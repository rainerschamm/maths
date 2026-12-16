import Maths.Random.S212Fail

/-!
# S212: the failure events given `D_σ`, part 2

(p), (s), the size of `S₁`, the sizes of the small sets, the count `|B₁₀|`, the counts of the
candidates for the big sets, and (h0).
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

local notation "β" => Modal.S207.beta

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

lemma beta_le_one' (k : ℕ) : β k ≤ 1 := by
  unfold Modal.S207.beta
  have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  linarith

/-- The arrows of (p). -/
def Pev (x0 r : Fin n) (x : St n) : Prop :=
  x (x0, x0) = false ∧ x (r, r) = false ∧ x (r, x0) = false

include hS0 hSr hxr in
/-- **(p)**: `P(D ∧ (p)) ≥ P(D)/8`. -/
theorem pr_D_P : pr (1 / 2) (Dev S x0 r) / 8 ≤ pr (1 / 2) (fun x => Dev S x0 r x ∧ Pev x0 r x) := by
  set Jc : Finset (Fin n × Fin n) := {(r, r), (r, x0)}
  have hJC : Disjoint Jc (CoreC S x0 r) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Jc, CoreC, mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq] at h1 h2
    grind
  have hJT : ∀ v ∈ OutF S x0 r, Disjoint Jc (Tile S x0 r v) := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_OutF.1 hv
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [Jc, Tile, mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq] at h1 h2
    grind
  have hdep : Random.DependsOn (Pev x0 r) ↑(Tx S x0 ∪ Jc) := fun x y h => by
    unfold Pev
    rw [h (x0, x0) (by simp [Tx]), h (r, r) (by simp [Jc]), h (r, x0) (by simp [Jc])]
  rw [pr_D_x0 hS0 hSr hxr Jc hJC hJT _ hdep, pr_Dev hS0 hSr hxr]
  have e : pr (1 / 2) (fun x => cond S x0 x0 x ∧ Pev x0 r x) = (1 / 2) ^ 3 := by
    have e1 : (x0, x0) ≠ (r, r) := by simp [hxr]
    have e2 : (x0, x0) ≠ (r, x0) := by simp [hxr]
    have e3 : (r, r) ≠ (r, x0) := by simp [hxr.symm]
    have hc : ({(x0, x0), (r, r), (r, x0)} : Finset (Fin n × Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [e1, e2]), card_insert_of_notMem (by simp [e3]),
        card_singleton]
    rw [← hc, ← pr_presc _ (fun _ => false)]
    refine pr_congr fun x => ?_
    simp only [cond, Pev, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h1, h2, h3⟩ i (rfl | rfl | rfl) <;> assumption
    · intro h
      have h1 := h _ (Or.inl rfl)
      exact ⟨fun h' => by simp [h1] at h', h1, h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
  rw [e]
  have hβ : β S.card ≤ 1 := beta_le_one' S.card
  have hβ0 := beta_pos' S.card
  have hC := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Core S x0 r)
  have hO : 0 ≤ β S.card ^ (OutF S x0 r).card := by positivity
  have : pr (1 / 2) (Core S x0 r) * β S.card * β S.card ^ (OutF S x0 r).card ≤
      pr (1 / 2) (Core S x0 r) * β S.card ^ (OutF S x0 r).card := by
    have := mul_le_mul_of_nonneg_left hβ (mul_nonneg hC hO)
    nlinarith
  nlinarith

/-- (s): `x₀` has an arrow into `S₁` and one into `S₀`. -/
def Sev (S : Finset (Fin n)) (x0 : Fin n) (x : St n) : Prop :=
  (∃ s ∈ S, x (s, x0) = true ∧ x (x0, s) = true) ∧ ∃ s ∈ S, x (s, x0) = false ∧ x (x0, s) = true

omit hS0 hSr hxr in
lemma pr_miss_pairs (hS0 : x0 ∉ S) (c : Bool) :
    pr (1 / 2) (fun x : St n => ∀ s ∈ S, ¬ (x (s, x0) = c ∧ x (x0, s) = true)) =
      (3 / 4) ^ S.card := by
  have hdep : ∀ s ∈ S, Random.DependsOn (fun x : St n => ¬ (x (s, x0) = c ∧ x (x0, s) = true))
      ↑({(s, x0), (x0, s)} : Finset (Fin n × Fin n)) := fun s _ x y h => by
    show ¬ (x (s, x0) = c ∧ x (x0, s) = true) ↔ ¬ (y (s, x0) = c ∧ y (x0, s) = true)
    rw [h (s, x0) (by simp), h (x0, s) (by simp)]
  rw [pr_forall_finset S _ _ hdep (fun s hs t ht hst => by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro i h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp only [Prod.mk.injEq] at h
    · exact hst h.1
    · exact hS0 (h.1 ▸ hs)
    · exact hS0 (h.1 ▸ ht)
    · exact hst h.2)]
  rw [Finset.prod_congr rfl (g := fun _ => (3 / 4 : ℝ)), Finset.prod_const]
  intro s hs
  have hne : (s, x0) ≠ (x0, s) := fun h => hS0 (by simp only [Prod.mk.injEq] at h; exact h.1 ▸ hs)
  have h2 := pr_presc ({(s, x0), (x0, s)} : Finset (Fin n × Fin n))
    (fun i => if i = (s, x0) then c else true)
  rw [card_insert_of_notMem (by simp [hne]), card_singleton] at h2
  have h3 := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St n => x (s, x0) = c ∧ x (x0, s) = true)
  have h4 : pr (1 / 2) (fun x : St n => x (s, x0) = c ∧ x (x0, s) = true) = (1 / 2) ^ 2 := by
    rw [← h2]; refine pr_congr fun x => ?_
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ i (rfl | rfl)
      · simp [h1]
      · simp [hne.symm, h2]
    · intro h; exact ⟨by simpa using h _ (Or.inl rfl), by simpa [hne.symm] using h _ (Or.inr rfl)⟩
  rw [h4] at h3; linarith

include hS0 hSr hxr in
/-- **(s)**: `P(D ∧ ¬(s)) ≤ 2 (3/4)^k / β · P(D)`. -/
theorem pr_D_notS :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ Sev S x0 x) ≤
      2 * (3 / 4) ^ S.card / β S.card * pr (1 / 2) (Dev S x0 r) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hJC : Disjoint (S ×ˢ {x0}) (CoreC S x0 r) := disj_S1_Core hS0 hSr hxr
  have hJT := fun v (hv : v ∈ OutF S x0 r) => disj_S1_Tile (r := r) hS0 hv
  have hM : ∀ c : Bool, Random.DependsOn
      (fun x : St n => ∀ s ∈ S, ¬ (x (s, x0) = c ∧ x (x0, s) = true)) ↑(Tx S x0 ∪ S ×ˢ {x0}) :=
    fun c x y h => forall₂_congr fun s hs => by
      rw [h (s, x0) (by simp [hs]), h (x0, s) (by simp [Tx, hs])]
  have hb : ∀ c : Bool, pr (1 / 2) (fun x => Dev S x0 r x ∧
      ∀ s ∈ S, ¬ (x (s, x0) = c ∧ x (x0, s) = true)) ≤
        (3 / 4) ^ S.card / β S.card * pr (1 / 2) (Dev S x0 r) := by
    intro c
    rw [pr_D_x0 hS0 hSr hxr _ hJC hJT _ (hM c), pr_Dev hS0 hSr hxr]
    have h1 : pr (1 / 2) (fun x => cond S x0 x0 x ∧ ∀ s ∈ S, ¬ (x (s, x0) = c ∧ x (x0, s) = true))
        ≤ (3 / 4) ^ S.card := by
      rw [← pr_miss_pairs hS0 c]; exact pr_mono hp hp1 fun x h => h.2
    have hβ0 := beta_pos' S.card
    have hC := pr_nonneg (p := (1 / 2 : ℝ)) hp hp1 (Core S x0 r)
    have hO : 0 ≤ β S.card ^ (OutF S x0 r).card := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC hO)
    nlinarith
  calc pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ Sev S x0 x)
      ≤ pr (1 / 2) (fun x => (Dev S x0 r x ∧ ∀ s ∈ S, ¬ (x (s, x0) = true ∧ x (x0, s) = true)) ∨
          (Dev S x0 r x ∧ ∀ s ∈ S, ¬ (x (s, x0) = false ∧ x (x0, s) = true))) :=
        pr_mono hp hp1 fun x ⟨hD, hs⟩ => by
          unfold Sev at hs
          by_cases h1 : ∃ s ∈ S, x (s, x0) = true ∧ x (x0, s) = true
          · exact Or.inr ⟨hD, fun s hs' h' => hs ⟨h1, s, hs', h'⟩⟩
          · exact Or.inl ⟨hD, fun s hs' h' => h1 ⟨s, hs', h'⟩⟩
    _ ≤ _ := pr_or_le hp hp1 _ _
    _ ≤ _ := by
        have h1 := hb true
        have h2 := hb false
        have e : 2 * (3 / 4 : ℝ) ^ S.card / β S.card * pr (1 / 2) (Dev S x0 r) =
            (3 / 4) ^ S.card / β S.card * pr (1 / 2) (Dev S x0 r) +
              (3 / 4) ^ S.card / β S.card * pr (1 / 2) (Dev S x0 r) := by ring
        rw [e]; exact add_le_add h1 h2

/-! ## Chebyshev and Markov for tile events -/

/-- The hypotheses on an event `J` beside `D_σ`. -/
structure JOk (S : Finset (Fin n)) (x0 r : Fin n) (Jc : Finset (Fin n × Fin n))
    (J : St n → Prop) : Prop where
  hJC : Disjoint Jc (CoreC S x0 r)
  hJT : ∀ v ∈ OutF S x0 r, Disjoint Jc (Tile S x0 r v)
  hJx : Disjoint (Tx S x0) Jc
  hJ : Random.DependsOn J ↑Jc

lemma JOk_true : JOk S x0 r ∅ (fun _ => True) :=
  ⟨by simp, fun _ _ => by simp, by simp, fun _ _ _ => Iff.rfl⟩

include hS0 hSr hxr in
lemma JOk_S1 (A : Finset (Fin n)) : JOk S x0 r (S ×ˢ {x0}) (S1eq S x0 A) :=
  ⟨disj_S1_Core hS0 hSr hxr, fun _ hv => disj_S1_Tile hS0 hv, disj_Tx_S1 hS0, dep_S1eq A⟩

include hS0 hSr hxr in
lemma pr_DJ_tiles {Jc : Finset (Fin n × Fin n)} {J : St n → Prop} (hJ : JOk S x0 r Jc J)
    (Y : Finset (Fin n)) (hY : Y ⊆ OutF S x0 r) (L : Fin n → St n → Prop)
    (hL : ∀ v ∈ Y, Random.DependsOn (L v) ↑(Tile S x0 r v)) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧ ∀ v ∈ Y, L v x) =
      pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) *
        ∏ v ∈ Y, (pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card) := by
  have h1 := pr_D_tiles hS0 hSr hxr Jc hJ.hJC hJ.hJT hJ.hJx J hJ.hJ Y hY L hL
  have h0 := pr_D_tiles hS0 hSr hxr Jc hJ.hJC hJ.hJT hJ.hJx J hJ.hJ ∅ (empty_subset _) L
    (fun v hv => absurd hv (Finset.notMem_empty v))
  rw [Finset.prod_empty, mul_one] at h0
  rw [pr_congr (B := fun x => Dev S x0 r x ∧ J x ∧ ∀ v ∈ Y, L v x) (fun x => and_assoc), h1,
    show pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) = pr (1 / 2) (Dev S x0 r) * pr (1 / 2) J by
      rw [← h0]; exact pr_congr fun x => by simp]

open Classical in
include hS0 hSr hxr in
/-- **Chebyshev for a tile event given `D_σ ∧ J`.** -/
theorem cheb_tile {Jc : Finset (Fin n × Fin n)} {J : St n → Prop} (hJ : JOk S x0 r Jc J)
    (L : Fin n → St n → Prop) (hL : ∀ v ∈ OutF S x0 r, Random.DependsOn (L v) ↑(Tile S x0 r v))
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ v ∈ OutF S x0 r, pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card = t)
    {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧
      s ≤ |(((OutF S x0 r).filter fun v => L v x).card : ℝ) - (OutF S x0 r).card * t|) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) * ((OutF S x0 r).card * t / s ^ 2) := by
  have h := Modal.S207.s207_cheb (OutF S x0 r) (fun x => Dev S x0 r x ∧ J x) L ht0 (fun u hu => by
      have := pr_DJ_tiles hS0 hSr hxr hJ {u} (by simpa using hu) L (by simpa using hL u hu)
      rw [Finset.prod_singleton, ht u hu] at this
      rw [mul_comm t, ← this]; exact pr_congr fun x => by simp)
    (fun u hu w hw huw => by
      have := pr_DJ_tiles hS0 hSr hxr hJ {u, w} (by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption)
        L (by intro v hv; simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact hL _ hu
              · exact hL _ hw)
      rw [Finset.prod_pair huw, ht u hu, ht w hw] at this
      rw [show t ^ 2 * pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) =
        pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) * (t * t) by ring, ← this]
      exact pr_congr fun x => by simp [and_assoc]) hs
  exact h

open Classical in
include hS0 hSr hxr in
/-- **Markov for a tile event given `D_σ ∧ J`.** -/
theorem markov_tile {Jc : Finset (Fin n × Fin n)} {J : St n → Prop} (hJ : JOk S x0 r Jc J)
    (L : Fin n → St n → Prop) (hL : ∀ v ∈ OutF S x0 r, Random.DependsOn (L v) ↑(Tile S x0 r v))
    {t : ℝ} (ht : ∀ v ∈ OutF S x0 r, pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card ≤ t)
    {M : ℝ} (hM : 0 < M) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧
      M < (((OutF S x0 r).filter fun v => L v x).card : ℝ)) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) * ((OutF S x0 r).card * t / M) := by
  have h := markov_on (OutF S x0 r) (fun x => Dev S x0 r x ∧ J x) L hM
  have hsum : ∑ u ∈ OutF S x0 r, pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧ L u x) ≤
      ∑ u ∈ OutF S x0 r, pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) * t := by
    refine Finset.sum_le_sum fun u hu => ?_
    have := pr_DJ_tiles hS0 hSr hxr hJ {u} (by simpa using hu) L (by simpa using hL u hu)
    rw [Finset.prod_singleton] at this
    rw [show pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧ L u x) =
      pr (1 / 2) (fun x => (Dev S x0 r x ∧ J x) ∧ ∀ v ∈ ({u} : Finset (Fin n)), L v x) from
      pr_congr fun x => by simp, this]
    exact mul_le_mul_of_nonneg_left (ht u hu) (pr_nonneg (by norm_num) (by norm_num) _)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  calc _ ≤ _ := h
    _ ≤ (OutF S x0 r).card * (pr (1 / 2) (fun x => Dev S x0 r x ∧ J x) * t) / M :=
        div_le_div_of_nonneg_right hsum hM.le
    _ = _ := by ring

/-! ## The size of `S₁` -/

lemma dep_atom (i : Fin n × Fin n) (c : Bool) :
    Random.DependsOn (fun x : St n => x i = c) ↑({i} : Finset (Fin n × Fin n)) :=
  fun x y h => by show x i = c ↔ y i = c; rw [h i (by simp)]

lemma pr_atom (i : Fin n × Fin n) (c : Bool) : pr (1 / 2) (fun x : St n => x i = c) = 1 / 2 := by
  have := pr_presc ({i} : Finset (Fin n × Fin n)) (fun _ => c)
  rw [card_singleton, pow_one] at this
  exact (pr_congr fun x => by simp).trans this

include hS0 hSr hxr in
/-- `P(D ∧ ¬ (κ ≤ |S₁|, |S₀|)) ≤ P(D) (k/2)/s²` when `κ + s ≤ k/2`. -/
theorem pr_D_S1bad (κ : ℕ) {s : ℝ} (hs : 0 < s) (hκ : (κ : ℝ) + s ≤ S.card / 2) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ S1ok S x0 κ x) ≤
      pr (1 / 2) (Dev S x0 r) * (S.card * (1 / 2) / s ^ 2) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1 : ∀ u ∈ S, pr (1 / 2) (fun x => Dev S x0 r x ∧ x (u, x0) = true) =
      1 / 2 * pr (1 / 2) (Dev S x0 r) := by
    intro u hu
    rw [pr_D_J hS0 hSr hxr {(u, x0)} (by simp [hu]) (fun x => x (u, x0) = true)
      (dep_atom _ _), pr_atom]
    ring
  have h2 : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      pr (1 / 2) (fun x => Dev S x0 r x ∧ x (u, x0) = true ∧ x (w, x0) = true) =
        (1 / 2) ^ 2 * pr (1 / 2) (Dev S x0 r) := by
    intro u hu w hw huw
    rw [pr_D_J hS0 hSr hxr {(u, x0), (w, x0)} (by
        intro i hi; simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hu, hw])
      (fun x => x (u, x0) = true ∧ x (w, x0) = true)
      ((dep_atom (u, x0) true).and (dep_atom (w, x0) true) |>.mono (by
        intro i hi; simp only [Set.mem_union, Finset.coe_singleton, Set.mem_singleton_iff] at hi
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]; exact hi)),
      pr_and (dep_atom (u, x0) true) (dep_atom (w, x0) true) (by simp [huw]), pr_atom, pr_atom]
    ring
  have h := Modal.S207.s207_cheb S (Dev S x0 r) (fun u x => x (u, x0) = true)
    (t := 1 / 2) (by norm_num) h1 h2 hs
  refine le_trans (pr_mono hp hp1 fun x ⟨hD, hok⟩ => ⟨hD, ?_⟩) h
  suffices key : s ≤ |((S1set S x0 x).card : ℝ) - S.card * (1 / 2)| by
    convert key using 4; unfold S1set; congr 1; ext; simp
  have hsd : (S \ S1set S x0 x).card = S.card - (S1set S x0 x).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have hle : (S1set S x0 x).card ≤ S.card := card_le_card (filter_subset _ _)
  unfold S1ok at hok
  rw [hsd] at hok
  push Not at hok
  by_cases h1 : κ ≤ (S1set S x0 x).card
  · have h2 := hok h1
    have h2' : ((S.card - (S1set S x0 x).card : ℕ) : ℝ) < κ := by exact_mod_cast h2
    rw [Nat.cast_sub hle] at h2'
    rw [le_abs]; left; linarith
  · push Not at h1
    have h1' : ((S1set S x0 x).card : ℝ) < κ := by exact_mod_cast h1
    rw [le_abs]; right; linarith

/-! ## The sizes of the small sets -/

/-- The mean size of a set `Q_{ab}`. -/
noncomputable def muQ (S : Finset (Fin n)) (x0 r : Fin n) : ℝ :=
  (OutF S x0 r).card * ((1 / 2) ^ (S.card + 3) / β S.card)

/-- The mean size of a set `U_{ab}`. -/
noncomputable def muU (S : Finset (Fin n)) (x0 r : Fin n) : ℝ :=
  (OutF S x0 r).card * ((1 / 2) ^ (S.card + 3) * (1 - (1 / 2) ^ S.card) / β S.card)

open Classical in
lemma card_smallSet_q (x : St n) (a b : Bool) :
    (smallSet S x0 r (false, a, b) x).card =
      ((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card := by
  unfold smallSet; congr 1; ext v
  simp only [mem_filter]
  exact and_congr_right fun hv => smallIdx_q hv a b

open Classical in
lemma card_smallSet_u (x : St n) (a b : Bool) :
    (smallSet S x0 r (true, a, b) x).card =
      ((OutF S x0 r).filter fun v => Um S x0 r a b v x).card := by
  unfold smallSet; congr 1; ext v
  simp only [mem_filter]
  exact and_congr_right fun hv => smallIdx_u hv a b

include hS0 hSr hxr in
/-- `P(D ∧ ¬ SZok) ≤ P(D) · 8 μ_Q / s²` when `L + s ≤ μ_U` and `μ_Q + s ≤ L_m`. -/
theorem pr_D_SZbad {L Lm : ℕ} {s : ℝ} (hs : 0 < s) (hL : (L : ℝ) + s ≤ muU S x0 r)
    (hLm : muQ S x0 r + s ≤ Lm) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ SZok S x0 r L Lm x) ≤
      pr (1 / 2) (Dev S x0 r) * (8 * (muQ S x0 r / s ^ 2)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hβ := beta_pos' S.card
  have hUQ : muU S x0 r ≤ muQ S x0 r := by
    unfold muU muQ
    have : (1 / 2 : ℝ) ^ (S.card + 3) * (1 - (1 / 2) ^ S.card) / β S.card ≤
        (1 / 2) ^ (S.card + 3) / β S.card := by
      apply div_le_div_of_nonneg_right _ hβ.le
      have : (0 : ℝ) ≤ (1 / 2) ^ S.card := by positivity
      have : (0 : ℝ) ≤ (1 / 2) ^ (S.card + 3) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hμU0 : 0 ≤ muU S x0 r := by
    unfold muU
    have : (1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ S.card := by linarith
    positivity
  -- the events per small set
  let Ev : Sm → St n → Prop := fun j x => match j with
    | (false, a, b) => s ≤ |(((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card : ℝ) -
        muQ S x0 r|
    | (true, a, b) => s ≤ |(((OutF S x0 r).filter fun v => Um S x0 r a b v x).card : ℝ) -
        muU S x0 r|
  have hsub : ∀ x, Dev S x0 r x ∧ ¬ SZok S x0 r L Lm x →
      ∃ j ∈ (univ : Finset Sm), (Dev S x0 r x ∧ True) ∧ Ev j x := by
    intro x ⟨hD, hok⟩
    unfold SZok at hok; push Not at hok
    obtain ⟨⟨c, a, b⟩, hj⟩ := hok
    refine ⟨(c, a, b), mem_univ _, ⟨hD, trivial⟩, ?_⟩
    cases c
    · rw [card_smallSet_q] at hj
      show s ≤ |_ - _|
      by_cases h1 : L ≤ ((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card
      · have := hj h1
        have : (Lm : ℝ) < (((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card : ℝ) := by
          exact_mod_cast this
        rw [le_abs]; left; linarith
      · push Not at h1
        have : (((OutF S x0 r).filter fun v => Qm S x0 r a b v x).card : ℝ) < L := by
          exact_mod_cast h1
        rw [le_abs]; right; linarith
    · rw [card_smallSet_u] at hj
      show s ≤ |_ - _|
      by_cases h1 : L ≤ ((OutF S x0 r).filter fun v => Um S x0 r a b v x).card
      · have := hj h1
        have : (Lm : ℝ) < (((OutF S x0 r).filter fun v => Um S x0 r a b v x).card : ℝ) := by
          exact_mod_cast this
        rw [le_abs]; left; linarith
      · push Not at h1
        have : (((OutF S x0 r).filter fun v => Um S x0 r a b v x).card : ℝ) < L := by
          exact_mod_cast h1
        rw [le_abs]; right; linarith
  have hD1 : pr (1 / 2) (fun x => Dev S x0 r x ∧ True) = pr (1 / 2) (Dev S x0 r) :=
    pr_congr fun x => by simp
  have hb : ∀ j : Sm, pr (1 / 2) (fun x => (Dev S x0 r x ∧ True) ∧ Ev j x) ≤
      pr (1 / 2) (Dev S x0 r) * (muQ S x0 r / s ^ 2) := by
    rintro ⟨c, a, b⟩
    cases c
    · have := cheb_tile hS0 hSr hxr JOk_true (fun v x => Qm S x0 r a b v x)
        (fun v _ => dep_Qm a b v) (t := (1 / 2) ^ (S.card + 3) / β S.card) (by positivity)
        (fun v hv => by rw [pr_Qm hS0 hSr hxr a b hv]) hs
      rw [hD1] at this
      exact this
    · have h := cheb_tile hS0 hSr hxr JOk_true (fun v x => Um S x0 r a b v x)
        (fun v _ => dep_Um a b v) (t := (1 / 2) ^ (S.card + 3) * (1 - (1 / 2) ^ S.card) / β S.card)
        (by have : (1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have : 0 ≤ 1 - (1 / 2 : ℝ) ^ S.card := by linarith
            positivity)
        (fun v hv => by rw [pr_Um hS0 hSr hxr a b hv]) hs
      rw [hD1] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp hp1 _))
      exact div_le_div_of_nonneg_right hUQ (by positivity)
  calc _ ≤ pr (1 / 2) (fun x => ∃ j ∈ (univ : Finset Sm), (Dev S x0 r x ∧ True) ∧ Ev j x) :=
        pr_mono hp hp1 hsub
    _ ≤ ∑ j : Sm, pr (1 / 2) (fun x => (Dev S x0 r x ∧ True) ∧ Ev j x) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _j : Sm, pr (1 / 2) (Dev S x0 r) * (muQ S x0 r / s ^ 2) :=
        Finset.sum_le_sum fun j _ => hb j
    _ = _ := by rw [Finset.sum_const, card_univ]; simp; ring

/-! ## The count `|B₁₀|` and (h0) -/

open Classical in
lemma B10_sub {A : Finset (Fin n)} (hA : A ⊆ S) {x : St n} (h : S1eq S x0 A x) :
    B10set S x0 r x ⊆ (OutF S x0 r).filter fun v => B10ev S A v x := by
  classical
  intro v hv
  simp only [B10set, mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have h2 := hv.2.2
  rw [H1_iff hA h, H0_iff h] at h2
  unfold B10ev
  exact not_and_or.mp h2

include hS0 hSr hxr in
/-- `P(D ∧ S₁ = A ∧ |B₁₀| > M_b) ≤ P(D ∧ S₁ = A) |Out| (2^{-|A|} + 2^{-|S \ A|}) / (β M_b)`. -/
theorem pr_D_Bbad {A : Finset (Fin n)} (hA : A ⊆ S) {Mb : ℕ} (hMb : 0 < Mb) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ S1eq S x0 A x) ∧ ¬ Bok S x0 r Mb x) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x) * ((OutF S x0 r).card *
        (((1 / 2) ^ A.card + (1 / 2) ^ (S \ A).card) / β S.card) / Mb) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hβ := beta_pos' S.card
  refine le_trans (pr_mono hp hp1 fun x ⟨⟨hD, hS⟩, hB⟩ => ⟨⟨hD, hS⟩, ?_⟩)
    (markov_tile hS0 hSr hxr (JOk_S1 hS0 hSr hxr A) (fun v x => B10ev S A v x)
      (fun v _ => dep_B10ev A hA v) (fun v _ => div_le_div_of_nonneg_right
        ((pr_mono hp hp1 fun x h => h.2).trans (pr_B10ev_le A v)) hβ.le)
      (by exact_mod_cast hMb : (0 : ℝ) < Mb))
  unfold Bok at hB; push Not at hB
  have := card_le_card (B10_sub (r := r) hA hS)
  exact_mod_cast lt_of_lt_of_le hB this

/-- (h0): the points of the sets `U_{ab}` have arrows into `S₁` and `S₀`. -/
def H0cond (S : Finset (Fin n)) (x0 r : Fin n) (x : St n) : Prop :=
  ∀ v a b, smallIdx S x0 r x v = some (true, a, b) → H1 S x0 x v ∧ H0 S x0 x v

include hS0 hSr hxr in
/-- `P(D ∧ S₁ = A ∧ ¬(h0)) ≤ P(D ∧ S₁ = A) · 2 |Out| 2^{-k} (2^{-|A|} + 2^{-|S \ A|}) / β`. -/
theorem pr_D_h0bad {A : Finset (Fin n)} (hA : A ⊆ S) :
    pr (1 / 2) (fun x => (Dev S x0 r x ∧ S1eq S x0 A x) ∧ ¬ H0cond S x0 r x) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x) * ((OutF S x0 r).card *
        ((1 / 2) ^ S.card * ((1 / 2) ^ A.card + (1 / 2) ^ (S \ A).card) / β S.card) / (1 / 2)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hβ := beta_pos' S.card
  refine le_trans (pr_mono hp hp1 fun x ⟨⟨hD, hS⟩, hB⟩ => ⟨⟨hD, hS⟩, ?_⟩)
    (markov_tile hS0 hSr hxr (JOk_S1 hS0 hSr hxr A)
      (fun v x => (∀ s ∈ S, x (s, v) = false) ∧ B10ev S A v x)
      (fun v _ => (Random.DependsOn.and (dep_noIn (x0 := x0) (r := r) v)
        (dep_B10ev (x0 := x0) (r := r) A hA v)).mono (by simp))
      (fun v hv => div_le_div_of_nonneg_right
        ((pr_mono hp hp1 fun x h => h.2).trans (pr_h0ev_le hA (mem_OutF.1 hv).1)) hβ.le)
      (by norm_num : (0 : ℝ) < 1 / 2))
  unfold H0cond at hB; push Not at hB
  obtain ⟨v, a, b, hv, hnot⟩ := hB
  have hO := smallIdx_out hv
  have hvO : v ∈ OutF S x0 r := mem_OutF.2 hO.1
  have hU := (smallIdx_u hvO a b).1 hv
  have hmem : v ∈ (OutF S x0 r).filter fun v => (∀ s ∈ S, x (s, v) = false) ∧ B10ev S A v x := by
    simp only [mem_filter]
    refine ⟨hvO, hU.2.1, ?_⟩
    rw [H1_iff hA hS, H0_iff hS] at hnot
    unfold B10ev
    by_cases h : ∃ s ∈ A, x (v, s) = true
    · exact Or.inr (hnot h)
    · exact Or.inl h
  have : 1 ≤ ((OutF S x0 r).filter fun v => (∀ s ∈ S, x (s, v) = false) ∧ B10ev S A v x).card :=
    card_pos.2 ⟨v, hmem⟩
  have : (1 : ℝ) ≤ (((OutF S x0 r).filter fun v =>
      (∀ s ∈ S, x (s, v) = false) ∧ B10ev S A v x).card : ℝ) := by exact_mod_cast this
  refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) ?_
  convert this using 3; ext; simp

end Modal.S212
