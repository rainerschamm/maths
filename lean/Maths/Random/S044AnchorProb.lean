import Maths.Random.S044AnchorDet

/-!
# S58 (Theorem 58): the failure events for a fixed anchor and their probabilities

For a fixed anchor `v` (and a threshold `s₀`, the size `ρ` of `T`) the construction of
`Maths/Random/S044AnchorDet.lean` can fail in the following ways (`s058P…`):
* a cell is small (`|C a| < s₀`): Chebyshev (`pr_io_lt`, from `s055_cheb`);
* `|C t| ≥ s₀` but no `ρ`-subset of `C t` is hit by every point other than `v`: the covering lemma
  (Lemma 84, `cover`) after conditioning on the arrows at `v` (`pr_PT_le`);
* for `γ ∈ Γ`: `|T| = ρ`, `|C γ| ≥ s₀`, but some point other than `v` and outside `T` misses
  `missed T (C γ)`: `stage_last` after conditioning on the arrows at `v` and those ending in
  `W_t` (`pr_PG_le`);
* a large cell `D` has `|D| ≥ s₀` but some point other than `v` sends no arrow into it: a union
  bound after conditioning on the arrows at `v` (`pr_PB_le`).
Every event depends only on arrows with an end outside `W_y` (`dep_…`), hence not on the loops of
the points of `W_y`, which choose the anchor.
-/

namespace Modal.S058

open Modal Modal.Random Modal.Paths Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-! ## Congruences -/

lemma io_congr {v : Fin n} {W : Finset (Fin n)} {i o : Bool} {x x' : Fin n × Fin n → Bool}
    (h : ∀ u ∈ W, u ≠ v → x (u, v) = x' (u, v) ∧ x (v, u) = x' (v, u)) :
    s058io v W i o x = s058io v W i o x' := by
  unfold s058io
  refine Finset.filter_congr fun u hu => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (h u hu h1).1 ▸ h2, (h u hu h1).2 ▸ h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, (h u hu h1).1 ▸ h2, (h u hu h1).2 ▸ h3⟩

/-- `T` is a good set: a `ρ`-subset of `C t` hit by every point other than `v`. -/
def tGood (RF : S → S → Prop) (y t : S) (e : S ≃ Fin (Fintype.card S)) (ρ : ℕ) (v : Fin n)
    (x : Fin n × Fin n → Bool) (Q : Finset (Fin n)) : Prop :=
  Q ⊆ s058cell RF y e v t x ∧ Q.card = ρ ∧ ∀ s, s ≠ v → ∃ w ∈ Q, x (s, w) = true

/-- The set `T` (a good set if there is one). -/
noncomputable def tSet (RF : S → S → Prop) (y t : S) (e : S ≃ Fin (Fintype.card S)) (ρ : ℕ)
    (v : Fin n) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  pick (tGood RF y t e ρ v x)

variable {RF : S → S → Prop} {x0 y h t : S} {e : S ≃ Fin (Fintype.card S)}

lemma tSet_congr {ρ : ℕ} {v : Fin n} {x x' : Fin n × Fin n → Bool}
    (hC : s058cell RF y e v t x = s058cell RF y e v t x')
    (h : ∀ s, ∀ w ∈ s058cell RF y e v t x, x (s, w) = x' (s, w)) :
    tSet RF y t e ρ v x = tSet RF y t e ρ v x' := by
  unfold tSet
  congr 1
  funext Q
  apply propext
  unfold tGood
  rw [hC]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s hs => ?_⟩
    obtain ⟨w, hw, hx⟩ := h3 s hs
    exact ⟨w, hw, (h s w (hC ▸ h1 hw)).symm ▸ hx⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun s hs => ?_⟩
    obtain ⟨w, hw, hx⟩ := h3 s hs
    exact ⟨w, hw, (h s w (hC ▸ h1 hw)) ▸ hx⟩

lemma tSet_subset {ρ : ℕ} {v : Fin n} {x : Fin n × Fin n → Bool} :
    tSet RF y t e ρ v x ⊆ s058cell RF y e v t x := by
  unfold tSet
  rcases pick_or (tGood RF y t e ρ v x) with hg | he
  · exact hg.1
  · rw [he]; exact Finset.empty_subset _

/-! ## The events -/

/-- A cell is small. -/
def PS (D : Finset (Fin n)) (s₀ : ℝ) : Prop := (D.card : ℝ) < s₀

/-- The cover stage for `T` fails. -/
def PT (RF : S → S → Prop) (y t : S) (e : S ≃ Fin (Fintype.card S)) (ρ : ℕ) (s₀ : ℝ)
    (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  s₀ ≤ (s058cell RF y e v t x).card ∧ ¬ ∃ Q, tGood RF y t e ρ v x Q

/-- The stage of `γ` fails. -/
def PG (RF : S → S → Prop) (y t : S) (e : S ≃ Fin (Fintype.card S)) (ρ : ℕ) (s₀ : ℝ)
    (g : S) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (tSet RF y t e ρ v x).card = ρ ∧ s₀ ≤ (s058cell RF y e v g x).card ∧
    ¬ ∀ s, s ≠ v → s ∉ tSet RF y t e ρ v x →
      ∃ w ∈ missed (tSet RF y t e ρ v x) (s058cell RF y e v g x) x, x (s, w) = true

/-- A large cell `D` is missed by some point other than `v`. -/
def PB (D : Finset (Fin n)) (s₀ : ℝ) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  s₀ ≤ D.card ∧ ∃ s, s ≠ v ∧ ∀ w ∈ D, x (s, w) = false

/-! ## Dependence: only arrows with an end outside `W_y` -/

/-- The coordinates with an end outside `W_y`. -/
def Kgood (e : S ≃ Fin (Fintype.card S)) (y : S) : Set (Fin n × Fin n) :=
  {c | c.1 ∉ s058part e n y ∨ c.2 ∉ s058part e n y}

lemma part_ne {a b : S} (hab : a ≠ b) {u : Fin n} (hu : u ∈ s058part e n a) :
    u ∉ s058part e n b := fun h' => s058part_disj e hab hu h'

lemma io_congr_K {v : Fin n} {a : S} (ha : a ≠ y) {i o : Bool} {x x' : Fin n × Fin n → Bool}
    (h : ∀ c ∈ (Kgood e y : Set (Fin n × Fin n)), x c = x' c) :
    s058io v (s058part e n a) i o x = s058io v (s058part e n a) i o x' :=
  io_congr fun u hu _ => ⟨h _ (Or.inl (part_ne ha hu)), h _ (Or.inr (part_ne ha hu))⟩

lemma cell_congr_K {v : Fin n} {a : S} (ha : a ≠ y) {x x' : Fin n × Fin n → Bool}
    (h : ∀ c ∈ (Kgood e y : Set (Fin n × Fin n)), x c = x' c) :
    s058cell RF y e v a x = s058cell RF y e v a x' := io_congr_K ha h

lemma dep_PS {a : S} (ha : a ≠ y) (v : Fin n) (i o : Bool) (s₀ : ℝ) :
    Random.DependsOn (fun x => PS (s058io v (s058part e n a) i o x) s₀) (Kgood e y) :=
  fun x x' h => by simp only [PS]; rw [io_congr_K ha h]

lemma dep_PT (H : s058Hyp RF x0 y h t) (ρ : ℕ) (s₀ : ℝ) (v : Fin n) :
    Random.DependsOn (PT RF y t e ρ s₀ v) (Kgood e y) := fun x x' hxx => by
  have hC := cell_congr_K (RF := RF) (v := v) H.t_ne_y hxx
  have hw : ∀ s, ∀ w ∈ s058cell RF y e v t x, x (s, w) = x' (s, w) := fun s w hw =>
    hxx _ (Or.inr (part_ne H.t_ne_y (cell_part e v x hw)))
  unfold PT
  rw [hC]
  refine and_congr_right fun _ => not_congr (exists_congr fun Q => ?_)
  unfold tGood
  rw [hC]
  refine and_congr_right fun hQ => and_congr_right fun _ => forall₂_congr fun s _ =>
    exists_congr fun w => and_congr_right fun hwQ => ?_
  rw [hw s w (hC ▸ hQ hwQ)]

lemma dep_PG (H : s058Hyp RF x0 y h t) (ρ : ℕ) (s₀ : ℝ) {g : S} (hg : g ≠ y) (v : Fin n) :
    Random.DependsOn (PG RF y t e ρ s₀ g v) (Kgood e y) := fun x x' hxx => by
  have hC := cell_congr_K (RF := RF) (v := v) H.t_ne_y hxx
  have hT := tSet_congr (ρ := ρ) hC fun s w hw =>
    hxx _ (Or.inr (part_ne H.t_ne_y (cell_part e v x hw)))
  have hCg := cell_congr_K (RF := RF) (v := v) hg hxx
  have hwg : ∀ s, ∀ w ∈ s058cell RF y e v g x, x (s, w) = x' (s, w) := fun s w hw =>
    hxx _ (Or.inr (part_ne hg (cell_part e v x hw)))
  have hM : missed (tSet RF y t e ρ v x) (s058cell RF y e v g x) x' =
      missed (tSet RF y t e ρ v x) (s058cell RF y e v g x) x :=
    missed_congr _ _ fun u _ w hw => (hwg u w hw).symm
  unfold PG
  rw [← hT, ← hCg, hM]
  refine and_congr_right fun _ => and_congr_right fun _ => not_congr (forall₂_congr fun s _ =>
    forall_congr' fun _ => exists_congr fun w => and_congr_right fun hw => ?_)
  rw [hwg s w (missed_subset _ _ _ hw)]

lemma dep_PB {a : S} (ha : a ≠ y) (i o : Bool) (s₀ : ℝ) (v : Fin n) :
    Random.DependsOn (fun x => PB (s058io v (s058part e n a) i o x) s₀ v x) (Kgood e y) :=
  fun x x' hxx => by
    have hD := io_congr_K (v := v) (i := i) (o := o) ha hxx
    simp only [PB]
    rw [← hD]
    refine and_congr_right fun _ => exists_congr fun s => and_congr_right fun _ =>
      forall₂_congr fun w hw => ?_
    rw [hxx _ (Or.inr (part_ne ha (mem_io.1 hw).1))]

/-! ## Probabilities -/

variable {p : ℝ}

lemma pr_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι) (b : Bool) :
    pr p (fun x : ι → Bool => x c = b) = af p b := by
  rw [← (by simp : ∏ i ∈ ({c} : Finset ι), af p ((fun _ => b) i) = af p b),
    ← pr_allEq {c} (fun _ => b)]
  exact pr_congr fun x => by simp

/-- The two arrows between `u ≠ v` and `v` have the prescribed states. -/
lemma pr_io_one (v u : Fin n) (huv : u ≠ v) (i o : Bool) :
    pr p (fun x : Fin n × Fin n → Bool => x (u, v) = i ∧ x (v, u) = o) = af p i * af p o := by
  have hd : Disjoint ({(u, v)} : Set (Fin n × Fin n)) {(v, u)} := by
    simp only [Set.disjoint_singleton, ne_eq, Prod.mk.injEq, not_and]
    intro h; exact absurd h huv
  rw [pr_and (fun x y h => by rw [h (u, v) rfl]) (fun x y h => by rw [h (v, u) rfl]) hd,
    pr_coord, pr_coord]

lemma pr_io_two (v u w : Fin n) (hu : u ≠ v) (hw : w ≠ v) (huw : u ≠ w) (i o : Bool) :
    pr p (fun x : Fin n × Fin n → Bool => (x (u, v) = i ∧ x (v, u) = o) ∧
      (x (w, v) = i ∧ x (v, w) = o)) = (af p i * af p o) ^ 2 := by
  have hd : Disjoint ({(u, v), (v, u)} : Set (Fin n × Fin n)) {(w, v), (v, w)} := by
    rw [Set.disjoint_left]
    rintro c hc hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with h' | h' <;>
      simp only [Prod.mk.injEq] at h' <;> tauto
  rw [pr_and (K := {(u, v), (v, u)}) (K' := {(w, v), (v, w)})
    (fun x y h => by rw [h (u, v) (by simp), h (v, u) (by simp)])
    (fun x y h => by rw [h (w, v) (by simp), h (v, w) (by simp)]) hd,
    pr_io_one v u hu, pr_io_one v w hw, sq]

/-- **Chebyshev for a cell**: with `μ = |W \ {v}| p_i p_o`, `Pr(|cell| < s₀) ≤ 4/μ` when
`2 s₀ ≤ μ`. -/
theorem pr_io_lt (hp : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin n) (W : Finset (Fin n)) (i o : Bool)
    {s₀ : ℝ} (hμ : 0 < ((W.erase v).card : ℝ) * (af p i * af p o))
    (hs : 2 * s₀ ≤ ((W.erase v).card : ℝ) * (af p i * af p o)) :
    pr p (fun x => PS (s058io v W i o x) s₀) ≤
      4 / (((W.erase v).card : ℝ) * (af p i * af p o)) := by
  classical
  set t := af p i * af p o with htdef
  set μ := ((W.erase v).card : ℝ) * t with hμdef
  have ht0 : 0 ≤ t := mul_nonneg (af_nonneg hp hp1 i) (af_nonneg hp hp1 o)
  have hcheb := s055_cheb (p := p) hp hp1 (W.erase v)
    (fun u (x : Fin n × Fin n → Bool) => x (u, v) = i ∧ x (v, u) = o) ht0
    (fun u hu => pr_io_one v u (Finset.ne_of_mem_erase hu) i o)
    (fun u hu w hw huw => pr_io_two v u w (Finset.ne_of_mem_erase hu)
      (Finset.ne_of_mem_erase hw) huw i o) (by positivity : 0 < μ / 2)
  have hcard : ∀ x, s058io v W i o x =
      (W.erase v).filter (fun u => x (u, v) = i ∧ x (v, u) = o) := fun x => by
    ext u; simp [s058io, Finset.mem_erase]; tauto
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (hcheb.trans (le_of_eq ?_))
  · simp only [PS] at hx
    rw [hcard] at hx
    rw [abs_sub_comm, le_abs]
    left; linarith
  · field_simp; ring

/-- **The cover stage**, for a fixed anchor: conditioning on the arrows at `v`, then Lemma 84
on a subset of `C t` of size `m₀` (`m₀` with `κ L ≤ m₀ ≤ L²`). -/
theorem pr_PT_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : ℕ) (s₀ : ℝ) (v : Fin n) (m₀ : ℕ)
    (hm : (m₀ : ℝ) + 1 ≤ s₀) {ε : ℝ} (hε : 0 ≤ ε)
    (hcov : ∀ T : Finset (Fin n), T.card = m₀ →
      pr p (fun y : Fin (({v} : Finset (Fin n))ᶜ).card × Fin T.card → Bool =>
        ¬ ∃ Q : Finset (Fin T.card), Q.card = ρ ∧ ∀ s, ∃ d ∈ Q, y (s, d) = true) ≤ ε) :
    pr p (PT RF y t e ρ s₀ v) ≤ ε := by
  classical
  let K1 : Set (Fin n × Fin n) := {c | c.1 = v ∨ c.2 = v}
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun D x =>
    ¬ ∃ Q, Q ⊆ D.erase v ∧ Q.card = ρ ∧ ∀ s ∉ ({v} : Finset (Fin n)), ∃ w ∈ Q, x (s, w) = true
  have hstep : pr p (fun x => s₀ ≤ (s058cell RF y e v t x).card ∧
      F (s058cell RF y e v t x) x) ≤ ε := by
    refine pr_condition hp hp1 (K := K1) (fun x => s058cell RF y e v t x)
      (fun x x' hxx => io_congr fun u _ _ => ⟨hxx _ (Or.inr rfl), hxx _ (Or.inl rfl)⟩)
      (fun D => s₀ ≤ D.card) F (fun D x x' hxx => ?_) hε (fun D hD => ?_)
    · refine not_congr (exists_congr fun Q => and_congr_right fun hQ => and_congr_right fun _ =>
        forall₂_congr fun s hs => exists_congr fun w => and_congr_right fun hw => ?_)
      have hs' : s ≠ v := by simpa using hs
      have hw' : w ≠ v := Finset.ne_of_mem_erase (hQ hw)
      rw [hxx (s, w) (by simp [K1, hs', hw'])]
    · have hcard : m₀ ≤ (D.erase v).card := by
        have h1 := Finset.pred_card_le_card_erase (s := D) (a := v)
        have : (m₀ : ℝ) + 1 ≤ D.card := hm.trans hD
        have : m₀ + 1 ≤ D.card := by exact_mod_cast this
        omega
      obtain ⟨T, hTD, hTc⟩ := Finset.exists_subset_card_eq hcard
      calc pr p (F D) ≤ pr p (fun x : Fin n × Fin n → Bool => ¬ ∃ Q, Q ⊆ T ∧ Q.card = ρ ∧
            ∀ s ∉ ({v} : Finset (Fin n)), ∃ w ∈ Q, x (s, w) = true) :=
            pr_mono hp hp1 fun x hx ⟨Q, hQ, hQc, hQh⟩ => hx ⟨Q, hQ.trans hTD, hQc, hQh⟩
        _ = _ := pr_noCover_transfer {v} T ρ
        _ ≤ ε := hcov T hTc
  refine le_trans (pr_mono hp hp1 fun x hx => ⟨hx.1, fun ⟨Q, hQ, hQc, hQh⟩ => hx.2
    ⟨Q, ?_, hQc, fun s hs => hQh s (by simpa using hs)⟩⟩) hstep
  exact hQ.trans (Finset.erase_subset _ _)

/-- **The stage of `γ`**, for a fixed anchor: conditioning on the arrows at `v` and those ending
in `W_t`, then a bound `ε` for every fixed `T` with `|T| = ρ` and `D` with `|D| ≥ s₀`
(`stage_last`). -/
theorem pr_PG_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : ℕ) (s₀ : ℝ)
    {g : S} (hgt : g ≠ t) (v : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hlast : ∀ T D : Finset (Fin n), T.card = ρ → s₀ ≤ D.card →
      pr p (fun x => ¬ ∀ s ∉ T, ∃ w ∈ missed T D x, x (s, w) = true) ≤ ε) :
    pr p (PG RF y t e ρ s₀ g v) ≤ ε := by
  classical
  let K : Set (Fin n × Fin n) := {c | c.1 = v ∨ c.2 = v ∨ c.2 ∈ s058part e n t}
  let G : Finset (Fin n) × Finset (Fin n) → Prop := fun a =>
    a.1.card = ρ ∧ s₀ ≤ a.2.card ∧ v ∉ a.1 ∧ v ∉ a.2 ∧ a.2 ⊆ s058part e n g
  let F : Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ¬ ∀ s, s ≠ v → s ∉ a.1 → ∃ w ∈ missed (a.1.filter (· ≠ v))
      (a.2.filter (fun w => w ≠ v ∧ w ∈ s058part e n g)) x, x (s, w) = true
  have hgK : ∀ x x' : Fin n × Fin n → Bool, (∀ c ∈ K, x c = x' c) →
      s058cell RF y e v g x = s058cell RF y e v g x' := fun x x' hxx =>
    io_congr fun u _ _ => ⟨hxx _ (Or.inr (Or.inl rfl)), hxx _ (Or.inl rfl)⟩
  have htK : ∀ x x' : Fin n × Fin n → Bool, (∀ c ∈ K, x c = x' c) →
      tSet RF y t e ρ v x = tSet RF y t e ρ v x' := fun x x' hxx => by
    have hC : s058cell RF y e v t x = s058cell RF y e v t x' :=
      io_congr fun u _ _ => ⟨hxx _ (Or.inr (Or.inl rfl)), hxx _ (Or.inl rfl)⟩
    exact tSet_congr hC fun s w hw => hxx _ (Or.inr (Or.inr (cell_part e v x hw)))
  have hfilt : ∀ a : Finset (Fin n) × Finset (Fin n), G a →
      a.1.filter (· ≠ v) = a.1 ∧ a.2.filter (fun w => w ≠ v ∧ w ∈ s058part e n g) = a.2 :=
    fun a ha => ⟨Finset.filter_true_of_mem fun u hu h' => ha.2.2.1 (h' ▸ hu),
      Finset.filter_true_of_mem fun w hw => ⟨fun h' => ha.2.2.2.1 (h' ▸ hw), ha.2.2.2.2 hw⟩⟩
  have hstep : pr p (fun x => G (tSet RF y t e ρ v x, s058cell RF y e v g x) ∧
      F (tSet RF y t e ρ v x, s058cell RF y e v g x) x) ≤ ε := by
    refine pr_condition hp hp1 (K := K) (fun x => (tSet RF y t e ρ v x, s058cell RF y e v g x))
      (fun x x' hxx => by rw [htK x x' hxx, hgK x x' hxx]) G F (fun a x x' hxx => ?_) hε
      (fun a ha => ?_)
    · have hout : ∀ u w, u ≠ v → w ∈ a.2.filter (fun w => w ≠ v ∧ w ∈ s058part e n g) →
          x (u, w) = x' (u, w) := by
        intro u w hu hw
        obtain ⟨_, hwv, hwg⟩ := Finset.mem_filter.1 hw
        refine hxx _ ?_
        simp only [Set.mem_compl_iff, K, Set.mem_setOf_eq, not_or]
        exact ⟨hu, hwv, part_ne hgt hwg⟩
      have hM : missed (a.1.filter (· ≠ v)) (a.2.filter (fun w => w ≠ v ∧ w ∈ s058part e n g))
          x = missed (a.1.filter (· ≠ v))
            (a.2.filter (fun w => w ≠ v ∧ w ∈ s058part e n g)) x' :=
        missed_congr _ _ fun u hu w hw => hout u w (Finset.mem_filter.1 hu).2 hw
      simp only [F]
      rw [hM]
      exact not_congr (forall₂_congr fun s hs => forall_congr' fun _ => exists_congr fun w =>
        and_congr_right fun hw => by rw [hout s w hs (missed_subset _ _ _ hw)])
    · obtain ⟨h1, h2⟩ := hfilt a ha
      refine le_trans (pr_mono hp hp1 fun x hx => ?_) (hlast a.1 a.2 ha.1 ha.2.1)
      simp only [F, h1, h2] at hx
      intro hall
      exact hx fun s _ hs => hall s hs
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) hstep
  obtain ⟨hc, hs, hf⟩ := hx
  have hG : G (tSet RF y t e ρ v x, s058cell RF y e v g x) :=
    ⟨hc, hs, fun h' => (cell_arrows e v x (tSet_subset h')).1 rfl,
      fun h' => (cell_arrows e v x h').1 rfl, fun w hw => cell_part e v x hw⟩
  refine ⟨hG, ?_⟩
  obtain ⟨h1, h2⟩ := hfilt _ hG
  simp only [F, h1, h2]
  exact hf

/-- **A large cell**, for a fixed anchor: conditioning on the arrows at `v`, the probability that
`|D| ≥ s₀` and some point other than `v` misses `D` is at most `n q^k` when `k + 1 ≤ s₀`. -/
theorem pr_PB_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (s₀ : ℝ) (v : Fin n) (W : Finset (Fin n))
    (i o : Bool) (k : ℕ) (hk : (k : ℝ) + 1 ≤ s₀) :
    pr p (fun x => PB (s058io v W i o x) s₀ v x) ≤ n * (1 - p) ^ k := by
  classical
  let K1 : Set (Fin n × Fin n) := {c | c.1 = v ∨ c.2 = v}
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun D x =>
    ∃ s ∈ (univ.erase v : Finset (Fin n)), ∀ w ∈ D.erase v, x (s, w) = false
  have hq0 : 0 ≤ 1 - p := by linarith
  have hstep : pr p (fun x => s₀ ≤ (s058io v W i o x).card ∧ F (s058io v W i o x) x) ≤
      n * (1 - p) ^ k := by
    refine pr_condition hp hp1 (K := K1) (fun x => s058io v W i o x)
      (fun x x' hxx => io_congr fun u _ _ => ⟨hxx _ (Or.inr rfl), hxx _ (Or.inl rfl)⟩)
      (fun D => s₀ ≤ D.card) F (fun D x x' hxx => ?_) (by positivity) (fun D hD => ?_)
    · refine exists_congr fun s => and_congr_right fun hs => forall₂_congr fun w hw => ?_
      have hs' : s ≠ v := Finset.ne_of_mem_erase hs
      have hw' : w ≠ v := Finset.ne_of_mem_erase hw
      rw [hxx (s, w) (by simp [K1, hs', hw'])]
    · have hcard : k ≤ (D.erase v).card := by
        have h1 := Finset.pred_card_le_card_erase (s := D) (a := v)
        have : (k : ℝ) + 1 ≤ D.card := hk.trans hD
        have : k + 1 ≤ D.card := by exact_mod_cast this
        omega
      calc pr p (F D) ≤ ∑ s ∈ (univ.erase v : Finset (Fin n)),
            pr p (fun x : Fin n × Fin n → Bool => ∀ w ∈ D.erase v, x (s, w) = false) :=
            pr_exists_le hp hp1 _ _
        _ ≤ ∑ _s ∈ (univ.erase v : Finset (Fin n)), (1 - p) ^ k := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hinj : Function.Injective (fun w : Fin n => (s, w)) := fun w w' h' => by
              simpa using congrArg Prod.snd h'
            rw [show pr p (fun x : Fin n × Fin n → Bool => ∀ w ∈ D.erase v, x (s, w) = false)
                = (1 - p) ^ (D.erase v).card from by
              rw [← Finset.card_image_of_injective _ hinj, ← pr_allFalse]
              exact pr_congr fun x => by simp]
            exact pow_le_pow_of_le_one hq0 (by linarith) hcard
        _ ≤ n * (1 - p) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
            have := Finset.card_le_univ (univ.erase v : Finset (Fin n))
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
  refine le_trans (pr_mono hp hp1 fun x hx => ⟨hx.1, ?_⟩) hstep
  obtain ⟨s, hs, hall⟩ := hx.2
  exact ⟨s, Finset.mem_erase.2 ⟨hs, mem_univ _⟩, fun w hw => hall w (Finset.mem_of_mem_erase hw)⟩

end Modal.S058
