import Maths.Random.S044CBackProb
import Maths.Random.S059Tools

/-!
# S44 (monograph Theorem 7.10) in general: the construction on a region

The construction of Lemma 43 (with one seed `c` of another size, `S044CBack.lean`) is carried out
on the frame induced on a region `Y ⊆ Fin n` (the points outside the candidates `V*` and the
cluster `T` of `t`), read through the enumeration `s044c_e Y : Fin |Y| → Fin n`.

* `s044c_res Y x`: the induced configuration; `s044c_pr_res`: an event of the induced
  configuration has its own probability (`pr_comp`).
* `s044c_Back`: the back end: no bad event of the construction on `Y` (`Bad`, `s044c_BadC`), and
  every point of a set `Xa` outside `Y` sends an arrow into the core of every cluster other than
  that of `c`, and the points of `X0 ⊆ Xa` also into the cluster of `c`.
* `s044c_pr_not_back_le`: its probability of failure, for fixed `n`.
* `s044c_back_dependsOn`: it looks only at the arrows that end in `Y`, and not at the arrows inside
  the seeds without loops.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {n : ℕ} {p : ℝ}

/-! ## The region -/

/-- The enumeration of the region `Y`. -/
noncomputable def s044c_e (Y : Finset (Fin n)) (i : Fin Y.card) : Fin n := (Y.equivFin.symm i).1

lemma s044c_e_inj (Y : Finset (Fin n)) : Function.Injective (s044c_e Y) := fun _ _ h =>
  Y.equivFin.symm.injective (Subtype.ext h)

lemma s044c_e_mem (Y : Finset (Fin n)) (i : Fin Y.card) : s044c_e Y i ∈ Y :=
  (Y.equivFin.symm i).2

lemma s044c_e_surj (Y : Finset (Fin n)) {v : Fin n} (hv : v ∈ Y) : ∃ i, s044c_e Y i = v :=
  ⟨Y.equivFin ⟨v, hv⟩, by simp [s044c_e]⟩

/-- The configuration induced on `Y`. -/
noncomputable def s044c_res (Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Fin Y.card × Fin Y.card → Bool := fun ij => x (s044c_e Y ij.1, s044c_e Y ij.2)

/-- The points of `Y` in `A`, as points of `Fin |Y|`. -/
noncomputable def s044c_pull (Y A : Finset (Fin n)) : Finset (Fin Y.card) :=
  univ.filter fun i => s044c_e Y i ∈ A

lemma s044c_mem_pull {Y A : Finset (Fin n)} {i : Fin Y.card} :
    i ∈ s044c_pull Y A ↔ s044c_e Y i ∈ A := by simp [s044c_pull]

lemma s044c_map_pull {Y A : Finset (Fin n)} (hA : A ⊆ Y) :
    (s044c_pull Y A).map ⟨s044c_e Y, s044c_e_inj Y⟩ = A := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, s044c_mem_pull]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hv
    obtain ⟨i, rfl⟩ := s044c_e_surj Y (hA hv)
    exact ⟨i, hv, rfl⟩

lemma s044c_card_pull {Y A : Finset (Fin n)} (hA : A ⊆ Y) : (s044c_pull Y A).card = A.card := by
  have := congrArg Finset.card (s044c_map_pull hA)
  rw [Finset.card_map] at this
  exact this

lemma s044c_pull_disj {Y A A' : Finset (Fin n)} (h : Disjoint A A') :
    Disjoint (s044c_pull Y A) (s044c_pull Y A') :=
  Finset.disjoint_left.2 fun _ hi hi' =>
    Finset.disjoint_left.1 h (s044c_mem_pull.1 hi) (s044c_mem_pull.1 hi')

/-- An event of the induced configuration has its own probability. -/
theorem s044c_pr_res (Y : Finset (Fin n)) (P : (Fin Y.card × Fin Y.card → Bool) → Prop) :
    pr p (fun x : Fin n × Fin n → Bool => P (s044c_res Y x)) = pr p P := by
  have hE : Function.Injective (fun ij : Fin Y.card × Fin Y.card =>
      (s044c_e Y ij.1, s044c_e Y ij.2)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (s044c_e_inj Y hab.1) (s044c_e_inj Y hab.2)
  exact pr_comp (p := p) hE P

/-! ## The back end -/

variable {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] {RG : G → G → Prop}
  (D : ForestData RG)

/-- The seeds of the construction on `Y`: `C` for `c`, `Σ y` for the other seed points. -/
noncomputable def s044c_seeds (Y : Finset (Fin n)) (c : G) (C : Finset (Fin n))
    (Sg : G → Finset (Fin n)) (y : G) : Finset (Fin Y.card) :=
  s044c_pull Y (if y = c then C else Sg y)

/-- **The back end** on the region `Y`, for seeds `S'` of the construction on `Y`. -/
def s044c_Back (Y Xa X0 : Finset (Fin n)) (c : G) (S' : G → Finset (Fin Y.card))
    (h m M B : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ Bad D Y.card h S' m M B (s044c_res Y x) ∧
  ¬ s044c_BadC D Y.card h S' c M (s044c_res Y x) ∧
  ∀ u ∈ Xa, ∀ b, (b ≠ c ∨ u ∈ X0) →
    ∃ w ∈ s044c_core D Y.card h S' (s044c_res Y x) b, x (u, s044c_e Y w) = true

variable {D}

/-- The back end looks only at the arrows that end in `Y`. -/
theorem s044c_back_dependsOn_Y (Y Xa X0 : Finset (Fin n)) (c : G)
    (S' : G → Finset (Fin Y.card)) (h m M B : ℕ) :
    Random.DependsOn (s044c_Back D Y Xa X0 c S' h m M B)
      ({i | i.2 ∈ Y} : Set (Fin n × Fin n)) := by
  intro x x' hxx
  have hr : s044c_res Y x = s044c_res Y x' := by
    funext ij; exact hxx _ (s044c_e_mem Y ij.2)
  unfold s044c_Back
  rw [hr]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall₂_congr fun u _ => forall₂_congr fun b _ => exists_congr fun w =>
    and_congr_right fun _ => ?_
  rw [hxx _ (s044c_e_mem Y w)]

/-- The arrows inside the seeds without loops, read in `Fin n`. -/
def s044c_KY (Y : Finset (Fin n)) (S' : G → Finset (Fin Y.card)) : Set (Fin n × Fin n) :=
  {e | ∃ y, D.IsSeed y ∧ ¬ RG y y ∧ ∃ i ∈ S' y, ∃ j ∈ S' y, e = (s044c_e Y i, s044c_e Y j)}

/-- The back end does not look at the arrows inside the seeds without loops, if the points of
`Xa` lie outside `Y` and `c` has a loop. -/
theorem s044c_back_dependsOn_K (Y Xa X0 : Finset (Fin n)) (hXa : Disjoint Xa Y) {c : G}
    (hc : D.IsSeed c) (hcl : RG c c) (S' : G → Finset (Fin Y.card)) (hS : SeedsDisj D S')
    (h m M B : ℕ) :
    Random.DependsOn (s044c_Back D Y Xa X0 c S' h m M B) (s044c_KY (D := D) Y S')ᶜ := by
  intro x x' hxx
  have hK : ∀ e ∈ ({e | ∃ y, D.IsSeed y ∧ ¬ RG y y ∧ e.1 ∈ S' y ∧ e.2 ∈ S' y} :
      Set (Fin Y.card × Fin Y.card))ᶜ, s044c_res Y x e = s044c_res Y x' e := by
    intro e he
    refine hxx _ fun hm => he ?_
    obtain ⟨y, hy, hl, i, hi, j, hj, hij⟩ := hm
    refine ⟨y, hy, hl, ?_, ?_⟩
    · have := (Prod.mk.inj hij).1
      rwa [s044c_e_inj Y this]
    · have := (Prod.mk.inj hij).2
      rwa [s044c_e_inj Y this]
  have hag : ∀ v w, v ∉ SS D Y.card S' → s044c_res Y x (v, w) = s044c_res Y x' (v, w) :=
    fun v w hv => hK (v, w) fun ⟨y, hy, _, hvy, _⟩ => hv (mem_SS.2 ⟨y, hy, hvy⟩)
  have e1 := bad_dependsOn hS m M B (h := h) (s044c_res Y x) (s044c_res Y x') hK
  have e2 := s044c_badC_dependsOn hS hc hcl M (h := h) (s044c_res Y x) (s044c_res Y x') hK
  have e3 : ∀ b, s044c_core D Y.card h S' (s044c_res Y x) b =
      s044c_core D Y.card h S' (s044c_res Y x') b := s044c_core_congr hag
  unfold s044c_Back
  refine and_congr (not_congr e1) (and_congr (not_congr e2) ?_)
  simp only [e3]
  refine forall₂_congr fun u hu => forall₂_congr fun b _ => exists_congr fun w =>
    and_congr_right fun _ => ?_
  have hnot : (u, s044c_e Y w) ∉ s044c_KY (D := D) Y S' := by
    rintro ⟨_, _, _, i, _, j, _, hij⟩
    have : u = s044c_e Y i := (Prod.mk.inj hij).1
    exact Finset.disjoint_left.1 hXa hu (this ▸ s044c_e_mem Y i)
  rw [hxx _ hnot]

/-- **The probability that the back end fails**, for fixed `n` and a fixed region. -/
theorem s044c_pr_not_back_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (Y Xa X0 : Finset (Fin n))
    (hXa : Disjoint Xa Y) {c : G} (hc : D.IsSeed c) (S' : G → Finset (Fin Y.card))
    (hS : SeedsDisj D S') {h k m M B : ℕ}
    (hkle : ∀ y, D.IsSeed y → (S' y).card ≤ k)
    (hkge : ∀ y, D.IsSeed y → y ≠ c → h ≤ (S' y).card)
    (hhk : h ≤ k) (hhm : h ≤ m) (hm : 0 < m)
    (hsz : ∀ c', 2 * (m : ℝ) ≤ (Wr D Y.card S' c').card * (1 - p) ^ k)
    (hM : 0 < M) (h2 : 2 * ((Y.card : ℝ) * (1 - p) ^ h) ≤ M)
    (h2c : 2 * ((Y.card : ℝ) * (1 - p) ^ (S' c).card) ≤ M)
    (hB : ∀ r, B ≤ (Wr D Y.card S' r).card - Fintype.card G * M) :
    pr p (fun x => ¬ s044c_Back D Y Xa X0 c S' h m M B x) ≤
      ((Fintype.card G : ℝ) ^ 2 * (2 / m) +
        Fintype.card G * ((SS D Y.card S').card * (1 - p) ^ h) +
        (Fintype.card G : ℝ) ^ 2 * (Y.card * ((1 - p) ^ h * (1 - p) ^ h)) +
        (Fintype.card G : ℝ) ^ 2 * (Y.card * (1 - p) ^ m) +
        (Fintype.card G : ℝ) ^ 2 * (4 * (Y.card * (1 - p) ^ h) / (M : ℝ) ^ 2) +
        Fintype.card G * (Y.card * (1 - p) ^ B)) +
      ((SS D Y.card S').card * (1 - p) ^ (S' c).card +
        Fintype.card G * (Y.card * ((1 - p) ^ (S' c).card * (1 - p) ^ h)) +
        Fintype.card G * (4 * (Y.card * (1 - p) ^ (S' c).card) / (M : ℝ) ^ 2)) +
      (Xa.card * (Fintype.card G * (1 - p) ^ min h (min m B)) +
        X0.card * (1 - p) ^ (S' c).card) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  set th := min h (min m B) with hth
  have hbad := s044c_pr_bad_le hp hp1 hS hkle hhk hm hsz hM h2 (B := B)
  have hbadC := s044c_pr_badC_le hp hp1 hS hc (h := h) hM h2c
  rw [← s044c_pr_res (p := p) Y] at hbad hbadC
  -- the stage for the cores
  let g : (Fin n × Fin n → Bool) → (G → Finset (Fin Y.card)) := fun x b =>
    s044c_core D Y.card h S' (s044c_res Y x) b
  let Gd : (G → Finset (Fin Y.card)) → Prop := fun a => a c = S' c ∧ ∀ b, b ≠ c → th ≤ (a b).card
  let Fv : (G → Finset (Fin Y.card)) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∃ u ∈ Xa, ∃ b, (b ≠ c ∨ u ∈ X0) ∧ ∀ w ∈ a b, x (u, s044c_e Y w) = false
  have hstage : pr p (fun x => Gd (g x) ∧ Fv (g x) x) ≤
      Xa.card * (Fintype.card G * (1 - p) ^ th) + X0.card * (1 - p) ^ (S' c).card := by
    refine s059_stage hp hp1 (K := {i | i.1 ∈ Y ∧ i.2 ∈ Y}) g (fun x x' hxx => ?_) Gd Fv
      (fun a _ => ?_) (by positivity) (fun a ha => ?_)
    · have hr : s044c_res Y x = s044c_res Y x' := by
        funext ij; exact hxx _ ⟨s044c_e_mem Y ij.1, s044c_e_mem Y ij.2⟩
      simp only [g, hr]
    · intro x x' hxx
      refine exists_congr fun u => ?_
      refine and_congr_right fun hu => exists_congr fun b => and_congr_right fun _ =>
        forall₂_congr fun w _ => ?_
      rw [hxx _ fun h' => Finset.disjoint_left.1 hXa hu h'.1]
    · -- the union bound
      have hone : ∀ u (A : Finset (Fin Y.card)), pr p (fun x : Fin n × Fin n → Bool =>
          ∀ w ∈ A, x (u, s044c_e Y w) = false) = (1 - p) ^ A.card := by
        intro u A
        have := s055_pr_noSee (p := p) u (A.map ⟨s044c_e Y, s044c_e_inj Y⟩)
        rw [Finset.card_map] at this
        rw [← this]
        refine pr_congr fun x => ?_
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro h' _ ⟨w, hw, rfl⟩; exact h' w hw
        · intro h' w hw; exact h' _ ⟨w, hw, rfl⟩
      have hsplit : ∀ x, Fv a x → (∃ u ∈ Xa, ∃ b ∈ (univ : Finset G),
          b ≠ c ∧ ∀ w ∈ a b, x (u, s044c_e Y w) = false) ∨
          (∃ u ∈ X0, ∀ w ∈ a c, x (u, s044c_e Y w) = false) := by
        rintro x ⟨u, hu, b, hb, hw⟩
        by_cases hbc : b = c
        · subst hbc
          right; exact ⟨u, hb.resolve_left (fun h' => h' rfl), hw⟩
        · left; exact ⟨u, hu, b, mem_univ _, hbc, hw⟩
      refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_))
      · refine (pr_exists_le hp hp1 _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun u _ => (pr_exists_le hp hp1 _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hbc : b = c
        · refine le_trans (le_of_eq_of_le (pr_congr fun x => ?_) (le_of_eq pr_false))
            (by positivity)
          exact ⟨fun h' => h'.1 hbc, False.elim⟩
        · refine (pr_mono hp hp1 fun x hx => hx.2).trans ?_
          rw [hone]
          exact pow_le_pow_of_le_one hq0 (by linarith) (ha.2 b hbc)
      · refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
        rw [Finset.sum_congr rfl fun u _ => hone u (a c), ha.1, Finset.sum_const, nsmul_eq_mul]
  have hall : pr p (fun x => ¬ s044c_Back D Y Xa X0 c S' h m M B x) ≤
      pr p (fun x => Bad D Y.card h S' m M B (s044c_res Y x)) +
        (pr p (fun x => s044c_BadC D Y.card h S' c M (s044c_res Y x)) +
          pr p (fun x => Gd (g x) ∧ Fv (g x) x)) := by
    refine le_trans (pr_mono hp hp1 (B := fun x =>
        Bad D Y.card h S' m M B (s044c_res Y x) ∨ (s044c_BadC D Y.card h S' c M (s044c_res Y x) ∨
          (Gd (g x) ∧ Fv (g x) x))) fun x hx => ?_)
      ((pr_or_le hp hp1 _ _).trans (add_le_add le_rfl (pr_or_le hp hp1 _ _)))
    by_cases h1 : Bad D Y.card h S' m M B (s044c_res Y x)
    · exact Or.inl h1
    by_cases h3 : s044c_BadC D Y.card h S' c M (s044c_res Y x)
    · exact Or.inr (Or.inl h3)
    have hcc := s044c_core_card hc hkge hhm hB h1 h3
    refine Or.inr (Or.inr ⟨⟨hcc.1, fun b hb => hcc.2 b hb⟩, ?_⟩)
    have : ¬ ∀ u ∈ Xa, ∀ b, (b ≠ c ∨ u ∈ X0) →
        ∃ w ∈ s044c_core D Y.card h S' (s044c_res Y x) b, x (u, s044c_e Y w) = true :=
      fun h' => hx ⟨h1, h3, h'⟩
    push Not at this
    obtain ⟨u, hu, b, hb, hw⟩ := this
    exact ⟨u, hu, b, hb, fun w hw' => by simpa using hw w hw'⟩
  linarith

end Modal.S044C
