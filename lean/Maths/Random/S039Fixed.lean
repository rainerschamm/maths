import Maths.Random.S039Bev
import Maths.Random.S200Asym

/-!
# S39, S40 (monograph Theorem 7.4, Lemma 7.5): the construction for a given seed and class

The seed point `s_{i₀}` has no loop; every other seed point has one. For a candidate seed `S`
(`|S| = k`) of `s_{i₀}` and a candidate class `A` (`|A| = c`, `A ∩ S = ∅`) the other seeds
`S_j`, `j ≠ i₀`, are fixed blocks of sizes `ks j` inside `(S ∪ A)ᶜ` (`s039Ss`, via the order
embedding of `(S ∪ A)ᶜ`); they avoid `S` and `A`, so the class of `S` in the construction of
Lemma 40 is exactly `A` when `S` is independent with `Z(S) \ S = A`.

* `s039Fail S A`: an event on the arrows that do **not** end in `S`: (A0) into the other seeds,
  the other classes are disjoint from each other and from `A`, their sizes lie in the window
  `(3μ_j/4, 5μ_j/4)`, and (B2), (B3), (B5) for the classes `A`, `C_j`.
* `s039_pr_fail_le`: `Pr(s039Fail S A) ≤ ε_A + ε_B` (explicit, depending only on the sizes).
* `s039_maps_of_not_fail`: if `S` is independent with class `A` and `s039Fail S A` fails, the
  random frame maps onto `ℱ` (by `mapsOnto_of_seeds`).

This replaces the book's conditioning on `S_1` independent (with the class of `S_1` then in a
Chernoff window) by the conditioning on `S` independent **with class `A`**, as in the proof of
Theorem 57(a); with `s059_present_of_W''_core` it reduces Theorem 39 to the second moment of
`W''` (`s200_second_moment`).
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : ℝ} {n : ℕ} {a : ℕ}

/-! ## The other seeds -/

/-- The block length. -/
def s039Kb (ks : Fin a → ℕ) : ℕ := ∑ j, ks j + 1

/-- Block `j` of `Fin N`: its first `ks j` points. -/
def s039blk (ks : Fin a → ℕ) (N : ℕ) (j : Fin a) : Finset (Fin N) :=
  univ.filter fun t => t.val / s039Kb ks = j.val ∧ t.val % s039Kb ks < ks j

lemma s039_ks_lt_Kb (ks : Fin a → ℕ) (j : Fin a) : ks j < s039Kb ks := by
  unfold s039Kb
  have := Finset.single_le_sum (f := ks) (fun i _ => Nat.zero_le _) (mem_univ j)
  omega

lemma s039_blk_disjoint (ks : Fin a → ℕ) (N : ℕ) (i j : Fin a) (hij : i ≠ j) :
    Disjoint (s039blk ks N i) (s039blk ks N j) := by
  refine Finset.disjoint_left.2 fun v hi hj => hij ?_
  simp only [s039blk, mem_filter, mem_univ, true_and] at hi hj
  exact Fin.ext (hi.1.symm.trans hj.1)

lemma s039_blk_card (ks : Fin a → ℕ) {N : ℕ} (hN : a * s039Kb ks ≤ N) (i : Fin a) :
    (s039blk ks N i).card = ks i := by
  have hK : 0 < s039Kb ks := by unfold s039Kb; omega
  have hlt := s039_ks_lt_Kb ks i
  let f : Fin (ks i) → Fin N := fun t => ⟨i.val * s039Kb ks + t.val, by
    have h1 : (i.val + 1) * s039Kb ks ≤ a * s039Kb ks := Nat.mul_le_mul_right _ i.isLt
    have := t.isLt
    nlinarith⟩
  have hf : Function.Injective f := fun t t' h => Fin.ext (by
    have := congrArg Fin.val h; simp only [f] at this; omega)
  have himg : univ.image f = s039blk ks N i := by
    ext v
    simp only [mem_image, mem_univ, true_and, s039blk, mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [f]
      have ht := t.isLt
      refine ⟨?_, ?_⟩
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; exact ht
    · rintro ⟨h1, h2⟩
      refine ⟨⟨v.val % s039Kb ks, h2⟩, Fin.ext ?_⟩
      simp only [f]
      rw [← h1]
      exact Nat.div_add_mod' v.val (s039Kb ks)
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- The other seeds, placed in `T` (when `|T| = N`). -/
noncomputable def s039oth (ks : Fin a → ℕ) (N : ℕ) (T : Finset (Fin n)) (j : Fin a) :
    Finset (Fin n) :=
  if h : T.card = N then (s039blk ks N j).map (T.orderEmbOfFin h).toEmbedding else ∅

lemma s039_oth_sub (ks : Fin a → ℕ) (N : ℕ) (T : Finset (Fin n)) (j : Fin a) :
    s039oth ks N T j ⊆ T := by
  unfold s039oth
  split_ifs with h
  · intro v hv
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hv
    exact Finset.orderEmbOfFin_mem T h t
  · exact Finset.empty_subset _

lemma s039_oth_disjoint (ks : Fin a → ℕ) (N : ℕ) (T : Finset (Fin n)) (i j : Fin a)
    (hij : i ≠ j) : Disjoint (s039oth ks N T i) (s039oth ks N T j) := by
  unfold s039oth
  split_ifs with h
  · rw [Finset.disjoint_map]; exact s039_blk_disjoint ks N i j hij
  · exact disjoint_empty_left _

lemma s039_oth_card (ks : Fin a → ℕ) {N : ℕ} (hN : a * s039Kb ks ≤ N) {T : Finset (Fin n)}
    (hT : T.card = N) (j : Fin a) : (s039oth ks N T j).card = ks j := by
  unfold s039oth
  simp only [hT, ↓reduceDIte, Finset.card_map, s039_blk_card ks hN]

/-- All the seeds: `S` for `i₀`, the blocks in `(S ∪ A)ᶜ` for the others. -/
noncomputable def s039Ss (i₀ : Fin a) (ks : Fin a → ℕ) (N : ℕ) (S A : Finset (Fin n))
    (i : Fin a) : Finset (Fin n) :=
  if i = i₀ then S else s039oth ks N (S ∪ A)ᶜ i

section Seeds

variable {i₀ : Fin a} {ks : Fin a → ℕ} {N : ℕ} {S A : Finset (Fin n)}

lemma s039_Ss_i₀ : s039Ss i₀ ks N S A i₀ = S := by simp [s039Ss]

lemma s039_Ss_ne {j : Fin a} (hj : j ≠ i₀) : s039Ss i₀ ks N S A j = s039oth ks N (S ∪ A)ᶜ j := by
  simp [s039Ss, hj]

lemma s039_Ss_ne_sub {j : Fin a} (hj : j ≠ i₀) : s039Ss i₀ ks N S A j ⊆ (S ∪ A)ᶜ := by
  rw [s039_Ss_ne hj]; exact s039_oth_sub _ _ _ _

lemma s039_Ss_disjoint (i j : Fin a) (hij : i ≠ j) :
    Disjoint (s039Ss i₀ ks N S A i) (s039Ss i₀ ks N S A j) := by
  by_cases hi : i = i₀
  · subst hi
    have hj : j ≠ i := fun h => hij h.symm
    rw [s039_Ss_i₀]
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    have := s039_Ss_ne_sub hj hv'
    simp [hv] at this
  · by_cases hj : j = i₀
    · subst hj
      rw [s039_Ss_i₀]
      refine Finset.disjoint_left.2 fun v hv' hv => ?_
      have := s039_Ss_ne_sub hi hv'
      simp [hv] at this
    · rw [s039_Ss_ne hi, s039_Ss_ne hj]; exact s039_oth_disjoint _ _ _ i j hij

lemma s039_Ss_card (hN : a * s039Kb ks ≤ N) (hT : ((S ∪ A)ᶜ).card = N) (hS : S.card = ks i₀)
    (j : Fin a) : (s039Ss i₀ ks N S A j).card = ks j := by
  by_cases hj : j = i₀
  · subst hj; rw [s039_Ss_i₀, hS]
  · rw [s039_Ss_ne hj, s039_oth_card ks hN hT]

lemma s039_SU_card (hN : a * s039Kb ks ≤ N) (hT : ((S ∪ A)ᶜ).card = N) (hS : S.card = ks i₀) :
    (SU (s039Ss i₀ ks N S A)).card = ∑ j, ks j := by
  unfold SU
  rw [Finset.card_biUnion fun i _ j _ hij => s039_Ss_disjoint i j hij]
  exact Finset.sum_congr rfl fun j _ => s039_Ss_card hN hT hS j

lemma s039_A_sub_SU (hAS : Disjoint A S) : A ⊆ (SU (s039Ss i₀ ks N S A))ᶜ := by
  intro u hu
  rw [Finset.mem_compl, mem_SU]
  rintro ⟨i, hi⟩
  by_cases h : i = i₀
  · subst h; rw [s039_Ss_i₀] at hi; exact Finset.disjoint_left.1 hAS hu hi
  · have := s039_Ss_ne_sub h hi
    simp [hu] at this

end Seeds

/-! ## Stage A, for the seeds other than `S` -/

/-- Stage A: (A0) into the other seeds; the other classes are disjoint from each other and from
`A`; their sizes lie in the window. These depend only on arrows that end in the other seeds. -/
def s039A (i₀ : Fin a) (p : ℝ) (Ss : Fin a → Finset (Fin n)) (A : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i j, j ≠ i₀ → ∀ u ∈ Ss i, ∃ v ∈ Ss j, x (u, v) = true) ∧
  (∀ i j, i ≠ i₀ → j ≠ i₀ → i ≠ j → Disjoint (Cl Ss x i) (Cl Ss x j)) ∧
  (∀ j, j ≠ i₀ → Disjoint A (Cl Ss x j)) ∧
  ∀ j, j ≠ i₀ → |((Cl Ss x j).card : ℝ) - mu p Ss j| < mu p Ss j / 4

/-- **Stage A.** -/
theorem s039_pr_not_A_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i₀ : Fin a) (Ss : Fin a → Finset (Fin n))
    (A : Finset (Fin n)) (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j))
    (hμ : ∀ i, 0 < mu p Ss i) :
    pr p (fun x => ¬ s039A i₀ p Ss A x) ≤
      epsA p Ss + ∑ j, (A.card : ℝ) * (1 - p) ^ (Ss j).card := by
  classical
  have hsplit : ∀ x, ¬ s039A i₀ p Ss A x →
      (∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)),
        ∃ u ∈ Ss i, ¬ ∃ v ∈ Ss j, x (u, v) = true) ∨
      ((∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)).erase i,
        ∃ u ∈ (univ : Finset (Fin n)), ∀ v ∈ Ss i ∪ Ss j, x (u, v) = false) ∨
      ((∃ i ∈ (univ : Finset (Fin a)),
        mu p Ss i / 4 ≤ |((Cl Ss x i).card : ℝ) - mu p Ss i|) ∨
      ∃ j ∈ (univ : Finset (Fin a)), ∃ u ∈ A, ¬ ∃ v ∈ Ss j, x (u, v) = true)) := by
    intro x hx
    simp only [s039A, not_and_or, not_forall, not_lt] at hx
    rcases hx with h | h | h | h
    · left
      obtain ⟨i, j, -, u, hu, hn⟩ := h
      exact ⟨i, mem_univ _, j, mem_univ _, u, hu, hn⟩
    · right; left
      obtain ⟨i, j, -, -, hij, hd⟩ := h
      obtain ⟨u, hui, huj⟩ := Finset.not_disjoint_iff.1 hd
      refine ⟨i, mem_univ _, j, Finset.mem_erase.2 ⟨fun e => hij e.symm, mem_univ _⟩, u,
        mem_univ _, fun v hv => ?_⟩
      rcases Finset.mem_union.1 hv with hv | hv
      · exact (mem_Cl.1 hui).2 v hv
      · exact (mem_Cl.1 huj).2 v hv
    · right; right; right
      obtain ⟨j, -, hd⟩ := h
      obtain ⟨u, huA, huj⟩ := Finset.not_disjoint_iff.1 hd
      refine ⟨j, mem_univ _, u, huA, ?_⟩
      simp only [not_exists, not_and, Bool.not_eq_true]
      exact (mem_Cl.1 huj).2
    · right; right; left
      obtain ⟨j, -, hj⟩ := h
      exact ⟨j, mem_univ _, hj⟩
  refine (pr_mono hp0 hp1 hsplit).trans ((pr_or_le hp0 hp1 _ _).trans ?_)
  refine (add_le_add le_rfl ((pr_or_le hp0 hp1 _ _).trans
    (add_le_add le_rfl (pr_or_le hp0 hp1 _ _)))).trans ?_
  have e1 : pr p (fun x => ∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)),
      ∃ u ∈ Ss i, ¬ ∃ v ∈ Ss j, x (u, v) = true) ≤
      ∑ i, ∑ j, ((Ss i).card : ℝ) * (1 - p) ^ (Ss j).card := by
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact s055_pr_exists_noSee hp0 hp1 (Ss i) (Ss j)
  have e2 : pr p (fun x => ∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)).erase i,
      ∃ u ∈ (univ : Finset (Fin n)), ∀ v ∈ Ss i ∪ Ss j, x (u, v) = false) ≤
      ∑ i, ∑ j, (n : ℝ) * (1 - p) ^ ((Ss i).card + (Ss j).card) := by
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (pr_exists_le hp0 hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset i univ) fun j _ _ => by positivity)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    refine (pr_exists_le hp0 hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun u _ => s055_pr_noSee u (Ss i ∪ Ss j),
      Finset.card_union_of_disjoint (hdS i j hij)]
    simp
  have e3 : pr p (fun x => ∃ i ∈ (univ : Finset (Fin a)),
      mu p Ss i / 4 ≤ |((Cl Ss x i).card : ℝ) - mu p Ss i|) ≤ ∑ i, 16 / mu p Ss i := by
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h := s055_cheb_rows (p := p) hp0 hp1 (SU Ss)ᶜ (Ss i) (s := mu p Ss i / 4)
      (by have := hμ i; positivity)
    have e : mu p Ss i / (mu p Ss i / 4) ^ 2 = 16 / mu p Ss i := by
      have := (hμ i).ne'; field_simp; ring
    unfold mu at h e ⊢
    refine (le_of_eq_of_le ?_ h).trans (le_of_eq e)
    rfl
  have e4 : pr p (fun x => ∃ j ∈ (univ : Finset (Fin a)), ∃ u ∈ A,
      ¬ ∃ v ∈ Ss j, x (u, v) = true) ≤ ∑ j, (A.card : ℝ) * (1 - p) ^ (Ss j).card := by
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact s055_pr_exists_noSee hp0 hp1 A (Ss j)
  unfold epsA
  linarith

/-! ## The failure event and its probability -/

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} [DecidableRel RF]
  {D : InSeedData F a}

/-- The classes: `A` for `i₀`, `C_j` for the others. -/
def s039Cf (i₀ : Fin a) (Ss : Fin a → Finset (Fin n)) (A : Finset (Fin n))
    (x : Fin n × Fin n → Bool) (j : Fin a) : Finset (Fin n) :=
  if j = i₀ then A else Cl Ss x j

/-- The failure event for the seed `S = Ss i₀` with class `A`. -/
def s039Fail (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (i₀ : Fin a) (p : ℝ)
    (Ss : Fin a → Finset (Fin n)) (A : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ s039A i₀ p Ss A x ∨ ¬ Bev D RF Ss (s039Cf i₀ Ss A x) x

lemma s039_Cl_congr {Ss : Fin a → Finset (Fin n)} {x y : Fin n × Fin n → Bool} {j : Fin a}
    (h : ∀ u, ∀ v ∈ Ss j, x (u, v) = y (u, v)) : Cl Ss x j = Cl Ss y j := by
  ext u
  simp only [mem_Cl]
  exact and_congr_right fun _ => forall₂_congr fun v hv => by rw [h u v hv]

lemma s039_Cf_congr {i₀ : Fin a} {Ss : Fin a → Finset (Fin n)} {A : Finset (Fin n)}
    {x y : Fin n × Fin n → Bool} (h : ∀ j, j ≠ i₀ → ∀ u, ∀ v ∈ Ss j, x (u, v) = y (u, v)) :
    s039Cf i₀ Ss A x = s039Cf i₀ Ss A y := by
  funext j
  unfold s039Cf
  split_ifs with hj
  · rfl
  · exact s039_Cl_congr (h j hj)

lemma s039_A_congr {i₀ : Fin a} {Ss : Fin a → Finset (Fin n)} {A : Finset (Fin n)}
    {x y : Fin n × Fin n → Bool} (h : ∀ j, j ≠ i₀ → ∀ u, ∀ v ∈ Ss j, x (u, v) = y (u, v)) :
    s039A i₀ p Ss A x ↔ s039A i₀ p Ss A y := by
  have hC : ∀ j, j ≠ i₀ → Cl Ss x j = Cl Ss y j := fun j hj => s039_Cl_congr (h j hj)
  unfold s039A
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hj =>
      forall₂_congr fun u _ => exists_congr fun v => and_congr_right fun hv => by
        rw [h j hj u v hv]
  · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
      forall_congr' fun hj => forall_congr' fun _ => by rw [hC i hi, hC j hj]
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [hC j hj]
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [hC j hj]

/-- The failure event does not look at the arrows that end in `S`. -/
lemma s039_fail_dependsOn (i₀ : Fin a) (Ss : Fin a → Finset (Fin n))
    (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j)) (A : Finset (Fin n))
    (hA : A ⊆ (SU Ss)ᶜ) :
    Modal.Random.DependsOn (s039Fail D RF i₀ p Ss A) {i | i.2 ∈ Ss i₀}ᶜ := by
  intro x y hxy
  have h : ∀ j, j ≠ i₀ → ∀ u, ∀ v ∈ Ss j, x (u, v) = y (u, v) := fun j hj u v hv =>
    hxy (u, v) fun hv' => Finset.disjoint_left.1 (hdS j i₀ hj) hv hv'
  have hC := s039_Cf_congr (A := A) h
  unfold s039Fail
  rw [s039_A_congr h, hC]
  refine or_congr Iff.rfl (not_congr ?_)
  have hsub : ∀ i, s039Cf i₀ Ss A y i ⊆ (SU Ss)ᶜ := by
    intro i
    unfold s039Cf
    split_ifs
    · exact hA
    · exact fun u hu => Finset.mem_compl.2 (mem_Cl.1 hu).1
  exact Bev_dependsOn Ss _ hsub x y fun i hi => hxy i fun hi' => hi (mem_SU.2 ⟨i₀, hi'⟩)

/-- **The probability of failure**, for a given seed and class. -/
theorem s039_pr_fail_le (hp0 : 0 < p) (hp1 : p < 1) (i₀ : Fin a) (Ss : Fin a → Finset (Fin n))
    (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j)) (hμ : ∀ i, 0 < mu p Ss i)
    (A : Finset (Fin n)) (hA : A ⊆ (SU Ss)ᶜ) (lo hi : Fin a → ℝ) (hlo0 : ∀ i, 0 < lo i)
    (hloA : lo i₀ ≤ A.card) (hhiA : (A.card : ℝ) ≤ hi i₀)
    (hlo : ∀ j, j ≠ i₀ → lo j ≤ 3 / 4 * mu p Ss j)
    (hhi : ∀ j, j ≠ i₀ → 5 / 4 * mu p Ss j ≤ hi j) {l2 l3 l5 l6 : ℝ}
    (h2 : ∀ i, l2 ≤ lo i) (h3 : ∀ i ∉ D.Iset RF, l3 ≤ lo i)
    (h5 : ∑ i ∈ D.Iset RF, hi i ≤ l5) (h5' : 0 ≤ l5)
    (h6 : l6 ≤ ((n / (D.nb + 1) : ℕ) : ℝ) - (SU Ss).card - ∑ i, hi i - 1) :
    pr p (s039Fail D RF i₀ p Ss A) ≤ epsA p Ss + ∑ j, (A.card : ℝ) * (1 - p) ^ (Ss j).card +
      s039epsB D p Ss hi l2 l3 l5 l6 := by
  classical
  have hp := hp0.le
  have hp1' := hp1.le
  have himp : ∀ x, s039Fail D RF i₀ p Ss A x → ¬ s039A i₀ p Ss A x ∨
      (True ∧ s039GoodC Ss lo hi (s039Cf i₀ Ss A x) ∧
        ¬ Bev D RF Ss (s039Cf i₀ Ss A x) x) := by
    intro x hx
    by_cases hA' : s039A i₀ p Ss A x
    · right
      rcases hx with h | h
      · exact absurd hA' h
      refine ⟨trivial, ⟨?_, ?_, ?_⟩, h⟩
      · intro i
        unfold s039Cf
        split_ifs
        · exact hA
        · exact fun u hu => Finset.mem_compl.2 (mem_Cl.1 hu).1
      · intro i j hij
        unfold s039Cf
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hij
        · exact hA'.2.2.1 j h2
        · exact (hA'.2.2.1 i h1).symm
        · exact hA'.2.1 i j h1 h2 hij
      · intro i
        unfold s039Cf
        split_ifs with h1
        · subst h1; exact ⟨hloA, hhiA⟩
        · have hw := abs_lt.1 (hA'.2.2.2 i h1)
          have := hlo i h1
          have := hhi i h1
          constructor <;> linarith [hw.1, hw.2]
    · exact Or.inl hA'
  refine (pr_mono hp hp1' himp).trans ((pr_or_le hp hp1' _ _).trans ?_)
  have hB := s055_pr_condition_mul hp hp1' (K := {i | i.2 ∈ SU Ss}) (fun _ => True)
    (fun _ _ _ => Iff.rfl) (s039Cf i₀ Ss A)
    (fun x y h => s039_Cf_congr fun j _ u v hv => h (u, v) (mem_SU.2 ⟨j, hv⟩))
    (s039GoodC Ss lo hi) (fun C x => ¬ Bev D RF Ss C x) (fun C hC => (Bev_dependsOn Ss C hC.1).not)
    (ε := s039epsB D p Ss hi l2 l3 l5 l6) ?_
    fun C hC => s039_pr_not_Bev_le hp0 hp1 Ss lo hi hlo0 C hC h2 h3 h5 h5' h6
  · rw [pr_true, one_mul] at hB
    have hA1 := s039_pr_not_A_le hp hp1' i₀ Ss A hdS hμ
    linarith
  · unfold s039epsB
    have hq0 : 0 < 1 - p := by linarith
    have : 0 ≤ ∑ i, hi i := Finset.sum_nonneg fun i _ => by
      by_cases h : i = i₀
      · subst h; have := Nat.cast_nonneg (α := ℝ) A.card; linarith
      · have := hμ i; have := hhi i h; linarith
    positivity

/-- **Outside the failure event an independent `S` with class `A` gives an `ℱ`-partition.** -/
theorem s039_maps_of_not_fail [Nonempty F] (hH : InSeedHyp RF D) (ha : 0 < a) (i₀ : Fin a)
    (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀)
    (Ss : Fin a → Finset (Fin n)) (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j))
    (hne : ∀ i, (Ss i).Nonempty) (hμ : ∀ i, 0 < mu p Ss i) (A : Finset (Fin n))
    (hA : A ⊆ (SU Ss)ᶜ) (hAne : A.Nonempty) {x : Fin n × Fin n → Bool}
    (hI : s055Ind (Ss i₀) x) (hcls : s055cls x (Ss i₀) = A)
    (hnf : ¬ s039Fail D RF i₀ p Ss A x) :
    MapsOnto (rel fun u v => x (u, v)) RF := by
  classical
  simp only [s039Fail, not_or, not_not] at hnf
  obtain ⟨hA', hB⟩ := hnf
  have hCl0 : Cl Ss x i₀ = A := by
    ext u
    rw [mem_Cl]
    constructor
    · rintro ⟨huS, hu⟩
      rw [← hcls, s055_mem_cls, s055_mem_Z]
      exact ⟨hu, fun h => huS (mem_SU.2 ⟨i₀, h⟩)⟩
    · intro hu
      have hu' := hu
      rw [← hcls, s055_mem_cls, s055_mem_Z] at hu'
      exact ⟨Finset.mem_compl.1 (hA hu), hu'.1⟩
  have hCf : s039Cf i₀ Ss A x = Cl Ss x := by
    funext j
    unfold s039Cf
    split_ifs with h
    · subst h; exact hCl0.symm
    · rfl
  rw [hCf] at hB
  obtain ⟨hA0, hdC, hdA, hwin⟩ := hA'
  refine mapsOnto_of_seeds hH ha hdS hne ?_ ?_ ?_ ?_ hB
  · intro i j hij u hu
    by_cases hj : j = i₀
    · subst hj
      have hi : i ≠ j := by
        rcases hij with h | h
        · exact h
        · exact absurd h hloop0
      have huS : u ∉ Ss j := fun h => Finset.disjoint_left.1 (hdS i j hi) hu h
      have huA : u ∉ A := fun h => Finset.mem_compl.1 (hA h) (mem_SU.2 ⟨i, hu⟩)
      rw [← hcls, s055_mem_cls, s055_mem_Z] at huA
      have hn : ¬ ∀ v ∈ Ss j, x (u, v) = false := fun h => huA ⟨h, huS⟩
      push Not at hn
      obtain ⟨v, hv, hx⟩ := hn
      exact ⟨v, hv, by simpa using hx⟩
    · exact hA0 i j hj u hu
  · intro i hi u hu v hv
    have := hloop i hi
    subst this
    exact hI u hu v hv
  · intro i j hij
    by_cases hi : i = i₀
    · subst hi; rw [hCl0]; exact hdA j (fun h => hij h.symm)
    · by_cases hj : j = i₀
      · subst hj; rw [hCl0]; exact (hdA i hi).symm
      · exact hdC i j hi hj hij
  · intro i
    by_cases hi : i = i₀
    · subst hi; rw [hCl0]; exact hAne
    · have hw := abs_lt.1 (hwin i hi)
      have := hμ i
      have h0 : (0 : ℝ) < (Cl Ss x i).card := by linarith [hw.1]
      exact Finset.card_pos.1 (by exact_mod_cast h0)

/-! ## The reduction to the second moment of `W''` -/

/-- `μ_j` in terms of the sizes. -/
noncomputable def s039mu (p : ℝ) (n : ℕ) (ks : Fin a → ℕ) (j : Fin a) : ℝ :=
  ((n : ℝ) - ∑ i, (ks i : ℝ)) * (1 - p) ^ ks j

/-- The bound `ε_A + ε_B` in terms of the sizes. -/
noncomputable def s039eps (p : ℝ) (n nb c : ℕ) (ks : Fin a → ℕ) (hi : Fin a → ℝ)
    (l2 l3 l5 l6 : ℝ) : ℝ :=
  ∑ i, ∑ j, (ks i : ℝ) * (1 - p) ^ ks j + ∑ i, ∑ j, (n : ℝ) * (1 - p) ^ (ks i + ks j) +
    ∑ i, 16 / s039mu p n ks i + ∑ j, (c : ℝ) * (1 - p) ^ ks j +
    (a * (∑ i, (ks i : ℝ) + ∑ i, hi i) * (1 - p) ^ l2 + n * a * (1 - p) ^ l3 +
      n * nb * Real.exp (-((1 - p) ^ l5 * p ^ (a + 1)) * l6))

/-- The conditions on the sizes at one `n`. -/
def s039SizeOK (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (i₀ : Fin a)
    (p : ℝ) (n k c : ℕ) (ks : Fin a → ℕ) (lo hi : Fin a → ℝ) (l2 l3 l5 l6 : ℝ) : Prop :=
  ks i₀ = k ∧ 1 ≤ c ∧ (∀ j, 1 ≤ ks j) ∧ a * s039Kb ks ≤ n - k - c ∧ k + c ≤ n ∧
    ∑ j, ks j < n ∧ (∀ i, 0 < lo i) ∧ lo i₀ ≤ c ∧ (c : ℝ) ≤ hi i₀ ∧
    (∀ j, j ≠ i₀ → lo j ≤ 3 / 4 * s039mu p n ks j) ∧
    (∀ j, j ≠ i₀ → 5 / 4 * s039mu p n ks j ≤ hi j) ∧ (∀ i, l2 ≤ lo i) ∧
    (∀ i ∉ D.Iset RF, l3 ≤ lo i) ∧ ∑ i ∈ D.Iset RF, hi i ≤ l5 ∧ 0 ≤ l5 ∧
    l6 ≤ ((n / (D.nb + 1) : ℕ) : ℝ) - ∑ j, (ks j : ℝ) - ∑ i, hi i - 1

lemma s039_mu_eq {i₀ : Fin a} {ks : Fin a → ℕ} {N : ℕ} {S A : Finset (Fin n)}
    (hN : a * s039Kb ks ≤ N) (hT : ((S ∪ A)ᶜ).card = N) (hS : S.card = ks i₀)
    (hn : ∑ j, ks j ≤ n) (j : Fin a) :
    mu p (s039Ss i₀ ks N S A) j = s039mu p n ks j := by
  unfold mu s039mu
  rw [Finset.card_compl, Fintype.card_fin, s039_SU_card hN hT hS, s039_Ss_card hN hT hS,
    Nat.cast_sub hn]
  push_cast
  rfl

/-- **The construction at one `n`**: for a seed `S` with class `A` and sizes as above,
the failure event has probability at most `s039eps`, and outside it there is a partition. -/
theorem s039_fixed (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D) (ha : 0 < a)
    (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀) {k c : ℕ} {ks : Fin a → ℕ}
    {lo hi : Fin a → ℝ} {l2 l3 l5 l6 : ℝ}
    (hok : s039SizeOK D RF i₀ p n k c ks lo hi l2 l3 l5 l6) (S A : Finset (Fin n))
    (hS : S.card = k) (hAS : Disjoint A S) (hA : A.card = c) :
    pr p (s039Fail D RF i₀ p (s039Ss i₀ ks (n - k - c) S A) A) ≤
        s039eps p n D.nb c ks hi l2 l3 l5 l6 ∧
      ∀ x, s055Ind S x → s055cls x S = A →
        ¬ s039Fail D RF i₀ p (s039Ss i₀ ks (n - k - c) S A) A x →
        MapsOnto (rel fun u v => x (u, v)) RF := by
  obtain ⟨hk0, hc1, hks1, hN, hkc, hsum, hlo0, hloA, hhiA, hlo, hhi, h2, h3, h5, h5', h6⟩ := hok
  set Ss := s039Ss i₀ ks (n - k - c) S A with hSs
  have hS' : S.card = ks i₀ := by rw [hS, hk0]
  have hT : ((S ∪ A)ᶜ).card = n - k - c := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAS.symm, hS, hA]
    omega
  have hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j) := fun i j h => s039_Ss_disjoint i j h
  have hmu : ∀ j, mu p Ss j = s039mu p n ks j := s039_mu_eq hN hT hS' hsum.le
  have hcard : ∀ j, (Ss j).card = ks j := s039_Ss_card hN hT hS'
  have hSU : (SU Ss).card = ∑ j, ks j := s039_SU_card hN hT hS'
  have hq0 : 0 < 1 - p := by linarith
  have hμ : ∀ j, 0 < mu p Ss j := by
    intro j; rw [hmu]; unfold s039mu
    have : (∑ i, (ks i : ℝ)) < n := by exact_mod_cast hsum
    have : 0 < (n : ℝ) - ∑ i, (ks i : ℝ) := by linarith
    positivity
  have hASU : A ⊆ (SU Ss)ᶜ := s039_A_sub_SU hAS
  have hne : ∀ i, (Ss i).Nonempty := fun i => by
    rw [← Finset.card_pos, hcard]; exact hks1 i
  have hS0 : Ss i₀ = S := s039_Ss_i₀
  refine ⟨?_, fun x hI hcls hnf => ?_⟩
  · have := s039_pr_fail_le (D := D) (RF := RF) (l2 := l2) (l3 := l3) (l5 := l5) (l6 := l6)
      hp0 hp1 i₀ Ss hdS hμ A hASU lo hi hlo0
      (by rw [hA]; exact_mod_cast hloA) (by rw [hA]; exact hhiA)
      (fun j hj => by rw [hmu]; exact hlo j hj) (fun j hj => by rw [hmu]; exact hhi j hj)
      h2 h3 h5 h5' (by rw [hSU]; push_cast; exact h6)
    refine this.trans (le_of_eq ?_)
    unfold epsA s039epsB s039eps
    simp only [hcard, hmu, hSU, hA]
    push_cast
    rfl
  · rw [← hS0] at hI hcls
    exact s039_maps_of_not_fail hH ha i₀ hloop0 hloop Ss hdS hne hμ A hASU
      (by rw [← Finset.card_pos, hA]; exact hc1) hI hcls hnf

/-- **The reduction**: with sizes satisfying `s039SizeOK` for all large `n`, `s039eps → 0`,
`E W'' > 0` and `E[W''²]/E[W'']² → 1`, the frame is present. -/
theorem s039_present_of (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (i₀ : Fin a) (hloop0 : ¬ RF (D.seed i₀) (D.seed i₀))
    (hloop : ∀ i, ¬ RF (D.seed i) (D.seed i) → i = i₀) (k c : ℕ → ℕ) (ks : ℕ → Fin a → ℕ)
    (lo hi : ℕ → Fin a → ℝ) (l2 l3 l5 l6 : ℕ → ℝ)
    (hok : ∀ᶠ n in atTop, s039SizeOK D RF i₀ p n (k n) (c n) (ks n) (lo n) (hi n) (l2 n) (l3 n)
      (l5 n) (l6 n))
    (hε : Tendsto (fun n => s039eps p n D.nb (c n) (ks n) (hi n) (l2 n) (l3 n) (l5 n) (l6 n))
      atTop (𝓝 0))
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < s200EW p n (k n) (c n))
    (hsm : Tendsto (fun n => s059ratio p n (k n) (c n)) atTop (𝓝 1)) :
    Present p RF := by
  classical
  set ε : ℕ → ℝ := fun n =>
    max (s039eps p n D.nb (c n) (ks n) (hi n) (l2 n) (l3 n) (l5 n) (l6 n)) 0 with hεdef
  have hε' : Tendsto ε atTop (𝓝 0) := by
    have := hε.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this
  refine s059_present_of_W''_core hp0 hp1 RF
    (fun n x S => MapsOnto (fun u v : Fin n => x (u, v) = true) RF) (fun n x S h => h)
    (fun n S A => s039Fail D RF i₀ p (s039Ss i₀ (ks n) (n - k n - c n) S A) A) k c ε
    ?_ ?_ ?_ hε' (fun n => le_max_right _ _) hpos hsm
  · intro n S A hAS
    have h := s039_fail_dependsOn (D := D) (RF := RF) (p := p) i₀
      (s039Ss i₀ (ks n) (n - k n - c n) S A) (fun i j h => s039_Ss_disjoint i j h) A
      (s039_A_sub_SU hAS)
    rwa [s039_Ss_i₀] at h
  · filter_upwards [hok] with n hn x S hS hF hnf
    exact (s039_fixed hp0 hp1 hH ha i₀ hloop0 hloop hn S (s055cls x S) hS
      (Finset.disjoint_left.2 fun u hu huS => (s055_mem_cls.1 hu).2 huS) hF.2).2 x hF.1 rfl hnf
  · filter_upwards [hok] with n hn S A hS hAS hA
    exact (s039_fixed hp0 hp1 hH ha i₀ hloop0 hloop hn S A hS hAS hA).1.trans (le_max_left _ _)

end Modal.S008
