import Maths.Statements.S055
import Maths.Statements.S045

/-!
# S200, part 1: the rows of an independent set and its class

Tools for the second moment of `W''`, the number of independent `k`-sets `S` whose class
`Z(S) \ S` (`s055cls`: the points outside `S` that send no arrow into `S`) has `c` points.

The event "`S` independent and `Z(S) \ S = C`" is a conjunction over the points `u` of events
on the row of `u` (the arrows that leave `u`), so its probability is a product
(`s200_pr_one`): `q^{k²} (q^k)^{|C|} (1 - q^k)^{n-k-|C|}`, `q = 1 - p`. For two sets `S`, `S'`
and two classes `C`, `C'` the same holds, and each row's probability is bounded by the product
of the two single-set row weights times a factor `R` (for a point of `S ∩ S'`, of `C ∩ S'`,
`C' ∩ S` or `C ∩ C'`) or `E₀ = 1 + 4 q^{|S ∪ S'|}` (for the others): `s200_pr_pair_le`.
Dropping the class of `S'` gives a second bound (`s200_pr_pairD_le`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ} {p : ℝ}

/-! ## Rows -/

/-- `u` sends no arrow into `V`. -/
def s200N (u : Fin n) (V : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ V, x (u, v) = false

lemma s200_dep_N (u : Fin n) (V : Finset (Fin n)) :
    DependsOn (s200N u V) {i | i.1 = u} := fun x y h =>
  forall₂_congr fun v _ => by rw [h (u, v) rfl]

lemma s200_pr_N (u : Fin n) (V : Finset (Fin n)) : pr p (s200N u V) = (1 - p) ^ V.card :=
  s055_pr_noSee u V

lemma s200_N_union {u : Fin n} {V W : Finset (Fin n)} {x : Fin n × Fin n → Bool} :
    s200N u (V ∪ W) x ↔ s200N u V x ∧ s200N u W x := by
  simp only [s200N, mem_union]
  constructor
  · intro h; exact ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩
  · rintro ⟨h1, h2⟩ v (hv | hv)
    · exact h1 v hv
    · exact h2 v hv

lemma s200_pr_and_not {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr p (fun x => A x ∧ ¬ B x) = pr p A - pr p (fun x => A x ∧ B x) := by
  classical
  rw [eq_sub_iff_add_eq]
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

lemma s200_pr_not_not {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr p (fun x => ¬ A x ∧ ¬ B x) =
      1 - pr p A - pr p B + pr p (fun x => A x ∧ B x) := by
  classical
  have h1 := pr_add_not (p := p) (fun x => A x ∨ B x)
  have h2 := pr_and_add_or (p := p) A B
  have e : pr p (fun x => ¬ (A x ∨ B x)) = pr p (fun x => ¬ A x ∧ ¬ B x) :=
    pr_congr fun x => not_or
  linarith

/-- The row event of `u` for the set `S` with class `C`. -/
def s200Row (S C : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (u ∈ S → s200N u S x) ∧ (u ∉ S → (u ∈ C ↔ s200N u S x))

lemma s200_dep_row (S C : Finset (Fin n)) (u : Fin n) :
    DependsOn (s200Row S C u) {i | i.1 = u} := fun x y h => by
  have := s200_dep_N u S x y h
  unfold s200Row
  rw [this]

lemma s200_rows_disj (u u' : Fin n) (h : u ≠ u') :
    Disjoint ({i | i.1 = u} : Set (Fin n × Fin n)) {i | i.1 = u'} :=
  Set.disjoint_left.2 fun _ h1 h2 => h (h1.symm.trans h2)

/-- `S` independent with class `C` iff every row event holds. -/
lemma s200_iff_rows {S C : Finset (Fin n)} (hCS : Disjoint C S) (x : Fin n × Fin n → Bool) :
    (s055Ind S x ∧ s055cls x S = C) ↔ ∀ u ∈ (univ : Finset (Fin n)), s200Row S C u x := by
  constructor
  · rintro ⟨hI, hC⟩ u _
    refine ⟨fun hu v hv => hI u hu v hv, fun hu => ?_⟩
    rw [← hC, s055_mem_cls, s055_mem_Z]
    simp only [s200N, hu, not_false_eq_true, and_true]
  · intro h
    refine ⟨fun u hu v hv => (h u (mem_univ _)).1 hu v hv, ?_⟩
    ext u
    rw [s055_mem_cls, s055_mem_Z]
    by_cases hu : u ∈ S
    · simp only [hu, not_true_eq_false, and_false, false_iff]
      exact fun h' => Finset.disjoint_left.1 hCS h' hu
    · simp only [hu, not_false_eq_true, and_true]
      exact ((h u (mem_univ _)).2 hu).symm

/-- The single-set row weight. -/
noncomputable def s200w (q : ℝ) (k : ℕ) (S C : Finset (Fin n)) (u : Fin n) : ℝ :=
  if u ∈ S then q ^ k else if u ∈ C then q ^ k else 1 - q ^ k

lemma s200_pr_row {S C : Finset (Fin n)} {k : ℕ} (hS : S.card = k) (u : Fin n) :
    pr p (s200Row S C u) = s200w (1 - p) k S C u := by
  unfold s200w
  by_cases hu : u ∈ S
  · simp only [hu, ↓reduceIte]
    rw [← hS, ← s200_pr_N u S]
    exact pr_congr fun x => by simp [s200Row, hu]
  · by_cases hC : u ∈ C
    · simp only [hu, hC, ↓reduceIte]
      rw [← hS, ← s200_pr_N u S]
      exact pr_congr fun x => by simp [s200Row, hu, hC]
    · simp only [hu, hC, ↓reduceIte]
      have h := pr_add_not (p := p) (s200N u S)
      rw [s200_pr_N, hS] at h
      rw [show pr p (s200Row S C u) = pr p (fun x => ¬ s200N u S x) from
        pr_congr fun x => by simp [s200Row, hu, hC]]
      linarith

/-- A product of a three-valued weight. -/
lemma s200_prod_ite3 {S C : Finset (Fin n)} (hCS : Disjoint C S) (a b d : ℝ) :
    ∏ u : Fin n, (if u ∈ S then a else if u ∈ C then b else d) =
      a ^ S.card * b ^ C.card * d ^ (n - S.card - C.card) := by
  classical
  rw [Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const]
  have h1 : (univ.filter fun u : Fin n => u ∈ S) = S := by ext u; simp
  have h2 : ((univ.filter fun u : Fin n => u ∉ S).filter fun u => u ∈ C) = C := by
    ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun h' => Finset.disjoint_left.1 hCS h h', h⟩
  have h3 : ((univ.filter fun u : Fin n => u ∉ S).filter fun u => u ∉ C) = (S ∪ C)ᶜ := by
    ext u; simp
  rw [h1, h2, h3, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hCS.symm]
  rw [mul_assoc, Nat.sub_sub]

/-- **One set**: `Pr(S independent, Z(S) \ S = C) = q^{k²} (q^k)^{|C|} (1-q^k)^{n-k-|C|}`. -/
theorem s200_pr_one {S C : Finset (Fin n)} {k : ℕ} (hS : S.card = k) (hCS : Disjoint C S) :
    pr p (fun x => s055Ind S x ∧ s055cls x S = C) =
      (1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ C.card * (1 - (1 - p) ^ k) ^ (n - k - C.card) := by
  rw [pr_congr (s200_iff_rows hCS)]
  rw [pr_forall_finset univ (fun u => s200Row S C u) (fun u => {i | i.1 = u})
    (fun u _ => s200_dep_row S C u) (fun u _ u' _ h => s200_rows_disj u u' h)]
  simp only [s200_pr_row hS, s200w]
  rw [s200_prod_ite3 hCS, hS, ← pow_mul, sq]

/-! ## Decomposition by the classes -/

lemma s200_pr_mem_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (g : (ι → Bool) → α) (A : Finset α) (B : (ι → Bool) → Prop) :
    pr p (fun x => g x ∈ A ∧ B x) = ∑ a ∈ A, pr p (fun x => g x = a ∧ B x) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  by_cases h2 : B x
  · simp only [h2, and_true]
    rw [Finset.sum_ite_eq]
  · simp [h2]

lemma s200_cls_sub (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : s055cls x S ⊆ Sᶜ :=
  fun _ hu => mem_compl.2 (s055_mem_cls.1 hu).2

lemma s200_cls_mem_iff (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) (c : ℕ) :
    s055cls x S ∈ Sᶜ.powersetCard c ↔ (s055cls x S).card = c := by
  rw [mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨s200_cls_sub x S, h⟩⟩

lemma s200_disj_of_mem {S C : Finset (Fin n)} {c : ℕ} (hC : C ∈ Sᶜ.powersetCard c) :
    Disjoint C S := by
  rw [mem_powersetCard] at hC
  exact Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (hC.1 hu) hS

/-- `Pr(F''_c(S)) = C(n-k, c) q^{k²} (q^k)^c (1-q^k)^{n-k-c}`. -/
theorem s200_pr_F {S : Finset (Fin n)} {k : ℕ} (hS : S.card = k) (c : ℕ) :
    pr p (s055F'' c S) = ((n - k).choose c : ℝ) *
      ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c)) := by
  classical
  have e : pr p (s055F'' c S) =
      pr p (fun x => s055cls x S ∈ Sᶜ.powersetCard c ∧ s055Ind S x) :=
    pr_congr fun x => by rw [s200_cls_mem_iff]; exact and_comm
  rw [e, s200_pr_mem_sum]
  have hterm : ∀ C ∈ Sᶜ.powersetCard c, pr p (fun x => s055cls x S = C ∧ s055Ind S x) =
      (1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c) := by
    intro C hC
    rw [← (mem_powersetCard.1 hC).2, ← s200_pr_one hS (s200_disj_of_mem hC)]
    exact pr_congr fun x => and_comm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_powersetCard, Finset.card_compl,
    Fintype.card_fin, hS, nsmul_eq_mul]

/-- `Pr(F''(S) ∧ F''(S'))` as a double sum over the classes. -/
lemma s200_pr_pair_sum (S S' : Finset (Fin n)) (c : ℕ) :
    pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) =
      ∑ C ∈ Sᶜ.powersetCard c, ∑ C' ∈ S'ᶜ.powersetCard c,
        pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ (s055Ind S' x ∧ s055cls x S' = C')) := by
  classical
  have e : pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) =
      pr p (fun x => (s055cls x S, s055cls x S') ∈ Sᶜ.powersetCard c ×ˢ S'ᶜ.powersetCard c ∧
        (s055Ind S x ∧ s055Ind S' x)) :=
    pr_congr fun x => by
      rw [mem_product, s200_cls_mem_iff, s200_cls_mem_iff]
      unfold s055F''
      tauto
  rw [e, s200_pr_mem_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun C' _ => ?_
  exact pr_congr fun x => by rw [Prod.mk.injEq]; tauto

/-- `Pr(F''(S) ∧ S' independent)` as a sum over the classes of `S`. -/
lemma s200_pr_pairD_sum (S S' : Finset (Fin n)) (c : ℕ) :
    pr p (fun x => s055F'' c S x ∧ s055Ind S' x) =
      ∑ C ∈ Sᶜ.powersetCard c, pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s055Ind S' x) := by
  classical
  have e : pr p (fun x => s055F'' c S x ∧ s055Ind S' x) =
      pr p (fun x => s055cls x S ∈ Sᶜ.powersetCard c ∧ (s055Ind S x ∧ s055Ind S' x)) :=
    pr_congr fun x => by rw [s200_cls_mem_iff]; unfold s055F''; tauto
  rw [e, s200_pr_mem_sum]
  exact Finset.sum_congr rfl fun _ _ => pr_congr fun x => by tauto

/-! ## Two sets: the row bounds -/

section Pair

variable {S S' C C' : Finset (Fin n)} {k : ℕ}

lemma s200_pr_NN (u : Fin n) (S S' : Finset (Fin n)) :
    pr p (fun x => s200N u S x ∧ s200N u S' x) = (1 - p) ^ (S ∪ S').card := by
  rw [← s200_pr_N u (S ∪ S')]
  exact pr_congr fun x => s200_N_union.symm

lemma s200_pr_NnotN (u : Fin n) (S S' : Finset (Fin n)) :
    pr p (fun x => s200N u S x ∧ ¬ s200N u S' x) =
      (1 - p) ^ S.card - (1 - p) ^ (S ∪ S').card := by
  rw [s200_pr_and_not, s200_pr_N, s200_pr_NN]

lemma s200_pr_notNnotN (u : Fin n) (S S' : Finset (Fin n)) :
    pr p (fun x => ¬ s200N u S x ∧ ¬ s200N u S' x) =
      1 - (1 - p) ^ S.card - (1 - p) ^ S'.card + (1 - p) ^ (S ∪ S').card := by
  rw [s200_pr_not_not, s200_pr_N, s200_pr_N, s200_pr_NN]

/-- The pair row factor. -/
noncomputable def s200rho (S S' C C' : Finset (Fin n)) (R E₀ : ℝ) (u : Fin n) : ℝ :=
  if (u ∈ S ∧ u ∈ S') ∨ (u ∈ C ∧ u ∈ S') ∨ (u ∈ C' ∧ u ∈ S) ∨ (u ∈ C ∧ u ∈ C') then R else E₀

/-- **The row bound for two sets.** -/
lemma s200_pr_row_pair (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : S.card = k) (hS' : S'.card = k)
    (hCS : Disjoint C S) (hCS' : Disjoint C' S') {R E₀ : ℝ}
    (hR : (1 - p) ^ (S ∪ S').card ≤ (1 - p) ^ k * (1 - p) ^ k * R) (hE₀ : 1 ≤ E₀)
    (hE : 1 - 2 * (1 - p) ^ k + (1 - p) ^ (S ∪ S').card ≤ (1 - (1 - p) ^ k) ^ 2 * E₀)
    (u : Fin n) :
    pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) ≤
      s200w (1 - p) k S C u * s200w (1 - p) k S' C' u * s200rho S S' C C' R E₀ u := by
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hU : (S ∪ S').card ≤ 2 * k := by
    have := Finset.card_union_le S S'; omega
  have h2k : q ^ k * q ^ k ≤ q ^ (S ∪ S').card := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hmix : q ^ k - q ^ (S ∪ S').card ≤ q ^ k * (1 - q ^ k) * E₀ := by
    have : 0 ≤ q ^ k * (1 - q ^ k) := mul_nonneg hqk0 (by linarith)
    nlinarith
  have hmix' : q ^ k - q ^ (S ∪ S').card ≤ (1 - q ^ k) * q ^ k * E₀ := by
    rw [mul_comm (1 - q ^ k)]; exact hmix
  have hCu : u ∈ C → u ∉ S := fun h h' => Finset.disjoint_left.1 hCS h h'
  have hCu' : u ∈ C' → u ∉ S' := fun h h' => Finset.disjoint_left.1 hCS' h h'
  have hNN := s200_pr_NN (p := p) u S S'
  have hNnN := s200_pr_NnotN (p := p) u S S'
  have hnNN := s200_pr_NnotN (p := p) u S' S
  rw [Finset.union_comm S' S] at hnNN
  have hnn := s200_pr_notNnotN (p := p) u S S'
  rw [hS] at hNnN hnn
  rw [hS'] at hnNN hnn
  unfold s200w s200rho
  by_cases hu : u ∈ S <;> by_cases hu' : u ∈ S'
  · -- `u ∈ S ∩ S'`
    simp only [hu, hu', true_and, true_or, ↓reduceIte]
    rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
      pr p (fun x => s200N u S x ∧ s200N u S' x) from
        pr_congr fun x => by simp [s200Row, hu, hu']]
    rw [hNN]; exact hR
  · have hnC : u ∉ C := fun h => hCu h hu
    by_cases hC' : u ∈ C'
    · simp only [hu, hu', hC', ↓reduceIte, and_true, true_or, or_true]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S x ∧ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC']]
      rw [hNN]; exact hR
    · simp only [hu, hu', hC', hnC, ↓reduceIte, and_false, false_and, or_self]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S x ∧ ¬ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC']]
      rw [hNnN]; exact hmix
  · have hnC' : u ∉ C' := fun h => hCu' h hu'
    by_cases hC : u ∈ C
    · simp only [hu, hu', hC, ↓reduceIte, and_true, true_or, or_true]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S x ∧ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC]]
      rw [hNN]; exact hR
    · simp only [hu, hu', hC, hnC', ↓reduceIte, and_false, false_and, or_self]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S' x ∧ ¬ s200N u S x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC]; tauto]
      rw [hnNN]; exact hmix'
  · by_cases hC : u ∈ C <;> by_cases hC' : u ∈ C'
    · simp only [hu, hu', hC, hC', ↓reduceIte, and_true, or_true]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S x ∧ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC, hC']]
      rw [hNN]; exact hR
    · simp only [hu, hu', hC, hC', ↓reduceIte, and_false, or_self]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S x ∧ ¬ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC, hC']]
      rw [hNnN]; exact hmix
    · simp only [hu, hu', hC, hC', ↓reduceIte, and_false, false_and, or_self]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => s200N u S' x ∧ ¬ s200N u S x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC, hC']; tauto]
      rw [hnNN]; exact hmix'
    · simp only [hu, hu', hC, hC', ↓reduceIte, and_false, or_self]
      rw [show pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) =
        pr p (fun x => ¬ s200N u S x ∧ ¬ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu', hC, hC']]
      rw [hnn]
      have : (1 - q ^ k) * (1 - q ^ k) * E₀ = (1 - q ^ k) ^ 2 * E₀ := by ring
      rw [this]; linarith

lemma s200_w_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (S C : Finset (Fin n)) (u : Fin n) :
    0 ≤ s200w (1 - p) k S C u := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have : 0 ≤ (1 - p) ^ k := pow_nonneg hq0 k
  unfold s200w; split_ifs <;> linarith

lemma s200_prod_w (hS : S.card = k) (hCS : Disjoint C S) (q : ℝ) :
    ∏ u : Fin n, s200w q k S C u =
      q ^ (k ^ 2) * (q ^ k) ^ C.card * (1 - q ^ k) ^ (n - k - C.card) := by
  unfold s200w
  rw [s200_prod_ite3 hCS, hS, ← pow_mul, sq]

/-- **Two sets with given classes.** -/
theorem s200_pr_J_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : S.card = k) (hS' : S'.card = k)
    (hCS : Disjoint C S) (hCS' : Disjoint C' S') {R E₀ : ℝ} (hR1 : 1 ≤ R)
    (hR : (1 - p) ^ (S ∪ S').card ≤ (1 - p) ^ k * (1 - p) ^ k * R) (hE₀ : 1 ≤ E₀)
    (hE : 1 - 2 * (1 - p) ^ k + (1 - p) ^ (S ∪ S').card ≤ (1 - (1 - p) ^ k) ^ 2 * E₀) :
    pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ (s055Ind S' x ∧ s055cls x S' = C')) ≤
      ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ C.card * (1 - (1 - p) ^ k) ^ (n - k - C.card)) *
      ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ C'.card * (1 - (1 - p) ^ k) ^ (n - k - C'.card)) *
      (R ^ ((S ∩ S').card + (C ∩ (S' ∪ C')).card + (C' ∩ S).card) * E₀ ^ n) := by
  classical
  have e : pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ (s055Ind S' x ∧ s055cls x S' = C')) =
      pr p (fun x => ∀ u ∈ (univ : Finset (Fin n)), s200Row S C u x ∧ s200Row S' C' u x) :=
    pr_congr fun x => by
      rw [s200_iff_rows hCS, s200_iff_rows hCS']
      exact ⟨fun h u hu => ⟨h.1 u hu, h.2 u hu⟩, fun h => ⟨fun u hu => (h u hu).1,
        fun u hu => (h u hu).2⟩⟩
  rw [e, pr_forall_finset univ (fun u x => s200Row S C u x ∧ s200Row S' C' u x)
    (fun u => {i | i.1 = u}) (fun u _ => (s200_dep_row S C u).and (s200_dep_row S' C' u) |>.mono
      (by simp)) (fun u _ u' _ h => s200_rows_disj u u' h)]
  have hE0 : (0 : ℝ) ≤ E₀ := by linarith
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hle : ∏ u : Fin n, pr p (fun x => s200Row S C u x ∧ s200Row S' C' u x) ≤
      ∏ u : Fin n, (s200w (1 - p) k S C u * s200w (1 - p) k S' C' u *
        s200rho S S' C C' R E₀ u) :=
    Finset.prod_le_prod₀ (fun u _ => pr_nonneg hp hp1 _)
      (fun u _ => s200_pr_row_pair hp hp1 hS hS' hCS hCS' hR hE₀ hE u)
  refine hle.trans ?_
  have hA : 0 ≤ (∏ u : Fin n, s200w (1 - p) k S C u) * ∏ u : Fin n, s200w (1 - p) k S' C' u :=
    mul_nonneg (Finset.prod_nonneg fun u _ => s200_w_nonneg hp hp1 k S C u)
      (Finset.prod_nonneg fun u _ => s200_w_nonneg hp hp1 k S' C' u)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left (c := R ^ ((S ∩ S').card + (C ∩ (S' ∪ C')).card +
    (C' ∩ S).card) * E₀ ^ n) ?_ hA).trans_eq ?_
  swap
  · rw [s200_prod_w hS hCS, s200_prod_w hS' hCS']
  unfold s200rho
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  set D := (univ : Finset (Fin n)).filter fun u =>
    (u ∈ S ∧ u ∈ S') ∨ (u ∈ C ∧ u ∈ S') ∨ (u ∈ C' ∧ u ∈ S) ∨ (u ∈ C ∧ u ∈ C')
  have hD : D.card ≤ (S ∩ S').card + (C ∩ (S' ∪ C')).card + (C' ∩ S).card := by
    have hsub : D ⊆ (S ∩ S') ∪ (C ∩ (S' ∪ C')) ∪ (C' ∩ S) := by
      intro u hu
      simp only [D, mem_filter, mem_univ, true_and] at hu
      simp only [mem_union, mem_inter]
      tauto
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h1 : R ^ D.card ≤ R ^ ((S ∩ S').card + (C ∩ (S' ∪ C')).card + (C' ∩ S).card) :=
    pow_le_pow_right₀ hR1 hD
  have h2 : E₀ ^ ((univ : Finset (Fin n)).filter fun u => ¬ ((u ∈ S ∧ u ∈ S') ∨
      (u ∈ C ∧ u ∈ S') ∨ (u ∈ C' ∧ u ∈ S) ∨ (u ∈ C ∧ u ∈ C'))).card ≤ E₀ ^ n := by
    refine pow_le_pow_right₀ hE₀ ?_
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The row factor when the class of `S'` is dropped. -/
noncomputable def s200v (S S' C : Finset (Fin n)) (a b : ℝ) (u : Fin n) : ℝ :=
  if u ∈ S' ∧ (u ∈ S ∨ u ∈ C) then a else if u ∈ S' then b else 1

lemma s200_pr_row_pairD (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : S.card = k) (hS' : S'.card = k)
    (hCS : Disjoint C S) {a : ℝ} (ha : (1 - p) ^ (S ∪ S').card ≤ (1 - p) ^ k * a) (u : Fin n) :
    pr p (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) ≤
      s200w (1 - p) k S C u * s200v S S' C a ((1 - p) ^ k) u := by
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hU : (S ∪ S').card ≤ 2 * k := by
    have := Finset.card_union_le S S'; omega
  have h2k : q ^ k * q ^ k ≤ q ^ (S ∪ S').card := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hCu : u ∈ C → u ∉ S := fun h h' => Finset.disjoint_left.1 hCS h h'
  have hNN := s200_pr_NN (p := p) u S S'
  have hnNN := s200_pr_NnotN (p := p) u S' S
  rw [Finset.union_comm S' S, hS'] at hnNN
  unfold s200v
  by_cases hu' : u ∈ S'
  · by_cases hu : u ∈ S
    · have hw : s200w q k S C u = q ^ k := by simp [s200w, hu]
      rw [show pr p (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) =
        pr p (fun x => s200N u S x ∧ s200N u S' x) from
          pr_congr fun x => by simp [s200Row, hu, hu']]
      simp only [hu', hu, true_or, and_self, ↓reduceIte, hw]
      rw [hNN]; exact ha
    · by_cases hC : u ∈ C
      · have hw : s200w q k S C u = q ^ k := by simp [s200w, hu, hC]
        rw [show pr p (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) =
          pr p (fun x => s200N u S x ∧ s200N u S' x) from
            pr_congr fun x => by simp [s200Row, hu, hu', hC]]
        simp only [hu', hC, or_true, and_self, ↓reduceIte, hw]
        rw [hNN]; exact ha
      · have hw : s200w q k S C u = 1 - q ^ k := by simp [s200w, hu, hC]
        rw [show pr p (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) =
          pr p (fun x => s200N u S' x ∧ ¬ s200N u S x) from
            pr_congr fun x => by simp [s200Row, hu, hu', hC]; tauto]
        simp only [hu', hu, hC, or_self, and_false, ↓reduceIte, hw]
        rw [hnNN]; nlinarith
  · simp only [hu', false_and, ↓reduceIte, mul_one]
    rw [← s200_pr_row hS u]
    exact le_of_eq (pr_congr fun x => by simp)

/-- **Two sets, the class of `S'` dropped.** -/
theorem s200_pr_JD_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : S.card = k) (hS' : S'.card = k)
    (hCS : Disjoint C S) {a : ℝ}
    (ha : (1 - p) ^ (S ∪ S').card ≤ (1 - p) ^ k * a) :
    pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s055Ind S' x) ≤
      ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ C.card * (1 - (1 - p) ^ k) ^ (n - k - C.card)) *
      (a ^ (S' ∩ (S ∪ C)).card * ((1 - p) ^ k) ^ (S' \ (S ∪ C)).card) := by
  classical
  have e : pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s055Ind S' x) =
      pr p (fun x => ∀ u ∈ (univ : Finset (Fin n)),
        s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) :=
    pr_congr fun x => by
      rw [s200_iff_rows hCS]
      exact ⟨fun h u hu => ⟨h.1 u hu, fun hu' v hv => h.2 u hu' v hv⟩,
        fun h => ⟨fun u hu => (h u hu).1, fun u hu' v hv => (h u (mem_univ _)).2 hu' v hv⟩⟩
  have hdep : ∀ u ∈ (univ : Finset (Fin n)), DependsOn
      (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) {i | i.1 = u} := fun u _ x y h => by
    have h1 := s200_dep_row S C u x y h
    have h2 := s200_dep_N u S' x y h
    simp only [h1, h2]
  rw [e, pr_forall_finset univ _ (fun u => {i | i.1 = u}) hdep
    (fun u _ u' _ h => s200_rows_disj u u' h)]
  have hq0 : 0 ≤ (1 - p) := by linarith
  have hle : ∏ u : Fin n, pr p (fun x => s200Row S C u x ∧ (u ∈ S' → s200N u S' x)) ≤
      ∏ u : Fin n, (s200w (1 - p) k S C u * s200v S S' C a ((1 - p) ^ k) u) :=
    Finset.prod_le_prod₀ (fun u _ => pr_nonneg hp hp1 _)
      (fun u _ => s200_pr_row_pairD hp hp1 hS hS' hCS ha u)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, s200_prod_w hS hCS]
  congr 1
  unfold s200v
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]
  congr 2
  · congr 1; ext u; simp
  · congr 1; ext u; simp; tauto

end Pair

end Modal.Random
