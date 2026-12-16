import Maths.Random.S062Gen
import Maths.Random.S073Rows

/-!
# S93, part 1: the configurations of Theorem 93 and their rows

At `p = 1/2`. A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
(`s062Cfg`) with sizes `s093sz q t = (1, q+1, q, t)`: `ω 0 = V = {v}` (the cluster of `y`),
`ω 1 = R`, `ω 2 = Q`, `ω 3 = T` (the clusters of `r`, `q'`, `t`). `S = s062U ω` is the union.
The book's event `H_ω` is a conjunction over the rows (`s093H`):

* the *prescribed* arrows of row `u` (`s093C ω u`): the forbidden arrows (f) into `Q` (for
  `u ∈ R ∪ T`) or into `R` (for `u ∈ Q`), all absent, and for `u ∈ S` the anchor arrow (a)
  `u → v`, present iff `β (slot of u)` (`β 0` is the loop at `y`, `β 1, β 2, β 3` the arrows
  `r → y`, `q' → y`, `t → y`);
* the requirements (d1)–(d3) (`s093Req`): `u ∉ Q` hits `R`, `u ∉ R ∪ T` hits `Q`, every `u`
  hits `T`.

`Pr(row u) = 2^{-|C_u|} h_u` (`s093_pr_row`), with `h_u` the product of the
`1 - 2^{-|X|}` over the sets `X` that `u` must hit.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- The sizes `(1, q + 1, q, t)`. -/
def s093sz (q t : ℕ) : Fin 4 → ℕ := ![1, q + 1, q, t]

/-- The forbidden columns of row `u`. -/
def s093F (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  if u ∈ ω 1 then ω 2 else if u ∈ ω 2 then ω 1 else if u ∈ ω 3 then ω 2 else ∅

/-- The prescribed columns of row `u`. -/
def s093C (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  s093F ω u ∪ (if u ∈ s062U ω then ω 0 else ∅)

/-- The prescribed value of the arrow `u → a`. -/
def s093val (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u a : Fin n) : Bool :=
  if a ∈ ω 0 then
    (if u ∈ ω 0 then β 0 else if u ∈ ω 1 then β 1 else if u ∈ ω 2 then β 2 else β 3)
  else false

/-- The pattern of row `u`. -/
def s093Pat (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ a ∈ s093C ω u, x (u, a) = s093val β ω u a

/-- The requirement sets: `R`, `Q`, `T`. -/
def s093X (ω : Fin 4 → Finset (Fin n)) : Fin 3 → Finset (Fin n) := ![ω 1, ω 2, ω 3]

open Classical in
/-- The active requirements of row `u`. -/
noncomputable def s093I (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin 3) :=
  univ.filter fun i => (i = 0 → u ∉ ω 2) ∧ (i = 1 → u ∉ ω 1 ∧ u ∉ ω 3)

/-- The requirements (d1)–(d3) of row `u`. -/
def s093Req (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ s093I ω u, ¬ s200N u (s093X ω i) x

/-- The row event. -/
def s093Row (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  s093Pat β ω u x ∧ s093Req ω u x

/-- The book's event `H_ω`. -/
def s093H (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, s093Row β ω u x

/-- `H_ω` without the requirements of the points of `U` (the book's `H^{-U}_ω`). -/
def s093Hm (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (U : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, (u ∈ U → s093Pat β ω u x) ∧ (u ∉ U → s093Row β ω u x)

/-- The factor of the requirements of row `u`. -/
noncomputable def s093h (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : ℝ :=
  ∏ i ∈ s093I ω u, (1 - (1 / 2 : ℝ) ^ (s093X ω i).card)

/-! ## Membership facts -/

section Mem

variable {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s093_disj (hω : ω ∈ s062Cfg n s) {a b : Fin 4} (h : a ≠ b) : Disjoint (ω a) (ω b) :=
  (s062_mem_cfg.1 hω).2 a b h

lemma s093_card (hω : ω ∈ s062Cfg n s) (a : Fin 4) : (ω a).card = s a :=
  (s062_mem_cfg.1 hω).1 a

lemma s093_not_mem (hω : ω ∈ s062Cfg n s) {a b : Fin 4} (h : a ≠ b) {u : Fin n}
    (hu : u ∈ ω a) : u ∉ ω b := fun h' => Finset.disjoint_left.1 (s093_disj hω h) hu h'

lemma s093_mem_S {a : Fin 4} {u : Fin n} (hu : u ∈ ω a) : u ∈ s062U ω := s062_mem_U.2 ⟨a, hu⟩

lemma s093_F_sub (u : Fin n) : s093F ω u ⊆ ω 1 ∪ ω 2 := by
  unfold s093F
  split_ifs
  · exact subset_union_right
  · exact subset_union_left
  · exact subset_union_right
  · exact empty_subset _

lemma s093_C_sub (u : Fin n) : s093C ω u ⊆ ω 0 ∪ ω 1 ∪ ω 2 := by
  intro a ha
  unfold s093C at ha
  rcases mem_union.1 ha with h | h
  · rcases mem_union.1 (s093_F_sub u h) with h' | h'
    · exact mem_union_left _ (mem_union_right _ h')
    · exact mem_union_right _ h'
  · split_ifs at h
    · exact mem_union_left _ (mem_union_left _ h)
    · simp at h

/-- The prescribed columns of a point outside `S` are empty. -/
lemma s093_C_out {u : Fin n} (hu : u ∉ s062U ω) : s093C ω u = ∅ := by
  have h1 : u ∉ ω 1 := fun h => hu (s093_mem_S h)
  have h2 : u ∉ ω 2 := fun h => hu (s093_mem_S h)
  have h3 : u ∉ ω 3 := fun h => hu (s093_mem_S h)
  simp [s093C, s093F, h1, h2, h3, hu]

/-- The forbidden columns and `V` are disjoint. -/
lemma s093_F_disj_V (hω : ω ∈ s062Cfg n s) (u : Fin n) : Disjoint (s093F ω u) (ω 0) := by
  refine Finset.disjoint_of_subset_left (s093_F_sub u) ?_
  exact Finset.disjoint_union_left.2 ⟨s093_disj hω (by decide), s093_disj hω (by decide)⟩

lemma s093_card_C (hω : ω ∈ s062Cfg n s) (u : Fin n) :
    (s093C ω u).card = (s093F ω u).card + (if u ∈ s062U ω then (ω 0).card else 0) := by
  unfold s093C
  split_ifs with h
  · rw [card_union_of_disjoint (s093_F_disj_V hω u)]
  · simp

/-- The requirement sets of row `u` do not meet its prescribed columns. -/
lemma s093_C_disj_X (hω : ω ∈ s062Cfg n s) (u : Fin n) {i : Fin 3} (hi : i ∈ s093I ω u) :
    Disjoint (s093C ω u) (s093X ω i) := by
  classical
  simp only [s093I, mem_filter, mem_univ, true_and] at hi
  obtain ⟨hi0, hi1⟩ := hi
  have hV : ∀ b : Fin 4, b ≠ 0 → Disjoint (ω 0) (ω b) := fun b hb => s093_disj hω (Ne.symm hb)
  unfold s093C
  refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
  · unfold s093F
    fin_cases i <;> simp only [s093X, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] at hi0 hi1 ⊢ <;>
      simp only [Fin.isValue, forall_const, Fin.reduceEq, IsEmpty.forall_iff] at hi0 hi1 <;>
      split_ifs <;> first
        | exact s093_disj hω (by decide)
        | exact Finset.disjoint_empty_left _
        | (exfalso; tauto)
  · split_ifs
    · fin_cases i
      · exact hV 1 (by decide)
      · exact hV 2 (by decide)
      · exact hV 3 (by decide)
    · exact Finset.disjoint_empty_left _

lemma s093_X_disj (hω : ω ∈ s062Cfg n s) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (s093X ω i) (s093X ω j) := by
  fin_cases i <;> fin_cases j <;> simp at h <;> exact s093_disj hω (by decide)

end Mem

/-! ## One row -/

section Row

/-- **A pattern and some hits on one row.** -/
lemma s093_pr_pat_hits (u : Fin n) (J : Finset (Fin n)) (f : Fin n → Bool) {k : ℕ}
    (I : Finset (Fin k)) (X : Fin k → Finset (Fin n))
    (hJX : ∀ i ∈ I, Disjoint J (X i)) (hX : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j)) :
    pr (1 / 2 : ℝ) (fun x => (∀ a ∈ J, x (u, a) = f a) ∧ ∀ i ∈ I, ¬ s200N u (X i) x) =
      (1 / 2 : ℝ) ^ J.card * ∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (X i).card) := by
  have hdepI : DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ I, ¬ s200N u (X i) x)
      (⋃ i ∈ I, {j : Fin n × Fin n | j.1 = u ∧ j.2 ∈ X i}) :=
    DependsOn.forall_finset I _ _ fun i _ => (s073_dep_N u (X i)).not
  rw [pr_and (s073_dep_pat u J f) hdepI, s073_pr_pat]
  · congr 1
    rw [pr_forall_finset I _ (fun i => {j : Fin n × Fin n | j.1 = u ∧ j.2 ∈ X i})
      (fun i _ => (s073_dep_N u (X i)).not)]
    · exact Finset.prod_congr rfl fun i _ => s073_pr_notN u (X i)
    · intro i hi j hj hij
      refine Set.disjoint_left.2 fun a h1 h2 => ?_
      exact Finset.disjoint_left.1 (hX i hi j hj hij) h1.2 h2.2
  · refine Set.disjoint_left.2 fun a h1 h2 => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2
    obtain ⟨i, hi, -, h2⟩ := h2
    exact Finset.disjoint_left.1 (hJX i hi) h1.2 h2

variable {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- **The probability of a row.** -/
lemma s093_pr_row (hω : ω ∈ s062Cfg n s) (u : Fin n) :
    pr (1 / 2 : ℝ) (s093Row β ω u) = (1 / 2 : ℝ) ^ (s093C ω u).card * s093h ω u :=
  s093_pr_pat_hits u (s093C ω u) (s093val β ω u) (s093I ω u) (s093X ω)
    (fun i hi => s093_C_disj_X hω u hi) (fun i _ j _ h => s093_X_disj hω h)

lemma s093_dep_Pat (u : Fin n) : DependsOn (s093Pat β ω u) {i | i.1 = u} :=
  (s073_dep_pat u _ _).mono fun i h => h.1

lemma s093_dep_Pat' (u : Fin n) :
    DependsOn (s093Pat β ω u) {i | i.1 = u ∧ i.2 ∈ s093C ω u} := s073_dep_pat u _ _

lemma s093_dep_Req (u : Fin n) : DependsOn (s093Req ω u) {i | i.1 = u} :=
  (DependsOn.forall_finset _ _ _ fun i _ => (s073_dep_N u (s093X ω i)).not).mono fun j h => by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h
    obtain ⟨i, -, h, -⟩ := h
    exact h

lemma s093_dep_Row (u : Fin n) : DependsOn (s093Row β ω u) {i | i.1 = u} :=
  (s093_dep_Pat β u).and (s093_dep_Req u) |>.mono fun i h => by
    rcases h with h | h <;> exact h

lemma s093_pr_Pat (u : Fin n) :
    pr (1 / 2 : ℝ) (s093Pat β ω u) = (1 / 2 : ℝ) ^ (s093C ω u).card := s073_pr_pat u _ _

lemma s093_h_nonneg (u : Fin n) : 0 ≤ s093h ω u :=
  Finset.prod_nonneg fun i _ => by
    have : (1 / 2 : ℝ) ^ (s093X ω i).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

lemma s093_h_le_one (u : Fin n) : s093h ω u ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => by
    have : (1 / 2 : ℝ) ^ (s093X ω i).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) fun i _ => by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s093X ω i).card := by positivity
    linarith

/-- `h_u ≥ (1 - 2^{-q})³` when every requirement set has at least `q` points. -/
lemma s093_h_ge {q : ℕ} (hq : ∀ i, q ≤ (s093X ω i).card) (u : Fin n) :
    (1 - (1 / 2 : ℝ) ^ q) ^ 3 ≤ s093h ω u := by
  have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ q := by
    have : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h1 : 1 - (1 / 2 : ℝ) ^ q ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := by positivity
    linarith
  calc (1 - (1 / 2 : ℝ) ^ q) ^ 3 ≤ (1 - (1 / 2 : ℝ) ^ q) ^ (s093I ω u).card := by
        refine pow_le_pow_of_le_one h0 h1 ?_
        simpa using Finset.card_le_univ (s093I ω u)
    _ = ∏ i ∈ s093I ω u, (1 - (1 / 2 : ℝ) ^ q) := by rw [Finset.prod_const]
    _ ≤ s093h ω u := Finset.prod_le_prod₀ (fun _ _ => h0) fun i _ => by
        have : (1 / 2 : ℝ) ^ (s093X ω i).card ≤ (1 / 2 : ℝ) ^ q :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hq i)
        linarith

/-- `h_u` is at least the product over all three requirement sets. -/
lemma s093_h_ge_all (u : Fin n) :
    ∏ i, (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) ≤ s093h ω u := by
  unfold s093h
  rw [← Finset.prod_mul_prod_compl (s093I ω u)]
  have h1 : ∏ i ∈ (s093I ω u)ᶜ, (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by
      have : (1 / 2 : ℝ) ^ (s093X ω i).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) fun i _ => by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s093X ω i).card := by positivity
      linarith
  have h2 : 0 ≤ ∏ i ∈ s093I ω u, (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) := s093_h_nonneg u
  nlinarith

end Row

/-! ## The whole configuration -/

section Whole

variable {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- **`Pr(H_ω)` as a product over the rows.** -/
theorem s093_pr_H (hω : ω ∈ s062Cfg n s) :
    pr (1 / 2 : ℝ) (s093H β ω) = ∏ u, ((1 / 2 : ℝ) ^ (s093C ω u).card * s093h ω u) := by
  unfold s093H
  rw [s073_pr_rows _ (s093_dep_Row β)]
  exact Finset.prod_congr rfl fun u _ => s093_pr_row β hω u

/-- **`Pr(H^{-U}_ω)` as a product over the rows.** -/
theorem s093_pr_Hm (hω : ω ∈ s062Cfg n s) (U : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s093Hm β ω U) =
      ∏ u, ((1 / 2 : ℝ) ^ (s093C ω u).card * (if u ∈ U then 1 else s093h ω u)) := by
  unfold s093Hm
  rw [s073_pr_rows _ fun u => ?_]
  · refine Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u ∈ U
    · rw [pr_congr fun x => (by simp [hu] : ((u ∈ U → s093Pat β ω u x) ∧
        (u ∉ U → s093Row β ω u x)) ↔ s093Pat β ω u x), s093_pr_Pat]
      simp [hu]
    · rw [pr_congr fun x => (by simp [hu] : ((u ∈ U → s093Pat β ω u x) ∧
        (u ∉ U → s093Row β ω u x)) ↔ s093Row β ω u x), s093_pr_row β hω]
      simp [hu]
  · intro x y h
    exact and_congr (imp_congr_right fun _ => s093_dep_Pat β u x y h)
      (imp_congr_right fun _ => s093_dep_Row β u x y h)

end Whole

end Modal.Random
