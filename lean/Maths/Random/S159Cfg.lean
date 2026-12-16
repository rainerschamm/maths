import Maths.Random.S093Part
import Maths.Random.S093Prob

/-!
# S159, part 2: the configurations of the set `S₀` with any sizes

At `p = 1/2`. Configurations `ω : Fin 4 → Finset (Fin n)` (`s062Cfg`) with sizes
`(k, r, q, t)` (`s159sz`): `ω 0 = V` (the cluster of `y`), `ω 1 = R`, `ω 2 = Q`, `ω 3 = T`.

* `s159_pr_H_eq`: for `k = 1`, `Pr(H_ω) = 2^{-(2rq+tq+s+1)} (1-2^{-r})^{n-q} (1-2^{-q})^{n-r-t}
  (1-2^{-t})^n` (`s159pi`), the formula of Theorem 93 with `r` free (Theorem 159, section 2).
* `s159C β ω`: the event for `|V| = k ≥ 2` (case (C) of Theorem 159): the forbidden arrows (f)
  are absent; a point of `R`, `Q`, `T` whose point `x ∈ {r, q', t}` has `x → y` (`β`) sends an
  arrow into `V`, the others send none; every point outside `V ∪ R ∪ Q ∪ T` sends an arrow into
  `R` and into `Q`. `s159_pr_C`: its probability is
  `2^{-(2rq+tq)} g_r^r g_q^q g_t^t ((1-2^{-r})(1-2^{-q}))^{n-k-s}`, `g = 1-2^{-k}` or `2^{-k}`.
* `s159_good_H`, `s159_good_C`: the clusters of a good configuration of `S₀ = {y, r, q', t}`
  with (N1)–(N4) give `H_ω` (if `|P_y| = 1`) or `s159C` (if `|P_y| ≥ 2`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The sizes `(k, r, q, t)`. -/
def s159sz (k r q t : ℕ) : Fin 4 → ℕ := ![k, r, q, t]

/-- `Pr(H_ω)` for sizes `(1, r, q, t)`. -/
noncomputable def s159pi (n r q t : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * r * q + t * q + r + q + t + 1) *
    ((1 - (1 / 2 : ℝ) ^ r) ^ (n - q) * (1 - (1 / 2 : ℝ) ^ q) ^ (n - r - t) *
      (1 - (1 / 2 : ℝ) ^ t) ^ n)

section Count

variable {k r q t : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s159_card_S (hω : ω ∈ s062Cfg n (s159sz k r q t)) :
    (s062U ω).card = k + r + q + t := by
  rw [s062_card_U hω, Fin.sum_univ_four]
  simp only [s159sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]

lemma s159_card_F (hω : ω ∈ s062Cfg n (s159sz k r q t)) (u : Fin n) :
    (s093F ω u).card = (if u ∈ ω 1 then q else 0) + (if u ∈ ω 2 then r else 0) +
      (if u ∈ ω 3 then q else 0) := by
  have c1 := s093_card hω 1; have c2 := s093_card hω 2
  simp only [s159sz, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    Matrix.cons_val_zero] at c1 c2
  unfold s093F
  by_cases h1 : u ∈ ω 1
  · have h2 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 2) h1
    have h3 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 3) h1
    simp [h1, h2, h3, c2]
  · by_cases h2 : u ∈ ω 2
    · have h3 := s093_not_mem hω (by decide : (2 : Fin 4) ≠ 3) h2
      simp [h1, h2, h3, c1]
    · by_cases h3 : u ∈ ω 3
      · simp [h1, h2, h3, c2]
      · simp [h1, h2, h3]

/-- The number of prescribed arrows for `k = 1`: `2rq + tq + s + 1`. -/
theorem s159_sum_C (hω : ω ∈ s062Cfg n (s159sz 1 r q t)) :
    ∑ u, (s093C ω u).card = 2 * r * q + t * q + r + q + t + 1 := by
  have c0 := s093_card hω 0; have c1 := s093_card hω 1; have c2 := s093_card hω 2
  have c3 := s093_card hω 3
  simp only [s159sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at c0 c1 c2 c3
  simp_rw [s093_card_C hω, s159_card_F hω, c0]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    s093_sum_ite_card, s093_sum_ite_card, s093_sum_ite_card, s093_sum_ite_card, c1, c2, c3,
    s159_card_S hω]
  ring

theorem s159_prod_h (hω : ω ∈ s062Cfg n (s159sz k r q t)) :
    ∏ u, s093h ω u = (1 - (1 / 2 : ℝ) ^ r) ^ (n - q) *
      (1 - (1 / 2 : ℝ) ^ q) ^ (n - r - t) * (1 - (1 / 2 : ℝ) ^ t) ^ n := by
  classical
  have c1 := s093_card hω 1; have c2 := s093_card hω 2; have c3 := s093_card hω 3
  simp only [s159sz, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    Matrix.cons_val_zero] at c1 c2 c3
  have e : ∀ u, s093h ω u = ∏ i : Fin 3, (if i ∈ s093I ω u then
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) else 1) := fun u => by
    rw [s093h, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [e]
  rw [Finset.prod_comm, Fin.prod_univ_three]
  have h0 : ∀ i : Fin 3, ∏ u : Fin n, (if i ∈ s093I ω u then
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) else 1) =
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) ^ (univ.filter fun u => i ∈ s093I ω u).card :=
    fun i => by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h0, h0, h0]
  have hX0 : s093X ω 0 = ω 1 := rfl
  have hX1 : s093X ω 1 = ω 2 := rfl
  have hX2 : s093X ω 2 = ω 3 := rfl
  rw [hX0, hX1, hX2, c1, c2, c3]
  have f0 : (univ.filter fun u => (0 : Fin 3) ∈ s093I ω u) = univ.filter fun u => u ∉ ω 2 := by
    ext u; simp [s093I]
  have f1 : (univ.filter fun u => (1 : Fin 3) ∈ s093I ω u) =
      univ.filter fun u => u ∉ ω 1 ∪ ω 3 := by
    ext u; simp [s093I]
  have f2 : (univ.filter fun u => (2 : Fin 3) ∈ s093I ω u) = univ := by
    ext u; simp [s093I]
  rw [f0, f1, f2, s093_card_compl, s093_card_compl, card_univ, Fintype.card_fin, c2,
    card_union_of_disjoint (s093_disj hω (by decide)), c1, c3, Nat.sub_sub]

/-- **`Pr(H_ω)` for sizes `(1, r, q, t)`.** -/
theorem s159_pr_H_eq (β : Fin 4 → Bool) (hω : ω ∈ s062Cfg n (s159sz 1 r q t)) :
    pr (1 / 2 : ℝ) (s093H β ω) = s159pi n r q t := by
  rw [s093_pr_H β hω, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, s159_sum_C hω,
    s159_prod_h hω, s159pi]

end Count

/-! ## The event of case (C) -/

/-- The value of `β` at the slot of `u` (`R`, `Q` or `T`). -/
def s159b (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Bool :=
  if u ∈ ω 1 then β 1 else if u ∈ ω 2 then β 2 else β 3

/-- The sets to hit: `R`, `Q`, `V`. -/
def s159X (ω : Fin 4 → Finset (Fin n)) : Fin 3 → Finset (Fin n) := ![ω 1, ω 2, ω 0]

/-- `u ∈ R ∪ Q ∪ T`. -/
def s159In (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Prop := u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3

open Classical in
/-- The columns with no arrow from `u`. -/
noncomputable def s159J (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  if s159In ω u then s093F ω u ∪ (if s159b β ω u = true then ∅ else ω 0) else ∅

open Classical in
/-- The sets that `u` must hit. -/
noncomputable def s159I (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) :
    Finset (Fin 3) :=
  if s159In ω u then (if s159b β ω u = true then {2} else ∅)
  else if u ∈ ω 0 then ∅ else {0, 1}

/-- The row event of case (C). -/
def s159Row (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ a ∈ s159J β ω u, x (u, a) = false) ∧ ∀ i ∈ s159I β ω u, ¬ s200N u (s159X ω i) x

/-- The event of case (C). -/
def s159C (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u, s159Row β ω u x

/-- The factor of the slot `c` for `|V| = k`. -/
noncomputable def s159g (b : Bool) (k : ℕ) : ℝ := if b then 1 - (1 / 2 : ℝ) ^ k else (1 / 2) ^ k

section Cprob

variable {k r q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

lemma s159_X_disj (hω : ω ∈ s062Cfg n (s159sz k r q t)) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (s159X ω i) (s159X ω j) := by
  fin_cases i <;> fin_cases j <;> simp at h <;> exact s093_disj hω (by decide)

lemma s159_J_disj (hω : ω ∈ s062Cfg n (s159sz k r q t)) (u : Fin n) {i : Fin 3}
    (hi : i ∈ s159I β ω u) : Disjoint (s159J β ω u) (s159X ω i) := by
  classical
  unfold s159I at hi
  unfold s159J
  by_cases hin : s159In ω u
  · rw [if_pos hin] at hi ⊢
    by_cases hb : s159b β ω u = true
    · rw [if_pos hb, mem_singleton] at hi
      subst hi
      rw [if_pos hb, Finset.union_empty]
      refine Finset.disjoint_of_subset_left (s093_F_sub u) ?_
      exact Finset.disjoint_union_left.2 ⟨s093_disj hω (by decide), s093_disj hω (by decide)⟩
    · rw [if_neg hb] at hi; simp at hi
  · rw [if_neg hin]; exact Finset.disjoint_empty_left _

/-- The probability of a row. -/
lemma s159_pr_row (hω : ω ∈ s062Cfg n (s159sz k r q t)) (u : Fin n) :
    pr (1 / 2 : ℝ) (s159Row β ω u) =
      (1 / 2 : ℝ) ^ (s159J β ω u).card * ∏ i ∈ s159I β ω u, (1 - (1 / 2 : ℝ) ^ (s159X ω i).card) :=
  s093_pr_pat_hits u (s159J β ω u) (fun _ => false) (s159I β ω u) (s159X ω)
    (fun _ hi => s159_J_disj β hω u hi) (fun _ _ _ _ h => s159_X_disj hω h)

lemma s159_dep_Row (u : Fin n) : DependsOn (s159Row β ω u) {i | i.1 = u} := by
  refine s073_dep_of _ u fun x y h => ?_
  unfold s159Row s200N
  simp only [h]

/-- The value of the row probability, slot by slot. -/
lemma s159_pr_row_eq (hω : ω ∈ s062Cfg n (s159sz k r q t)) (u : Fin n) :
    pr (1 / 2 : ℝ) (s159Row β ω u) =
      if u ∈ ω 1 then (1 / 2 : ℝ) ^ q * s159g (β 1) k
      else if u ∈ ω 2 then (1 / 2 : ℝ) ^ r * s159g (β 2) k
      else if u ∈ ω 3 then (1 / 2 : ℝ) ^ q * s159g (β 3) k
      else if u ∈ ω 0 then 1
      else (1 - (1 / 2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ q) := by
  classical
  have c0 := s093_card hω 0; have c1 := s093_card hω 1; have c2 := s093_card hω 2
  simp only [s159sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at c0 c1 c2
  rw [s159_pr_row β hω u]
  have hF := s159_card_F hω u
  have hFV := s093_F_disj_V hω u
  have key : ∀ (b : Bool), (1 / 2 : ℝ) ^ (s093F ω u ∪ (if b = true then ∅ else ω 0)).card *
      ∏ i ∈ (if b = true then ({2} : Finset (Fin 3)) else ∅),
        (1 - (1 / 2 : ℝ) ^ (s159X ω i).card) = (1 / 2 : ℝ) ^ (s093F ω u).card * s159g b k := by
    intro b
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_empty, mul_one, s159g]
      rw [card_union_of_disjoint hFV, pow_add, c0]
    · simp [s159g, s159X, c0]
  by_cases h1 : u ∈ ω 1
  · have h2 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 2) h1
    have h3 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 3) h1
    have hin : s159In ω u := Or.inl h1
    simp only [s159J, s159I, hin, ↓reduceIte, h1]
    rw [show s159b β ω u = β 1 by simp [s159b, h1], key, hF]
    simp [h1, h2, h3]
  by_cases h2 : u ∈ ω 2
  · have h3 := s093_not_mem hω (by decide : (2 : Fin 4) ≠ 3) h2
    have hin : s159In ω u := Or.inr (Or.inl h2)
    simp only [s159J, s159I, hin, ↓reduceIte, h1, h2]
    rw [show s159b β ω u = β 2 by simp [s159b, h1, h2], key, hF]
    simp [h1, h2, h3]
  by_cases h3 : u ∈ ω 3
  · have hin : s159In ω u := Or.inr (Or.inr h3)
    simp only [s159J, s159I, hin, ↓reduceIte, h1, h2, h3]
    rw [show s159b β ω u = β 3 by simp [s159b, h1, h2], key, hF]
    simp [h1, h2, h3]
  have hin : ¬ s159In ω u := by simp [s159In, h1, h2, h3]
  by_cases h0 : u ∈ ω 0
  · simp [s159J, s159I, hin, h0, h1, h2, h3]
  · simp only [s159J, s159I, hin, h0, h1, h2, h3, ↓reduceIte, card_empty, pow_zero, one_mul]
    rw [Finset.prod_pair (by decide)]
    simp [s159X, c1, c2]

/-- **The probability of the event of case (C).** -/
theorem s159_pr_C (hω : ω ∈ s062Cfg n (s159sz k r q t)) :
    pr (1 / 2 : ℝ) (s159C β ω) =
      (1 / 2 : ℝ) ^ (2 * r * q + t * q) * (s159g (β 1) k ^ r * s159g (β 2) k ^ q *
        s159g (β 3) k ^ t) *
        ((1 - (1 / 2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ q)) ^ (n - (k + r + q + t)) := by
  classical
  unfold s159C
  rw [s073_pr_rows _ (s159_dep_Row β)]
  simp_rw [s159_pr_row_eq β hω]
  have c0 := s093_card hω 0; have c1 := s093_card hω 1; have c2 := s093_card hω 2
  have c3 := s093_card hω 3
  simp only [s159sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue] at c0 c1 c2 c3
  set a1 := (1 / 2 : ℝ) ^ q * s159g (β 1) k
  set a2 := (1 / 2 : ℝ) ^ r * s159g (β 2) k
  set a3 := (1 / 2 : ℝ) ^ q * s159g (β 3) k
  set a4 := (1 - (1 / 2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ q)
  have hpt : ∀ u, (if u ∈ ω 1 then a1 else if u ∈ ω 2 then a2 else if u ∈ ω 3 then a3
      else if u ∈ ω 0 then 1 else a4) =
      a1 ^ (if u ∈ ω 1 then 1 else 0) * a2 ^ (if u ∈ ω 2 then 1 else 0) *
        a3 ^ (if u ∈ ω 3 then 1 else 0) * a4 ^ (if u ∈ (s062U ω)ᶜ then 1 else 0) := by
    intro u
    have hS : u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := by
      rw [s062_mem_U]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr hi))
      · rintro (h | h | h | h) <;> exact ⟨_, h⟩
    by_cases h1 : u ∈ ω 1
    · have h2 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 2) h1
      have h3 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 3) h1
      simp [h1, h2, h3, hS]
    by_cases h2 : u ∈ ω 2
    · have h3 := s093_not_mem hω (by decide : (2 : Fin 4) ≠ 3) h2
      simp [h1, h2, h3, hS]
    by_cases h3 : u ∈ ω 3
    · simp [h1, h2, h3, hS]
    by_cases h0 : u ∈ ω 0
    · simp [h0, h1, h2, h3, hS]
    · simp [h0, h1, h2, h3, hS]
  simp_rw [hpt]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, s093_sum_ite_card, s093_sum_ite_card, s093_sum_ite_card,
    s093_sum_ite_card, mul_one, mul_one, mul_one, mul_one, c1, c2, c3]
  have hc : (s062U ω)ᶜ.card = n - (k + r + q + t) := by
    rw [card_compl, Fintype.card_fin, s159_card_S hω]
  rw [hc]
  simp only [a1, a2, a3, mul_pow, ← pow_mul]
  have : (1 / 2 : ℝ) ^ (2 * r * q + t * q) = (1 / 2 : ℝ) ^ (q * r) * (1 / 2 : ℝ) ^ (r * q) *
      (1 / 2 : ℝ) ^ (q * t) := by rw [← pow_add, ← pow_add]; ring_nf
  rw [this]; ring

end Cprob

end Modal.Random
