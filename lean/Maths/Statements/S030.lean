import Maths.Statements.S045

/-!
# S30 (monograph Proposition 6.3, `prop:215-expectation`) and S29(1) (Lemma 6.2(1))

Monograph chapter 6, section "Frame 215: the template"; statement files `029`, `030`.

**Statement (book).** Let `Y_n` be the number of suitable independent sets of `𝒢_n`. For every
`p`, `Pr(𝒢_n has a 215-partition) ≤ Pr(Y_n ≥ 1) ≤ E Y_n`, and
`E Y_n = ∑_{k,c ≥ 1} C(n,k) C(n-k,c) q^{k²+ck} (1-q^k)^{n-k-c} (1-q^c)^n
  · ∑_{j ≥ 1} C(n-k-c,j) q^{cj} (1-q^c)^{n-k-c-j} (1-q^j)^{n-c}`.

## What is verified

* `s030_Suitable E S`: the book's definition of a suitable set, word for word: `S` non-empty and
  independent, and with `C = Z(S) \ S` (`s030_C`) and `P` the set of the points outside `S ∪ C`
  that receive no arrow from `C` (`s030_P`): (a) `C ≠ ∅`, (b) every point sends an arrow into
  `C`, (c) every point outside `C` sends an arrow into `P`.
* **Lemma 29(1)** (`s030_lemma29_1`): for a surjective p-morphism `f` of a configuration onto
  frame 215 (`s017codeFrame 3 215`), the cluster `P₃ = f⁻¹(y₃)` is suitable, its `C` is
  `P₂ = f⁻¹(y₂)`, and `P₁ = f⁻¹(y₁) ⊆ P`. So `MapsOnto → ∃ S, Suitable` (`s030_exists_suitable`).
* **Proposition 30, first claim** (`S030_markov`), for `0 ≤ p ≤ 1`:
  `prob (𝒢_n ↠ 215) ≤ prob (1 ≤ Y_n) ≤ E Y_n`, where `s030_Y E` is the number of suitable sets
  of `E` and `s030_EY p n = ∑_E weight p E · Y_n(E)` is its expectation.
* **Proposition 30, the formula** (`S030_formula`), for every real `p` and every `n`, exactly as
  in the book with `q = 1 - p`; the sums run over `1 ≤ k, c, j ≤ n` (larger values give zero
  binomial coefficients). The subtractions in the exponents are those of `ℕ` (truncated); where
  one is truncated the term has a zero binomial coefficient.
* `S030_bound`: the two together, `prob (𝒢_n ↠ 215) ≤` the formula.

## Proof and differences from the book

The book's proof of the formula goes through the conditions one at a time. Here the formula is
obtained from the formalisation of Theorem 45: for `S ≠ ∅`, `S` is suitable iff `Good S C P`
holds for some disjoint `C`, `P` (then `C = s030_C`, `P = s030_P`: `s030_good_CP`,
`s030_good_of_suitable`, `s030_suitable_of_good`), so `Y_n = ∑_{k,c,j ≥ 1} W_{k,c,j}`
(`s030_Y_eq`) with `W` the count `Wc` of S45, and `E W_{k,c,j}` is `ex_W` (from `pr_good`, the
independence over the points). The book's term is the regrouping `s030_term` of `piG`.

## Not verified

The two tables of values of `E Y_n` at `p = 1/2`, the simulation, and the heuristic remark on the
growth of `E Y_n` (these are numerics and a heuristic, not part of the statement).

No error was found. One point worth knowing: the book's sum has `j ≥ 1` although the definition
of a suitable set does not ask that `P ≠ ∅`; this is right, since (c) for a point of `S` forces
`P ≠ ∅` (used in `s030_ind_eq`).
-/

namespace Modal.S030

open Modal.Random Modal.S045 Finset

variable {n : ℕ}

/-! ## Suitable sets -/

/-- `Z(S)`: the points that send no arrow into `S`. -/
def s030_Z (E : Config n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ S, E u v = false

/-- `C = Z(S) \ S`. -/
def s030_C (E : Config n) (S : Finset (Fin n)) : Finset (Fin n) := s030_Z E S \ S

/-- `P`: the points outside `S ∪ C` that receive no arrow from `C`. -/
def s030_P (E : Config n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => v ∉ S ∧ v ∉ s030_C E S ∧ ∀ w ∈ s030_C E S, E w v = false

/-- `S` is a suitable independent set of the frame of `E` (the definition before Lemma 29):
non-empty, independent, (a) `C ≠ ∅`, (b) every point sends an arrow into `C`, (c) every point
outside `C` sends an arrow into `P`. -/
def s030_Suitable (E : Config n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ u ∈ S, ∀ v ∈ S, E u v = false) ∧ (s030_C E S).Nonempty ∧
    (∀ u, ∃ v ∈ s030_C E S, E u v = true) ∧
    (∀ u, u ∉ s030_C E S → ∃ v ∈ s030_P E S, E u v = true)

open Classical in
/-- `Y_n`: the number of suitable independent sets. -/
noncomputable def s030_Y (E : Config n) : ℕ := (univ.filter (s030_Suitable E)).card

/-- `E Y_n`. -/
noncomputable def s030_EY (p : ℝ) (n : ℕ) : ℝ := ∑ E : Config n, weight p E * (s030_Y E : ℝ)

lemma s030_mem_C {E : Config n} {S : Finset (Fin n)} {u : Fin n} :
    u ∈ s030_C E S ↔ u ∉ S ∧ ∀ v ∈ S, E u v = false := by
  simp only [s030_C, s030_Z, mem_sdiff, mem_filter, mem_univ, true_and]
  tauto

lemma s030_mem_P {E : Config n} {S : Finset (Fin n)} {v : Fin n} :
    v ∈ s030_P E S ↔ v ∉ S ∧ v ∉ s030_C E S ∧ ∀ w ∈ s030_C E S, E w v = false := by
  simp only [s030_P, mem_filter, mem_univ, true_and]

lemma s030_disjoint (E : Config n) (S : Finset (Fin n)) :
    Disjoint S (s030_C E S) ∧ Disjoint S (s030_P E S) ∧ Disjoint (s030_C E S) (s030_P E S) :=
  ⟨Finset.disjoint_right.2 fun _ hu => (s030_mem_C.1 hu).1,
    Finset.disjoint_right.2 fun _ hu => (s030_mem_P.1 hu).1,
    Finset.disjoint_right.2 fun _ hu => (s030_mem_P.1 hu).2.1⟩

/-! ## Lemma 29(1) -/

lemma s030_opt (o : Option (Fin 3)) : o = none ∨ o = some 0 ∨ o = some 1 ∨ o = some 2 := by
  revert o; decide

/-- **Lemma 29(1).** If `(A, P₁, P₂, P₃)` is a 215-partition (the fibres of a surjective
p-morphism `f` onto frame 215), then `P₃` is a suitable independent set, with `C = P₂` and
`P₁ ⊆ P`. -/
theorem s030_lemma29_1 {E : Config n} {f : Fin n → Option (Fin 3)} (hf : Function.Surjective f)
    (hm : IsPMorphism (rel E) frame215 f) :
    s030_Suitable E (univ.filter fun v => f v = some 2) ∧
      s030_C E (univ.filter fun v => f v = some 2) = univ.filter (fun v => f v = some 1) ∧
      univ.filter (fun v => f v = some 0) ⊆ s030_P E (univ.filter fun v => f v = some 2) := by
  have forth : ∀ u v a b, f u = a → f v = b → ¬ frame215 a b → E u v = false := by
    intro u v a b ha hb hab
    refine Bool.eq_false_iff.2 fun ht => hab ?_
    rw [← ha, ← hb]; exact hm.forth u v ht
  have back : ∀ u b, frame215 (f u) b → ∃ v, f v = b ∧ E u v = true := by
    intro u b h
    obtain ⟨v, hv, hfv⟩ := hm.back u b h
    exact ⟨v, hfv, hv⟩
  have hC : s030_C E (univ.filter fun v => f v = some 2) = univ.filter (fun v => f v = some 1) := by
    ext u
    simp only [s030_mem_C, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h2, hno⟩
      rcases s030_opt (f u) with h | h | h | h
      · obtain ⟨v, hv, hE⟩ := back u (some 2) (by rw [h]; decide)
        rw [hno v hv] at hE; exact absurd hE (by simp)
      · obtain ⟨v, hv, hE⟩ := back u (some 2) (by rw [h]; decide)
        rw [hno v hv] at hE; exact absurd hE (by simp)
      · exact h
      · exact absurd h h2
    · intro h
      exact ⟨by rw [h]; decide, fun v hv => forth u v _ _ h hv (by decide)⟩
  have hP : univ.filter (fun v => f v = some 0) ⊆
      s030_P E (univ.filter fun v => f v = some 2) := by
    intro v hv
    have hv0 : f v = some 0 := (mem_filter.1 hv).2
    rw [s030_mem_P, hC]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [hv0]; decide, by rw [hv0]; decide,
      fun w hw => forth w v _ _ hw hv0 (by decide)⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hC, hP⟩
  · obtain ⟨v, hv⟩ := hf (some 2)
    exact ⟨v, by simp [hv]⟩
  · intro u hu v hv
    exact forth u v _ _ (mem_filter.1 hu).2 (mem_filter.1 hv).2 (by decide)
  · rw [hC]
    obtain ⟨v, hv⟩ := hf (some 1)
    exact ⟨v, by simp [hv]⟩
  · intro u
    rw [hC]
    obtain ⟨v, hv, hE⟩ := back u (some 1) (by rcases s030_opt (f u) with h | h | h | h <;>
      rw [h] <;> decide)
    exact ⟨v, by simp [hv], hE⟩
  · intro u hu
    rw [hC] at hu
    have hu1 : f u ≠ some 1 := fun h => hu (by simp [h])
    obtain ⟨v, hv, hE⟩ := back u (some 0) (by
      rcases s030_opt (f u) with h | h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · exact absurd h hu1
      · rw [h]; decide)
    exact ⟨v, hP (by simp [hv]), hE⟩

/-- A configuration with a 215-partition has a suitable independent set. -/
theorem s030_exists_suitable {E : Config n} (h : MapsOnto (rel E) frame215) :
    ∃ S, s030_Suitable E S := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨_, (s030_lemma29_1 hf hm).1⟩

/-! ## Suitable sets and the good triples of S45 -/

/-- The configuration of a state of the `n²` arrows. -/
def s030_cur (x : Fin n × Fin n → Bool) : Config n := fun u v => x (u, v)

variable {S C P : Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- In a good triple, `C` and `P` are the sets of the definition of a suitable set. -/
lemma s030_good_CP (hg : Good S C P x) (hSC : Disjoint S C) (hSP : Disjoint S P)
    (hCP : Disjoint C P) : C = s030_C (s030_cur x) S ∧ P = s030_P (s030_cur x) S := by
  have hC : C = s030_C (s030_cur x) S := by
    ext u; rw [mem_C_iff hg hSC, s030_mem_C]; rfl
  subst hC
  refine ⟨rfl, ?_⟩
  ext u; rw [mem_P_iff hg hSP hCP, s030_mem_P]; rfl

lemma s030_good_of_suitable (h : s030_Suitable (s030_cur x) S) :
    Good S (s030_C (s030_cur x) S) (s030_P (s030_cur x) S) x := by
  obtain ⟨-, hind, -, hb, hc⟩ := h
  refine ⟨hind, ?_, ?_, hb, ?_, hc⟩
  · intro u hu v hv
    rcases mem_union.1 hv with h | h
    · exact (s030_mem_C.1 hu).2 v h
    · exact (s030_mem_P.1 h).2.2 u hu
  · intro u hS hC
    refine by_contra fun hcon => hC (s030_mem_C.2 ⟨hS, fun v hv => ?_⟩)
    exact Bool.eq_false_iff.2 fun ht => hcon ⟨v, hv, ht⟩
  · intro u hS hC hP
    refine by_contra fun hcon => hP (s030_mem_P.2 ⟨hS, hC, fun w hw => ?_⟩)
    exact Bool.eq_false_iff.2 fun ht => hcon ⟨w, hw, ht⟩

lemma s030_suitable_of_good (hg : Good S C P x) (hS : S.Nonempty) (hSC : Disjoint S C)
    (hSP : Disjoint S P) (hCP : Disjoint C P) : s030_Suitable (s030_cur x) S := by
  obtain ⟨hC, hP⟩ := s030_good_CP hg hSC hSP hCP
  subst hC; subst hP
  refine ⟨hS, hg.1, ?_, hg.2.2.2.1, hg.2.2.2.2.2⟩
  obtain ⟨u, -⟩ := hS
  obtain ⟨v, hv, -⟩ := hg.2.2.2.1 u
  exact ⟨v, hv⟩

open Classical in
/-- The indicator of "`S` is suitable" is the number of good triples `(S, C, P)` with non-empty
`C` and `P`. -/
lemma s030_ind_eq (hS : S.Nonempty) (x : Fin n × Fin n → Bool) :
    (if s030_Suitable (s030_cur x) S then (1 : ℝ) else 0) =
      ∑ c ∈ Icc 1 n, ∑ j ∈ Icc 1 n, NS c j S x := by
  classical
  by_cases h : s030_Suitable (s030_cur x) S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hg := s030_good_of_suitable h
    obtain ⟨hSC, hSP, hCP⟩ := s030_disjoint (s030_cur x) S
    have hzero : ∀ c j, (c ≠ (s030_C (s030_cur x) S).card ∨ j ≠ (s030_P (s030_cur x) S).card) →
        NS c j S x = 0 := by
      intro c j hne
      unfold NS
      refine Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun P hP => ?_
      obtain ⟨hSC', hCc⟩ := mem_range_C hC
      obtain ⟨hSP', hCP', hPj⟩ := mem_range_P hP
      simp only [ind]
      split_ifs with hg'
      · obtain ⟨h1, h2⟩ := s030_good_CP hg' hSC' hSP' hCP'
        subst h1; subst h2
        rcases hne with h1 | h1
        · exact absurd hCc.symm h1
        · exact absurd hPj.symm h1
      · rfl
    have hn : ∀ T : Finset (Fin n), T.card ≤ n := fun T => by
      simpa using Finset.card_le_univ T
    have hc0 : (s030_C (s030_cur x) S).card ∈ Icc 1 n :=
      mem_Icc.2 ⟨Finset.card_pos.2 h.2.2.1, hn _⟩
    have hP0 : (s030_P (s030_cur x) S).Nonempty := by
      obtain ⟨u, hu⟩ := hS
      obtain ⟨v, hv, -⟩ := h.2.2.2.2 u (Finset.disjoint_left.1 hSC hu)
      exact ⟨v, hv⟩
    have hj0 : (s030_P (s030_cur x) S).card ∈ Icc 1 n :=
      mem_Icc.2 ⟨Finset.card_pos.2 hP0, hn _⟩
    rw [Finset.sum_eq_single_of_mem _ hc0
        (fun c _ hc => Finset.sum_eq_zero fun j _ => hzero c j (Or.inl hc)),
      Finset.sum_eq_single_of_mem _ hj0 (fun j _ hj => hzero _ j (Or.inr hj))]
    apply le_antisymm
    · have hCm : s030_C (s030_cur x) S ∈
          powersetCard (s030_C (s030_cur x) S).card (univ \ S) :=
        mem_powersetCard.2 ⟨fun u hu =>
          mem_sdiff.2 ⟨mem_univ _, Finset.disjoint_right.1 hSC hu⟩, rfl⟩
      have hPm : s030_P (s030_cur x) S ∈ powersetCard (s030_P (s030_cur x) S).card
          (univ \ (S ∪ s030_C (s030_cur x) S)) :=
        mem_powersetCard.2 ⟨fun u hu => mem_sdiff.2 ⟨mem_univ _, fun hu' => by
          rcases mem_union.1 hu' with h' | h'
          · exact Finset.disjoint_right.1 hSP hu h'
          · exact Finset.disjoint_right.1 hCP hu h'⟩, rfl⟩
      calc (1 : ℝ) = ind (Good S (s030_C (s030_cur x) S) (s030_P (s030_cur x) S)) x := by
            simp [ind, hg]
        _ ≤ ∑ P ∈ powersetCard (s030_P (s030_cur x) S).card
              (univ \ (S ∪ s030_C (s030_cur x) S)), ind (Good S (s030_C (s030_cur x) S) P) x :=
            Finset.single_le_sum (f := fun P => ind (Good S (s030_C (s030_cur x) S) P) x)
              (fun P _ => ind_nonneg _ _) hPm
        _ ≤ NS _ _ S x :=
            Finset.single_le_sum (f := fun C => ∑ P ∈ powersetCard (s030_P (s030_cur x) S).card
              (univ \ (S ∪ C)), ind (Good S C P) x)
              (fun C _ => Finset.sum_nonneg fun _ _ => ind_nonneg _ _) hCm
    · exact (NS_le _ _ S x).trans (ind_le_one _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    symm
    unfold NS
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun P hP => ?_
    simp only [ind]
    exact ite_eq_right_of_eq_false _ _ (eq_false fun hg' =>
      h (s030_suitable_of_good hg' hS (mem_range_C hC).1 (mem_range_P hP).1
        (mem_range_P hP).2.1))

lemma s030_range (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext k; simp only [mem_range, mem_insert, mem_Icc]; omega

/-- `Y_n = ∑_{k, c, j ≥ 1} W_{k,c,j}`. -/
theorem s030_Y_eq (x : Fin n × Fin n → Bool) :
    (s030_Y (s030_cur x) : ℝ) = ∑ k ∈ Icc 1 n, ∑ c ∈ Icc 1 n, ∑ j ∈ Icc 1 n, Wc k c j x := by
  classical
  unfold s030_Y
  rw [Finset.natCast_card_filter, ← Finset.powerset_univ, Finset.sum_powerset,
    Finset.card_univ, Fintype.card_fin, s030_range,
    Finset.sum_insert (by simp)]
  have h0 : ∑ S ∈ powersetCard 0 (univ : Finset (Fin n)),
      (if s030_Suitable (s030_cur x) S then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have : S = ∅ := Finset.card_eq_zero.1 (mem_powersetCard.1 hS).2
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨hne, -⟩
    rw [this] at hne; exact Finset.not_nonempty_empty hne
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  rw [Finset.sum_congr rfl fun S hS => s030_ind_eq
    (Finset.card_pos.1 (by rw [(mem_powersetCard.1 hS).2]; exact hk1)) x]
  unfold Wc
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-! ## The expectation -/

lemma s030_sum_weight (p : ℝ) (g : Config n → ℝ) :
    ∑ E : Config n, weight p E * g E = ex p (fun x => g (s030_cur x)) := by
  unfold ex
  refine Fintype.sum_equiv (Equiv.curry (Fin n) (Fin n) Bool).symm _ _ fun E => ?_
  have hw : weight p E = wt p ((Equiv.curry (Fin n) (Fin n) Bool).symm E) := by
    unfold weight rowW wt
    rw [← Fintype.prod_prod_type']
    rfl
  rw [hw]
  rfl

/-- The book's term is `E W_{k,c,j}`, regrouped. -/
lemma s030_term (q : ℝ) (n k c j : ℕ) :
    (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * piG q n k c j =
      (n.choose k * (n - k).choose c * q ^ (k ^ 2 + c * k) * (1 - q ^ k) ^ (n - k - c) *
          (1 - q ^ c) ^ n) *
        ((n - k - c).choose j * q ^ (c * j) * (1 - q ^ c) ^ (n - k - c - j) *
          (1 - q ^ j) ^ (n - c)) := by
  by_cases h : k + c + j ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : c + j + m - c = j + m := by omega
    have e2 : k + c + j + m - k = c + j + m := by omega
    have e3 : k + c + j + m - c = k + j + m := by omega
    have e4 : k + c + j + m - (k + c + j) = m := by omega
    have e5 : j + m - j = m := by omega
    unfold piG reqVal
    simp only [e2, e3, e4, e1, e5, mul_pow]
    ring
  · have hz : n.choose k * (n - k).choose c * (n - k - c).choose j = 0 := by
      by_cases h1 : n < k
      · rw [Nat.choose_eq_zero_of_lt h1]; simp
      · by_cases h2 : n - k < c
        · rw [Nat.choose_eq_zero_of_lt h2]; simp
        · rw [Nat.choose_eq_zero_of_lt (show n - k - c < j by omega)]; simp
    have hz' : (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) = 0 := by
      exact_mod_cast hz
    linear_combination (piG q n k c j - q ^ (k ^ 2 + c * k) * (1 - q ^ k) ^ (n - k - c) *
      (1 - q ^ c) ^ n * (q ^ (c * j) * (1 - q ^ c) ^ (n - k - c - j) * (1 - q ^ j) ^ (n - c))) * hz'

/-- **Proposition 30, the formula**, for every `p` (with `q = 1 - p`):
`E Y_n = ∑_{k,c ≥ 1} C(n,k) C(n-k,c) q^{k²+ck} (1-q^k)^{n-k-c} (1-q^c)^n
  · ∑_{j ≥ 1} C(n-k-c,j) q^{cj} (1-q^c)^{n-k-c-j} (1-q^j)^{n-c}`. -/
theorem S030_formula (p : ℝ) (n : ℕ) :
    s030_EY p n = ∑ k ∈ Icc 1 n, ∑ c ∈ Icc 1 n,
      (n.choose k * (n - k).choose c * (1 - p) ^ (k ^ 2 + c * k) *
          (1 - (1 - p) ^ k) ^ (n - k - c) * (1 - (1 - p) ^ c) ^ n) *
        ∑ j ∈ Icc 1 n, ((n - k - c).choose j * (1 - p) ^ (c * j) *
          (1 - (1 - p) ^ c) ^ (n - k - c - j) * (1 - (1 - p) ^ j) ^ (n - c)) := by
  unfold s030_EY
  rw [s030_sum_weight]
  simp_rw [s030_Y_eq]
  rw [ex_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ex_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ex_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ex_W, s030_term]

/-- **Proposition 30, first claim**: `Pr(215-partition) ≤ Pr(Y_n ≥ 1) ≤ E Y_n`. -/
theorem S030_markov {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) frame215) ≤
        prob p (fun E : Config n => 1 ≤ s030_Y E) ∧
      prob p (fun E : Config n => 1 ≤ s030_Y E) ≤ s030_EY p n := by
  classical
  constructor
  · refine prob_mono hp hp1 fun E h => ?_
    obtain ⟨S, hS⟩ := s030_exists_suitable h
    exact Finset.card_pos.2 ⟨S, by simp [hS]⟩
  · unfold prob s030_EY
    refine Finset.sum_le_sum fun E _ => ?_
    split_ifs with h
    · exact le_mul_of_one_le_right (weight_nonneg hp hp1 E) (by exact_mod_cast h)
    · exact mul_nonneg (weight_nonneg hp hp1 E) (Nat.cast_nonneg _)

/-- **Proposition 30**, the two claims together: the probability of a 215-partition is at most
the sum of the formula. -/
theorem S030_bound {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) frame215) ≤ ∑ k ∈ Icc 1 n, ∑ c ∈ Icc 1 n,
      (n.choose k * (n - k).choose c * (1 - p) ^ (k ^ 2 + c * k) *
          (1 - (1 - p) ^ k) ^ (n - k - c) * (1 - (1 - p) ^ c) ^ n) *
        ∑ j ∈ Icc 1 n, ((n - k - c).choose j * (1 - p) ^ (c * j) *
          (1 - (1 - p) ^ c) ^ (n - k - c - j) * (1 - (1 - p) ^ j) ^ (n - c)) := by
  rw [← S030_formula]
  exact (S030_markov hp hp1 n).1.trans (S030_markov hp hp1 n).2

end Modal.S030
