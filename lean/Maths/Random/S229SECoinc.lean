import Maths.Random.S229SEFixed

/-!
# S229SE: the coincidences of case (iii) of the book's Lemma 3 (Theorem 14.29)

Proves `s229se_Piece3C` of `S229SEPlan.lean` (`s229se_piece3C`): along `n = n*_k`,
`m₀ = ⌊log₂ n⌋`, the ordered pairs of triples with `D' ≠ D`, `|D ∩ D'| ≤ i₀` that are not
generic contribute at most `δ_k = 2^{14} k⁴ (2/e)^k` to `E[Y₀²]` for `k ≥ 32`, so
`≤ δ_k E[Y₀]² + δ_k` with `δ_k → 0`. With `s229se_case1Set` (`S229SEFixed.lean`) this gives
`s229se_stageE_of_two : s229se_Piece2 → s229se_Piece3Ratio → s229s_StageE`.

## Proof (a direct bound, not the book's comparison with the generic pairs)

The book bounds a coincident pair by the generic bound `(1+o(1)) 2^{i²} P(ℰ_t) P(ℰ_{t'})` times a
ratio `O(k 2^i/n)`; that would need the likelihood-ratio computation of the generic pairs
(`s229se_Piece3Ratio`, open). Instead the coincidences are bounded absolutely, which works because
they are a share `O(k/n) = O(2^{-k})` of the pairs while a crude bound loses only `(1.47)^k`:

* **One pair** (`s229sc_pp_le`, any two admissible triples): condition on the arrows into
  `D ∪ D'` (`s229se_pr_cond`). Keep of the patterns only the reduced conditions `Pat`: no arrow
  inside `D`, none inside `D'`, none from `r, y` into `D ∖ D'`, none from `r', y'` into
  `D' ∖ D` (`2k² - i² + 4(k-i)` arrows for every pair, `s229sc_card_FR`). Weaken (C3), (C4) to
  `H₁ = E ∖ (D' ∪ {r', y'})` and `H₂ = E' ∖ (D ∪ E)` (`s229sc_Lite`, probability at most
  `2 · 4^{-|H ∖ {r,y}|}`, `s229sc_pr_Lite`), and drop (W). Every ordinary point (outside
  `D ∪ D' ∪ {r,y,r',y'}`) of `E ∪ E'` lies in `H₁ ∖ {r,y}` or `H₂ ∖ {r',y'}` (`s229sc_N_le`), so
  `P(ℰ_t ∧ ℰ_{t'}) ≤ 4 E[1_{Pat} 4^{-N}]` with `N` the number of ordinary points in `E ∪ E'`.
* **The product** (`s229sc_ex_prod`, `s229sc_ex_eq`): the rows of the ordinary points are
  independent of `Pat` and of each other, so `E[1_{Pat} 4^{-N}] = 2^{-|FR|} (1 - 3p/4)^{|G|}` with
  `p = P(v ∈ E ∪ E') = 2^{-k}(2 - 2^{-(k-i)}) ≥ 2^{-k}(2 - 1/k²)` (`s229sc_pr_A`,
  `s229sc_p_bounds`) and `|G| ≥ n - 2k - 4`. Hence (`s229sc_pp_num`)
  `P(ℰ_t ∧ ℰ_{t'}) ≤ 4 · 2^{-2k²-4k} · 2^{i²} 16^i · c₀^{n-2k-4}`, `c₀ = 1 - (3/4)2^{-k}(2 - 1/k²)`.
* **The count** (`s229sc_fixed`): for fixed `D, D'` at most `4(k+1)n³` tuples `(r,y,r',y')` are
  not generic (`s229sc_count_nonGen`: one of `r, y ∈ D'`, `r', y' ∈ D`, or a shared special
  point); the sum over `D'` of `2^{i²} 16^i` is at most `(1 + 32/k) C(n,k)` for `k ≥ 32`
  (`s229sc_inner_le`, from `s229se_term_le` of `S229SECount.lean`).
* **Along `n*_k`** (`s229sc_B_le`): `C(n,k) 2^{-k²} ≤ (2e)^k`, `n³ 2^{-4k} = 8k³ 2^{-k}`,
  `c₀^{n-2k-4} ≤ e^{3-3k}`, so the total is at most `512 e³ k⁴ (2/e)^k ≤ 2^{14} k⁴ (2/e)^k`.

## Deviation from the book and a remark

The book's argument for the coincidences ("ratio `4k 2^{i₀}/n`", "ratio `C 2^i/n`") rests on the
generic likelihood-ratio computation; this file does not use it and needs no part of case (iii)
generic. The bound `δ_k = O(k⁴ (2/e)^k)` is absolute (not relative to `E[Y₀]²`).

## Not formalised

Nothing of `s229se_Piece3C` is left out. Stage E itself still needs `s229se_Piece2` and
`s229se_Piece3Ratio`.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

variable {n : ℕ}

/-! ## The reduced pattern and the weight -/

/-- The prescribed absent arrows kept from the patterns: none inside `D`, none inside `D'`,
none from `r, y` into `D \ D'`, none from `r', y'` into `D' \ D`. -/
def s229sc_FR (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Finset (Fin n × Fin n) :=
  (D ×ˢ D ∪ D' ×ˢ D') ∪
    (({r, y} : Finset (Fin n)) ×ˢ (D \ D') ∪ ({r', y'} : Finset (Fin n)) ×ˢ (D' \ D))

/-- The reduced pattern condition. -/
def s229sc_Pat (D D' : Finset (Fin n)) (r y r' y' : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ s229sc_FR D D' r y r' y', x i = false

/-- `v ∈ E ∪ E'`, read off the row of `v`. -/
def s229sc_A (D D' : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ d ∈ D, x (v, d) = false) ∨ ∀ d ∈ D', x (v, d) = false

/-- The ordinary points: outside `D ∪ D' ∪ {r, y, r', y'}`. -/
def s229sc_Gs (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Finset (Fin n) :=
  univ \ (D ∪ D' ∪ {r, y, r', y'})

open Classical in
/-- The number of ordinary points in `E ∪ E'`. -/
noncomputable def s229sc_N (D D' : Finset (Fin n)) (r y r' y' : Fin n)
    (x : Fin n × Fin n → Bool) : ℕ :=
  ((s229sc_Gs D D' r y r' y').filter fun v => s229sc_A D D' v x).card

/-- The weakened conditions (C3), (C4) of a triple on a set `a`: for `v ∈ a \ {r, y}`, `y ↛ v`,
and `r ↛ v` or `v` misses `a`. -/
def s229sc_Lite (a : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ a \ {r, y}, s229sf_H a {r} y v x

/-! ## The probability of the weakened conditions -/

lemma s229sc_dep_Lite (a : Finset (Fin n)) (r y : Fin n) :
    Modal.Random.DependsOn (s229sc_Lite a r y) {i | i.2 ∈ a} := by
  refine (DependsOn.forall_finset (a \ {r, y}) (fun v => s229sf_H a {r} y v)
    (fun v => ↑(s229sf_K a {r} y v)) fun v _ => s229sf_dep_H a {r} y v).mono ?_
  intro i hi
  simp only [Set.mem_iUnion, Finset.mem_coe] at hi
  obtain ⟨v, hv, hi⟩ := hi
  have hva := (Finset.mem_sdiff.1 hv).1
  simp only [s229sf_K, Finset.mem_union, Finset.mem_singleton, Finset.mem_product] at hi
  show i.2 ∈ a
  rcases hi with h | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]; exact hva
  · rw [h]; exact hva
  · exact h

lemma s229sc_one_add_pow (m : ℕ) : (1 + (1 / 2 : ℝ) ^ m) ^ m ≤ 2 := by
  have hme : (m : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
    have h2 : (2 * m : ℝ) ≤ 2 ^ m := by exact_mod_cast s229sf_two_mul_le m
    have : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m)
    linarith
  have h1 : 1 + (1 / 2 : ℝ) ^ m ≤ Real.exp ((1 / 2 : ℝ) ^ m) := by
    have := Real.add_one_le_exp ((1 / 2 : ℝ) ^ m); linarith
  calc (1 + (1 / 2 : ℝ) ^ m) ^ m ≤ Real.exp ((1 / 2 : ℝ) ^ m) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp (m * (1 / 2 : ℝ) ^ m) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hme
    _ ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        have hp := Real.exp_pos (1 / 2)
        nlinarith

/-- `P(Lite(a)) ≤ 2 · 4^{-|a \ {r,y}|}`. -/
lemma s229sc_pr_Lite (a : Finset (Fin n)) {r y : Fin n} (hry : r ≠ y) :
    pr (1 / 2) (s229sc_Lite a r y) ≤ 2 * (1 / 4 : ℝ) ^ (a \ {r, y}).card := by
  have e := s229sf_pr_prod (a := a) (R := {r}) (V := a \ {r, y}) (y := y)
    (F := ∅) (T := ∅) (Finset.notMem_singleton.2 hry.symm)
    (fun v hv h => by
      rw [Finset.mem_singleton] at h
      simp [h] at hv)
    (by simp) (Finset.disjoint_empty_left _) (by simp)
  have e2 : pr (1 / 2) (s229sc_Lite a r y) = pr (1 / 2) (fun x =>
      ((∀ i ∈ (∅ : Finset (Fin n × Fin n)), x i = false) ∧
        (∀ i ∈ (∅ : Finset (Fin n × Fin n)), x i = true)) ∧
      ∀ v ∈ a \ {r, y}, s229sf_H a {r} y v x) :=
    pr_congr fun x => by simp [s229sc_Lite]
  rw [e2, e, Finset.card_singleton, s229sf_h1]
  simp only [Finset.card_empty, add_zero, pow_zero, one_mul]
  set j := (a \ {r, y}).card
  have hj : j ≤ a.card := Finset.card_le_card Finset.sdiff_subset
  have h0 : (1 : ℝ) ≤ 1 + (1 / 2) ^ a.card := by
    have : (0 : ℝ) ≤ (1 / 2) ^ a.card := by positivity
    linarith
  have h1 : (1 + (1 / 2 : ℝ) ^ a.card) ^ j ≤ 2 :=
    (pow_le_pow_right₀ h0 hj).trans (s229sc_one_add_pow a.card)
  rw [div_eq_mul_one_div, mul_pow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## One pair: conditioning on the arrows into `D ∪ D'` -/

section pair

variable {D D' : Finset (Fin n)} {r y r' y' : Fin n} {x : Fin n × Fin n → Bool}

/-- (C3), (C4) give the weakened conditions on any `a ⊆ E`. -/
lemma s229sc_Lite_of {a : Finset (Fin n)} (hC : s229s_C14 D r y x) (ha : a ⊆ s229s_ED D x) :
    s229sc_Lite a r y x := by
  intro v hv
  have hva := (Finset.mem_sdiff.1 hv).1
  have hvr : v ≠ r := fun h => (Finset.mem_sdiff.1 hv).2 (by simp [h])
  have hvy : v ≠ y := fun h => (Finset.mem_sdiff.1 hv).2 (by simp [h])
  have hvE := ha hva
  obtain ⟨-, -, -, -, -, ⟨-, -, hyE⟩, h4⟩ := hC
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Finset.mem_singleton] at hi; rw [hi]; exact hyE v hvE
  · by_cases hrv : x (r, v) = true
    · right
      intro i hi
      obtain ⟨u, w⟩ := i
      simp only [Finset.mem_product, Finset.mem_singleton] at hi
      rw [hi.1]; exact h4 v hvE hvr hvy hrv w (ha hi.2)
    · left
      intro i hi
      obtain ⟨u, w⟩ := i
      simp only [Finset.mem_product, Finset.mem_singleton] at hi
      rw [hi.1, hi.2]; simpa using hrv

/-- The first weakened set `H₁ = E \ (D' ∪ {r', y'})`. -/
noncomputable def s229sc_H1 (D D' : Finset (Fin n)) (r' y' : Fin n) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) := s229s_ED D x \ (D' ∪ {r', y'})

/-- The second weakened set `H₂ = E' \ (D ∪ E)`. -/
noncomputable def s229sc_H2 (D D' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) := s229s_ED D' x \ (D ∪ s229s_ED D x)

/-- The ordinary points in `E ∪ E'` lie in `H₁ \ {r, y}` or in `H₂ \ {r', y'}`. -/
lemma s229sc_N_le (x : Fin n × Fin n → Bool) :
    s229sc_N D D' r y r' y' x ≤
      (s229sc_H1 D D' r' y' x \ {r, y}).card + (s229sc_H2 D D' x \ {r', y'}).card := by
  classical
  unfold s229sc_N
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro v hv
  rw [Finset.mem_filter] at hv
  obtain ⟨hG, hA⟩ := hv
  simp only [s229sc_Gs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hG
  obtain ⟨⟨hD, hD'⟩, hvr, hvy, hvr', hvy'⟩ := hG
  by_cases h1 : ∀ d ∈ D, x (v, d) = false
  · refine Finset.mem_union_left _ ?_
    simp only [s229sc_H1, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, not_or, s229se_mem_ED]
    exact ⟨⟨⟨hD, h1⟩, hD', hvr', hvy'⟩, hvr, hvy⟩
  · have h2 : ∀ d ∈ D', x (v, d) = false := hA.resolve_left h1
    refine Finset.mem_union_right _ ?_
    simp only [s229sc_H2, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, not_or, s229se_mem_ED]
    exact ⟨⟨⟨hD', h2⟩, hD, fun h => h1 h.2⟩, hvr', hvy'⟩

lemma s229sc_H12_disj (x : Fin n × Fin n → Bool) :
    Disjoint (s229sc_H1 D D' r' y' x) (s229sc_H2 D D' x) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [s229sc_H1, s229sc_H2, Finset.mem_sdiff, Finset.mem_union, not_or] at h1 h2
  exact h2.2.2 h1.1

lemma s229sc_H1_out (x : Fin n × Fin n → Bool) {v : Fin n} (h : v ∈ s229sc_H1 D D' r' y' x) :
    v ∉ D ∪ D' := by
  simp only [s229sc_H1, Finset.mem_sdiff, Finset.mem_union, not_or] at h
  simp only [Finset.mem_union, not_or]
  exact ⟨s229se_ED_inter _ _ h.1, h.2.1⟩

lemma s229sc_H2_out (x : Fin n × Fin n → Bool) {v : Fin n} (h : v ∈ s229sc_H2 D D' x) :
    v ∉ D ∪ D' := by
  simp only [s229sc_H2, Finset.mem_sdiff, Finset.mem_union, not_or] at h
  simp only [Finset.mem_union, not_or]
  exact ⟨h.2.1, s229se_ED_inter _ _ h.1⟩

lemma s229sc_E_dep2 (D D' : Finset (Fin n)) :
    ∀ x z : Fin n × Fin n → Bool, (∀ i ∈ {i : Fin n × Fin n | i.2 ∈ D ∪ D'}, x i = z i) →
      s229s_ED D x = s229s_ED D z ∧ s229s_ED D' x = s229s_ED D' z := by
  intro x z h
  constructor
  · ext v
    rw [s229se_mem_ED, s229se_mem_ED]
    exact and_congr Iff.rfl (forall₂_congr fun d hd => by
      rw [h (v, d) (Finset.mem_union_left _ hd)])
  · ext v
    rw [s229se_mem_ED, s229se_mem_ED]
    exact and_congr Iff.rfl (forall₂_congr fun d hd => by
      rw [h (v, d) (Finset.mem_union_right _ hd)])

lemma s229sc_dep_Pat (D D' : Finset (Fin n)) (r y r' y' : Fin n) :
    Modal.Random.DependsOn (s229sc_Pat D D' r y r' y') {i | i.2 ∈ D ∪ D'} := by
  refine (Modal.S217.dep_allEq (s229sc_FR D D' r y r' y') false).mono ?_
  intro i hi
  obtain ⟨u, w⟩ := i
  simp only [s229sc_FR, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
    Finset.mem_sdiff] at hi
  show w ∈ D ∪ D'
  rcases hi with (h | h) | (h | h)
  · exact Finset.mem_union_left _ h.2
  · exact Finset.mem_union_right _ h.2
  · exact Finset.mem_union_left _ h.2.1
  · exact Finset.mem_union_right _ h.2.1

end pair

open Classical in
/-- **One pair**: `P(ℰ_t ∧ ℰ_{t'}) ≤ 4 E[1_{Pat} 4^{-N}]` for any two admissible triples. -/
theorem s229sc_pp_le {k m0 : ℕ} {t t' : s229se_T n} (ha : s229se_Adm t) (ha' : s229se_Adm t') :
    s229se_pp k m0 t t' ≤ 4 * ex (1 / 2) (fun x =>
      if s229sc_Pat t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 x then
        (1 / 4 : ℝ) ^ s229sc_N t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 x else 0) := by
  obtain ⟨D, r, y⟩ := t
  obtain ⟨D', r', y'⟩ := t'
  obtain ⟨hr, hy, hry⟩ := ha
  obtain ⟨hr', hy', hry'⟩ := ha'
  dsimp only at hr hy hry hr' hy' hry' ⊢
  have himp : ∀ x, s229se_Ev k m0 (D, r, y) x ∧ s229se_Ev k m0 (D', r', y') x →
      s229sc_Pat D D' r y r' y' x ∧
        (fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
          (s229sc_H1 D D' r' y' x, s229sc_H2 D D' x) x := by
    rintro x ⟨⟨hC, -⟩, ⟨hC', -⟩⟩
    refine ⟨fun i hi => ?_, s229sc_Lite_of hC Finset.sdiff_subset,
      s229sc_Lite_of hC' Finset.sdiff_subset⟩
    obtain ⟨u, w⟩ := i
    simp only [s229sc_FR, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with (h | h) | (⟨h | h, h2⟩ | ⟨h | h, h2⟩)
    · exact hC.2.2.2.1 u h.1 w h.2
    · exact hC'.2.2.2.1 u h.1 w h.2
    · rw [h]; exact (hC.2.2.2.2.1 w h2.1).1
    · rw [h]; exact (hC.2.2.2.2.1 w h2.1).2
    · rw [h]; exact (hC'.2.2.2.2.1 w h2.1).1
    · rw [h]; exact (hC'.2.2.2.2.1 w h2.1).2
  unfold s229se_pp
  refine (pr_mono (by norm_num) (by norm_num) himp).trans ?_
  have hF : ∀ x, Modal.Random.DependsOn
      ((fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
        (s229sc_H1 D D' r' y' x, s229sc_H2 D D' x)) {i : Fin n × Fin n | i.2 ∈ D ∪ D'}ᶜ := by
    intro x
    refine ((s229sc_dep_Lite _ r y).and (s229sc_dep_Lite _ r' y')).mono ?_
    intro i hi
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff] at hi ⊢
    rcases hi with h | h
    · exact s229sc_H1_out x h
    · exact s229sc_H2_out x h
  rw [s229se_pr_cond (s229sc_Pat D D' r y r' y') (fun x => (s229sc_H1 D D' r' y' x,
      s229sc_H2 D D' x)) (fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
    (s229sc_dep_Pat D D' r y r' y') (fun x z h => by
      obtain ⟨e1, e2⟩ := s229sc_E_dep2 D D' x z h
      simp only [s229sc_H1, s229sc_H2, e1, e2]) hF]
  rw [← s229se_ex_const_mul]
  refine s229se_ex_le fun x => ?_
  dsimp only
  split_ifs with hP
  · rw [one_mul, pr_and (s229sc_dep_Lite _ r y) (s229sc_dep_Lite _ r' y') (by
      rw [Set.disjoint_left]
      intro i h1 h2
      exact Finset.disjoint_left.1 (s229sc_H12_disj (r' := r') (y' := y') x) h1 h2)]
    have h1 := s229sc_pr_Lite (s229sc_H1 D D' r' y' x) hry
    have h2 := s229sc_pr_Lite (s229sc_H2 D D' x) hry'
    have hN := s229sc_N_le (D := D) (D' := D') (r := r) (y := y) (r' := r') (y' := y') x
    have hp1 : 0 ≤ pr (1 / 2) (s229sc_Lite (s229sc_H1 D D' r' y' x) r y) :=
      pr_nonneg (by norm_num) (by norm_num) _
    calc pr (1 / 2) (s229sc_Lite (s229sc_H1 D D' r' y' x) r y) *
          pr (1 / 2) (s229sc_Lite (s229sc_H2 D D' x) r' y')
        ≤ (2 * (1 / 4 : ℝ) ^ (s229sc_H1 D D' r' y' x \ {r, y}).card) *
          (2 * (1 / 4 : ℝ) ^ (s229sc_H2 D D' x \ {r', y'}).card) :=
          mul_le_mul h1 h2 (pr_nonneg (by norm_num) (by norm_num) _) (by positivity)
      _ = 4 * (1 / 4 : ℝ) ^ ((s229sc_H1 D D' r' y' x \ {r, y}).card +
          (s229sc_H2 D D' x \ {r', y'}).card) := by rw [pow_add]; ring
      _ ≤ 4 * (1 / 4 : ℝ) ^ s229sc_N D D' r y r' y' x :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
            (by norm_num)
  · rw [zero_mul, mul_zero]

/-! ## The expectation of `1_{Pat} 4^{-N}`: a product over the ordinary points -/

section product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s229sc_ex_ind (P : (ι → Bool) → Prop) [DecidablePred P] :
    ex (1 / 2) (fun x => if P x then (1 : ℝ) else 0) = pr (1 / 2) P := by
  unfold ex pr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

lemma s229sc_ex_sum' {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    ex (1 / 2) (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ex (1 / 2) (f i) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma s229sc_ex_cmul (c : ℝ) (f : (ι → Bool) → ℝ) :
    ex (1 / 2) (fun x => c * f x) = c * ex (1 / 2) f := by
  unfold ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The product formula over the subsets. -/
lemma s229sc_sum_powerset {κ : Type*} [DecidableEq κ] (G : Finset κ) (p : κ → ℝ) :
    ∑ S ∈ G.powerset, (1 / 4 : ℝ) ^ S.card * ∏ v ∈ G, (if v ∈ S then p v else 1 - p v) =
      ∏ v ∈ G, (1 - 3 / 4 * p v) := by
  have e : ∀ v ∈ G, 1 - 3 / 4 * p v = p v / 4 + (1 - p v) := fun v _ => by ring
  rw [Finset.prod_congr rfl e, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS',
    ← Finset.sdiff_eq_filter, Finset.prod_div_distrib, Finset.prod_const]
  rw [div_eq_mul_one_div (∏ v ∈ S, p v), one_div_pow]
  ring

open Classical in
/-- **`E[1_{Pat} 4^{-N}] = P(Pat) ∏_{v ∈ G} (1 - 3 P(A_v)/4)`** when `Pat` and the events `A_v`
read disjoint sets of coordinates. -/
theorem s229sc_ex_prod {κ : Type*} [DecidableEq κ] (Pat : (ι → Bool) → Prop) (KP : Set ι)
    (hP : Modal.Random.DependsOn Pat KP) (G : Finset κ) (A : κ → (ι → Bool) → Prop)
    (Ks : κ → Set ι) (hA : ∀ v ∈ G, Modal.Random.DependsOn (A v) (Ks v))
    (hdis : ∀ v ∈ G, Disjoint KP (Ks v))
    (hdis' : ∀ v ∈ G, ∀ v' ∈ G, v ≠ v' → Disjoint (Ks v) (Ks v')) :
    ex (1 / 2) (fun x => if Pat x then (1 / 4 : ℝ) ^ (G.filter fun v => A v x).card else 0) =
      pr (1 / 2) Pat * ∏ v ∈ G, (1 - 3 / 4 * pr (1 / 2) (A v)) := by
  -- the pointwise expansion over the subsets
  have hpt : ∀ x, (if Pat x then (1 / 4 : ℝ) ^ (G.filter fun v => A v x).card else 0) =
      ∑ S ∈ G.powerset, (1 / 4 : ℝ) ^ S.card *
        (if Pat x ∧ ∀ v ∈ G, (v ∈ S ↔ A v x) then 1 else 0) := by
    intro x
    by_cases hx : Pat x
    · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem (G.filter fun v => A v x)
        (Finset.mem_powerset.2 (Finset.filter_subset _ _))]
      · rw [ite_eq_left ⟨hx, fun v hv => by simp [hv]⟩, mul_one]
      · intro S hS hne
        rw [ite_eq_right, mul_zero]
        rintro ⟨-, h⟩
        apply hne
        ext v
        rw [Finset.mem_filter]
        constructor
        · intro hv
          have hvG := Finset.mem_powerset.1 hS hv
          exact ⟨hvG, (h v hvG).1 hv⟩
        · rintro ⟨hvG, hA⟩
          exact (h v hvG).2 hA
    · rw [ite_eq_right hx]
      exact (Finset.sum_eq_zero fun S _ => by
        rw [ite_eq_right fun h => hx h.1, mul_zero]).symm
  rw [show (fun x => if Pat x then (1 / 4 : ℝ) ^ (G.filter fun v => A v x).card else 0) =
      fun x => ∑ S ∈ G.powerset, (1 / 4 : ℝ) ^ S.card *
        (if Pat x ∧ ∀ v ∈ G, (v ∈ S ↔ A v x) then 1 else 0) from funext hpt,
    s229sc_ex_sum']
  have hB : ∀ S : Finset κ, ∀ v ∈ G, Modal.Random.DependsOn (fun x => v ∈ S ↔ A v x) (Ks v) :=
    fun S v hv x z h => iff_congr Iff.rfl (hA v hv x z h)
  have hterm : ∀ S ∈ G.powerset, pr (1 / 2) (fun x => Pat x ∧ ∀ v ∈ G, (v ∈ S ↔ A v x)) =
      pr (1 / 2) Pat * ∏ v ∈ G, (if v ∈ S then pr (1 / 2) (A v) else 1 - pr (1 / 2) (A v)) := by
    intro S _
    rw [pr_and hP (DependsOn.forall_finset G _ Ks (hB S)) (Set.disjoint_iUnion₂_right.2
      fun v hv => hdis v hv), pr_forall_finset G _ Ks (hB S) hdis']
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]; exact pr_congr fun x => by simp [hv]
    · rw [ite_eq_right hv]
      have := pr_add_not (p := (1 / 2 : ℝ)) (A v)
      rw [pr_congr (B := fun x => ¬ A v x) fun x => by simp [hv]]
      linarith
  have hS : ∀ S ∈ G.powerset, ex (1 / 2) (fun x => (1 / 4 : ℝ) ^ S.card *
      (if Pat x ∧ ∀ v ∈ G, (v ∈ S ↔ A v x) then 1 else 0)) = pr (1 / 2) Pat *
      ((1 / 4 : ℝ) ^ S.card *
        ∏ v ∈ G, (if v ∈ S then pr (1 / 2) (A v) else 1 - pr (1 / 2) (A v))) := by
    intro S hS
    rw [s229sc_ex_cmul, s229sc_ex_ind, hterm S hS]
    ring
  rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, s229sc_sum_powerset G]

end product

/-! ## The numbers: `P(A_v)`, `|FR|`, `|G|` -/

section numbers

variable {D D' : Finset (Fin n)} {r y r' y' : Fin n}

lemma s229sc_pr_or {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : (ι → Bool) → Prop}
    (h : ∀ x, ¬ (X x ∧ Y x)) :
    pr (1 / 2) (fun x => X x ∨ Y x) = pr (1 / 2) X + pr (1 / 2) Y := by
  classical
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hX : X x <;> by_cases hY : Y x
  · exact absurd ⟨hX, hY⟩ (h x)
  all_goals simp [hX, hY]

/-- `P(v ∈ E ∪ E') = 2^{-|D'|} + 2^{-|D|}(1 - 2^{-|D' \ D|})`. -/
lemma s229sc_pr_A (v : Fin n) :
    pr (1 / 2) (s229sc_A D D' v) = (1 / 2 : ℝ) ^ D'.card +
      (1 / 2 : ℝ) ^ D.card * (1 - (1 / 2 : ℝ) ^ (D' \ D).card) := by
  have hiff : ∀ x, s229sc_A D D' v x ↔ (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D', x i = false) ∨
      ((∀ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = false) ∧
        ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ (D' \ D), x i = true) := by
    intro x
    simp only [s229sc_A, Finset.mem_product, Finset.mem_singleton, and_imp, Prod.forall,
      Finset.mem_sdiff, Prod.exists]
    constructor
    · rintro (h | h)
      · by_cases h2 : ∀ d ∈ D', x (v, d) = false
        · exact Or.inl fun a b ha hb => by rw [ha]; exact h2 b hb
        · right
          push Not at h2
          obtain ⟨d, hd, hx⟩ := h2
          refine ⟨fun a b ha hb => by rw [ha]; exact h b hb, v, d, ⟨rfl, hd, fun hdD => ?_⟩,
            by simpa using hx⟩
          exact hx (h d hdD)
      · exact Or.inl fun a b ha hb => by rw [ha]; exact h b hb
    · rintro (h | ⟨h, -⟩)
      · exact Or.inr fun d hd => h v d rfl hd
      · exact Or.inl fun d hd => h v d rfl hd
  rw [pr_congr hiff, s229sc_pr_or (by
    rintro x ⟨h1, -, ⟨i, hi, hx⟩⟩
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ D' := by
      simp only [Finset.mem_product, Finset.mem_sdiff] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    rw [h1 i hi'] at hx
    exact Bool.false_ne_true hx)]
  rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_someTrue _) (by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_sdiff] at h1 h2
    exact h2.2.2 h1.2)]
  rw [pr_allFalse, pr_allFalse, pr_someTrue]
  simp only [Finset.card_product, Finset.card_singleton, one_mul, S228.half_sub]

/-- `|FR| = 2k² - i² + 4(k - i)`, written additively. -/
lemma s229sc_card_FR (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) (hr' : r' ∉ D') (hy' : y' ∉ D')
    (hry' : r' ≠ y') :
    (s229sc_FR D D' r y r' y').card + (D ∩ D').card * (D ∩ D').card =
      D.card * D.card + D'.card * D'.card + 2 * (D \ D').card + 2 * (D' \ D).card := by
  unfold s229sc_FR
  have h1 : Disjoint (D ×ˢ D ∪ D' ×ˢ D')
      (({r, y} : Finset (Fin n)) ×ˢ (D \ D') ∪ ({r', y'} : Finset (Fin n)) ×ˢ (D' \ D)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at h h'
    rcases h' with ⟨ha, hb1, hb2⟩ | ⟨ha, hb1, hb2⟩
    · rcases h with h | h
      · rcases ha with rfl | rfl
        · exact hr h.1
        · exact hy h.1
      · exact hb2 h.2
    · rcases h with h | h
      · exact hb2 h.2
      · rcases ha with rfl | rfl
        · exact hr' h.1
        · exact hy' h.1
  have h2 : Disjoint (({r, y} : Finset (Fin n)) ×ˢ (D \ D'))
      (({r', y'} : Finset (Fin n)) ×ˢ (D' \ D)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [Finset.mem_product, Finset.mem_sdiff] at h h'
    exact h.2.2 h'.2.1
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2,
    Finset.card_product, Finset.card_product, Finset.card_pair hry, Finset.card_pair hry']
  have h3 := Finset.card_union_add_card_inter (D ×ˢ D) (D' ×ˢ D')
  rw [Finset.product_inter_product, Finset.card_product, Finset.card_product,
    Finset.card_product] at h3
  omega

/-- `|G| ≥ n - 2k - 4`. -/
lemma s229sc_card_Gs {k : ℕ} (hD : D.card = k) (hD' : D'.card = k) :
    n - (2 * k + 4) ≤ (s229sc_Gs D D' r y r' y').card := by
  unfold s229sc_Gs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have : (D ∪ D' ∪ {r, y, r', y'}).card ≤ 2 * k + 4 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_union_le D D'
    have h2 : ({r, y, r', y'} : Finset (Fin n)).card ≤ 4 := Finset.card_le_four
    omega
  omega

end numbers

/-! ## One pair, with numbers -/

open Classical in
/-- `E[1_{Pat} 4^{-N}] = 2^{-|FR|} (1 - 3p/4)^{|G|}`. -/
lemma s229sc_ex_eq (D D' : Finset (Fin n)) (r y r' y' : Fin n) :
    ex (1 / 2) (fun x => if s229sc_Pat D D' r y r' y' x then
      (1 / 4 : ℝ) ^ s229sc_N D D' r y r' y' x else 0) =
      (1 / 2 : ℝ) ^ (s229sc_FR D D' r y r' y').card *
        (1 - 3 / 4 * ((1 / 2 : ℝ) ^ D'.card +
          (1 / 2 : ℝ) ^ D.card * (1 - (1 / 2 : ℝ) ^ (D' \ D).card))) ^
            (s229sc_Gs D D' r y r' y').card := by
  have h := s229sc_ex_prod (s229sc_Pat D D' r y r' y') ↑(s229sc_FR D D' r y r' y')
    (Modal.S217.dep_allEq _ false) (s229sc_Gs D D' r y r' y') (fun v => s229sc_A D D' v)
    (fun v => {i : Fin n × Fin n | i.1 = v})
    (fun v _ x z h => by
      unfold s229sc_A
      refine or_congr (forall₂_congr fun d _ => ?_) (forall₂_congr fun d _ => ?_) <;>
        rw [h (v, d) rfl])
    (fun v hv => by
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Set.mem_ofPred_eq] at h2
      subst h2
      simp only [s229sc_Gs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp only [s229sc_FR, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (h | h) | (h | h)
      · exact hv.1.1 h.1
      · exact hv.1.2 h.1
      · rcases h.1 with h' | h'
        · exact hv.2.1 h'
        · exact hv.2.2.1 h'
      · rcases h.1 with h' | h'
        · exact hv.2.2.2.1 h'
        · exact hv.2.2.2.2 h')
    (fun v _ v' _ hvv' => by
      rw [Set.disjoint_left]
      intro i h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hvv' (h1.symm.trans h2))
  unfold s229sc_N
  rw [h, show pr (1 / 2) (s229sc_Pat D D' r y r' y') = (1 / 2 : ℝ) ^ (s229sc_FR D D' r y r' y').card
    by unfold s229sc_Pat; rw [pr_allFalse, S228.half_sub]]
  congr 1
  rw [Finset.prod_congr rfl fun v _ => by rw [s229sc_pr_A], Finset.prod_const]

lemma s229sc_p_bounds {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) (hi : (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k) :
    (1 / 2 : ℝ) ^ k * (2 - 1 / (k : ℝ) ^ 2) ≤
      (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ (k - i)) ∧
    (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ (k - i)) ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (1 / 2 : ℝ) ^ (k - i) ≤ 1 / (k : ℝ) ^ 2 := by
    have e : (1 / 2 : ℝ) ^ (k - i) = 2 ^ i / 2 ^ k := by
      rw [show (2 : ℝ) ^ k = 2 ^ (k - i) * 2 ^ i by rw [← pow_add, Nat.sub_add_cancel hik]]
      rw [one_div_pow]
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ (k - i) := by positivity
  have h4 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- The base `c₀ = 1 - (3/4) 2^{-k} (2 - 1/k²)`. -/
noncomputable def s229sc_c0 (k : ℕ) : ℝ := 1 - 3 / 4 * ((1 / 2 : ℝ) ^ k * (2 - 1 / (k : ℝ) ^ 2))

/-- **One pair, with numbers**: for admissible triples with `|D| = |D'| = k` and
`k² 2^i ≤ 2^k`, `P(ℰ_t ∧ ℰ_{t'}) ≤ 4 · 2^{-2k²-4k} · 2^{i²} 16^i · c₀^{n-2k-4}`. -/
theorem s229sc_pp_num {k m0 : ℕ} {t t' : s229se_T n} (ha : s229se_Adm t) (ha' : s229se_Adm t')
    (hD : t.1.card = k) (hD' : t'.1.card = k) (hk : 1 ≤ k)
    (hi : (k : ℝ) ^ 2 * 2 ^ (t.1 ∩ t'.1).card ≤ 2 ^ k) :
    s229se_pp k m0 t t' ≤ 4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) *
      ((2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) * 16 ^ (t.1 ∩ t'.1).card) *
        s229sc_c0 k ^ (n - (2 * k + 4)) := by
  obtain ⟨D, r, y⟩ := t
  obtain ⟨D', r', y'⟩ := t'
  have ha0 := ha
  have ha0' := ha'
  obtain ⟨hr, hy, hry⟩ := ha
  obtain ⟨hr', hy', hry'⟩ := ha'
  dsimp only at hr hy hry hr' hy' hry' hD hD' hi ⊢
  set i := (D ∩ D').card with hi_def
  have hik : i ≤ k := hD ▸ Finset.card_le_card Finset.inter_subset_left
  have hs1 : (D' \ D).card = k - i := by rw [Finset.card_sdiff, hD']
  have hs2 : (D \ D').card = k - i := by rw [Finset.card_sdiff, hD, Finset.inter_comm]
  have hFR := s229sc_card_FR hr hy hry hr' hy' hry'
  rw [hD, hD', hs1, hs2] at hFR
  have he : (s229sc_FR D D' r y r' y').card + (i ^ 2 + 4 * i) = 2 * k ^ 2 + 4 * k := by
    rw [sq, sq]
    generalize i * i = a at hFR ⊢
    generalize k * k = b at hFR ⊢
    omega
  have hpow : (1 / 2 : ℝ) ^ (s229sc_FR D D' r y r' y').card =
      (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * ((2 : ℝ) ^ (i ^ 2) * 16 ^ i) := by
    rw [← he, pow_add, mul_assoc]
    have : (1 / 2 : ℝ) ^ (i ^ 2 + 4 * i) * ((2 : ℝ) ^ (i ^ 2) * 16 ^ i) = 1 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← mul_pow]
      norm_num
    rw [this, mul_one]
  have hpp := s229sc_pp_le (k := k) (m0 := m0) (t := (D, r, y)) (t' := (D', r', y')) ha0 ha0'
  dsimp only at hpp
  rw [s229sc_ex_eq, hD, hD', hs1, hpow] at hpp
  obtain ⟨hp1, hp2⟩ := s229sc_p_bounds hk hik hi
  set p := (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ (k - i))
  have hc0 : 0 ≤ 1 - 3 / 4 * p := by linarith
  have hc1 : 1 - 3 / 4 * p ≤ s229sc_c0 k := by unfold s229sc_c0; linarith
  have hc2 : 1 - 3 / 4 * p ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (k - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have : 0 ≤ p := by simp only [p]; nlinarith
    linarith
  have hG := s229sc_card_Gs (r := r) (y := y) (r' := r') (y' := y') hD hD'
  have hpow2 : (1 - 3 / 4 * p) ^ (s229sc_Gs D D' r y r' y').card ≤
      s229sc_c0 k ^ (n - (2 * k + 4)) :=
    (pow_le_pow_of_le_one hc0 hc2 hG).trans (pow_le_pow_left₀ hc0 hc1 _)
  refine hpp.trans ?_
  have hA : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * ((2 : ℝ) ^ (i ^ 2) * 16 ^ i) := by
    positivity
  calc 4 * ((1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * ((2 : ℝ) ^ (i ^ 2) * 16 ^ i) *
        (1 - 3 / 4 * p) ^ (s229sc_Gs D D' r y r' y').card)
      ≤ 4 * ((1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * ((2 : ℝ) ^ (i ^ 2) * 16 ^ i) *
        s229sc_c0 k ^ (n - (2 * k + 4))) := by gcongr
    _ = _ := by ring

/-! ## Counting the pairs -/

/-- Sums of indicators over four points. -/
macro "s229sc_s4" : tactic => `(tactic| (
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_one, Finset.filter_eq,
    Finset.filter_eq', Finset.card_singleton, Nat.cast_one]
  try push_cast
  ring))

open Classical in
/-- The tuples `(r, y, r', y')` of a non-generic pair, for fixed `D`, `D'`: at most
`4(k+1)n³`. -/
lemma s229sc_count_nonGen {k : ℕ} (D D' : Finset (Fin n)) (hD : D.card = k)
    (hD' : D'.card = k) :
    (∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
      if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) ≤ 4 * (k + 1) * (n : ℝ) ^ 3 := by
  have hpt : ∀ p p' : Fin n × Fin n, (if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) ≤
      (if p.1 ∈ D' then 1 else 0) + (if p.2 ∈ D' then 1 else 0) +
      (if p'.1 ∈ D then 1 else 0) + (if p'.2 ∈ D then 1 else 0) +
      (if p.1 = p'.1 then 1 else 0) + (if p.1 = p'.2 then 1 else 0) +
      (if p.2 = p'.1 then 1 else 0) + (if p.2 = p'.2 then 1 else 0) := by
    intro p p'
    unfold s229se_Gen
    dsimp only
    by_cases h : p.1 ∉ D' ∧ p.2 ∉ D' ∧ p'.1 ∉ D ∧ p'.2 ∉ D ∧ p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧
        p.2 ≠ p'.1 ∧ p.2 ≠ p'.2
    · rw [ite_eq_right (not_not.2 h)]; positivity
    · rw [ite_eq_left h]
      simp only [not_and_or, not_not] at h
      rcases h with h | h | h | h | h | h | h | h <;> simp only [h, ↓reduceIte] <;>
        (split_ifs <;> norm_num)
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hpt p p').trans
    (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, Finset.sum_add_distrib]
  have e1 : ∀ S : Finset (Fin n), (∑ a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ _d : Fin n,
      if a ∈ S then (1 : ℝ) else 0) = S.card * (n : ℝ) ^ 3 := fun S => by s229sc_s4
  have e2 : ∀ S : Finset (Fin n), (∑ _a : Fin n, ∑ b : Fin n, ∑ _c : Fin n, ∑ _d : Fin n,
      if b ∈ S then (1 : ℝ) else 0) = S.card * (n : ℝ) ^ 3 := fun S => by s229sc_s4
  have e3 : ∀ S : Finset (Fin n), (∑ _a : Fin n, ∑ _b : Fin n, ∑ c : Fin n, ∑ _d : Fin n,
      if c ∈ S then (1 : ℝ) else 0) = S.card * (n : ℝ) ^ 3 := fun S => by s229sc_s4
  have e4 : ∀ S : Finset (Fin n), (∑ _a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ d : Fin n,
      if d ∈ S then (1 : ℝ) else 0) = S.card * (n : ℝ) ^ 3 := fun S => by s229sc_s4
  have e5 : (∑ a : Fin n, ∑ _b : Fin n, ∑ c : Fin n, ∑ _d : Fin n,
      if a = c then (1 : ℝ) else 0) = (n : ℝ) ^ 3 := by s229sc_s4
  have e6 : (∑ a : Fin n, ∑ _b : Fin n, ∑ _c : Fin n, ∑ d : Fin n,
      if a = d then (1 : ℝ) else 0) = (n : ℝ) ^ 3 := by s229sc_s4
  have e7 : (∑ _a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ _d : Fin n,
      if b = c then (1 : ℝ) else 0) = (n : ℝ) ^ 3 := by s229sc_s4
  have e8 : (∑ _a : Fin n, ∑ b : Fin n, ∑ _c : Fin n, ∑ d : Fin n,
      if b = d then (1 : ℝ) else 0) = (n : ℝ) ^ 3 := by s229sc_s4
  rw [e1, e2, e3, e4, e5, e6, e7, e8, hD, hD']
  ring

/-- The weight of a pair of sets in the coincidences of case (iii). -/
noncomputable def s229sc_W3 (i0 : ℕ) (D D' : Finset (Fin n)) : ℝ :=
  if D' ≠ D ∧ (D ∩ D').card ≤ i0 then
    (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card else 0

/-- The sum over `D'` for one `D`: at most `(1 + 32/k) C(n,k)` for `k ≥ 32`. -/
lemma s229sc_inner_le {n k i0 : ℕ} (hk : 32 ≤ k) (hkn : k ≤ n)
    (hi0 : ∀ i, 1 ≤ i → i ≤ i0 → (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k) (hi0k : i0 ≤ k)
    (hnk : (k : ℝ) * 2 ^ k ≤ ((n - k : ℕ) : ℝ)) (D : Finset (Fin n)) (hD : D.card = k) :
    ∑ D' ∈ powersetCard k (univ : Finset (Fin n)), s229sc_W3 i0 D D' ≤
      (1 + 32 / k) * n.choose k := by
  classical
  set P := powersetCard k (univ : Finset (Fin n))
  set P0 := P.filter fun D' => (D ∩ D').card ≤ i0
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have step1 : ∑ D' ∈ P, s229sc_W3 i0 D D' ≤
      ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun D' _ => ?_
    unfold s229sc_W3
    split_ifs with h1 h2 h2 <;> first | exact le_refl _ | positivity | exact absurd h1.2 h2
  have step2 : ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card =
      ∑ i ∈ range (i0 + 1), ∑ D' ∈ P0.filter (fun D' => (D ∩ D').card = i),
        (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card :=
    (Finset.sum_fiberwise_of_maps_to (g := fun D' => (D ∩ D').card) (fun D' hD' => by
      rw [Finset.mem_range]; have := (Finset.mem_filter.1 hD').2; omega) _).symm
  have step3 : ∀ i ∈ range (i0 + 1), ∑ D' ∈ P0.filter (fun D' => (D ∩ D').card = i),
      (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card ≤
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * 16 ^ i := by
    intro i _
    rw [Finset.sum_congr rfl fun D' hD' => by rw [(Finset.mem_filter.1 hD').2],
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_assoc ((k.choose i : ℝ) * _)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : P0.filter (fun D' => (D ∩ D').card = i) ⊆
        P.filter (fun D' => (D ∩ D').card = i) := by
      intro D' hD'
      simp only [P0, Finset.mem_filter] at hD' ⊢
      exact ⟨hD'.1.1, hD'.2⟩
    have := (Finset.card_le_card hsub).trans (Modal.S045.card_meet_le (i := i) D hD)
    exact_mod_cast this
  have hc : (0 : ℝ) ≤ n.choose k := by positivity
  have step4 : ∑ i ∈ range (i0 + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
      2 ^ (i ^ 2) * 16 ^ i ≤
        n.choose k + ∑ i ∈ Ico 1 (i0 + 1), n.choose k * (16 / (k : ℝ)) ^ i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_zero, mul_one]
      exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
    · have hi' := Finset.mem_Ico.1 hi
      have := s229se_term_le (by omega) hkn (by omega) (hi0 i hi'.1 (by omega)) hnk
      calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * 16 ^ i
          ≤ n.choose k * (1 / (k : ℝ)) ^ i * 16 ^ i := by gcongr
        _ = n.choose k * (16 / (k : ℝ)) ^ i := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring
  have hgeom : ∑ i ∈ Ico 1 (i0 + 1), (16 / (k : ℝ)) ^ i ≤ 32 / k := by
    have hk32 : (32 : ℝ) ≤ k := by exact_mod_cast hk
    have hx : 16 / (k : ℝ) < 1 := by
      rw [div_lt_one hkr]; linarith
    refine (geom_sum_Ico_le_of_lt_one (by positivity) hx).trans ?_
    rw [pow_one, div_le_div_iff₀ (by linarith [hx]) hkr]
    field_simp
    nlinarith
  calc ∑ D' ∈ P, s229sc_W3 i0 D D'
      ≤ ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) * 16 ^ (D ∩ D').card := step1
    _ ≤ ∑ i ∈ range (i0 + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          2 ^ (i ^ 2) * 16 ^ i := by rw [step2]; exact Finset.sum_le_sum step3
    _ ≤ n.choose k + ∑ i ∈ Ico 1 (i0 + 1), n.choose k * (16 / (k : ℝ)) ^ i := step4
    _ = n.choose k * (1 + ∑ i ∈ Ico 1 (i0 + 1), (16 / (k : ℝ)) ^ i) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ n.choose k * (1 + 32 / k) := by gcongr
    _ = (1 + 32 / k) * n.choose k := by ring

/-! ## The sum at a fixed size -/

lemma s229sc_sq_le_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    calc (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ j := by omega
      _ = 2 ^ (j + 1) := by ring

lemma s229sc_c0_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ s229sc_c0 k := by
  unfold s229sc_c0
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

open Classical in
/-- The pointwise bound of one pair of the coincidences. -/
lemma s229sc_term_le {k m0 : ℕ} (hk : 32 ≤ k) (t t' : s229se_T n) (ht : t.1.card = k)
    (ht' : t'.1.card = k) :
    (if s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t' then s229se_pp k m0 t t' else 0) ≤
      4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * s229sc_c0 k ^ (n - (2 * k + 4)) *
        ((if ¬ s229se_Gen t t' then (1 : ℝ) else 0) * s229sc_W3 (s229se_i0 k) t.1 t'.1) := by
  have hM : 0 ≤ 4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * s229sc_c0 k ^ (n - (2 * k + 4)) :=
    mul_nonneg (by positivity) (pow_nonneg (s229sc_c0_nonneg (by omega)) _)
  have hW : 0 ≤ s229sc_W3 (s229se_i0 k) t.1 t'.1 := by
    unfold s229sc_W3; split_ifs <;> positivity
  have hR : 0 ≤ 4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * s229sc_c0 k ^ (n - (2 * k + 4)) *
      ((if ¬ s229se_Gen t t' then (1 : ℝ) else 0) * s229sc_W3 (s229se_i0 k) t.1 t'.1) :=
    mul_nonneg hM (mul_nonneg (by split_ifs <;> norm_num) hW)
  by_cases h : s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t'
  · rw [ite_eq_left h]
    obtain ⟨⟨hne, hi0⟩, hg⟩ := h
    rw [ite_eq_left hg, one_mul]
    unfold s229sc_W3
    rw [ite_eq_left (show t'.1 ≠ t.1 ∧ (t.1 ∩ t'.1).card ≤ s229se_i0 k from ⟨hne, hi0⟩)]
    by_cases ha : s229se_Adm t ∧ s229se_Adm t'
    · have hi : (k : ℝ) ^ 2 * 2 ^ (t.1 ∩ t'.1).card ≤ 2 ^ k := by
        rcases Nat.eq_zero_or_pos (t.1 ∩ t'.1).card with h0 | h0
        · rw [h0, pow_zero, mul_one]
          exact_mod_cast s229sc_sq_le_pow (by omega)
        · exact s229se_i0_bound h0 hi0
      have := s229sc_pp_num (m0 := m0) ha.1 ha.2 ht ht' (by omega) hi
      refine this.trans (le_of_eq ?_)
      ring
    · rw [s229se_pp_zero ha]
      exact mul_nonneg hM (by positivity)
  · rw [ite_eq_right h]
    exact hR

/-- The bound of the fixed-size theorem. -/
noncomputable def s229sc_B (n k : ℕ) : ℝ :=
  4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * s229sc_c0 k ^ (n - (2 * k + 4)) *
    (4 * (k + 1) * (n : ℝ) ^ 3 * ((1 + 32 / k) * n.choose k * n.choose k))

open Classical in
/-- **The coincidences of case (iii) at a fixed size.** -/
theorem s229sc_fixed {n k : ℕ} (m0 : ℕ) (hk : 32 ≤ k) (hkn : k ≤ n)
    (hnk : (k : ℝ) * 2 ^ k ≤ ((n - k : ℕ) : ℝ)) :
    s229se_S n k m0 (fun t t' => s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t') ≤
      s229sc_B n k := by
  set M := 4 * (1 / 2 : ℝ) ^ (2 * k ^ 2 + 4 * k) * s229sc_c0 k ^ (n - (2 * k + 4)) with hM_def
  have hM : 0 ≤ M := mul_nonneg (by positivity) (pow_nonneg (s229sc_c0_nonneg (by omega)) _)
  rw [s229se_S_eq]
  have step1 : ∀ t ∈ s229s_Trip n k, ∀ t' ∈ s229s_Trip n k,
      (if s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t' then s229se_pp k m0 t t'
        else 0) ≤ M * ((if ¬ s229se_Gen t t' then (1 : ℝ) else 0) *
          s229sc_W3 (s229se_i0 k) t.1 t'.1) := fun t ht t' ht' =>
    s229sc_term_le hk t t' (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 ht').2
  refine (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' =>
    step1 t ht t' ht').trans ?_
  rw [s229se_trip_sum_eq]
  simp_rw [s229se_trip_sum_eq n k]
  have step2 : ∀ D ∈ powersetCard k (univ : Finset (Fin n)),
      (∑ p : Fin n × Fin n, ∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
        ∑ p' : Fin n × Fin n, M * ((if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) *
          s229sc_W3 (s229se_i0 k) (D, p).1 (D', p').1)) ≤
        M * (4 * (k + 1) * (n : ℝ) ^ 3 * ((1 + 32 / k) * n.choose k)) := by
    intro D hD
    have hDc : D.card = k := (Finset.mem_powersetCard.1 hD).2
    rw [Finset.sum_comm]
    have e : ∀ D' ∈ powersetCard k (univ : Finset (Fin n)),
        (∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
          M * ((if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) *
            s229sc_W3 (s229se_i0 k) (D, p).1 (D', p').1)) ≤
          M * (4 * (k + 1) * (n : ℝ) ^ 3) * s229sc_W3 (s229se_i0 k) D D' := by
      intro D' hD'
      have hDc' : D'.card = k := (Finset.mem_powersetCard.1 hD').2
      have hW : 0 ≤ s229sc_W3 (s229se_i0 k) D D' := by
        unfold s229sc_W3; split_ifs <;> positivity
      have e2 : (∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
          M * ((if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) *
            s229sc_W3 (s229se_i0 k) (D, p).1 (D', p').1)) =
          M * s229sc_W3 (s229se_i0 k) D D' * (∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
            if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ => ?_
        ring
      rw [e2]
      calc M * s229sc_W3 (s229se_i0 k) D D' * (∑ p : Fin n × Fin n, ∑ p' : Fin n × Fin n,
            if ¬ s229se_Gen (D, p) (D', p') then (1 : ℝ) else 0)
          ≤ M * s229sc_W3 (s229se_i0 k) D D' * (4 * (k + 1) * (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (s229sc_count_nonGen D D' hDc hDc') (mul_nonneg hM hW)
        _ = M * (4 * (k + 1) * (n : ℝ) ^ 3) * s229sc_W3 (s229se_i0 k) D D' := by ring
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.mul_sum]
    have hin := s229sc_inner_le hk hkn (fun i h1 h2 => s229se_i0_bound h1 h2)
      (by unfold s229se_i0; omega) hnk D hDc
    have hc : 0 ≤ M * (4 * (k + 1) * (n : ℝ) ^ 3) := by positivity
    calc M * (4 * (k + 1) * (n : ℝ) ^ 3) *
          ∑ D' ∈ powersetCard k (univ : Finset (Fin n)), s229sc_W3 (s229se_i0 k) D D'
        ≤ M * (4 * (k + 1) * (n : ℝ) ^ 3) * ((1 + 32 / k) * n.choose k) :=
          mul_le_mul_of_nonneg_left hin hc
      _ = _ := by ring
  refine (Finset.sum_le_sum step2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold s229sc_B
  rw [← hM_def]
  ring

/-! ## Along `n*_k` -/

lemma s229sc_n_eq (k : ℕ) : ((s229s_n k : ℕ) : ℝ) = 2 * k * 2 ^ k := by
  have : s229s_n k = k * 2 ^ (k + 1) := rfl
  rw [this]; push_cast; ring

lemma s229sc_half_mul (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- `C(n,k) 2^{-k²} ≤ (2e)^k` along `n*_k`. -/
lemma s229sc_choose_bound (k : ℕ) :
    ((s229s_n k).choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) ≤ (2 * Real.exp 1) ^ k := by
  have h1 : ((s229s_n k).choose k : ℝ) ≤ ((s229s_n k : ℝ) ^ k) / k.factorial :=
    Nat.choose_le_pow_div k (s229s_n k)
  have h2 : ((s229s_n k : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k ^ 2) = 2 ^ k * (k : ℝ) ^ k := by
    have e : (s229s_n k : ℝ) * (1 / 2) ^ k = 2 * k := by
      rw [s229sc_n_eq, mul_assoc, mul_comm ((2 : ℝ) ^ k), s229sc_half_mul, mul_one]
    rw [sq, pow_mul, ← mul_pow, e, mul_pow]
  have h3 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (hx := by positivity) (n := k)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc ((s229s_n k).choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)
      ≤ ((s229s_n k : ℝ) ^ k) / k.factorial * (1 / 2 : ℝ) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ k * ((k : ℝ) ^ k / k.factorial) := by
        rw [div_mul_eq_mul_div, h2]; ring
    _ ≤ 2 ^ k * Real.exp k := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * Real.exp 1) ^ k := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-- `n³ 2^{-4k} = 8 k³ 2^{-k}` along `n*_k`. -/
lemma s229sc_cube (k : ℕ) :
    ((s229s_n k : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (4 * k) = 8 * (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k := by
  rw [s229sc_n_eq]
  have e : (1 / 2 : ℝ) ^ (4 * k) = ((1 / 2 : ℝ) ^ k) ^ 3 * (1 / 2) ^ k := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [e]
  have h := s229sc_half_mul k
  calc (2 * (k : ℝ) * 2 ^ k) ^ 3 * (((1 / 2 : ℝ) ^ k) ^ 3 * (1 / 2) ^ k)
      = 8 * (k : ℝ) ^ 3 * ((1 / 2 : ℝ) ^ k * 2 ^ k) ^ 3 * (1 / 2) ^ k := by ring
    _ = 8 * (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k := by rw [h]; ring

/-- `c₀^{n - 2k - 4} ≤ e^{3 - 3k}` along `n*_k`, `k ≥ 32`. -/
lemma s229sc_c0_pow {k : ℕ} (hk : 32 ≤ k) :
    s229sc_c0 k ^ (s229s_n k - (2 * k + 4)) ≤ Real.exp (3 - 3 * k) := by
  have hk1 : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set h := (1 / 2 : ℝ) ^ k with hh
  have hh2 : h * 2 ^ k = 1 := s229sc_half_mul k
  have hpos : 0 < h := by positivity
  -- `2k + 4 ≤ 2^k`
  have hsq : (k : ℝ) ^ 2 ≤ 2 ^ k := by exact_mod_cast s229sc_sq_le_pow (by omega)
  have h24 : (2 * k + 4 : ℝ) ≤ 2 ^ k := by nlinarith
  have h24' : (2 * k + 4 : ℝ) * h ≤ 1 := by
    calc (2 * k + 4 : ℝ) * h ≤ 2 ^ k * h := mul_le_mul_of_nonneg_right h24 hpos.le
      _ = 1 := by rw [mul_comm]; exact hh2
  have hn : 2 * k + 4 ≤ s229s_n k := by
    have : s229s_n k = k * 2 ^ (k + 1) := rfl
    have h2 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this]; nlinarith
  set x := 3 / 4 * (h * (2 - 1 / (k : ℝ) ^ 2)) with hx
  have hc : s229sc_c0 k = 1 - x := rfl
  have hc0 := s229sc_c0_nonneg (k := k) (by omega)
  have hM : ((s229s_n k - (2 * k + 4) : ℕ) : ℝ) = 2 * k * 2 ^ k - 2 * k - 4 := by
    rw [Nat.cast_sub hn, s229sc_n_eq]; push_cast; ring
  have hxM : 3 * k - 3 ≤ x * ((s229s_n k - (2 * k + 4) : ℕ) : ℝ) := by
    rw [hM, hx]
    have e : 3 / 4 * (h * (2 - 1 / (k : ℝ) ^ 2)) * (2 * k * 2 ^ k - 2 * k - 4) =
        3 / 4 * (2 - 1 / (k : ℝ) ^ 2) * (2 * k * (h * 2 ^ k) - (2 * k + 4) * h) := by ring
    rw [e, hh2]
    have hk2 : 1 / (k : ℝ) ^ 2 ≤ 1 / k := by
      rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith
    have hk3 : 1 / (k : ℝ) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
    have hk4 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    have hk5 : (k : ℝ) * (1 / k) = 1 := by field_simp
    nlinarith
  calc s229sc_c0 k ^ (s229s_n k - (2 * k + 4))
      ≤ Real.exp (-x) ^ (s229s_n k - (2 * k + 4)) := by
        rw [hc]; exact pow_le_pow_left₀ (hc ▸ hc0) (Real.one_sub_le_exp_neg x) _
    _ = Real.exp (-(x * ((s229s_n k - (2 * k + 4) : ℕ) : ℝ))) := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (3 - 3 * k) := Real.exp_le_exp.2 (by linarith)

/-- `B(n*_k, k) ≤ 2^{14} k⁴ (2/e)^k` for `k ≥ 32`. -/
lemma s229sc_B_le {k : ℕ} (hk : 32 ≤ k) :
    s229sc_B (s229s_n k) k ≤ 2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k := by
  have hk1 : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set n := s229s_n k
  set C : ℝ := (n.choose k : ℝ)
  set c := s229sc_c0 k ^ (n - (2 * k + 4))
  have hC := s229sc_choose_bound k
  have hcube := s229sc_cube k
  have hc := s229sc_c0_pow hk
  have hc0 : 0 ≤ c := pow_nonneg (s229sc_c0_nonneg (by omega)) _
  have e1 : s229sc_B n k = 16 * ((k + 1) * (1 + 32 / k)) *
      ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (4 * k)) *
      ((C * (1 / 2 : ℝ) ^ (k ^ 2)) * (C * (1 / 2 : ℝ) ^ (k ^ 2))) * c := by
    unfold s229sc_B
    rw [show 2 * k ^ 2 + 4 * k = k ^ 2 + k ^ 2 + 4 * k by ring, pow_add, pow_add]
    ring
  have hkk : ((k : ℝ) + 1) * (1 + 32 / k) ≤ 4 * k := by
    have : (32 : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; linarith
    nlinarith
  have hCC : (C * (1 / 2 : ℝ) ^ (k ^ 2)) * (C * (1 / 2 : ℝ) ^ (k ^ 2)) ≤
      (2 * Real.exp 1) ^ k * (2 * Real.exp 1) ^ k :=
    mul_le_mul hC hC (by positivity) (by positivity)
  have he3 : Real.exp 3 ≤ 21 := by
    have h := Real.exp_one_lt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [e]
    have h0 := Real.exp_pos 1
    have h1 : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le (by linarith) 3
    norm_num at h1 ⊢
    linarith
  have hexp : Real.exp (3 - 3 * k) = Real.exp 3 * (Real.exp 1 ^ k)⁻¹ ^ 3 := by
    rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul, mul_one, ← Real.exp_neg,
      ← Real.exp_natCast_mul]
    ring_nf
  rw [e1, hcube]
  have hpos1 : (0 : ℝ) ≤ 16 * ((k + 1) * (1 + 32 / k)) := by positivity
  have hpos2 : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k := by positivity
  calc 16 * ((k + 1) * (1 + 32 / k)) * (8 * (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) *
        ((C * (1 / 2 : ℝ) ^ (k ^ 2)) * (C * (1 / 2 : ℝ) ^ (k ^ 2))) * c
      ≤ 16 * (4 * k) * (8 * (k : ℝ) ^ 3 * (1 / 2 : ℝ) ^ k) *
        ((2 * Real.exp 1) ^ k * (2 * Real.exp 1) ^ k) * Real.exp (3 - 3 * k) := by
        gcongr
    _ = 512 * Real.exp 3 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k := by
        have hT := s229sc_half_mul k
        have hE : Real.exp 1 ^ k ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
        rw [hexp, mul_pow, div_pow (2 : ℝ) (Real.exp 1) k]
        generalize Real.exp 1 ^ k = E at hE ⊢
        generalize (1 / 2 : ℝ) ^ k = H at hT ⊢
        generalize (2 : ℝ) ^ k = T at hT ⊢
        field_simp
        linear_combination (512 * T) * hT
    _ ≤ 2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k := by
        have : (0 : ℝ) ≤ (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k := by positivity
        nlinarith

/-! ## `s229se_Piece3C` and Stage E from the two remaining pieces -/

lemma s229sc_delta_tendsto :
    Tendsto (fun k : ℕ => 2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k) atTop (𝓝 0) := by
  have hr : |2 / Real.exp 1| < 1 := by
    have h := Real.exp_one_gt_d9
    have hp := Real.exp_pos 1
    rw [abs_of_pos (by positivity), div_lt_one hp]
    linarith
  have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hr).const_mul (2 ^ 14 : ℝ)
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  ring

/-- **`s229se_Piece3C`**: the coincidences of case (iii) give at most
`δ_k = 2^{14} k⁴ (2/e)^k → 0` along `n*_k` (for `k ≥ 32`). -/
theorem s229se_piece3C : s229se_Piece3C := by
  refine ⟨fun k => 2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k, s229sc_delta_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 32] with k hk
  have hn : s229s_n k = k * 2 ^ (k + 1) := rfl
  have hkn : k ≤ s229s_n k := by have := s229se_four_k (k := k) (by omega); omega
  have hnk : (k : ℝ) * 2 ^ k ≤ ((s229s_n k - k : ℕ) : ℝ) := by
    have h1 : k * 2 ^ k ≤ s229s_n k - k := by
      rw [hn, pow_succ]
      have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
      have e : k * (2 ^ k * 2) = k * 2 ^ k + k * 2 ^ k := by ring
      omega
    exact_mod_cast h1
  have hS : s229se_Sk k (fun t t' => s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t') ≤
      2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k :=
    (s229sc_fixed (s229s_m0 k) hk hkn hnk).trans (s229sc_B_le hk)
  have hd : (0 : ℝ) ≤ 2 ^ 14 * (k : ℝ) ^ 4 * (2 / Real.exp 1) ^ k := by
    have := Real.exp_pos 1
    positivity
  have := mul_nonneg hd (sq_nonneg (s229se_EY k))
  linarith

/-- **Stage E from the two remaining pieces**: case (ii) and the likelihood ratio of case (iii). -/
theorem s229se_stageE_of_two (h2 : s229se_Piece2) (hr : s229se_Piece3Ratio) : s229s_StageE :=
  s229se_stageE_of_open s229se_case1Set h2 hr s229se_piece3C

end Modal.S229S
