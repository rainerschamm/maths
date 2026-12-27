import Maths.Random.S229SPlan
import Maths.Random.PathStages

/-!
# S229S, Stage F: restoring the condition (G) costs nothing in the limit (book Theorem 14.29)

`s229s_stageF : s229s_StageF`: along `n*_k`, `E[Z] - E[Z*] → 0`, where `Z` counts the triples
`(D, r, y)` with (C1)–(C5) and (W), and `Z*` those that moreover have (G) (every point has an
arrow into `T = T_D`).

## Proof (cruder than the book's, and simpler)

The book conditions on the arrows into `D ∪ E` and treats the arrows into `T` as fair coins.
Here no conditioning is needed: a triple counted by `Z` but not by `Z*` has a point `u` without an
arrow into `T`, and `|T| ≥ n - 4k` by (W) (`|D| = k`, `|E| ≤ 3k`), so the event
`bad`: "some point `u` misses some set `S` of `n - 4k` points" holds (`s229sf_diff_le`). Hence,
pointwise, `Z - Z* ≤ N · 1_bad` with `N = |Trip| ≤ C(n,k) n²`, and by the union bound
`P(bad) ≤ n C(n, n - 4k) 2^{-(n-4k)}` (`s229sf_pr_bad`). Altogether
`0 ≤ E[Z] - E[Z*] ≤ n^{5k+3} 2^{-(n-4k)} ≤ 2^{-k}` for `k ≥ 6` at `n = k 2^{k+1}`
(`s229sf_bound`), which tends to `0`. This holds for every `m₀`; the book's `0.49` per arrow and
the factor `E[Z]` are not needed.

## Not formalised

Nothing of Stage F is left out.
-/

namespace Modal.S229S

open Finset Modal.Random Filter Topology

variable {n : ℕ}

/-- The event `bad`: some point has no arrow into some set of `n - 4k` points. -/
def s229sf_bad (n k : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ u ∈ (univ : Finset (Fin n)), ∃ S ∈ powersetCard (n - 4 * k) (univ : Finset (Fin n)),
    ∀ s ∈ S, x (u, s) = false

lemma s229sf_card_T {D : Finset (Fin n)} {x : Fin n × Fin n → Bool} {k : ℕ} (hD : D.card = k)
    (hE : (s229s_ED D x).card ≤ 3 * k) : n - 4 * k ≤ (s229s_TD D x).card := by
  classical
  have hsub : (univ : Finset (Fin n)) ⊆ s229s_TD D x ∪ (D ∪ s229s_ED D x) := by
    intro v _
    by_cases hv : v ∈ D
    · exact mem_union_right _ (mem_union_left _ hv)
    · by_cases hvE : v ∈ s229s_ED D x
      · exact mem_union_right _ (mem_union_right _ hvE)
      · exact mem_union_left _ (by unfold s229s_TD; simp [hv, hvE])
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le (s229s_TD D x) (D ∪ s229s_ED D x)
  have h3 := card_union_le D (s229s_ED D x)
  omega

/-- A triple with (C1)–(C5) and (W) but not (G) makes `bad` true. -/
lemma s229sf_bad_of {k m0 : ℕ} {D : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hD : D.card = k) (hW : s229s_W m0 k D x) (hG : ¬ s229s_G D x) : s229sf_bad n k x := by
  classical
  unfold s229s_G at hG
  push Not at hG
  obtain ⟨u, hu⟩ := hG
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s229sf_card_T hD hW.2)
  refine ⟨u, mem_univ _, S, mem_powersetCard.2 ⟨subset_univ _, hcard⟩, fun s hs => ?_⟩
  have := hu s (hS hs)
  simpa using this

open Classical in
/-- Pointwise: `Z - Z* ≤ |Trip| · 1_bad`. -/
lemma s229sf_diff_le (k m0 : ℕ) (x : Fin n × Fin n → Bool) :
    s229s_Z n k m0 x - s229s_Zs n k m0 x ≤
      ((s229s_Trip n k).card : ℝ) * (if s229sf_bad n k x then 1 else 0) := by
  unfold s229s_Z s229s_Zs
  have hsub : ((s229s_Trip n k).filter fun t =>
      s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x ∧
        s229s_G t.1 x) ⊆ (s229s_Trip n k).filter fun t =>
      s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x := by
    intro t ht
    obtain ⟨h0, h1, h2, h3, -⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h0, h1, h2, h3⟩
  by_cases hb : s229sf_bad n k x
  · rw [ite_eq_left_iff.2 (fun h => absurd hb h), mul_one]
    have h1 : (((s229s_Trip n k).filter fun t =>
        s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x).card : ℝ) ≤
        (s229s_Trip n k).card := by exact_mod_cast card_filter_le _ _
    have h2 : (0 : ℝ) ≤ (((s229s_Trip n k).filter fun t =>
        s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x ∧
          s229s_G t.1 x).card : ℝ) := by positivity
    linarith
  · simp only [hb, ↓reduceIte, mul_zero, sub_nonpos]
    have heq : ((s229s_Trip n k).filter fun t =>
        s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x) ⊆
        (s229s_Trip n k).filter fun t =>
        s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x ∧
          s229s_G t.1 x := by
      intro t ht
      obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨h0, h1, h2, h3, ?_⟩
      by_contra hG
      exact hb (s229sf_bad_of (mem_filter.1 h0).2 h2 hG)
    exact_mod_cast card_le_card heq

/-- `Z* ≤ Z` pointwise. -/
lemma s229sf_Zs_le (k m0 : ℕ) (x : Fin n × Fin n → Bool) :
    s229s_Zs n k m0 x ≤ s229s_Z n k m0 x := by
  classical
  unfold s229s_Z s229s_Zs
  refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
  obtain ⟨h0, h1, h2, h3, -⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨h0, h1, h2, h3⟩

/-- The union bound for `bad`. -/
lemma s229sf_pr_bad (k : ℕ) :
    pr (1 / 2) (s229sf_bad n k) ≤
      (n : ℝ) * ((n.choose (n - 4 * k) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n - 4 * k) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hS : ∀ u : Fin n, ∀ S : Finset (Fin n),
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ s ∈ S, x (u, s) = false) =
        (1 / 2 : ℝ) ^ S.card := by
    intro u S
    let e : Fin n ↪ Fin n × Fin n := ⟨fun s => (u, s), fun a b h => (Prod.ext_iff.1 h).2⟩
    rw [pr_congr (B := fun x => ∀ i ∈ S.map e, x i = false) fun x => by
      simp only [Finset.mem_map]
      exact ⟨fun h _ ⟨s, hs, he⟩ => he ▸ h s hs, fun h s hs => h _ ⟨s, hs, rfl⟩⟩,
      pr_allFalse, card_map]
    norm_num
  unfold s229sf_bad
  refine (pr_exists_le hp hp1 _ _).trans ?_
  refine (sum_le_sum fun u _ => pr_exists_le hp hp1 _ _).trans ?_
  rw [sum_congr rfl fun u _ => sum_congr rfl fun S hS' => by
    rw [hS, (mem_powersetCard.1 hS').2]]
  simp [card_powersetCard, mul_assoc]

/-- The number of triples. -/
lemma s229sf_card_Trip (k : ℕ) : (s229s_Trip n k).card ≤ n.choose k * (n * n) := by
  classical
  have hsub : s229s_Trip n k ⊆ powersetCard k (univ : Finset (Fin n)) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))) := by
    intro t ht
    have hk := (mem_filter.1 ht).2
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hk⟩, mem_product.2
      ⟨mem_univ _, mem_univ _⟩⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  simp [card_product, card_powersetCard]

open Classical in
/-- `0 ≤ E[Z] - E[Z*] ≤ |Trip| P(bad)`. -/
lemma s229sf_ex_diff (k m0 : ℕ) :
    0 ≤ ex (1 / 2) (s229s_Z n k m0) - ex (1 / 2) (s229s_Zs n k m0) ∧
    ex (1 / 2) (s229s_Z n k m0) - ex (1 / 2) (s229s_Zs n k m0) ≤
      ((s229s_Trip n k).card : ℝ) * pr (1 / 2) (s229sf_bad n k) := by
  have hw := fun x : Fin n × Fin n → Bool => wt_nonneg (p := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num) x
  unfold ex
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun x _ => by
      rw [← mul_sub]; exact mul_nonneg (hw x) (sub_nonneg.2 (s229sf_Zs_le k m0 x))
  · unfold pr
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (s229sf_diff_le k m0 x) (hw x)).trans (le_of_eq ?_)
    split_ifs <;> ring

/-! ## The arithmetic along `n*_k` -/

lemma s229sf_two_mul_le (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ]; omega

lemma s229sf_lin_le {k : ℕ} (hk : 6 ≤ k) : 10 * k + 11 ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

/-- For `k ≥ 6`: `n^{5k+3} 2^k ≤ 2^{n-4k}` at `n = k 2^{k+1}`. -/
lemma s229sf_nat {k : ℕ} (hk : 6 ≤ k) :
    s229s_n k ^ (5 * k + 3) * 2 ^ k ≤ 2 ^ (s229s_n k - 4 * k) := by
  have hn : s229s_n k = k * 2 ^ (k + 1) := rfl
  have h1 : s229s_n k ≤ 2 ^ (2 * k) := by
    rw [hn, pow_succ, two_mul k, pow_add]
    have := s229sf_two_mul_le k
    calc k * (2 ^ k * 2) = 2 * k * 2 ^ k := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ this
  have h2 : k * (10 * k + 11) ≤ s229s_n k := by
    rw [hn]; exact Nat.mul_le_mul_left _ (s229sf_lin_le hk)
  have h3 : 2 * k * (5 * k + 3) + k ≤ s229s_n k - 4 * k := by
    have : 2 * k * (5 * k + 3) + k + 4 * k = k * (10 * k + 11) := by ring
    omega
  calc s229s_n k ^ (5 * k + 3) * 2 ^ k ≤ (2 ^ (2 * k)) ^ (5 * k + 3) * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = 2 ^ (2 * k * (5 * k + 3) + k) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (s229s_n k - 4 * k) := Nat.pow_le_pow_right (by norm_num) h3

/-- `0 ≤ E[Z] - E[Z*] ≤ 2^{-k}` for `k ≥ 6`. -/
lemma s229sf_bound {k : ℕ} (hk : 6 ≤ k) (m0 : ℕ) :
    ex (1 / 2) (s229s_Z (s229s_n k) k m0) - ex (1 / 2) (s229s_Zs (s229s_n k) k m0) ≤
      (1 / 2 : ℝ) ^ k := by
  set n := s229s_n k with hn
  have h4 : 4 * k ≤ n := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    change 4 * k ≤ k * 2 ^ (k + 1)
    calc 4 * k = k * 4 := by ring
      _ ≤ k * 2 ^ (k + 1) := Nat.mul_le_mul_left _ this
  obtain ⟨-, hd⟩ := s229sf_ex_diff (n := n) k m0
  have hT : ((s229s_Trip n k).card : ℝ) ≤ (n : ℝ) ^ k * (n * n) := by
    have := (s229sf_card_Trip (n := n) k).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_pow n k))
    exact_mod_cast this
  have hC : ((n.choose (n - 4 * k) : ℕ) : ℝ) ≤ (n : ℝ) ^ (4 * k) := by
    rw [Nat.choose_symm h4]; exact_mod_cast Nat.choose_le_pow n (4 * k)
  have hP := s229sf_pr_bad (n := n) k
  have hP0 : 0 ≤ pr (1 / 2) (s229sf_bad n k) := pr_nonneg (by norm_num) (by norm_num) _
  have hnat : ((n : ℝ) ^ (5 * k + 3)) * 2 ^ k ≤ 2 ^ (n - 4 * k) := by
    exact_mod_cast s229sf_nat hk
  have hq : (0 : ℝ) < 2 ^ (n - 4 * k) := by positivity
  have key : (n : ℝ) ^ k * (n * n) * ((n : ℝ) * (n : ℝ) ^ (4 * k) * (1 / 2 : ℝ) ^ (n - 4 * k))
      ≤ (1 / 2 : ℝ) ^ k := by
    have e : (n : ℝ) ^ k * (n * n) * ((n : ℝ) * (n : ℝ) ^ (4 * k) * (1 / 2 : ℝ) ^ (n - 4 * k))
        = (n : ℝ) ^ (5 * k + 3) / 2 ^ (n - 4 * k) := by
      rw [one_div_pow, div_eq_mul_inv]
      ring
    rw [e, div_le_iff₀ hq, one_div_pow, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)]
    exact hnat
  calc _ ≤ ((s229s_Trip n k).card : ℝ) * pr (1 / 2) (s229sf_bad n k) := hd
    _ ≤ (n : ℝ) ^ k * (n * n) * ((n : ℝ) * (n : ℝ) ^ (4 * k) * (1 / 2 : ℝ) ^ (n - 4 * k)) := by
        refine mul_le_mul hT (hP.trans ?_) hP0 (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
          (by positivity)
    _ ≤ _ := key

/-- **Stage F**: `E[Z] - E[Z*] → 0` along `n*_k`. -/
theorem s229s_stageF : s229s_StageF := by
  unfold s229s_StageF
  refine squeeze_zero' (Eventually.of_forall fun k => (s229sf_ex_diff k (s229s_m0 k)).1)
    ((eventually_ge_atTop 6).mono fun k hk => s229sf_bound hk (s229s_m0 k))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Modal.S229S
