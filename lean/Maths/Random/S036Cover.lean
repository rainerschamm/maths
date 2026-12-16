import Maths.Random.PathStages

/-!
# S37: covering a small set by a few chosen points

Monograph chapter 6, Lemma `lem:covering-few-points` (S37), used in the book's proof of S36.

Let `0 < p < 1`, `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`) and, for an integer `j`,
`κ_j = ln(1/q) / ln(1/(1 - q^j))` (`s037Kappa`), so that `(1 - q^j)^{κ_j L} = 1/n`. Suppose `j`
satisfies

* (K1) `j (1 - q/(1-q^j)²) ≥ 3/2`,
* (K2) `j q^{j-1}/(1-q^j)² ≤ 1/2`.

**Lemma 37** (`S037_cover`). There is a constant `B` (depending only on `p` and `j`) such that
for every `n ≥ 1`, every set `R` of `r ≤ (3/4) j κ_j L` points and every set `Π` of
`N ≥ n/4` points, with
the arrows from `R` to `Π` present independently with probability `p` (coordinates
`Fin r × Fin N`), the probability that no `j`-subset `J ⊆ Π` receives an arrow from every point of
`R` is at most `B / √n`.

Verified as stated (`B = (4j)^j + (j+1) 2^j (8j)^j`, valid for every `n ≥ 1`). The proof is the
book's: Chebyshev (`pr_eq_zero_le`), `E X = C(N,j)(1-q^j)^r`, the pairs grouped by `i = |J ∩ J'|`
(here the count of `J'` with `|J ∩ J'| = i` is bounded by `C(j,i) C(N,j-i)`, which gives the
book's `w_i ≤ C(j,i)(j/(N-j))^i`), `g_i^r ≤ n^{e_i}`, and `i - e_i ≥ 1/2` from (K1), (K2) and the
concavity of `m ↦ j - m - j q^m/(1-q^j)²`, done discretely (`s037_min_le`). The book's (K3) is not
needed here (it is used in stage 3 of S36). `j ≥ 2` follows from (K1).
-/

namespace Modal.S037

open Modal.Random Finset Real

/-- `κ_j = ln(1/q) / ln(1/(1 - q^j))`. -/
noncomputable def s037Kappa (p : ℝ) (j : ℕ) : ℝ :=
  Real.log (1 / (1 - p)) / Real.log (1 / (1 - (1 - p) ^ j))

/-! ## A discrete concavity lemma -/

/-- A sequence with antitone differences is at least `min (h 1) (h K)` on `[1, K]`. -/
lemma s037_min_le (h : ℕ → ℝ) (hanti : ∀ k k', k ≤ k' → h (k' + 1) - h k' ≤ h (k + 1) - h k)
    {m K : ℕ} (h1 : 1 ≤ m) (hK : m ≤ K) : min (h 1) (h K) ≤ h m := by
  by_cases hd : 0 ≤ h m - h (m - 1)
  · have : ∀ d, d ≤ m - 1 → h 1 ≤ h (1 + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd'
        have := hanti (1 + d) (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at this
        rw [show 1 + (d + 1) = 1 + d + 1 by ring]
        linarith [ih (by omega)]
    have := this (m - 1) le_rfl
    rw [show 1 + (m - 1) = m by omega] at this
    exact (min_le_left _ _).trans this
  · push Not at hd
    have : ∀ d, m + d ≤ K → h (m + d) ≤ h m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd'
        have := hanti (m - 1) (m + d) (by omega)
        rw [show m - 1 + 1 = m by omega] at this
        rw [show m + (d + 1) = m + d + 1 by ring]
        linarith [ih (by omega)]
    have := this (K - m) (by omega)
    rw [show m + (K - m) = K by omega] at this
    exact (min_le_right _ _).trans this

/-! ## Counting pairs by their intersection -/

section Count

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The `j`-sets `J'` meeting a given `j`-set `J` in `i` points number at most `C(j,i) C(N,j-i)`. -/
lemma s037_card_fiber {j : ℕ} (J : Finset D) (hJ : J.card = j) (i : ℕ) :
    (((univ : Finset D).powersetCard j).filter fun J' => (J ∩ J').card = i).card ≤
      j.choose i * (Fintype.card D).choose (j - i) := by
  classical
  let g : Finset D → Finset D × Finset D := fun J' => (J ∩ J', J' \ J)
  have hinj : Set.InjOn g ↑(((univ : Finset D).powersetCard j).filter
      fun J' => (J ∩ J').card = i) := by
    intro A _ B _ hAB
    have h1 : J ∩ A = J ∩ B := congrArg Prod.fst hAB
    have h2 : A \ J = B \ J := congrArg Prod.snd hAB
    ext d
    by_cases hd : d ∈ J
    · have := congrArg (d ∈ ·) h1; simpa [hd] using this
    · have := congrArg (d ∈ ·) h2; simpa [hd] using this
  have hmaps : ∀ A ∈ ((univ : Finset D).powersetCard j).filter (fun J' => (J ∩ J').card = i),
      g A ∈ J.powersetCard i ×ˢ (univ : Finset D).powersetCard (j - i) := by
    intro A hA
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hA
    simp only [g, mem_product, mem_powersetCard, inter_subset_left, true_and, subset_univ]
    refine ⟨hA.2, ?_⟩
    have := card_sdiff_add_card_inter A J
    rw [inter_comm] at this
    omega
  have := card_le_card_of_injOn g hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard, hJ, card_univ] at this
  exact this

end Count

/-! ## Ratios of binomial coefficients -/

/-- `C(N, j - i) ≤ C(N, j) (j/(N-j))^i` for `j < N`. -/
lemma s037_choose_ratio {N j : ℕ} (hjN : j < N) (i : ℕ) (hi : i ≤ j) :
    ((N.choose (j - i) : ℕ) : ℝ) ≤ (N.choose j : ℝ) * ((j : ℝ) / (N - j)) ^ i := by
  have hNj : (0 : ℝ) < N - j := by
    have : (j : ℝ) < N := by exact_mod_cast hjN
    linarith
  induction i with
  | zero => simp
  | succ i ih =>
    have ih := ih (by omega)
    set k := j - (i + 1) with hk
    have hk1 : j - i = k + 1 := by omega
    have e := Nat.choose_succ_right_eq N k
    have e' : ((N.choose (k + 1) : ℕ) : ℝ) * (k + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
      have hkN : k ≤ N := by omega
      exact_mod_cast (by rw [e]; push_cast [Nat.cast_sub hkN]; ring :
        ((N.choose (k + 1) * (k + 1) : ℕ) : ℝ) = (N.choose k : ℝ) * ((N : ℝ) - k))
    rw [hk1] at ih
    have hkj : (k : ℝ) + 1 ≤ j := by
      have : k + 1 ≤ j := by omega
      exact_mod_cast this
    have hNk : (N : ℝ) - j ≤ N - k := by
      have : (k : ℝ) ≤ j := by linarith
      linarith
    have h0 : (0 : ℝ) ≤ N.choose (k + 1) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ N.choose k := Nat.cast_nonneg _
    have hrat : (0 : ℝ) ≤ (j : ℝ) / (N - j) := by positivity
    -- `C(N,k) (N - j) ≤ C(N,k) (N - k) = C(N,k+1)(k+1) ≤ C(N,k+1) j`
    have step : (N.choose k : ℝ) ≤ N.choose (k + 1) * ((j : ℝ) / (N - j)) := by
      rw [mul_div_assoc', le_div_iff₀ hNj]
      calc (N.choose k : ℝ) * (N - j) ≤ (N.choose k : ℝ) * (N - k) :=
            mul_le_mul_of_nonneg_left hNk h0'
        _ = N.choose (k + 1) * (k + 1) := e'.symm
        _ ≤ N.choose (k + 1) * j := mul_le_mul_of_nonneg_left hkj h0
    calc (N.choose k : ℝ) ≤ N.choose (k + 1) * ((j : ℝ) / (N - j)) := step
      _ ≤ (N.choose j : ℝ) * ((j : ℝ) / (N - j)) ^ i * ((j : ℝ) / (N - j)) :=
          mul_le_mul_of_nonneg_right ih hrat
      _ = _ := by rw [pow_succ, mul_assoc]

/-! ## The analytic bounds

Here `q = 1 - p` is a parameter with `0 < q < 1`. -/

section Analysis

variable {q : ℝ}

/-- `g_i^r ≤ n^{e_i}`: with `t = q^j`, `a = 1 - t`, `b_i = 1 - 2t + q^{2j-i}`, if
`r ln(1/a) ≤ j ln n`, then `(b_i/a²)^r ≤ exp(j q^{j-i}/a² · ln n)`. -/
lemma s037_g_le (hq0 : 0 < q) (hq1 : q < 1) {j i r : ℕ} (hj : 1 ≤ j) (hi : i ≤ j) {n : ℝ}
    (hr : (r : ℝ) * Real.log (1 / (1 - q ^ j)) ≤ j * Real.log n) :
    ((1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2) ^ r ≤
      Real.exp (j * q ^ (j - i) / (1 - q ^ j) ^ 2 * Real.log n) := by
  have ht0 : 0 < q ^ j := pow_pos hq0 j
  have ht1 : q ^ j < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have ha : 0 < 1 - q ^ j := by linarith
  have ha2 : 0 < (1 - q ^ j) ^ 2 := by positivity
  have hsplit : q ^ (2 * j - i) = q ^ j * q ^ (j - i) := by
    rw [← pow_add]; congr 1; omega
  have hu0 : 0 ≤ q ^ (j - i) := pow_nonneg hq0.le _
  have htu : q ^ j * q ^ j ≤ q ^ j * q ^ (j - i) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) ht0.le
  have hb0 : 0 ≤ (1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2 := by
    rw [hsplit]; apply div_nonneg _ ha2.le; nlinarith
  have hb : (1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2 ≤
      Real.exp (q ^ j * q ^ (j - i) / (1 - q ^ j) ^ 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [hsplit, div_add_one ha2.ne', div_le_div_iff_of_pos_right ha2]
    nlinarith
  have hlog : q ^ j ≤ Real.log (1 / (1 - q ^ j)) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_sub_one_of_pos ha
    linarith
  have h1 : (r : ℝ) * q ^ j ≤ j * Real.log n :=
    le_trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)) hr
  calc ((1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2) ^ r
      ≤ (Real.exp (q ^ j * q ^ (j - i) / (1 - q ^ j) ^ 2)) ^ r := pow_le_pow_left₀ hb0 hb r
    _ = Real.exp (r * (q ^ j * q ^ (j - i) / (1 - q ^ j) ^ 2)) :=
        by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (j * q ^ (j - i) / (1 - q ^ j) ^ 2 * Real.log n) := by
        apply Real.exp_le_exp.2
        have e1 : (r : ℝ) * (q ^ j * q ^ (j - i) / (1 - q ^ j) ^ 2) =
            (r * q ^ j) * (q ^ (j - i) / (1 - q ^ j) ^ 2) := by ring
        have e2 : (j : ℝ) * q ^ (j - i) / (1 - q ^ j) ^ 2 * Real.log n =
            (j * Real.log n) * (q ^ (j - i) / (1 - q ^ j) ^ 2) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The exponent: `i - j q^{j-i}/a² ≥ 1/2` for `1 ≤ i ≤ j - 1`, from (K1), (K2). -/
lemma s037_exponent (hq0 : 0 < q) (hq1 : q < 1) {j i : ℕ} (hi1 : 1 ≤ i) (hij : i + 1 ≤ j)
    (hK1 : 3 / 2 ≤ j * (1 - q / (1 - q ^ j) ^ 2))
    (hK2 : j * q ^ (j - 1) / (1 - q ^ j) ^ 2 ≤ 1 / 2) :
    1 / 2 ≤ i - j * q ^ (j - i) / (1 - q ^ j) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (j : ℝ) / (1 - q ^ j) ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have ec : ∀ m : ℕ, (j : ℝ) * q ^ m / (1 - q ^ j) ^ 2 = c * q ^ m := fun m => by
    rw [hc]; ring
  let h : ℕ → ℝ := fun m => j - m - c * q ^ m
  have hanti : ∀ k k', k ≤ k' → h (k' + 1) - h k' ≤ h (k + 1) - h k := by
    intro k k' hkk
    simp only [h]
    push_cast
    have := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hkk) hc0
    rw [pow_succ, pow_succ]
    nlinarith
  have hm := s037_min_le h hanti (m := j - i) (K := j - 1) (by omega) (by omega)
  have h1 : 1 / 2 ≤ h 1 := by
    simp only [h, pow_one, Nat.cast_one]
    have e : (j : ℝ) * (1 - q / (1 - q ^ j) ^ 2) = j - c * q := by
      have := ec 1
      rw [pow_one] at this
      rw [mul_sub, mul_one, ← mul_div_assoc, this]
    linarith
  have hK : 1 / 2 ≤ h (j - 1) := by
    simp only [h]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    rw [ec] at hK2
    push_cast
    linarith
  have := le_trans (le_min h1 hK) hm
  simp only [h] at this
  rw [Nat.cast_sub (by omega : i ≤ j)] at this
  rw [ec]
  linarith

/-- `n^{-1/2}` as an exponential. -/
lemma s037_exp_half {n : ℝ} (hn : 0 < n) : Real.exp (-(1 / 2) * Real.log n) = 1 / Real.sqrt n := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn, neg_mul, Real.exp_neg, one_div, mul_comm,
    one_div]

/-- **The middle terms**: for `1 ≤ i ≤ j - 1`, `N ≥ 2j`, `N ≥ n/4`,
`C(j,i) C(N,j-i)/C(N,j) · g_i^r ≤ 2^j (8j)^j / √n`. -/
lemma s037_middle (hq0 : 0 < q) (hq1 : q < 1) {j i r N : ℕ} (hi1 : 1 ≤ i) (hij : i + 1 ≤ j)
    (hK1 : 3 / 2 ≤ j * (1 - q / (1 - q ^ j) ^ 2))
    (hK2 : j * q ^ (j - 1) / (1 - q ^ j) ^ 2 ≤ 1 / 2) {n : ℝ} (hn : 1 ≤ n)
    (hN : n / 4 ≤ N) (hN2 : 2 * j ≤ N)
    (hr : (r : ℝ) * Real.log (1 / (1 - q ^ j)) ≤ j * Real.log n) :
    (j.choose i : ℝ) * ((N.choose (j - i) : ℝ) / N.choose j) *
        ((1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2) ^ r ≤
      2 ^ j * (8 * j) ^ j * (1 / Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have hjN : j < N := by omega
  have hC : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos hjN.le
  have hj2 : (2 * j : ℝ) ≤ N := by exact_mod_cast hN2
  have hNj : (n : ℝ) / 8 ≤ N - j := by linarith
  have hn8 : (0 : ℝ) < n / 8 := by positivity
  have hjr : (0 : ℝ) ≤ (j : ℝ) / (N - j) := div_nonneg (Nat.cast_nonneg j) (by linarith)
  have hrat : (j : ℝ) / (N - j) ≤ 8 * j / n := by
    rw [div_le_div_iff₀ (by linarith) hn0]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hratio : (N.choose (j - i) : ℝ) / N.choose j ≤ (8 * j / n) ^ i := by
    rw [div_le_iff₀ hC]
    refine le_trans (s037_choose_ratio hjN i (by omega)) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hjr hrat i) hC.le
  have hg := s037_g_le hq0 hq1 (j := j) (i := i) (r := r) (by omega) (by omega) hr
  have hex := s037_exponent hq0 hq1 hi1 hij hK1 hK2
  have hchoose : (j.choose i : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j i
  obtain ⟨e, he⟩ : ∃ e, e = (j : ℝ) * q ^ (j - i) / (1 - q ^ j) ^ 2 := ⟨_, rfl⟩
  rw [← he] at hg hex
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hpow : (8 * j / n) ^ i * Real.exp (e * Real.log n) ≤
      (8 * j) ^ j * Real.exp (-(1 / 2) * Real.log n) := by
    have e1 : (8 * j / n) ^ i = (8 * j) ^ i * Real.exp (-(i * Real.log n)) := by
      rw [div_pow, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn0, div_eq_mul_inv]
    rw [e1, mul_assoc, ← Real.exp_add]
    have h8 : (1 : ℝ) ≤ 8 * j := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith
    apply mul_le_mul (pow_le_pow_right₀ h8 (by omega)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    nlinarith
  have hg0 : 0 ≤ ((1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2) ^ r := by
    have ht : q ^ j * q ^ j ≤ q ^ (2 * j - i) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have : 0 ≤ 1 - 2 * q ^ j + q ^ (2 * j - i) := by nlinarith [sq_nonneg (1 - q ^ j)]
    positivity
  have hr0 : 0 ≤ (N.choose (j - i) : ℝ) / N.choose j := by positivity
  rw [← s037_exp_half hn0]
  calc (j.choose i : ℝ) * ((N.choose (j - i) : ℝ) / N.choose j) *
        ((1 - 2 * q ^ j + q ^ (2 * j - i)) / (1 - q ^ j) ^ 2) ^ r
      ≤ 2 ^ j * (8 * j / n) ^ i * Real.exp (e * Real.log n) :=
        mul_le_mul (mul_le_mul hchoose hratio hr0 (by positivity)) hg hg0 (by positivity)
    _ = 2 ^ j * ((8 * j / n) ^ i * Real.exp (e * Real.log n)) := by ring
    _ ≤ 2 ^ j * ((8 * j) ^ j * Real.exp (-(1 / 2) * Real.log n)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- **The first moment** `μ = C(N,j)(1-q^j)^r ≥ n^{j/4}/(4j)^j`, so `1/μ ≤ (4j)^j/√n`. -/
lemma s037_inv_mu (hq0 : 0 < q) (hq1 : q < 1) {j r N : ℕ} (hj : 2 ≤ j) {n : ℝ} (hn : 1 ≤ n)
    (hN : n / 4 ≤ N) (hjN : j ≤ N)
    (hr : (r : ℝ) * Real.log (1 / (1 - q ^ j)) ≤ 3 / 4 * j * Real.log n) :
    1 / ((N.choose j : ℝ) * (1 - q ^ j) ^ r) ≤ (4 * j) ^ j * (1 / Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht1 : q ^ j < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have ha : 0 < 1 - q ^ j := by linarith
  have hC : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos hjN
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have har : Real.exp (-(3 / 4 * j * Real.log n)) ≤ (1 - q ^ j) ^ r := by
    rw [← Real.exp_log (pow_pos ha r), Real.log_pow]
    apply Real.exp_le_exp.2
    rw [one_div, Real.log_inv] at hr
    linarith
  have hCN : (n / (4 * j)) ^ j ≤ N.choose j := by
    have h1 : (N : ℝ) ^ j ≤ N.choose j * (j : ℝ) ^ j := by
      exact_mod_cast pow_le_choose_mul_pow N j hjN
    have h2 : (n / (4 * j)) ^ j ≤ ((N : ℝ) / j) ^ j := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hj0]
      nlinarith
    calc (n / (4 * j)) ^ j ≤ ((N : ℝ) / j) ^ j := h2
      _ = (N : ℝ) ^ j / (j : ℝ) ^ j := div_pow _ _ _
      _ ≤ N.choose j := by rw [div_le_iff₀ (by positivity)]; exact h1
  have hnj : (n / (4 * j)) ^ j = Real.exp (j * Real.log n) / (4 * j) ^ j := by
    rw [Real.exp_natCast_mul, Real.exp_log hn0, div_pow]
  -- `μ ≥ exp((j/4) ln n)/(4j)^j`
  have hmu : Real.exp (j / 4 * Real.log n) / (4 * j) ^ j ≤ (N.choose j : ℝ) * (1 - q ^ j) ^ r := by
    have e : Real.exp (j / 4 * Real.log n) / (4 * j) ^ j =
        (Real.exp (j * Real.log n) / (4 * j) ^ j) * Real.exp (-(3 / 4 * j * Real.log n)) := by
      have h3 : Real.exp (j / 4 * Real.log n) =
          Real.exp (j * Real.log n) * Real.exp (-(3 / 4 * j * Real.log n)) := by
        rw [← Real.exp_add]; ring_nf
      rw [h3]; ring
    rw [e, ← hnj]
    exact mul_le_mul hCN har (Real.exp_pos _).le hC.le
  have hpos : 0 < Real.exp (j / 4 * Real.log n) / (4 * j) ^ j := by positivity
  calc 1 / ((N.choose j : ℝ) * (1 - q ^ j) ^ r)
      ≤ 1 / (Real.exp (j / 4 * Real.log n) / (4 * j) ^ j) :=
        one_div_le_one_div_of_le hpos hmu
    _ = (4 * j) ^ j * Real.exp (-(j / 4 * Real.log n)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ (4 * j) ^ j * Real.exp (-(1 / 2) * Real.log n) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
    _ = _ := by rw [s037_exp_half hn0]

end Analysis

/-! ## The second moment -/

section Moment

variable {p : ℝ}

/-- The inner sum of `E[X²]`, grouped by `i = |J ∩ J'|`. -/
lemma s037_inner_le (hp0 : 0 < p) (hp1 : p < 1) {r N j : ℕ} (J : Finset (Fin N))
    (hJ : J.card = j) :
    ∑ J' ∈ (univ : Finset (Fin N)).powersetCard j,
        pr p (fun x => Hits (S := Fin r) J x ∧ Hits J' x) ≤
      ∑ i ∈ range (j + 1), (j.choose i * N.choose (j - i) : ℝ) *
        (1 - 2 * (1 - p) ^ j + (1 - p) ^ (2 * j - i)) ^ r := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set F : ℕ → ℝ := fun i => (1 - 2 * (1 - p) ^ j + (1 - p) ^ (2 * j - i)) ^ r with hF
  have hterm : ∀ J' ∈ (univ : Finset (Fin N)).powersetCard j,
      pr p (fun x => Hits (S := Fin r) J x ∧ Hits J' x) = F (J ∩ J').card := by
    intro J' hJ'
    rw [mem_powersetCard] at hJ'
    rw [pr_hits_both, Fintype.card_fin, hF]
    have hu := card_union_add_card_inter J J'
    have hi : (J ∩ J').card ≤ j := hJ ▸ card_le_card inter_subset_left
    congr 2
    · rw [hJ, hJ'.2]; ring
    · congr 1; omega
  rw [sum_congr rfl hterm]
  have hmaps : ∀ J' ∈ (univ : Finset (Fin N)).powersetCard j, (J ∩ J').card ∈ range (j + 1) :=
    fun J' _ => mem_range.2 (Nat.lt_succ_of_le (hJ ▸ card_le_card inter_subset_left))
  rw [← sum_fiberwise_of_maps_to' hmaps F]
  refine sum_le_sum fun i hi => ?_
  rw [sum_const, nsmul_eq_mul]
  have hF0 : 0 ≤ F i := by
    rw [hF]
    by_cases hij : i ≤ j
    · have ht : (1 - p) ^ j * (1 - p) ^ j ≤ (1 - p) ^ (2 * j - i) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one hq0.le hq1 (by omega)
      have : 0 ≤ 1 - 2 * (1 - p) ^ j + (1 - p) ^ (2 * j - i) := by
        nlinarith [sq_nonneg (1 - (1 - p) ^ j)]
      positivity
    · exact absurd (mem_range.1 hi) (by omega)
  apply mul_le_mul_of_nonneg_right _ hF0
  have := s037_card_fiber J hJ i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

end Moment

/-! ## Lemma 37 -/

/-- **Lemma 37.** Under (K1) and (K2) there is a constant `B` such that for every `n ≥ 1`,
`r ≤ (3/4) j κ_j L` and `N ≥ n/4`, the probability that no `j`-subset of the `N` points receives
an arrow from each of the `r` points is at most `B/√n`. -/
theorem S037_cover {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ)
    (hK1 : 3 / 2 ≤ j * (1 - (1 - p) / (1 - (1 - p) ^ j) ^ 2))
    (hK2 : j * (1 - p) ^ (j - 1) / (1 - (1 - p) ^ j) ^ 2 ≤ 1 / 2) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r N : ℕ,
      (r : ℝ) ≤ 3 / 4 * j * s037Kappa p j * coverL p n → (n : ℝ) / 4 ≤ N →
      pr p (fun x : Fin r × Fin N → Bool =>
        ¬ ∃ J : Finset (Fin N), J.card = j ∧ ∀ s, ∃ d ∈ J, x (s, d) = true) ≤
        B / Real.sqrt n := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  -- `j ≥ 2`
  have hj : 2 ≤ j := by
    by_contra hj
    have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    have : 0 ≤ (1 - p) / (1 - (1 - p) ^ j) ^ 2 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ht1 : (1 - p) ^ j < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have ha : 0 < 1 - (1 - p) ^ j := by linarith
  have hla : 0 < Real.log (1 / (1 - (1 - p) ^ j)) := by
    apply Real.log_pos; rw [lt_div_iff₀ ha]; linarith [pow_pos hq0 j]
  have hlq : 0 < Real.log (1 / (1 - p)) := by
    apply Real.log_pos; rw [lt_div_iff₀ hq0]; linarith
  set c : ℝ := 2 ^ j * (8 * j) ^ j with hc
  refine ⟨(4 * j) ^ j + (j + 1) * c, fun n hn r N hr hN => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hc0 : 0 ≤ c := by positivity
  have hpr0 := pr_nonneg hp0.le hp1.le (fun x : Fin r × Fin N → Bool =>
    ¬ ∃ J : Finset (Fin N), J.card = j ∧ ∀ s, ∃ d ∈ J, x (s, d) = true)
  have hpr1 : pr p (fun x : Fin r × Fin N → Bool =>
      ¬ ∃ J : Finset (Fin N), J.card = j ∧ ∀ s, ∃ d ∈ J, x (s, d) = true) ≤ 1 := by
    have := pr_mono (p := p) hp0.le hp1.le (A := fun x : Fin r × Fin N → Bool =>
      ¬ ∃ J : Finset (Fin N), J.card = j ∧ ∀ s, ∃ d ∈ J, x (s, d) = true)
      (B := fun _ => True) fun _ _ => trivial
    rwa [pr_true] at this
  -- the condition on `r` in the form `r ln(1/a) ≤ (3/4) j ln n`
  have hr' : (r : ℝ) * Real.log (1 / (1 - (1 - p) ^ j)) ≤ 3 / 4 * j * Real.log n := by
    have e : 3 / 4 * j * s037Kappa p j * coverL p n * Real.log (1 / (1 - (1 - p) ^ j)) =
        3 / 4 * j * Real.log n := by
      rw [s037Kappa, coverL, Real.logb]; field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_right hr hla.le
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnR
  by_cases hsmall : (n : ℝ) < 8 * j
  · -- small `n`: the bound is at least `1`
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : Real.sqrt n ≤ 4 * j := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h2 : (4 * j : ℝ) ≤ (4 * j) ^ j := by
      calc (4 * j : ℝ) = (4 * j) ^ 1 := (pow_one _).symm
        _ ≤ (4 * j) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
    have : 1 ≤ ((4 * j) ^ j + (j + 1) * c) / Real.sqrt n := by
      rw [le_div_iff₀ hsq]; nlinarith
    linarith
  push Not at hsmall
  have hN2 : 2 * j ≤ N := by
    have : (2 * j : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hjN : j ≤ N := by omega
  -- the count `X` and its moments
  set X := coverCount (S := Fin r) (D := Fin N) j with hX
  have hzero : pr p (fun x : Fin r × Fin N → Bool =>
      ¬ ∃ J : Finset (Fin N), J.card = j ∧ ∀ s, ∃ d ∈ J, x (s, d) = true) =
      pr p (fun x => X x = 0) :=
    pr_congr fun x => by rw [hX, coverCount_eq_zero_iff]; rfl
  have hC : (0 : ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos hjN
  have hμ : ex p X = (N.choose j : ℝ) * (1 - (1 - p) ^ j) ^ r := by
    rw [hX, ex_coverCount]
    rw [sum_congr rfl fun Q hQ => by
      rw [pr_hits, (mem_powersetCard.1 hQ).2, Fintype.card_fin]]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  set μ := ex p X with hμdef
  have hμ0 : 0 < μ := by rw [hμ]; exact mul_pos hC (pow_pos ha r)
  have hsec := pr_eq_zero_le hp0.le hp1.le X hμ0
  -- `E[X²] ≤ C(N,j) S`
  set b : ℕ → ℝ := fun i => 1 - 2 * (1 - p) ^ j + (1 - p) ^ (2 * j - i) with hb
  have hE2 : ex p (fun x => X x ^ 2) ≤ (N.choose j : ℝ) *
      ∑ i ∈ range (j + 1), (j.choose i * N.choose (j - i) : ℝ) * b i ^ r := by
    rw [hX, ex_coverCount_sq]
    calc _ ≤ ∑ J ∈ (univ : Finset (Fin N)).powersetCard j,
          ∑ i ∈ range (j + 1), (j.choose i * N.choose (j - i) : ℝ) * b i ^ r :=
          sum_le_sum fun J hJ => s037_inner_le hp0 hp1 J (mem_powersetCard.1 hJ).2
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the ratio as a sum of terms `T_i`
  set T : ℕ → ℝ := fun i => (j.choose i : ℝ) * ((N.choose (j - i) : ℝ) / N.choose j) *
    (b i / (1 - (1 - p) ^ j) ^ 2) ^ r with hT
  have hratio : (N.choose j : ℝ) *
      (∑ i ∈ range (j + 1), (j.choose i * N.choose (j - i) : ℝ) * b i ^ r) / μ ^ 2 =
      ∑ i ∈ range (j + 1), T i := by
    rw [hμ, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [hT, div_pow, mul_pow, ← pow_mul]
    field_simp
    ring
  -- the terms
  have hTj : T j = 1 / μ := by
    have hbj : b j = 1 - (1 - p) ^ j := by
      simp only [hb, show 2 * j - j = j by omega]; ring
    have e1 : b j / (1 - (1 - p) ^ j) ^ 2 = (1 - (1 - p) ^ j)⁻¹ := by
      rw [hbj, sq, div_mul_eq_div_div, div_self ha.ne', one_div]
    simp only [hT, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.choose_zero_right, e1, inv_pow, hμ]
    field_simp
  have hTb : ∀ i ∈ range (j + 1), T i ≤ (if i = 0 then 1 else 0) + (if i = j then 1 / μ else 0) +
      c * (1 / Real.sqrt n) := by
    intro i hi
    have hi' := mem_range.1 hi
    have hcn : 0 ≤ c * (1 / Real.sqrt n) := by positivity
    by_cases h0 : i = 0
    · subst h0
      have hb0 : b 0 = (1 - (1 - p) ^ j) ^ 2 := by
        simp only [hb, Nat.sub_zero, show 2 * j = j + j by ring, pow_add]; ring
      have : T 0 = 1 := by
        simp only [hT, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hb0,
          div_self (pow_pos ha 2).ne', one_pow, mul_one]
        exact div_self hC.ne'
      rw [this, if_pos rfl, if_neg (by omega)]; linarith
    by_cases hjj : i = j
    · rw [hjj, hTj, if_neg (by omega), if_pos rfl]; linarith
    · rw [if_neg h0, if_neg hjj, zero_add, zero_add]
      have hjl := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hlogn
      exact s037_middle hq0 hq1 (by omega) (by omega) hK1 hK2 hnR hN hN2 (by linarith)
  have hsum : ∑ i ∈ range (j + 1), T i ≤ 1 + 1 / μ + (j + 1) * (c * (1 / Real.sqrt n)) := by
    refine (sum_le_sum hTb).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' (range (j + 1)) 0,
      sum_ite_eq' (range (j + 1)) j, if_pos (mem_range.2 (by omega)),
      if_pos (mem_range.2 (by omega)), sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  have hinv := s037_inv_mu hq0 hq1 hj hnR hN hjN hr'
  rw [← hμ] at hinv
  have hE2' : ex p (fun x => X x ^ 2) / μ ^ 2 ≤ ∑ i ∈ range (j + 1), T i := by
    rw [← hratio]
    exact div_le_div_of_nonneg_right hE2 (sq_nonneg _)
  rw [hzero]
  calc pr p (fun x => X x = 0) ≤ ex p (fun x => X x ^ 2) / μ ^ 2 - 1 := hsec
    _ ≤ 1 / μ + (j + 1) * (c * (1 / Real.sqrt n)) := by linarith
    _ ≤ (4 * j) ^ j * (1 / Real.sqrt n) + (j + 1) * (c * (1 / Real.sqrt n)) := by linarith
    _ = ((4 * j) ^ j + (j + 1) * c) / Real.sqrt n := by ring

end Modal.S037
