import Maths.Random.S235Upper

/-!
# S235(a), part 2: the first-moment sum of `ψ₃` tends to `0` at almost all sizes

`T*(n) = s235T n` is the sum of `Maths/Random/S235Upper.lean`. With `u = n 2^{-k}`,
`P_k = (u/2)^k e^{-u/2}/k!` (`PP`), `X = 2^k`, as in `Maths/Random/S232Sum.lean`:

* `4^k ≤ n`: only quadruples; `s232_regI`.
* `4^k > n` (`s235_regII`): outside the main range the bounds `s232_termB`, `s232_termC` for the
  quadruples. In the main range, where `n 2^{-j} ≥ 32 ln n` the quadruples, with
  `e ≤ (e/16) k P_k 2^{-j}` (`s235_quad_le`: `s232_termA` and `exp(-n 2^{-j-4}) ≤ n^{-2}`), and
  where `n 2^{-j} < 32 ln n` the cores, with `e^κ ≤ (e/2) k n P_k 2^{-j}` (`s235_core_le`: the
  core term is at most `8/n` times the base of `s232_base`); the second sum is at most
  `2 · 32 ln n/n` by telescoping (`s235_geo`).
* So the main term is `e k P_k (1/8 + 32 ln n) ≤ 65e k² P_k`, and at the sizes outside `s228Exc`
  `k² P_k ≤ 400/k² + 256 (2023/2048)^k` (`s235_M_le`).
* `s235_T_tendsto`: `T*(n) → 0` along the sizes outside `s228Exc`.

This replaces the book's transfer of the steps 1–4 of Theorem 228 (with the factor
`min(1, n e^{-a/4})`) by cruder direct estimates; no rate, and the bound `O(log n)` inside the
window is not verified.
-/

namespace Modal.S235

open Modal.S228 Modal.S232 Modal.Random Finset Real Filter Topology

/-- The term of the cores. -/
noncomputable def s235c (n k j : ℕ) : ℝ :=
  (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1).choose j : ℝ) * s235_pi n k (j + 1)

lemma s235_pi_nonneg' (n k m : ℕ) : 0 ≤ s235_pi n k m := by
  unfold s235_pi
  have := half_pow_le_one k
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma s235c_nonneg (n k j : ℕ) : 0 ≤ s235c n k j := by
  unfold s235c
  have := s235_pi_nonneg' n k (j + 1)
  positivity

open Classical in
lemma s235_Qgq (n k : ℕ) :
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s235_gq n k =
      ∑ j ∈ range (n - k - 2 + 1),
        (if s235_uc n k j then 0 else s232e false false n k j) := by
  classical
  unfold s235_gq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hu : s235_uc n k j
  · simp only [hu, ↓reduceIte]; ring
  · simp only [hu, ↓reduceIte]
    unfold s232e s232f
    ring

open Classical in
lemma s235_Rgc (n k : ℕ) :
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k =
      ∑ j ∈ range (n - k - 1 + 1), (if s235_uc n k j then s235c n k j else 0) := by
  classical
  unfold s235_gc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hu : s235_uc n k j
  · simp only [hu, ↓reduceIte]
    unfold s235c
    ring
  · simp only [hu, ↓reduceIte]; ring

/-! ## The main range -/

/-- **The quadruples where `n 2^{-j} ≥ 32 ln n`.** -/
lemma s235_quad_le (n k j : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hA1 : k + j + 2 ≤ 2 ^ k)
    (hA2 : 4 * (k + j + 2) ≤ n) (hl : 32 * Real.log n * 2 ^ j ≤ (n : ℝ)) :
    s232e false false n k j ≤ exp 1 / 16 * k * PP n k * (1 / 2 : ℝ) ^ j := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := s232_termA false false n k j hk hA1 hA2
  simp only [cD, cE, Bool.false_eq_true, ite_false, mul_one] at h
  refine h.trans ?_
  have hP := PP_nonneg n k
  have h2j : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hpj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have hy : 2 * Real.log n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (j + 4) := by
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ (j + 4) = n * (1 / 2 : ℝ) ^ j / 16 := by
      rw [pow_add]; norm_num; ring
    rw [e, le_div_iff₀ (by norm_num)]
    have h3 := mul_le_mul_of_nonneg_right hl hpj.le
    have h4 : 32 * Real.log n * 2 ^ j * (1 / 2 : ℝ) ^ j = 32 * Real.log n := by
      rw [mul_assoc, h2j, mul_one]
    linarith
  have hexp : exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤ 1 / (n : ℝ) ^ 2 := by
    have h1 : exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))) ≤ exp (-(2 * Real.log n)) :=
      exp_le_exp.2 (by linarith)
    have h2 : exp (-(2 * Real.log n)) = 1 / (n : ℝ) ^ 2 := by
      rw [exp_neg, show (2 : ℝ) * Real.log n = Real.log n + Real.log n by ring, exp_add,
        exp_log hn0]
      rw [one_div, sq]
    linarith
  calc exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k *
        ((1 / 2 : ℝ) ^ j * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ (j + 4))))
      ≤ exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * ((1 / 2 : ℝ) ^ j * (1 / (n : ℝ) ^ 2)) := by
        gcongr
    _ = _ := by field_simp

/-- **The cores in the main range.** -/
lemma s235_core_le (n k j : ℕ) (hA1 : k + j + 2 ≤ 2 ^ k) (hA2 : 4 * (k + j + 2) ≤ n) :
    s235c n k j ≤ exp 1 / 2 * k * n * PP n k * (1 / 2 : ℝ) ^ j := by
  have hbase := s232_base n k j hA1 hA2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨N, hN⟩ : ∃ N, N = n - k - 2 := ⟨_, rfl⟩
  have e1 : n - k - 1 = N + 1 := by omega
  have e2 : n - (k + (j + 1)) = N - j + 1 := by omega
  have hjN : j ≤ N := by omega
  have hch : ((N.choose j : ℕ) : ℝ) * ((N : ℝ) + 1) =
      ((N + 1).choose j : ℝ) * ((N : ℝ) + 1 - j) := by
    have := Nat.choose_mul_succ_eq N j
    have h2 : ((N.choose j * (N + 1) : ℕ) : ℝ) = (((N + 1).choose j * (N + 1 - j) : ℕ) : ℝ) := by
      rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
    push_cast at h2
    exact h2
  have hNj : (n : ℝ) / 2 ≤ (N : ℝ) + 1 - j := by
    have : n ≤ 2 * (N + 1 - j) := by omega
    have h2 : (n : ℝ) ≤ 2 * ((N + 1 - j : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith
  have hε0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by
    have := half_pow_le_one k
    linarith
  have hε1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith
  -- the core term is at most `8/n` times the base
  have hle : s235c n k j ≤ 8 / n * (A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j) := by
    unfold s235c s235_pi A1 BB
    rw [e1, e2, ← hN]
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
    rw [← hε] at hε0 hε1 ⊢
    have hpw : (1 / 2 : ℝ) ^ ((k + (j + 1)) * k + 2 * (j + 1)) =
        4 * ((1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ k) ^ j) := by
      have hA : (k + (j + 1)) * k + 2 * (j + 1) = (k ^ 2 + k) + 2 * (j + 1) + k * j := by ring
      have h1 : (1 / 2 : ℝ) ^ ((k ^ 2 + k) + 2 * (j + 1) + k * j) =
          (1 / 2 : ℝ) ^ (k ^ 2 + k) * ((1 / 2 : ℝ) ^ 2) ^ (j + 1) * ((1 / 2 : ℝ) ^ k) ^ j := by
        rw [pow_add, pow_add, pow_mul, pow_mul]
      have h2 : (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) = (1 / 2 : ℝ) ^ (k ^ 2 + k) * (1 / 2 : ℝ) ^ 2 :=
        pow_add _ _ _
      rw [hA, h1, h2, show ((1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num]
      ring
    rw [hpw]
    obtain ⟨pw, hpwd⟩ : ∃ pw : ℝ, pw = (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) *
      ((1 / 2 : ℝ) ^ k) ^ j := ⟨_, rfl⟩
    have hpw0 : 0 ≤ pw := by rw [hpwd]; positivity
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have he0 : 0 ≤ ε ^ (N - j) := pow_nonneg hε0 _
    have hC0 : (0 : ℝ) ≤ ((N + 1).choose j : ℝ) := Nat.cast_nonneg _
    have hlhs : (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((N + 1).choose j : ℝ) *
        (4 * ((1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ k) ^ j) *
          ε ^ (N - j + 1)) =
        X * pw * ε ^ (N - j) * ((N + 1).choose j : ℝ) * (4 * ε) := by
      rw [hX, hpwd, pow_succ]; ring
    have hrhs : 8 / (n : ℝ) * ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) *
          ((N.choose j : ℝ) * ((1 / 2 : ℝ) ^ k) ^ j * ε ^ (N - j))) =
        X * pw * ε ^ (N - j) * ((N + 1).choose j : ℝ) * (8 / n * ((N : ℝ) + 1 - j)) := by
      have : 8 / (n : ℝ) * ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) *
          (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) *
            ((N.choose j : ℝ) * ((1 / 2 : ℝ) ^ k) ^ j * ε ^ (N - j))) =
          X * pw * ε ^ (N - j) * (8 / n) * ((N.choose j : ℝ) * ((N : ℝ) + 1)) := by
        rw [hX, hpwd]; push_cast; ring
      rw [this, hch]; ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h8 : 4 ≤ 8 / (n : ℝ) * ((N : ℝ) + 1 - j) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn0]; linarith
    linarith
  refine hle.trans ?_
  calc 8 / (n : ℝ) * (A1 n k * (1 / 4 : ℝ) ^ (j + 1) * BB (n - k - 2) k j)
      ≤ 8 / (n : ℝ) * (exp 1 / 16 * k * (n : ℝ) ^ 2 * PP n k * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by field_simp; ring

/-- `∑_{j : n < λ 2^j} 2^{-j} ≤ 2 λ/n`. -/
lemma s235_geo (n M : ℕ) (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ j ∈ range M, (if (n : ℝ) < lam * 2 ^ j then (1 / 2 : ℝ) ^ j else 0) ≤ 2 * (lam / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set g : ℕ → ℝ := fun j => min ((1 / 2 : ℝ) ^ j) (lam / n) with hg
  have hmono : ∀ j, g (j + 1) ≤ g j := fun j => by
    simp only [hg]
    refine min_le_min ?_ le_rfl
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
  have hterm : ∀ j ∈ range M, (if (n : ℝ) < lam * 2 ^ j then (1 / 2 : ℝ) ^ j else 0) ≤
      2 * (g j - g (j + 1)) := by
    intro j _
    split_ifs with h
    · have h2j : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have hpj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      have h1 : (1 / 2 : ℝ) ^ j ≤ lam / n := by
        rw [le_div_iff₀ hn0]
        have h3 := mul_lt_mul_of_pos_right h hpj
        have h4 : lam * 2 ^ j * (1 / 2 : ℝ) ^ j = lam := by rw [mul_assoc, h2j, mul_one]
        linarith
      have h2 : (1 / 2 : ℝ) ^ (j + 1) ≤ lam / n :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans h1
      simp only [hg]
      rw [min_eq_left h1, min_eq_left h2, pow_succ]
      linarith
    · have := hmono j
      linarith
  calc ∑ j ∈ range M, (if (n : ℝ) < lam * 2 ^ j then (1 / 2 : ℝ) ^ j else 0)
      ≤ ∑ j ∈ range M, 2 * (g j - g (j + 1)) := Finset.sum_le_sum hterm
    _ = 2 * (g 0 - g M) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 2 * (lam / n) := by
        have h0 : g 0 ≤ lam / n := min_le_right _ _
        have hM : 0 ≤ g M ∨ lam / n ≤ g M := by
          simp only [hg]
          rcases le_total ((1 / 2 : ℝ) ^ M) (lam / n) with h | h
          · left; rw [min_eq_left h]; positivity
          · right; rw [min_eq_right h]
        have hln : 0 ≤ lam / n := by positivity
        rcases hM with h | h
        · linarith
        · linarith

/-! ## Regime II -/

/-- The main term of regime II. -/
noncomputable def s235M (n k : ℕ) : ℝ := exp 1 * k * PP n k * (1 / 8 + 32 * Real.log n)

/-- **Regime II.** -/
lemma s235_regII (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hn4 : n < 4 ^ k) (hn : 32 ≤ n) :
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s235_gq n k +
        (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k ≤
      s235M n k + n * (((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3))) +
        n * (55 * (n : ℝ) ^ 3 * r8 ^ n) := by
  classical
  rw [s235_Qgq, s235_Rgc]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP := PP_nonneg n k
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = exp 1 / 16 * k * PP n k := ⟨_, rfl⟩
  obtain ⟨fB, hfBd⟩ : ∃ fB : ℝ, fB = ((2 : ℝ) ^ k) ^ 6 * exp (-((2 : ℝ) ^ k / 3)) := ⟨_, rfl⟩
  obtain ⟨fC, hfCd⟩ : ∃ fC : ℝ, fC = 55 * (n : ℝ) ^ 3 * r8 ^ n := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hfB : 0 ≤ fB := by rw [hfBd]; positivity
  have hfC : 0 ≤ fC := by rw [hfCd]; have := r8_pos; positivity
  rw [← hfBd, ← hfCd]
  -- the quadruples
  have hq : ∀ j ∈ range (n - k - 2 + 1),
      (if s235_uc n k j then 0 else s232e false false n k j) ≤
        c * (1 / 2 : ℝ) ^ j + fB + fC := by
    intro j _
    have hcA : 0 ≤ c * (1 / 2 : ℝ) ^ j := by positivity
    by_cases hu : s235_uc n k j
    · simp only [hu, ↓reduceIte]; linarith
    · simp only [hu, ↓reduceIte]
      by_cases hb : 2 ^ k < k + j + 2
      · have := s232_termB false false n k j hn4 hb
        rw [← hfBd] at this; linarith
      · push Not at hb
        by_cases hcc : n < 4 * (k + j + 2)
        · have := s232_termC false false n k j hn hkn hb hcc
          rw [← hfCd] at this; linarith
        · push Not at hcc
          have hl : 32 * Real.log n * 2 ^ j ≤ (n : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hu ⟨hn4, hb, hcc, hlt⟩
          have := s235_quad_le n k j hk (by omega) hb hcc hl
          rw [hc]; linarith
  have hQ : ∑ j ∈ range (n - k - 2 + 1),
      (if s235_uc n k j then 0 else s232e false false n k j) ≤ 2 * c + n * fB + n * fC := by
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard : ((n - k - 2 + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : n - k - 2 + 1 ≤ n)
    have hgeo : ∑ j ∈ range (n - k - 2 + 1), (1 / 2 : ℝ) ^ j ≤ 2 := sum_geometric_two_le _
    have := mul_le_mul_of_nonneg_left hgeo hc0
    have := mul_le_mul_of_nonneg_right hcard hfB
    have := mul_le_mul_of_nonneg_right hcard hfC
    linarith
  -- the cores
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = exp 1 / 2 * k * n * PP n k := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hr : ∀ j ∈ range (n - k - 1 + 1), (if s235_uc n k j then s235c n k j else 0) ≤
      d * (if (n : ℝ) < 32 * Real.log n * 2 ^ j then (1 / 2 : ℝ) ^ j else 0) := by
    intro j _
    by_cases hu : s235_uc n k j
    · simp only [hu, hu.2.2.2, ↓reduceIte]
      rw [hd]
      exact s235_core_le n k j hu.2.1 hu.2.2.1
    · simp only [hu, ↓reduceIte]
      refine mul_nonneg hd0 ?_
      split_ifs <;> positivity
  have hR : ∑ j ∈ range (n - k - 1 + 1), (if s235_uc n k j then s235c n k j else 0) ≤
      exp 1 * k * PP n k * (32 * Real.log n) := by
    refine (Finset.sum_le_sum hr).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (s235_geo n _ (by omega) (by positivity)) hd0).trans
      (le_of_eq ?_)
    rw [hd]; field_simp
  unfold s235M
  have e : exp 1 * k * PP n k * (1 / 8 + 32 * Real.log n) =
      2 * c + exp 1 * k * PP n k * (32 * Real.log n) := by rw [hc]; ring
  rw [e]
  linarith

/-! ## The whole sum -/

lemma s235_gq_nonneg (n k : ℕ) : 0 ≤ s235_gq n k := by
  classical
  unfold s235_gq
  refine Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ?_
  split_ifs
  · exact le_rfl
  · have := s232e_nonneg false false n k j
    unfold s232f
    simp only [Bool.false_eq_true, ite_false, mul_one]
    have := half_pow_le_one k
    have := half_pow_le_one (j + 2)
    have h1 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (j + 2) := by linarith
    positivity

lemma s235_gc_nonneg (n k : ℕ) : 0 ≤ s235_gc n k := by
  classical
  unfold s235_gc
  refine Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) ?_
  split_ifs
  · exact s235_pi_nonneg' n k (j + 1)
  · exact le_rfl

lemma s235T_nonneg (n : ℕ) : 0 ≤ s235T n := by
  unfold s235T
  refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun k _ => ?_)
  · have := s235_gq_nonneg n k; positivity
  · have := s235_gc_nonneg n k; positivity

/-- Regime I: only quadruples. -/
lemma s235_regI (n k : ℕ) (hk : 1 ≤ k) (h4 : 4 ^ k ≤ n) :
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s235_gq n k +
        (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k ≤
      exp (3 / 4) * (n : ℝ) ^ (k + 2) * exp (-(√n / 2)) := by
  classical
  rw [s235_Qgq, s235_Rgc]
  have hu : ∀ j, ¬ s235_uc n k j := fun j h => absurd h.1 (by omega)
  have e1 : ∑ j ∈ range (n - k - 2 + 1),
      (if s235_uc n k j then 0 else s232e false false n k j) =
      ∑ j ∈ range (n - k - 2 + 1), s232e false false n k j :=
    Finset.sum_congr rfl fun j _ => by simp only [hu j, ↓reduceIte]
  have e2 : ∑ j ∈ range (n - k - 1 + 1), (if s235_uc n k j then s235c n k j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp only [hu j, ↓reduceIte]
  rw [e1, e2, add_zero]
  exact s232_regI false false n k hk h4

/-- **The bound for `T*(n)`**: the main terms of regime II and a remainder. -/
theorem s235_T_le (n : ℕ) (hn : 32 ≤ n) :
    s235T n ≤ exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) +
      ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s235M n k +
      7142567040 * (1 / 2 : ℝ) ^ (Nat.log 4 n) + 55 * ((n : ℝ) ^ 5 * r8 ^ n) := by
  unfold s235T
  rw [← Finset.sum_add_distrib]
  set a := Nat.log 4 n with ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hM0 : ∀ k, 0 ≤ s235M n k := fun k => by
    unfold s235M
    have := PP_nonneg n k
    positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 n) (fun k => 4 ^ k ≤ n)]
  have hI : ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n),
      ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s235_gq n k +
        (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k) ≤
        exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
    calc _ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => 4 ^ k ≤ n),
          exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          have hk1' := (Finset.mem_Icc.1 hk1).1
          refine (s235_regI n k hk1' hk4).trans ?_
          have hkL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num)
            ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k).trans hk4)
          gcongr
      _ ≤ (n : ℝ) * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have := Finset.card_filter_le (Icc 1 n) (fun k => 4 ^ k ≤ n)
          rw [Nat.card_Icc] at this
          exact_mod_cast (by omega : ((Icc 1 n).filter (fun k => 4 ^ k ≤ n)).card ≤ n)
      _ = _ := by ring
  set K := (Icc 1 n).filter (fun k => ¬ 4 ^ k ≤ n)
  have hKsub : K ⊆ Ico (a + 1) (n + 1) := by
    intro k hk
    obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
    push Not at hk4
    have := Nat.log_lt_of_lt_pow (by omega) hk4
    rw [Finset.mem_Ico]; rw [Finset.mem_Icc] at hk1; omega
  have hII : ∑ k ∈ K,
      ((n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * s235_gq n k +
        (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k) ≤
      ∑ k ∈ Ico (a + 1) (n + 1), s235M n k + 7142567040 * (1 / 2 : ℝ) ^ a +
        55 * ((n : ℝ) ^ 5 * r8 ^ n) := by
    have hq := r8_pos
    calc _ ≤ ∑ k ∈ K, (s235M n k + 7142567040 * (1 / 2 : ℝ) ^ k +
          (n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          push Not at hk4
          obtain ⟨hk1', hkn⟩ := Finset.mem_Icc.1 hk1
          refine (s235_regII n k hk1' hkn hk4 hn).trans ?_
          have h2 := s232_fB_le n k hk4
          linarith
      _ = ∑ k ∈ K, s235M n k + 7142567040 * ∑ k ∈ K, (1 / 2 : ℝ) ^ k +
          K.card * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Ico (a + 1) (n + 1), s235M n k + 7142567040 * (1 / 2 : ℝ) ^ a +
          (n : ℝ) * ((n : ℝ) * (55 * (n : ℝ) ^ 3 * r8 ^ n)) := by
          gcongr
          · exact fun k _ _ => hM0 k
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          · have hc : K.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast hc
      _ = _ := by ring
  linarith

/-! ## The main term -/

/-- The ratio of the geometric part. -/
noncomputable def s235_rho : ℝ := 2023 / 2048

lemma s235_PP_le (n k : ℕ) (hu : uu n k ≤ k) : PP n k ≤ (7 / 8 : ℝ) ^ k := by
  unfold PP
  have hu0 := uu_nonneg n k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h := s071_poisson hu0 k
  have he : exp (1 / 2 : ℝ) ≤ 7 / 4 := by
    have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
      rw [sq, ← exp_add]; norm_num
    have h2 := exp_one_lt_d9
    have h3 : 0 < exp (1 / 2 : ℝ) := exp_pos _
    by_contra hlt
    push Not at hlt
    nlinarith
  have hek : exp ((k : ℝ) / 2) ≤ (7 / 4 : ℝ) ^ k := by
    have : exp ((k : ℝ) / 2) = exp (1 / 2 : ℝ) ^ k := by
      rw [← exp_natCast_mul]; congr 1; ring
    rw [this]
    exact pow_le_pow_left₀ (exp_pos _).le he k
  rw [div_le_iff₀ hf]
  have e : (uu n k / 2) ^ k * exp (-(uu n k / 2)) =
      (1 / 2 : ℝ) ^ k * (uu n k ^ k * exp (-uu n k)) * exp (uu n k / 2) := by
    have : exp (-(uu n k / 2)) = exp (-uu n k) * exp (uu n k / 2) := by
      rw [← exp_add]; congr 1; ring
    rw [this, show uu n k / 2 = 1 / 2 * uu n k by ring, mul_pow]; ring
  rw [e]
  have h2 : exp (uu n k / 2) ≤ (7 / 4 : ℝ) ^ k :=
    (exp_le_exp.2 (by linarith)).trans hek
  calc (1 / 2 : ℝ) ^ k * (uu n k ^ k * exp (-uu n k)) * exp (uu n k / 2)
      ≤ (1 / 2 : ℝ) ^ k * k.factorial * (7 / 4 : ℝ) ^ k := by gcongr
    _ = (7 / 8 : ℝ) ^ k * k.factorial := by
        rw [show (7 / 8 : ℝ) = 1 / 2 * (7 / 4) by norm_num, mul_pow]; ring

lemma s235_k_sq (k : ℕ) : (k : ℝ) ^ 2 ≤ 256 * (289 / 256 : ℝ) ^ k := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 16) k
  have h1 : (k : ℝ) ≤ 16 * (17 / 16 : ℝ) ^ k := by
    have : (1 : ℝ) + 1 / 16 = 17 / 16 := by norm_num
    rw [this] at h
    linarith
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (289 / 256 : ℝ) ^ k = ((17 / 16 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  nlinarith [mul_le_mul h1 h1 h0 (by positivity)]

/-- **The main term at good sizes.** -/
lemma s235_M_le (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hn4 : n < 4 ^ k)
    (hg : 45 * Real.log k / k ≤ (s071x n k - 1) ^ 2) :
    s235M n k ≤ 65 * exp 1 * (400 * (1 / (k : ℝ) ^ 2) + 256 * s235_rho ^ k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP0 := PP_nonneg n k
  have hu0 := uu_nonneg n k
  -- `ln n ≤ 2 k`
  have hlog : Real.log n ≤ 2 * k := by
    have h1 : (n : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hn4.le
    have h2 : Real.log n ≤ Real.log ((4 : ℝ) ^ k) := Real.log_le_log hn0 h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 4 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    nlinarith
  have key : (k : ℝ) ^ 2 * PP n k ≤ 400 * (1 / (k : ℝ) ^ 2) + 256 * s235_rho ^ k := by
    have hρ0 : (0 : ℝ) ≤ s235_rho ^ k := by unfold s235_rho; positivity
    have hk2 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
    by_cases hu : (k : ℝ) ≤ uu n k
    · have h := s228_good_term n k hk hn hg
      have h1 : (k : ℝ) ^ 2 * PP n k ≤ ((k : ℝ) + 1) * uu n k * PP n k := by
        have : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) * uu n k := by nlinarith
        exact mul_le_mul_of_nonneg_right this hP0
      have e2 : 400 * (1 / (k : ℝ) ^ 2) = 400 / (k : ℝ) ^ 2 := by ring
      linarith
    · push Not at hu
      have h1 := s235_PP_le n k hu.le
      have h2 := s235_k_sq k
      have e : s235_rho ^ k = (289 / 256 : ℝ) ^ k * (7 / 8 : ℝ) ^ k := by
        unfold s235_rho; rw [← mul_pow]; norm_num
      rw [e]
      have h3 : (k : ℝ) ^ 2 * PP n k ≤ 256 * (289 / 256 : ℝ) ^ k * (7 / 8 : ℝ) ^ k :=
        mul_le_mul h2 h1 hP0 (by positivity)
      linarith
  unfold s235M
  have h65 : 1 / 8 + 32 * Real.log n ≤ 65 * (k : ℝ) := by linarith
  calc exp 1 * k * PP n k * (1 / 8 + 32 * Real.log n)
      ≤ exp 1 * k * PP n k * (65 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left h65 (by positivity)
    _ = 65 * exp 1 * ((k : ℝ) ^ 2 * PP n k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-! ## The limit -/

lemma s235_lim_rho : Tendsto (fun n : ℕ => s235_rho ^ (Nat.log 4 n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold s235_rho; norm_num)
    (by unfold s235_rho; norm_num)).comp s228_log4_tendsto

lemma s235_sum_rho (a M : ℕ) : ∑ k ∈ Ico (a + 1) M, s235_rho ^ k ≤ 82 * s235_rho ^ a := by
  refine (geom_sum_Ico_le_of_lt_one (by unfold s235_rho; norm_num)
    (by unfold s235_rho; norm_num)).trans ?_
  have h0 : (0 : ℝ) ≤ s235_rho ^ a := by unfold s235_rho; positivity
  rw [pow_succ, div_le_iff₀ (by unfold s235_rho; norm_num)]
  unfold s235_rho at h0 ⊢
  nlinarith

/-- **`ψ₃`**: `T*(n) → 0` along the sizes outside `s228Exc`. -/
theorem s235_T_tendsto : Tendsto s235T (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have hsum := (((((s228_lim1.add (s228_lim2.const_mul (26000 * exp 1))).add
    (s235_lim_rho.const_mul (1364480 * exp 1))).add
    (s228_lim3.const_mul 7142567040)).add (s232_lim5.const_mul 55)))
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall s235T_nonneg) ?_ (hsum.mono_left inf_le_left)
  have h1 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, 32 ≤ n :=
    (eventually_ge_atTop 32).filter_mono inf_le_left
  have h2 : ∀ᶠ n in atTop ⊓ 𝓟 s228Excᶜ, n ∈ s228Excᶜ := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with n hn hg
  have hg' : s228Good n := by simpa [s228Exc] using hg
  refine (s235_T_le n hn).trans ?_
  have ha2 : 1 ≤ Nat.log 4 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM : ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s235M n k ≤
      26000 * exp 1 * (1 / (Nat.log 4 n : ℝ)) + 1364480 * exp 1 * s235_rho ^ (Nat.log 4 n) := by
    calc _ ≤ ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1),
          65 * exp 1 * (400 * (1 / (k : ℝ) ^ 2) + 256 * s235_rho ^ k) :=
          Finset.sum_le_sum fun k hk => by
            have hk1 : 1 ≤ k := by rw [Finset.mem_Ico] at hk; omega
            have hk4 : n < 4 ^ k := by
              rw [Finset.mem_Ico] at hk
              exact Nat.lt_pow_of_log_lt (by norm_num) (by omega)
            exact s235_M_le n k hk1 (by omega) hk4 (hg' k hk1)
      _ = 65 * exp 1 * (400 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), (1 / (k : ℝ) ^ 2) +
          256 * ∑ k ∈ Ico (Nat.log 4 n + 1) (n + 1), s235_rho ^ k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 65 * exp 1 * (400 * (1 / (Nat.log 4 n : ℝ)) +
          256 * (82 * s235_rho ^ (Nat.log 4 n))) := by
          gcongr
          · exact s071_sum_inv_sq' _ ha2 _
          · exact s235_sum_rho _ _
      _ = _ := by ring
  linarith

end Modal.S235
