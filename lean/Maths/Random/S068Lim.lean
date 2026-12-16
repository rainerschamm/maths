import Maths.Random.S068Sum

/-!
# S68, part 3: the limit

Monograph, chapter 4, Theorem `thm:two-seeds`, every `0 < p < 1`. With `K = ⌈L⌉ + 1`
(`s068K`) and a fixed `k₁` with `log(1/(1 - q^{k₁})) ≤ log(1/q)/8` (`s068k1`), the bound of
`Maths/Random/S068Prob.lean` and `Maths/Random/S068Sum.lean` tends to `0` (`s068_tendsto`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

variable {p : ℝ}

/-- `K = ⌈L⌉ + 1`. -/
noncomputable def s068K (p : ℝ) (n : ℕ) : ℕ := ⌈s065L (1 - p) n⌉₊ + 1

lemma s068_K_ge (p : ℝ) (n : ℕ) : s065L (1 - p) n + 1 ≤ s068K p n := by
  unfold s068K; push_cast; linarith [Nat.le_ceil (s065L (1 - p) n)]

lemma s068_K_le (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) : (s068K p n : ℝ) ≤ s065L (1 - p) n + 2 := by
  unfold s068K; push_cast
  have := Nat.ceil_lt_add_one (s065_L_nonneg (by linarith : 0 < 1 - p) (by linarith) n)
  linarith

lemma s068_K_pos (p : ℝ) (n : ℕ) : 1 ≤ s068K p n := by unfold s068K; omega

/-- `log(1/q) > 0`. -/
lemma s068_lam_pos (hp0 : 0 < p) (hp1 : p < 1) : 0 < -Real.log (1 - p) := by
  have := Real.log_neg (by linarith : 0 < 1 - p) (by linarith); linarith

/-- `L log(1/q) = log n`. -/
lemma s068_L_mul (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    s065L (1 - p) n * (-Real.log (1 - p)) = Real.log n := by
  have h := (s068_lam_pos hp0 hp1).ne'
  unfold s065L; rw [div_mul_cancel₀ _ h]

/-- A fixed `k₁ ≥ 1` with `1/(1 - q^{k₁}) ≤ exp(log(1/q)/8)`. -/
lemma s068_k1_exists (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ k1 : ℕ, 1 ≤ k1 ∧ 1 / (1 - (1 - p) ^ k1) ≤ Real.exp (-Real.log (1 - p) / 8) := by
  have hl := s068_lam_pos hp0 hp1
  set e := Real.exp (-(-Real.log (1 - p) / 8))
  have he1 : e < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he0 : 0 < e := Real.exp_pos _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 1 - e) (by linarith : 1 - p < 1)
  refine ⟨k + 1, by omega, ?_⟩
  have h1 : (1 - p) ^ (k + 1) ≤ (1 - p) ^ k :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : e < 1 - (1 - p) ^ (k + 1) := by linarith
  rw [div_le_iff₀ (by linarith)]
  have : Real.exp (-Real.log (1 - p) / 8) * e = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-Real.log (1 - p) / 8)]

/-- `C(n,K) q^{K²} ≤ 1/n`. -/
lemma s068_G_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    (n.choose (s068K p n) : ℝ) * (1 - p) ^ (s068K p n ^ 2) ≤ 1 / n := by
  set K := s068K p n
  set q := 1 - p with hq
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := s068_lam_pos hp0 hp1
  have hK := s068_K_ge p n
  have hqK : q ^ K ≤ q / n := by
    rw [← Real.exp_log (pow_pos hq0 K), Real.log_pow,
      show q / n = Real.exp (Real.log q - Real.log n) by
        rw [Real.exp_sub, Real.exp_log hq0, Real.exp_log hn0]]
    refine Real.exp_le_exp.2 ?_
    have hLm := s068_L_mul hp0 hp1 n
    have : Real.log q < 0 := Real.log_neg hq0 hq1
    nlinarith
  have hnq : (n : ℝ) * q ^ K ≤ q := by
    rw [le_div_iff₀ hn0, mul_comm] at hqK; linarith
  have hc := Nat.choose_le_pow_div (α := ℝ) K n
  have hf : (1 : ℝ) ≤ K ! := by exact_mod_cast Nat.factorial_pos K
  calc (n.choose K : ℝ) * q ^ (K ^ 2) ≤ (n : ℝ) ^ K / (K ! : ℝ) * q ^ (K ^ 2) := by gcongr
    _ ≤ (n : ℝ) ^ K * q ^ (K ^ 2) := by
        gcongr; exact div_le_self (by positivity) hf
    _ = ((n : ℝ) * q ^ K) ^ K := by rw [mul_pow, ← pow_mul, sq]
    _ ≤ q ^ K := pow_le_pow_left₀ (by positivity) hnq K
    _ ≤ q / n := hqK
    _ ≤ 1 / n := by gcongr

/-- `exp(E log n - c n) → 0` for `c > 0`. -/
lemma s068_exp_tend (E : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (E * Real.log n - c * n)) atTop (𝓝 0) := by
  have h1 := s066_tend 1 (ε := 1) one_pos 1
  have hev : ∀ᶠ n : ℕ in atTop, 1 * ((Real.log n + 1) ^ 1 *
      Real.exp (-(1 * Real.log n))) < c / (2 * (|E| + 1)) :=
    (tendsto_order.1 h1).2 _ (by positivity)
  have h2 : Tendsto (fun n : ℕ => -(c / 2) * (n : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  have h3 := Real.tendsto_exp_atBot.comp h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp]
  refine Real.exp_le_exp.2 ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl := Real.log_natCast_nonneg n
  rw [one_mul, pow_one, one_mul, Real.exp_neg, Real.exp_log hn0] at hn
  have hE : E * Real.log n ≤ (|E| + 1) * (Real.log n + 1) := by
    have := le_abs_self E
    nlinarith [abs_nonneg E]
  have h4 : (|E| + 1) * (Real.log n + 1) ≤ c / 2 * n := by
    have : (Real.log n + 1) ≤ c / (2 * (|E| + 1)) * n := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hn0] at hn; linarith
    calc (|E| + 1) * (Real.log n + 1) ≤ (|E| + 1) * (c / (2 * (|E| + 1)) * n) := by
          gcongr
      _ = c / 2 * n := by field_simp
  linarith

/-- `β = (n - 2K - 1)/n ≥ 1/2` and `β^{-2K} ≤ e` when `4K(2K+1) ≤ n`. -/
lemma s068_beta {K n : ℕ} (hK : 1 ≤ K) (h : 4 * K * (2 * K + 1) ≤ n) :
    1 / 2 ≤ ((n : ℝ) - 2 * K - 1) / n ∧
      (1 / (((n : ℝ) - 2 * K - 1) / n)) ^ (2 * K) ≤ Real.exp 1 := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hR : (4 * K * (2 * K + 1) : ℝ) ≤ n := by exact_mod_cast h
  set x := (2 * (K : ℝ) + 1) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hKx : 4 * K * x ≤ 1 := by
    rw [hx, mul_div_assoc', div_le_one hn0]; linarith
  have hx4 : x ≤ 1 / 4 := by nlinarith
  have hβ : ((n : ℝ) - 2 * K - 1) / n = 1 - x := by rw [hx]; field_simp; ring
  rw [hβ]
  refine ⟨by linarith, ?_⟩
  have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc (1 / (1 - x)) ^ (2 * K) ≤ (1 + 2 * x) ^ (2 * K) :=
        pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) h1 _
    _ ≤ Real.exp (2 * x) ^ (2 * K) := by
        gcongr; linarith [Real.add_one_le_exp (2 * x)]
    _ = Real.exp (4 * K * x) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hKx

lemma s068_part1 {K : ℕ} {N l lam c e1 β : ℝ} (_hN : 0 < N) (hinv : 1 / N = Real.exp (-l))
    (hKl : (K : ℝ) ≤ c * (l + 1)) (hl : 0 ≤ l) (he1 : 0 ≤ e1) (hβ0 : 0 < β)
    (hε : e1 ^ (2 * K) ≤ Real.exp (l / 4 + lam / 2)) (hβK : (1 / β) ^ (2 * K) ≤ Real.exp 1) :
    (K : ℝ) ^ 2 * (1 / N * ((K : ℝ) ^ 2 * (e1 * (1 / β)) ^ (2 * K))) ≤
      c ^ 4 * Real.exp (1 + lam / 2) * ((l + 1) ^ 4 * Real.exp (-(3 / 4 * l))) := by
  have hK4 : (K : ℝ) ^ 4 ≤ c ^ 4 * (l + 1) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hKl 4
  have hb : 0 ≤ 1 / β := by positivity
  calc (K : ℝ) ^ 2 * (1 / N * ((K : ℝ) ^ 2 * (e1 * (1 / β)) ^ (2 * K)))
      = (K : ℝ) ^ 4 * (1 / N * (e1 ^ (2 * K) * (1 / β) ^ (2 * K))) := by rw [mul_pow]; ring
    _ ≤ (c ^ 4 * (l + 1) ^ 4) * (Real.exp (-l) * (Real.exp (l / 4 + lam / 2) *
        Real.exp 1)) := by
        rw [hinv]; gcongr
    _ = c ^ 4 * Real.exp (1 + lam / 2) * ((l + 1) ^ 4 * Real.exp (-(3 / 4 * l))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        rw [show c ^ 4 * Real.exp (1 + lam / 2) * ((l + 1) ^ 4 * Real.exp (-(3 / 4 * l))) =
          c ^ 4 * (l + 1) ^ 4 * (Real.exp (1 + lam / 2) * Real.exp (-(3 / 4 * l))) by ring,
          ← Real.exp_add]
        ring_nf

lemma s068_part2 {K k1 : ℕ} {N l c D A S x : ℝ} (hN1 : 1 ≤ N)
    (hnk : N ^ k1 = Real.exp (k1 * l)) (hK3 : (K : ℝ) ^ 3 ≤ c ^ 3 * Real.exp (3 * l))
    (hEb : Real.exp (-S) ≤ Real.exp (-(A / 4 * N))) (hx0 : 0 ≤ x)
    (hpow : x ^ K ≤ (4 / A) ^ 0 * D) (_hD0 : 0 ≤ D) (hc : 0 ≤ c) :
    (K : ℝ) ^ 2 * (2 * (1 / N * (N ^ k1 * Real.exp (-S) * (K * x ^ K)))) ≤
      2 * c ^ 3 * D * (Real.exp (3 * l + k1 * l) * Real.exp (-(A / 4 * N))) := by
  have hN0 : 0 < N := by linarith
  have h1n : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN1
  rw [pow_zero, one_mul] at hpow
  calc (K : ℝ) ^ 2 * (2 * (1 / N * (N ^ k1 * Real.exp (-S) * (K * x ^ K))))
      = 2 * (1 / N) * (K : ℝ) ^ 3 * N ^ k1 * Real.exp (-S) * x ^ K := by ring
    _ ≤ 2 * 1 * (c ^ 3 * Real.exp (3 * l)) * Real.exp (k1 * l) * Real.exp (-(A / 4 * N)) *
        D := by rw [hnk]; gcongr
    _ = 2 * c ^ 3 * D * (Real.exp (3 * l + k1 * l) * Real.exp (-(A / 4 * N))) := by
        rw [Real.exp_add]; ring

/-- `(2/(pβ))^K ≤ (4/p)² e^{D log n}` for `β ≥ 1/2`, `D = log(4/p)/log(1/q)`. -/
lemma s068_pow4p (hp0 : 0 < p) (hp1 : p < 1) {β : ℝ} (hβ : 1 / 2 ≤ β) (n : ℕ) :
    (2 / (p * β)) ^ s068K p n ≤
      (4 / p) ^ 2 * Real.exp (Real.log (4 / p) / (-Real.log (1 - p)) * Real.log n) := by
  have hl := s068_lam_pos hp0 hp1
  have hpb : 2 / (p * β) ≤ 4 / p := by
    rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
  have hlog : 0 ≤ Real.log (4 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  calc (2 / (p * β)) ^ s068K p n ≤ (4 / p) ^ s068K p n :=
        pow_le_pow_left₀ (by positivity) hpb _
    _ = Real.exp (s068K p n * Real.log (4 / p)) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp ((s065L (1 - p) n + 2) * Real.log (4 / p)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (s068_K_le hp0 hp1 n) hlog)
    _ = (4 / p) ^ 2 * Real.exp (Real.log (4 / p) / (-Real.log (1 - p)) * Real.log n) := by
        rw [add_mul, Real.exp_add, mul_comm (Real.exp _)]
        congr 1
        · rw [show (2 : ℝ) * Real.log (4 / p) = ((2 : ℕ) : ℝ) * Real.log (4 / p) by norm_num,
            ← Real.log_pow, Real.exp_log (by positivity)]
        · congr 1
          unfold s065L
          field_simp

/-- `(1/(1-q^{k₁}))^{2K} ≤ e^{log n/4 + λ/2}`. -/
lemma s068_eps_pow (hp0 : 0 < p) (hp1 : p < 1) {k1 : ℕ} (hk1 : 1 ≤ k1)
    (hk1e : 1 / (1 - (1 - p) ^ k1) ≤ Real.exp (-Real.log (1 - p) / 8)) (n : ℕ) :
    (1 / (1 - (1 - p) ^ k1)) ^ (2 * s068K p n) ≤
      Real.exp (Real.log n / 4 + -Real.log (1 - p) / 2) := by
  have hl := s068_lam_pos hp0 hp1
  have h0 : 0 ≤ 1 / (1 - (1 - p) ^ k1) := by
    have : (1 - p) ^ k1 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    have : 0 < 1 - (1 - p) ^ k1 := by linarith
    positivity
  calc (1 / (1 - (1 - p) ^ k1)) ^ (2 * s068K p n)
      ≤ Real.exp (-Real.log (1 - p) / 8) ^ (2 * s068K p n) := pow_le_pow_left₀ h0 hk1e _
    _ = Real.exp (2 * s068K p n * (-Real.log (1 - p) / 8)) := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    _ ≤ Real.exp (Real.log n / 4 + -Real.log (1 - p) / 2) := by
        refine Real.exp_le_exp.2 ?_
        have h1 := s068_K_le hp0 hp1 n
        have h2 := s068_L_mul hp0 hp1 n
        nlinarith

/-- **The bound of Theorem 68 tends to `0`**. -/
theorem s068_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => (n.choose (s068K p n) : ℝ) * (1 - p) ^ (s068K p n ^ 2) +
      ∑ k ∈ Icc 1 n, ∑ k' ∈ Icc 1 (n - k),
        ((n.choose k : ℝ) * ((n - k).choose k' : ℝ)) * s068F p n (s068K p n) k k')
      atTop (𝓝 0) := by
  obtain ⟨k1, hk1, hk1e⟩ := s068_k1_exists hp0 hp1
  have hl := s068_lam_pos hp0 hp1
  set lam := -Real.log (1 - p) with hlam
  set c := 1 / lam + 2 with hc
  have hc0 : 0 < c := by positivity
  set D := Real.log (4 / p) / lam with hD
  set A := (1 - p) ^ k1 * p with hA
  have hA0 : 0 < A := mul_pos (pow_pos (by linarith) _) hp0
  have hlim := ((s066_tend 0 (ε := 1) one_pos 1).add
    (s066_tend 4 (ε := 3 / 4) (by norm_num) (c ^ 4 * Real.exp (1 + lam / 2)))).add
    ((s068_exp_tend (3 + k1 + D) (c := A / 4) (by positivity)).const_mul
      (2 * c ^ 3 * ((4 / p) ^ 2)))
  simp only [add_zero, mul_zero] at hlim
  have hKc : ∀ n : ℕ, (s068K p n : ℝ) ≤ c * (Real.log n + 1) := by
    intro n
    have h1 := s068_K_le hp0 hp1 n
    have h2 : s065L (1 - p) n = Real.log n / lam := rfl
    have hln := Real.log_natCast_nonneg n
    rw [h2] at h1
    have : Real.log n / lam ≤ 1 / lam * (Real.log n + 1) := by
      rw [div_eq_mul_one_div, mul_comm]
      gcongr; linarith
    nlinarith
  have hev := (tendsto_order.1 (s066_tend 2 (ε := 1) one_pos (4 * c * (2 * c + 1)))).2 1
    one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    refine add_nonneg (by positivity) (sum_nonneg fun k _ => sum_nonneg fun k' _ =>
      mul_nonneg (by positivity) (s068_F_nonneg hp0.le hp1.le _ _ _ _))
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hinv : (1 : ℝ) / n = Real.exp (-Real.log n) := by
      rw [Real.exp_neg, Real.exp_log hn0, one_div]
    have hKl := hKc n
    have hK1 := s068_K_pos p n
    have h4K : 4 * s068K p n * (2 * s068K p n + 1) ≤ n := by
      have h1 : 4 * c * (2 * c + 1) * (Real.log n + 1) ^ 2 < n := by
        rw [one_mul, Real.exp_neg, Real.exp_log hn0, ← div_eq_mul_inv, ← mul_div_assoc,
          div_lt_one hn0] at hn
        linarith
      have hK0 : (0 : ℝ) ≤ s068K p n := Nat.cast_nonneg _
      have h2 : (4 * s068K p n * (2 * s068K p n + 1) : ℝ) ≤
          4 * c * (2 * c + 1) * (Real.log n + 1) ^ 2 := by
        have : (2 * s068K p n + 1 : ℝ) ≤ (2 * c + 1) * (Real.log n + 1) := by nlinarith
        nlinarith
      exact_mod_cast (show (4 * s068K p n * (2 * s068K p n + 1) : ℝ) ≤ n by linarith)
    have hn2 : 2 * s068K p n + 2 ≤ n := by nlinarith
    obtain ⟨hβ, hβK⟩ := s068_beta hK1 h4K
    have hG := s068_G_le hp0 hp1 hn1
    have hM := s068_main_le hp0 hp1 hn2 hk1
    have he : 1 / ((1 - (1 - p) ^ k1) * (((n : ℝ) - 2 * s068K p n - 1) / n)) =
        1 / (1 - (1 - p) ^ k1) * (1 / (((n : ℝ) - 2 * s068K p n - 1) / n)) := by
      rw [one_div_mul_one_div]
    rw [he] at hM
    have hP1 := s068_part1 (K := s068K p n) (lam := lam) hn0 hinv hKl hl0 (by
      have : (1 - p) ^ k1 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      have : 0 < 1 - (1 - p) ^ k1 := by linarith
      positivity) (by linarith) (s068_eps_pow hp0 hp1 hk1 hk1e n) hβK
    have hK3 : (s068K p n : ℝ) ^ 3 ≤ c ^ 3 * Real.exp (3 * Real.log n) := by
      calc (s068K p n : ℝ) ^ 3 ≤ (c * (Real.log n + 1)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hKl 3
        _ ≤ (c * Real.exp (Real.log n)) ^ 3 := by
            gcongr; linarith [Real.add_one_le_exp (Real.log n)]
        _ = c ^ 3 * Real.exp (3 * Real.log n) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf
    have hnk : (n : ℝ) ^ k1 = Real.exp (k1 * Real.log n) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hEb : Real.exp (-((1 - p) ^ k1 * p * (((n : ℝ) - 2 * s068K p n - 1) / n) * n / 2)) ≤
        Real.exp (-(A / 4 * n)) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ A * n := by positivity
      simp only [A] at this ⊢; nlinarith
    have hP2 := s068_part2 (K := s068K p n) (k1 := k1) (l := Real.log n) (c := c)
      (D := (4 / p) ^ 2 * Real.exp (D * Real.log n)) (A := A)
      (S := (1 - p) ^ k1 * p * (((n : ℝ) - 2 * s068K p n - 1) / n) * n / 2)
      (x := 2 / (p * (((n : ℝ) - 2 * s068K p n - 1) / n))) (by exact_mod_cast hn1) hnk hK3 hEb
      (by have : 0 < ((n : ℝ) - 2 * s068K p n - 1) / n := by linarith
          positivity)
      (by rw [pow_zero, one_mul]; exact s068_pow4p hp0 hp1 hβ n) (by positivity) hc0.le
    have hfin : 2 * c ^ 3 * ((4 / p) ^ 2 * Real.exp (D * Real.log n)) *
        (Real.exp (3 * Real.log n + k1 * Real.log n) * Real.exp (-(A / 4 * n))) =
        2 * c ^ 3 * ((4 / p) ^ 2) * Real.exp ((3 + k1 + D) * Real.log n - A / 4 * n) := by
      rw [show (3 + (k1 : ℝ) + D) * Real.log n - A / 4 * n =
        (3 * Real.log n + k1 * Real.log n) + (-(A / 4 * n)) + D * Real.log n by ring]
      simp only [Real.exp_add]
      ring
    rw [hfin] at hP2
    have h1 : (1 : ℝ) / n = 1 * ((Real.log n + 1) ^ 0 * Real.exp (-(1 * Real.log n))) := by
      rw [hinv]; ring_nf
    calc _ ≤ 1 / n + (((s068K p n : ℝ) ^ 2 * (1 / n * ((s068K p n : ℝ) ^ 2 *
            (1 / (1 - (1 - p) ^ k1) * (1 / (((n : ℝ) - 2 * s068K p n - 1) / n))) ^
              (2 * s068K p n)))) +
          (s068K p n : ℝ) ^ 2 * (2 * (1 / n * ((n : ℝ) ^ k1 *
            Real.exp (-((1 - p) ^ k1 * p * (((n : ℝ) - 2 * s068K p n - 1) / n) * n / 2)) *
              (s068K p n * (2 / (p * (((n : ℝ) - 2 * s068K p n - 1) / n))) ^ s068K p n))))) := by
          refine add_le_add hG (hM.trans (le_of_eq ?_))
          ring
      _ ≤ _ := by
          have := add_le_add hP1 hP2
          linarith [h1]

end Modal.Random
