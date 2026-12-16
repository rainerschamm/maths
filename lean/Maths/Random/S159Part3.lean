import Maths.Random.S159Near

/-!
# S159, part 11: part 3 of Theorem 159 (the windows)

* `s159_lam_lip`: `λ(b) ≤ λ(a) + |b - a| (|a| + |b| + 1)`.
* `s159_Tn_split`: the near term is at most `μ p_μ(q) p_μ(q+1) P(Y_μ ≥ q+1) + e^{-2μ}/(2π)`.
* `s159_near_far`: if `|n 2^{-k-1} - k| > A √k` for every `k ≥ 1`, the near term is eventually
  at most `(2/(3π)) e^{-3A²/8} + ε`.
* `s159_near_window`: if `|(n 2^{-k-1} - k)/√k - a| ≤ δ` for some `k ≥ 1`, the near term is
  eventually at most `λ(a) + δ (4|a| + 6) + ε`.
-/

namespace Modal.Random

open Real Finset Filter Topology

/-- `|e^{-x} - e^{-y}| ≤ |x - y|` on `[0, ∞)`, one direction. -/
lemma s159_exp_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : exp (-x) - exp (-y) ≤ |x - y| := by
  rcases le_total x y with h | h
  · have h1 := add_one_le_exp (-(y - x))
    have e : exp (-x) - exp (-y) = exp (-x) * (1 - exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← exp_add]; ring_nf
    have hx1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [e, abs_of_nonpos (by linarith)]
    have h2 : 0 ≤ 1 - exp (-(y - x)) := by
      have := exp_le_one_iff.2 (show -(y - x) ≤ 0 by linarith); linarith
    nlinarith [exp_pos (-x)]
  · have : exp (-x) ≤ exp (-y) := exp_le_exp.2 (by linarith)
    have := abs_nonneg (x - y); linarith

/-- **`λ` is locally Lipschitz.** -/
lemma s159_lam_lip (a b : ℝ) : s159lam b ≤ s159lam a + |b - a| * (|a| + |b| + 1) := by
  unfold s159lam
  have hπ := Real.pi_gt_three
  have hP1 := s159Phi_le_one b
  have hP0 := s159Phi_nonneg b
  have hPa := s159Phi_nonneg a
  -- `Φ(b) - Φ(a) ≤ |b - a|`
  have hΦ : s159Phi b - s159Phi a ≤ |b - a| := by
    rcases le_total a b with h | h
    · have := s159Phi_lip a (η := b - a) (by linarith)
      rw [add_sub_cancel] at this
      have hs : 1 ≤ √(2 * π) := by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
      have : (b - a) / √(2 * π) ≤ b - a := div_le_self (by linarith) hs
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := s159Phi_mono h; have := abs_nonneg (b - a); linarith
  -- `e^{-b²} - e^{-a²} ≤ |b - a| (|a| + |b|)`
  have hE : exp (-b ^ 2) - exp (-a ^ 2) ≤ |b - a| * (|a| + |b|) := by
    refine (s159_exp_lip (sq_nonneg b) (sq_nonneg a)).trans ?_
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      have := abs_add_le b a; rw [add_comm |b|] at this; exact this) (abs_nonneg _)
  have hD0 : 0 ≤ |b - a| * (|a| + |b|) := by positivity
  have hea : exp (-a ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
  have t1 : (exp (-b ^ 2) - exp (-a ^ 2)) * s159Phi b ≤ |b - a| * (|a| + |b|) := by
    rcases le_total 0 (exp (-b ^ 2) - exp (-a ^ 2)) with h | h
    · nlinarith
    · nlinarith
  have t2 : exp (-a ^ 2) * (s159Phi b - s159Phi a) ≤ |b - a| := by
    rcases le_total 0 (s159Phi b - s159Phi a) with h | h
    · nlinarith [exp_pos (-a ^ 2)]
    · nlinarith [exp_pos (-a ^ 2), abs_nonneg (b - a)]
  have e : exp (-b ^ 2) / (2 * π) * s159Phi b - exp (-a ^ 2) / (2 * π) * s159Phi a =
      ((exp (-b ^ 2) - exp (-a ^ 2)) * s159Phi b + exp (-a ^ 2) * (s159Phi b - s159Phi a)) /
        (2 * π) := by ring
  have hsum : (exp (-b ^ 2) - exp (-a ^ 2)) * s159Phi b + exp (-a ^ 2) * (s159Phi b - s159Phi a)
      ≤ |b - a| * (|a| + |b| + 1) := by nlinarith
  have hpos : 0 ≤ |b - a| * (|a| + |b| + 1) := by positivity
  have : ((exp (-b ^ 2) - exp (-a ^ 2)) * s159Phi b + exp (-a ^ 2) * (s159Phi b - s159Phi a)) /
      (2 * π) ≤ |b - a| * (|a| + |b| + 1) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **The near term splits** into `G` and `e^{-2μ}/(2π)`. -/
lemma s159_Tn_split (M n q : ℕ) :
    s159Tn M n q ≤ (n * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
        s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) *
        (1 - ∑ k ∈ range (q + 1), s159p (n * (1 / 2 : ℝ) ^ (q + 1)) k) +
      1 / (2 * π) * exp (-(2 * (n * (1 / 2 : ℝ) ^ (q + 1)))) := by
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hΨ := s159_Psi_le (n := (n : ℝ)) (by positivity) (s088K1 (1 / 2) M n M)
    (s088B (1 / 2) M n M) q
  rw [← hμ] at hΨ
  have hA0 : 0 ≤ μ * s159p μ q * s159p μ (q + 1) := by
    have := s159p_nonneg hμ0 q; have := s159p_nonneg hμ0 (q + 1); positivity
  have h2π := s159_two_pi hμ0 q
  unfold s159Tn
  rw [← hμ]
  calc μ * s159p μ q * s159p μ (q + 1) * s159Psi n (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) q
      ≤ μ * s159p μ q * s159p μ (q + 1) *
          ((1 - ∑ k ∈ range (q + 1), s159p μ k) + exp (-(2 * μ))) :=
        mul_le_mul_of_nonneg_left hΨ hA0
    _ = μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) +
          μ * s159p μ q * s159p μ (q + 1) * exp (-(2 * μ)) := by ring
    _ ≤ _ := by gcongr

/-- `e^{-2μ} ≤ ε/2` when `μ > 4q/5` and `q > 2/ε`. -/
lemma s159_exp_small {ε μ : ℝ} (hε : 0 < ε) {q : ℕ} (hq : 2 / ε < q) (hμq : 4 / 5 * (q : ℝ) < μ) :
    1 / (2 * π) * exp (-(2 * μ)) ≤ ε / 2 := by
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hμ0 : 0 < μ := by linarith
  have h1 := add_one_le_exp (2 * μ)
  have h2 : exp (-(2 * μ)) * exp (2 * μ) = 1 := by rw [← exp_add]; simp
  have h3 : exp (-(2 * μ)) ≤ 1 / (2 * μ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [exp_pos (-(2 * μ))]
  have h4 : 1 / (2 * μ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 < ε * q := by rwa [div_lt_iff₀ hε, mul_comm] at hq
    nlinarith
  have hπ := Real.pi_gt_three
  have h5 : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc 1 / (2 * π) * exp (-(2 * μ)) ≤ 1 * (ε / 2) :=
        mul_le_mul h5 (h3.trans h4) (exp_pos _).le zero_le_one
    _ = ε / 2 := one_mul _

/-- **Part 3, far from the windows.** -/
theorem s159_near_far (M : ℕ) (hM : 1 ≤ M) {A : ℝ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∀ k : ℕ, 1 ≤ k → A * √k < |(n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k|) →
      ∀ q ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M),
        s159Near n (q + 1) q → s159Tn M n q ≤ 2 / (3 * π) * exp (-(3 * A ^ 2 / 8)) + ε := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  set Q' : ℕ := ⌈2 / ε⌉₊ + 1 with hQ'
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    hLt.eventually (eventually_ge_atTop (2 * (Q' : ℝ) + 2)), eventually_ge_atTop 1]
    with n hLn hL2 hn hP q hq hnear
  have hL : S159Large M n := ⟨hLn.1, hLn.2.2.1, hLn.2.2.2.2.1, hLn.2.2.2.2.2.1⟩
  obtain ⟨hKL, -⟩ := s159_params hM hn hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqK := (Finset.mem_Icc.1 hq).1
  have hqQ' : Q' ≤ q := by
    have : (Q' : ℝ) ≤ s088K1 (1 / 2) M n M := by linarith
    have : Q' ≤ s088K1 (1 / 2) M n M := by exact_mod_cast this
    omega
  have hq1 : 1 ≤ q := by omega
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1) with hμ
  have hμ0 : 0 < μ := by positivity
  have hnear' : |(q : ℝ) - μ| < μ / 4 := hnear.1
  have hout : A * √q < |(q : ℝ) - μ| := by rw [abs_sub_comm]; exact hP q hq1
  have hG := s159_G_outside hq1 hμ0 hnear' hout hA
  have hqε : 2 / ε < q := by
    have h1 := Nat.le_ceil (2 / ε)
    have : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqQ'
    push_cast at this; linarith
  have hμq : 4 / 5 * (q : ℝ) < μ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hnear'; linarith
  have hE := s159_exp_small hε hqε hμq
  have := s159_Tn_split M n q
  rw [← hμ] at this
  linarith

/-- The shift of the argument: `|(d - 1/2)/t - d/r| ≤ (A² + A + 1)/r` when
`t² = r² + A r + 1`, `|d| ≤ A r`, `1 ≤ r ≤ t`. -/
lemma s159_b_close {r t A d : ℝ} (hr : 1 ≤ r) (ht : r ≤ t) (hts : t ^ 2 = r ^ 2 + A * r + 1)
    (hA : 0 ≤ A) (hd : |d| ≤ A * r) : |(d - 1 / 2) / t - d / r| ≤ (A ^ 2 + A + 1) / r := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have e : (d - 1 / 2) / t - d / r = (d * (r - t) - r / 2) / (r * t) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < r * t)]
  -- `0 ≤ t - r ≤ (A r + 1)/(2 r)`
  have htr0 : 0 ≤ t - r := by linarith
  have htr : (t - r) * (2 * r) ≤ A * r + 1 := by nlinarith
  have hnum : |d * (r - t) - r / 2| ≤ |d| * (t - r) + r / 2 := by
    calc |d * (r - t) - r / 2| ≤ |d * (r - t)| + |r / 2| := abs_sub _ _
      _ = |d| * (t - r) + r / 2 := by
          rw [abs_mul, abs_of_nonpos (by linarith : r - t ≤ 0),
            abs_of_pos (show (0 : ℝ) < r / 2 by linarith)]
          ring
  have hnum2 : |d| * (t - r) * (2 * r) ≤ A * r * (A * r + 1) := by
    have h1 := mul_le_mul_of_nonneg_left htr (abs_nonneg d)
    have h2 := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ A * r + 1)
    nlinarith
  rw [div_le_div_iff₀ (by positivity) hr0]
  have hrt : r * r ≤ r * t := by nlinarith
  set N := |d| * (t - r) + r / 2 with hN
  have s1 : |d * (r - t) - r / 2| * r ≤ N * r := mul_le_mul_of_nonneg_right hnum hr0.le
  have s2 : N * r * 2 ≤ A * r * (A * r + 1) + r * r := by
    have e : N * r * 2 = |d| * (t - r) * (2 * r) + r * r := by rw [hN]; ring
    rw [e]; linarith
  have s3 : A * r * (A * r + 1) + r * r ≤ (A ^ 2 + A + 1) * (r * r) * 2 := by
    have h1 : A * r ≤ A * r * r := by
      nlinarith [mul_nonneg (mul_nonneg hA hr0.le) (by linarith : (0 : ℝ) ≤ r - 1)]
    have h2 : A ^ 2 * r * r ≤ A ^ 2 * r * r * 2 := by nlinarith [sq_nonneg A]
    nlinarith [sq_nonneg (A * r)]
  have s4 : (A ^ 2 + A + 1) * (r * r) ≤ (A ^ 2 + A + 1) * (r * t) :=
    mul_le_mul_of_nonneg_left hrt (by positivity)
  linarith

lemma s159_poly_aux {A u : ℝ} (hA : 0 ≤ A) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hAu : A * u ≤ 1) :
    (1 + A * u) * (1 + A * u + u ^ 2) ≤ 1 + (4 * A + 1) * u := by
  set v := A * u with hv
  have hv0 : 0 ≤ v := by positivity
  have e : (1 + v) * (1 + v + u ^ 2) = 1 + 2 * v + u ^ 2 + v ^ 2 + v * u ^ 2 := by ring
  have h1 : v ^ 2 ≤ v := by nlinarith
  have h2 : u ^ 2 ≤ u := by nlinarith
  have h3 : v * u ^ 2 ≤ v := by nlinarith [sq_nonneg u]
  have e2 : 1 + (4 * A + 1) * u = 1 + 4 * v + u := by rw [hv]; ring
  rw [e, e2]; linarith

set_option maxHeartbeats 1000000 in
/-- **Part 3, near a window.** -/
theorem s159_near_window (M : ℕ) (hM : 1 ≤ M) (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∃ k : ℕ, 1 ≤ k ∧ |((n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k) / √k - a| ≤ δ) →
      ∀ q ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M),
        s159Near n (q + 1) q → s159Tn M n q ≤ s159lam a + δ * (4 * |a| + 6) + ε := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set A := |a| + 1 with hAd
  have hA0 : 0 < A := by positivity
  set T := s159lam a + δ * (4 * |a| + 6) with hTd
  have hT0 : 0 ≤ T := by have := s159lam_nonneg a; positivity
  set C := 1 + (4 * A + 1) * (T + 1) with hC
  have hC0 : 0 < C := by positivity
  set u0 := min (min (1 / (A + 1)) (δ / (A ^ 2 + A + 1))) (ε / (2 * C)) with hu0
  have hu00 : 0 < u0 := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set Q' : ℕ := ⌈1 / u0 ^ 2⌉₊ + ⌈2 / ε⌉₊ + 1 with hQ'
  set k0 : ℕ := ⌈64 * A ^ 2⌉₊ + 1 with hk0
  set N0 : ℝ := (1 + A) * k0 * 2 ^ (k0 + 1) with hN0
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    hLt.eventually (eventually_ge_atTop (2 * (Q' : ℝ) + 2)), eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop N0)]
    with n hLn hL2 hn hnN0 hP q hq hnear
  obtain ⟨k, hk1, hkx⟩ := hP
  have hL : S159Large M n := ⟨hLn.1, hLn.2.2.1, hLn.2.2.2.2.1, hLn.2.2.2.2.2.1⟩
  obtain ⟨hKL, -⟩ := s159_params hM hn hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqK := (Finset.mem_Icc.1 hq).1
  have hqQ' : Q' ≤ q := by
    have : (Q' : ℝ) ≤ s088K1 (1 / 2) M n M := by linarith
    have : Q' ≤ s088K1 (1 / 2) M n M := by exact_mod_cast this
    omega
  have hq1 : 1 ≤ q := by omega
  -- the point `k`
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0'
  have hskk : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt hk0'.le
  set μk := (n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) with hμk
  have hxk : |μk - k| ≤ A * √k := by
    have h1 : |(μk - k) / √k| ≤ A := by
      have := abs_sub_abs_le_abs_sub ((μk - k) / √k) a
      rw [hAd]; linarith
    rw [abs_div, abs_of_pos hsk, div_le_iff₀ hsk] at h1
    linarith
  -- `k` is large
  have hkbig : k0 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk' : (k : ℝ) ≤ k0 := by exact_mod_cast hlt.le
    have hsk1 : √(k : ℝ) ≤ k := by
      have : (1 : ℝ) ≤ √(k : ℝ) := by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
      calc √(k : ℝ) = √(k : ℝ) * 1 := (mul_one _).symm
        _ ≤ √(k : ℝ) * √(k : ℝ) := mul_le_mul_of_nonneg_left this hsk.le
        _ = k := hskk
    have hμle : μk ≤ (1 + A) * k := by
      have := (abs_le.1 hxk).2
      have := mul_le_mul_of_nonneg_left hsk1 hA0.le
      linarith
    have hn' : (n : ℝ) = μk * 2 ^ (k + 1) := by
      rw [hμk, mul_assoc, ← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (k0 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (n : ℝ) ≤ N0 := by
      rw [hn', hN0]
      have hμ0 : 0 ≤ μk := by positivity
      calc μk * 2 ^ (k + 1) ≤ ((1 + A) * k) * 2 ^ (k0 + 1) :=
            mul_le_mul hμle h2 (by positivity) (by positivity)
        _ ≤ ((1 + A) * k0) * 2 ^ (k0 + 1) := by gcongr
    linarith
  -- `k` is near, so `q = k`
  have hkA : 8 * A < √(k : ℝ) := by
    have h1 : (64 * A ^ 2 : ℝ) < k := by
      have := Nat.le_ceil (64 * A ^ 2)
      have : ((⌈64 * A ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hkbig
      push_cast at this; linarith
    by_contra h
    push Not at h
    have h2 := mul_le_mul h h hsk.le (by positivity)
    rw [hskk] at h2
    have : 8 * A * (8 * A) = 64 * A ^ 2 := by ring
    linarith
  have hknear : |(k : ℝ) - n / 2 ^ (k + 1)| < n / 2 ^ (k + 1) / 4 := by
    rw [← s159_u_eq, ← hμk, abs_sub_comm]
    have h1 := abs_le.1 hxk
    have h8 := mul_lt_mul_of_pos_right hkA hsk
    rw [hskk] at h8
    have hAk : 0 ≤ A * √(k : ℝ) := by positivity
    have : A * √k * 5 < k := by linarith
    rw [abs_lt]; constructor <;> linarith
  have hqnear : |(q : ℝ) - n / 2 ^ (q + 1)| < n / 2 ^ (q + 1) / 4 := by
    have := hnear.1; rwa [s159_u_eq] at this
  have hqk : q = k := s159_near_unique hn0 hq1 hqnear hknear
  subst hqk
  -- the inside bound with `λ(b)`
  set μ := μk
  have hμ0 : 0 < μ := by positivity
  have hin : |(q : ℝ) - μ| ≤ A * √q := by rw [abs_sub_comm]; exact hxk
  have hG := s159_G_inside_lam hq1 hμ0 hA0.le hin
  set u := 1 / √(q : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hq0 : (0 : ℝ) < q := hk0'
  have huq : 1 / (q : ℝ) = u ^ 2 := by rw [hu, div_pow, one_pow, sq (√(q : ℝ)), hskk]
  have huu0 : u ≤ u0 := by
    have hq' : 1 / u0 ^ 2 < q := by
      have := Nat.le_ceil (1 / u0 ^ 2)
      have : ((⌈1 / u0 ^ 2⌉₊ + ⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqQ'
      push_cast at this
      have : (0 : ℝ) ≤ ⌈2 / ε⌉₊ := Nat.cast_nonneg _
      linarith
    rw [hu, div_le_iff₀ hsk]
    have h1 : 1 < u0 ^ 2 * q := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hq'
    by_contra h
    push Not at h
    have h2 : (u0 * √q) ^ 2 < 1 := by nlinarith [mul_pos hu00 hsk]
    rw [mul_pow, sq (√(q : ℝ)), hskk] at h2
    linarith
  have hu1 : u ≤ 1 / (A + 1) := huu0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : u ≤ δ / (A ^ 2 + A + 1) := huu0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : u ≤ ε / (2 * C) := huu0.trans (min_le_right _ _)
  -- `λ(b) ≤ T`
  set b := (μ - q - 1 / 2) / √(q + A * √q + 1) with hb
  have hbx : |b - (μ - q) / √q| ≤ (A ^ 2 + A + 1) / √q := by
    have hr1 : 1 ≤ √(q : ℝ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq1)
    have hst : √(q : ℝ) ≤ √(q + A * √q + 1) := Real.sqrt_le_sqrt (by
      have : 0 ≤ A * √(q : ℝ) := by positivity
      linarith)
    have hts : √(q + A * √q + 1) ^ 2 = √(q : ℝ) ^ 2 + A * √q + 1 := by
      rw [Real.sq_sqrt (by positivity), sq (√(q : ℝ)), hskk]
    have hd : |μ - q| ≤ A * √q := hxk
    have := s159_b_close hr1 hst hts hA0.le hd
    rwa [hb, show μ - q - 1 / 2 = (μ - q) - 1 / 2 by ring]
  have hbclose : (A ^ 2 + A + 1) / √q ≤ δ := by
    have e : (A ^ 2 + A + 1) / √(q : ℝ) = (A ^ 2 + A + 1) * u := by rw [hu]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ A ^ 2 + A + 1)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hba : |b - a| ≤ 2 * δ := by
    have := abs_sub_le b ((μ - q) / √q) a
    linarith
  have hlb : s159lam b ≤ T := by
    have h1 := s159_lam_lip a b
    have hb' : |b| ≤ |a| + 2 * δ := by
      have := abs_sub_abs_le_abs_sub b a; linarith
    have : |b - a| * (|a| + |b| + 1) ≤ 2 * δ * (2 * |a| + 3) := by
      have h0 : 0 ≤ |a| + |b| + 1 := by positivity
      calc |b - a| * (|a| + |b| + 1) ≤ 2 * δ * (|a| + |b| + 1) :=
            mul_le_mul_of_nonneg_right hba h0
        _ ≤ 2 * δ * (2 * |a| + 3) := by
            have : |a| + |b| + 1 ≤ 2 * |a| + 3 := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
    have e : 2 * δ * (2 * |a| + 3) = δ * (4 * |a| + 6) := by ring
    rw [hTd]; linarith
  -- assemble
  have hAu : A * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hu1 hA0.le
    calc A * u ≤ A * (1 / (A + 1)) := this
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hu_1 : u ≤ 1 := by
    calc u ≤ 1 / (A + 1) := hu1
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpoly := s159_poly_aux hA0.le hu0.le hu_1 hAu
  have hCu : C * u ≤ ε / 2 := by
    calc C * u ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hu3 hC0.le
      _ = ε / 2 := by field_simp
  have hG' : μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) ≤
      T + ε / 2 := by
    refine hG.trans ?_
    rw [show A / √q = A * u by rw [hu]; ring, huq]
    have hX : 0 ≤ s159lam b + u := by have := s159lam_nonneg b; positivity
    calc (1 + A * u) * (1 + A * u + u ^ 2) * (s159lam b + u)
        ≤ (1 + (4 * A + 1) * u) * (T + u) :=
          mul_le_mul hpoly (by linarith) hX (by positivity)
      _ = T + u + (4 * A + 1) * u * (T + u) := by ring
      _ ≤ T + C * u := by
          have : (4 * A + 1) * u * (T + u) ≤ (4 * A + 1) * u * (T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have e : T + u + (4 * A + 1) * u * (T + 1) = T + C * u := by rw [hC]; ring
          linarith
      _ ≤ T + ε / 2 := by linarith
  -- the term `e^{-2μ}`
  have hqε : 2 / ε < q := by
    have h1 := Nat.le_ceil (2 / ε)
    have : ((⌈1 / u0 ^ 2⌉₊ + ⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqQ'
    push_cast at this
    have : (0 : ℝ) ≤ ⌈1 / u0 ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  have hnear' : |(q : ℝ) - μ| < μ / 4 := hnear.1
  have hμq : 4 / 5 * (q : ℝ) < μ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hnear'; linarith
  have hE := s159_exp_small hε hqε hμq
  have := s159_Tn_split M n q
  linarith

end Modal.Random
