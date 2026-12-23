import Maths.Random.S113Lim

/-!
# S113, part 5: the bound of `s113_bound` as a function of `L`

`s113_step`: for `n` with `L = log_{1/q} n ≥ 1`, `3L ≤ n^{1-β}`, `L⁴ ≤ n`, `2 ≤ q L³` and sets of
the sizes of Lemma 113 (`|M| + |Q| ≤ n`, `n^{1-β} ≤ |D| ≤ n`, `n^{1-β} ≤ |Q|`,
`L < n q^ρ ≤ L/q`), with `τ = ⌈2L⌉` and the cut-off `H = ⌈(β log n + 3 log L)/λ⌉`:
`Pr(X = 0) ≤ e^{s113gN p β L} + e^{s113a p L} − 1`.

The first moment is bounded from below as in the book (`C(d,ρ) ≥ (n^{1-β}/L)^ρ`,
`C(N,τ) ≥ (n^{1-β}/τ)^τ`, `θ ≥ L/n`, `(1-θ)^n ≥ e^{-2L/q}`; `s113_near`), the number of near
pairs from above by `e^{H(λL + 3 + log(L+1))}`. The far pairs (`s113_far`) need
`q^H ≤ n^{-β} L^{-3}`: the book's cut-off `i₀ = ⌊(1-β)L − 4 log_{1/q} L⌋` corresponds to
`ρ − i₀ ≈ βL + 3 log_{1/q} L` up to `log_{1/q} L`.
-/

namespace Modal.Random

open Finset Filter Real

lemma s113_exp_le_one_sub {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 1 / 2) :
    Real.exp (-(2 * θ)) ≤ 1 - θ ∧ (1 - θ)⁻¹ ≤ Real.exp (2 * θ) := by
  have h1t : 0 < 1 - θ := by linarith
  have hb : Real.exp (-(θ / (1 - θ))) ≤ 1 - θ := by
    have := Real.add_one_le_exp (θ / (1 - θ))
    have e : θ / (1 - θ) + 1 = 1 / (1 - θ) := by
      rw [div_add_one h1t.ne']; congr 1; ring
    rw [e] at this
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1t, ← one_div]
    exact this
  have h2 : θ / (1 - θ) ≤ 2 * θ := by
    rw [div_le_iff₀ h1t]; nlinarith
  refine ⟨le_trans (Real.exp_le_exp.2 (by linarith)) hb, ?_⟩
  rw [inv_le_comm₀ h1t (Real.exp_pos _), ← Real.exp_neg]
  exact le_trans (Real.exp_le_exp.2 (by linarith)) hb

/-- **The far pairs**: `Φ ≤ e^{s113a p L}`, from `q^H e^{βλL} L³ ≤ 1` (`e = e^{βλL} = n^β`). -/
lemma s113_far {p L θ n N e qH : ℝ} {τ : ℕ} (hq0 : 0 < 1 - p) (hL0 : 0 < L) (hθ0 : 0 < θ)
    (hθhalf : θ ≤ 1 / 2) (hθup : θ ≤ 1 / ((1 - p) * L ^ 3)) (hθlow : L / n < θ) (hn0 : 0 < n)
    (hnθ : n * θ ≤ L / (1 - p)) (hτ2 : (τ : ℝ) ≤ 2 * L + 1) (hN0 : 0 < N) (hN : n ≤ e * N)
    (he : 1 ≤ e) (hqH0 : 0 ≤ qH) (hqH : qH * e * L ^ 3 ≤ 1) :
    ((1 - θ)⁻¹) ^ (2 * τ) * Real.exp (n * θ * qH / (1 - θ) ^ 2) *
      Real.exp (qH / θ * τ ^ 2 / N) ≤ Real.exp (s113a p L) := by
  obtain ⟨-, hinv⟩ := s113_exp_le_one_sub hθ0.le hθhalf
  have h1t : 0 < 1 - θ := by linarith
  have hqL : qH * L ^ 3 ≤ 1 := by nlinarith [mul_nonneg hqH0 (pow_nonneg hL0.le 3)]
  have hf1 : ((1 - θ)⁻¹) ^ (2 * τ) ≤ Real.exp (4 * (2 * L + 1) / ((1 - p) * L ^ 3)) := by
    calc ((1 - θ)⁻¹) ^ (2 * τ) ≤ Real.exp (2 * θ) ^ (2 * τ) :=
          pow_le_pow_left₀ (inv_nonneg.2 h1t.le) hinv _
      _ = Real.exp (4 * τ * θ) := by
          rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : (τ : ℝ) * θ ≤ (2 * L + 1) * (1 / ((1 - p) * L ^ 3)) :=
            mul_le_mul hτ2 hθup hθ0.le (by positivity)
          rw [mul_one_div] at this
          rw [mul_div_assoc]
          linarith
  have hf2 : n * θ * qH / (1 - θ) ^ 2 ≤ 4 / ((1 - p) * L ^ 2) := by
    have h1 : (1 : ℝ) / 4 ≤ (1 - θ) ^ 2 := by nlinarith
    have h2 : n * θ * qH ≤ L / (1 - p) * qH := mul_le_mul_of_nonneg_right hnθ hqH0
    have h3 : L / (1 - p) * qH = qH * L ^ 3 / ((1 - p) * L ^ 2) := by field_simp
    have h4 : n * θ * qH ≤ 1 / ((1 - p) * L ^ 2) := by
      rw [h3] at h2
      exact h2.trans (div_le_div_of_nonneg_right hqL (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have h5 : 0 ≤ 1 / ((1 - p) * L ^ 2) := by positivity
    have : 4 / ((1 - p) * L ^ 2) = 4 * (1 / ((1 - p) * L ^ 2)) := by ring
    rw [this]
    nlinarith
  have hf3 : qH / θ * τ ^ 2 / N ≤ (2 * L + 1) ^ 2 / L ^ 4 := by
    have hθinv : 1 / θ ≤ n / L := by
      rw [div_le_div_iff₀ hθ0 hL0]; rw [div_lt_iff₀ hn0] at hθlow; linarith
    have hτsq : (τ : ℝ) ^ 2 ≤ (2 * L + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ2 2
    have hnN : n / N ≤ e := by rw [div_le_iff₀ hN0]; exact hN
    calc qH / θ * τ ^ 2 / N = qH * (1 / θ) * τ ^ 2 * (1 / N) := by ring
      _ ≤ qH * (n / L) * (2 * L + 1) ^ 2 * (1 / N) := by gcongr
      _ = qH * (n / N) * L ^ 3 * ((2 * L + 1) ^ 2 / L ^ 4) := by field_simp
      _ ≤ qH * e * L ^ 3 * ((2 * L + 1) ^ 2 / L ^ 4) := by gcongr
      _ ≤ 1 * ((2 * L + 1) ^ 2 / L ^ 4) := by gcongr
      _ = _ := one_mul _
  calc ((1 - θ)⁻¹) ^ (2 * τ) * Real.exp (n * θ * qH / (1 - θ) ^ 2) *
        Real.exp (qH / θ * τ ^ 2 / N)
      ≤ Real.exp (4 * (2 * L + 1) / ((1 - p) * L ^ 3)) * Real.exp (4 / ((1 - p) * L ^ 2)) *
        Real.exp ((2 * L + 1) ^ 2 / L ^ 4) := by
        gcongr
    _ = Real.exp (s113a p L) := by
        rw [← Real.exp_add, ← Real.exp_add, s113a]

/-- **The near pairs**: `Near / E[X] ≤ e^{s113gN p β L}`; `K = n^{1-β}`. -/
lemma s113_near {p β L lam n K θ : ℝ} {d ρ N τ sS H : ℕ} (hq0 : 0 < 1 - p)
    (hlam : lam = Real.log (1 / (1 - p))) (hlam0 : 0 < lam) (hβ0 : 0 < β) (hL1 : 1 ≤ L)
    (hn0 : 0 < n) (hlogn : Real.log n = lam * L) (hK0 : 0 < K)
    (hlogK : Real.log K = (1 - β) * (lam * L)) (hK : 3 * L ≤ K)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ 1 / 2) (hθlow : L / n < θ) (hnθ : n * θ ≤ L / (1 - p))
    (hρL : (ρ : ℝ) < L) (hρlow : L - Real.log (L / (1 - p)) / lam ≤ ρ)
    (hτ1 : 2 * L ≤ τ) (hτ2 : (τ : ℝ) < 2 * L + 1)
    (hd1 : K ≤ d) (hd2 : (d : ℝ) ≤ n) (hN1 : K ≤ N) (hsN : ((sS + (N - τ) : ℕ) : ℝ) ≤ n)
    (hH' : (H : ℝ) ≤ β * L + 3 * Real.log L / lam + 1) :
    ((H * (d + 1) ^ H * (H * (ρ + 1) ^ H) : ℕ) : ℝ) /
      ((d.choose ρ : ℝ) * ((N.choose τ : ℝ) * (1 - θ) ^ sS * θ ^ τ * (1 - θ) ^ (N - τ))) ≤
      Real.exp (s113gN p β L) := by
  have hL0 : 0 < L := by linarith
  have hτ0 : (0 : ℝ) < τ := by linarith
  set q := 1 - p with hq
  set W := lam * L + 3 + Real.log (L + 1) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ lam * L := by positivity
    linarith
  -- the number of near pairs
  have hnear : ((H * (d + 1) ^ H * (H * (ρ + 1) ^ H) : ℕ) : ℝ) ≤ Real.exp (H * W) := by
    push_cast
    have hHe : (H : ℝ) ≤ Real.exp H := by have := Real.add_one_le_exp (H : ℝ); linarith
    have hd : ((d : ℝ) + 1) ^ H ≤ Real.exp (H * (lam * L + 1)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (d + 1) ^ H by positivity), Real.log_pow]
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hn1 : 1 ≤ n := by
        by_contra h; push Not at h
        have := Real.log_neg hn0 h
        nlinarith [mul_pos hlam0 hL0]
      have h1 : ((d : ℝ) + 1) ≤ 2 * n := by linarith
      calc Real.log ((d : ℝ) + 1) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + lam * L := by rw [Real.log_mul (by norm_num) hn0.ne', hlogn]
        _ ≤ lam * L + 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr : ((ρ : ℝ) + 1) ^ H ≤ Real.exp (H * Real.log (L + 1)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (ρ + 1) ^ H by positivity), Real.log_pow]
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Real.log_le_log (by positivity) (by linarith)
    calc (H : ℝ) * ((d : ℝ) + 1) ^ H * ((H : ℝ) * ((ρ : ℝ) + 1) ^ H)
        ≤ Real.exp H * Real.exp (H * (lam * L + 1)) *
          (Real.exp H * Real.exp (H * Real.log (L + 1))) := by gcongr
      _ = Real.exp (H * W) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hW]; ring_nf
  have hnear' : Real.exp (H * W) ≤ Real.exp ((β * L + 3 * Real.log L / lam + 1) * W) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hH' hW0)
  -- the first moment
  set κ := K / L with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ hL0]; linarith
  have hlogκ : Real.log κ = (1 - β) * lam * L - Real.log L := by
    rw [hκ, Real.log_div hK0.ne' hL0.ne', hlogK]; ring
  have hlogκ0 : 0 ≤ Real.log κ := Real.log_nonneg hκ1
  have hC : Real.exp (ρ * Real.log κ) ≤ (d.choose ρ : ℝ) := by
    refine exp_le_choose hκ1 ?_
    calc κ * ρ ≤ κ * L := mul_le_mul_of_nonneg_left hρL.le (by linarith)
      _ = K := by rw [hκ]; field_simp
      _ ≤ d := hd1
  set κ2 := K / τ with hκ2
  have hκ21 : 1 ≤ κ2 := by rw [hκ2, le_div_iff₀ hτ0]; linarith
  have hlogκ2 : Real.log κ2 = (1 - β) * lam * L - Real.log τ := by
    rw [hκ2, Real.log_div hK0.ne' hτ0.ne', hlogK]; ring
  have hCN : Real.exp (τ * Real.log κ2) ≤ (N.choose τ : ℝ) := by
    refine exp_le_choose hκ21 ?_
    rw [hκ2, div_mul_cancel₀ _ hτ0.ne']; exact hN1
  have hθτ : Real.exp (τ * (Real.log L - lam * L)) ≤ θ ^ τ := by
    rw [← Real.exp_log (pow_pos hθ0 τ), Real.log_pow]
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := Real.log_le_log (by positivity) hθlow.le
    rw [Real.log_div hL0.ne' hn0.ne', hlogn] at this
    exact this
  have hpow1 : Real.exp (-(2 * L / q)) ≤ (1 - θ) ^ sS * (1 - θ) ^ (N - τ) := by
    obtain ⟨hb, -⟩ := s113_exp_le_one_sub hθ0.le hθhalf
    rw [← pow_add]
    calc Real.exp (-(2 * L / q)) ≤ Real.exp (-(2 * θ) * ((sS + (N - τ) : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.2
          have : θ * ((sS + (N - τ) : ℕ) : ℝ) ≤ L / q := by
            calc θ * ((sS + (N - τ) : ℕ) : ℝ) ≤ θ * n :=
                  mul_le_mul_of_nonneg_left hsN hθ0.le
              _ = n * θ := by ring
              _ ≤ L / q := hnθ
          have e : 2 * L / q = 2 * (L / q) := by ring
          rw [e]; nlinarith
      _ = Real.exp (-(2 * θ)) ^ (sS + (N - τ)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ (1 - θ) ^ (sS + (N - τ)) := pow_le_pow_left₀ (Real.exp_pos _).le hb _
  set Low := (L - Real.log (L / q) / lam) * ((1 - β) * lam * L - Real.log L) -
    (2 * L + 1) * (β * lam * L + 2) - 2 * L / q with hLow
  have hτlog : (τ : ℝ) * Real.log κ2 + τ * (Real.log L - lam * L) ≥
      -((2 * L + 1) * (β * lam * L + 2)) := by
    rw [hlogκ2]
    have hX0 : 0 ≤ β * lam * L + (Real.log τ - Real.log L) := by
      have : Real.log L ≤ Real.log τ := Real.log_le_log hL0 (by linarith)
      have : 0 ≤ β * lam * L := by positivity
      linarith
    have hX1 : Real.log τ - Real.log L ≤ 2 := by
      rw [← Real.log_div hτ0.ne' hL0.ne']
      have h3 : (τ : ℝ) / L ≤ 3 := by rw [div_le_iff₀ hL0]; linarith
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < τ / L by positivity)
      linarith
    have e : (τ : ℝ) * ((1 - β) * lam * L - Real.log τ) + τ * (Real.log L - lam * L) =
        -(τ * (β * lam * L + (Real.log τ - Real.log L))) := by ring
    rw [e, ge_iff_le, neg_le_neg_iff]
    calc (τ : ℝ) * (β * lam * L + (Real.log τ - Real.log L))
        ≤ (2 * L + 1) * (β * lam * L + (Real.log τ - Real.log L)) :=
          mul_le_mul_of_nonneg_right hτ2.le hX0
      _ ≤ (2 * L + 1) * (β * lam * L + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hρlog : (L - Real.log (L / q) / lam) * Real.log κ ≤ ρ * Real.log κ :=
    mul_le_mul_of_nonneg_right hρlow hlogκ0
  have hfirst : Real.exp Low ≤ (d.choose ρ : ℝ) *
      ((N.choose τ : ℝ) * (1 - θ) ^ sS * θ ^ τ * (1 - θ) ^ (N - τ)) := by
    have e : (N.choose τ : ℝ) * (1 - θ) ^ sS * θ ^ τ * (1 - θ) ^ (N - τ) =
        (N.choose τ : ℝ) * θ ^ τ * ((1 - θ) ^ sS * (1 - θ) ^ (N - τ)) := by ring
    rw [e]
    calc Real.exp Low ≤ Real.exp (ρ * Real.log κ) * (Real.exp (τ * Real.log κ2) *
          Real.exp (τ * (Real.log L - lam * L)) * Real.exp (-(2 * L / q))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.2
          rw [hLow, ← hlogκ]
          linarith
      _ ≤ _ := by gcongr
  have hfpos : 0 < (d.choose ρ : ℝ) *
      ((N.choose τ : ℝ) * (1 - θ) ^ sS * θ ^ τ * (1 - θ) ^ (N - τ)) :=
    lt_of_lt_of_le (Real.exp_pos _) hfirst
  rw [div_le_iff₀ hfpos]
  calc ((H * (d + 1) ^ H * (H * (ρ + 1) ^ H) : ℕ) : ℝ)
      ≤ Real.exp ((β * L + 3 * Real.log L / lam + 1) * W) := hnear.trans hnear'
    _ = Real.exp (s113gN p β L) * Real.exp Low := by
        rw [← Real.exp_add]; congr 1
        rw [s113gN, hLow, hW, ← hq, ← hlam]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfirst (Real.exp_pos _).le

theorem s113_step {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ0 : 0 < β) {n sS N d ρ : ℕ}
    (hL1 : 1 ≤ coverL p n) (hL3 : 3 * coverL p n ≤ (n : ℝ) ^ (1 - β))
    (hL4 : coverL p n ^ 4 ≤ n) (hLq : 2 ≤ (1 - p) * coverL p n ^ 3)
    (hsN : sS + N ≤ n) (hd1 : (n : ℝ) ^ (1 - β) ≤ d) (hd2 : d ≤ n)
    (hN1 : (n : ℝ) ^ (1 - β) ≤ N)
    (hρ1 : coverL p n < n * (1 - p) ^ ρ) (hρ2 : (n : ℝ) * (1 - p) ^ ρ ≤ coverL p n / (1 - p)) :
    pr p (fun x : (Fin sS ⊕ Fin N) × Fin d → Bool =>
        ¬ ∃ R : Finset (Fin d), R.card = ρ ∧ s113Good ⌈2 * coverL p n⌉₊ R x) ≤
      Real.exp (s113gN p β (coverL p n)) + Real.exp (s113a p (coverL p n)) - 1 := by
  have hLlam' : coverL p n * Real.log (1 / (1 - p)) = Real.log n := by
    have : Real.log (1 / (1 - p)) ≠ 0 := by
      rw [one_div, Real.log_inv, neg_ne_zero]
      exact (Real.log_neg (by linarith) (by linarith)).ne
    rw [coverL, Real.logb, div_mul_cancel₀ _ this]
  set L := coverL p n with hLdef
  set q := 1 - p with hq
  set lam := Real.log (1 / q) with hlam
  set θ := q ^ ρ with hθdef
  set τ := ⌈2 * L⌉₊ with hτdef
  set H := ⌈(β * Real.log n + 3 * Real.log L) / lam⌉₊ with hHdef
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hlogq : Real.log q = -lam := by rw [hlam, one_div, Real.log_inv]; ring
  have hlam0 : 0 < lam := by have := Real.log_neg hq0 hq1; linarith
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; rw [h0, Nat.cast_zero, Real.log_zero] at hLlam'; nlinarith
    · exact_mod_cast h0
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    exact_mod_cast this
  have hlogn : Real.log n = lam * L := by rw [← hLlam']; ring
  have hθ0 : 0 < θ := by positivity
  have hrpow : (n : ℝ) ^ (1 - β) = Real.exp ((1 - β) * (lam * L)) := by
    rw [Real.rpow_def_of_pos hn0, hlogn]; ring_nf
  have hexpn : Real.exp (lam * L) = n := by rw [← hlogn, Real.exp_log hn0]
  -- `θ`
  have hθlow : L / n < θ := by rw [div_lt_iff₀ hn0]; linarith
  have hnθ : (n : ℝ) * θ ≤ L / q := hρ2
  have hθup : θ ≤ 1 / (q * L ^ 3) := by
    have h1 : θ ≤ L / q / n := by rw [le_div_iff₀ hn0]; linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : L / q * (q * L ^ 3) = L ^ 4 := by field_simp
    rw [e]; linarith
  have hθhalf : θ ≤ 1 / 2 := hθup.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- `ρ`
  have hlognθ : Real.log (n * θ) = lam * (L - ρ) := by
    rw [Real.log_mul hn0.ne' hθ0.ne', hθdef, Real.log_pow, hlogq, hlogn]; ring
  have hρL : (ρ : ℝ) < L := by
    have h1 : 0 < Real.log (n * θ) := by
      have := Real.log_lt_log hL0 hρ1
      linarith
    rw [hlognθ] at h1
    nlinarith
  have hρlow : L - Real.log (L / q) / lam ≤ ρ := by
    have h1 := Real.log_le_log (by positivity) hnθ
    rw [hlognθ] at h1
    have h2 : L - ρ ≤ Real.log (L / q) / lam := by rw [le_div_iff₀ hlam0]; linarith
    linarith
  -- `τ`
  have hτ1 : 2 * L ≤ τ := Nat.le_ceil _
  have hτ2 : (τ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hτ3 : (τ : ℝ) ≤ 3 * L := by linarith
  have hτ0 : (0 : ℝ) < τ := by linarith
  -- the sizes
  have hρd : ρ ≤ d := by
    have : (ρ : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hτN : τ ≤ N := by
    have : (τ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  -- the second-moment bound
  have hmain := s113_bound (S := Fin sS) (B := Fin N) (D := Fin d) (p := p) hp0 hp1 (ρ := ρ)
    (τ := τ) H (n := (n : ℝ)) (by simpa using hρd) hθhalf (by simpa using hτN)
    (by simp only [Fintype.card_fin]; exact_mod_cast hsN)
  simp only [Fintype.card_fin] at hmain
  rw [← hq, ← hθdef] at hmain
  refine hmain.trans ?_
  -- `H`
  have hH1 : (β * Real.log n + 3 * Real.log L) / lam ≤ H := Nat.le_ceil _
  have hH2 : (H : ℝ) < (β * Real.log n + 3 * Real.log L) / lam + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hH' : (H : ℝ) ≤ β * L + 3 * Real.log L / lam + 1 := by
    have e : (β * Real.log n + 3 * Real.log L) / lam = β * L + 3 * Real.log L / lam := by
      rw [hlogn]; field_simp
    linarith
  have hqH : q ^ H * Real.exp (β * (lam * L)) * L ^ 3 ≤ 1 := by
    have h1 : q ^ H = Real.exp (-(lam * H)) := by
      rw [← Real.exp_log (pow_pos hq0 H), Real.log_pow, hlogq]; ring_nf
    have h2 : β * (lam * L) + 3 * Real.log L ≤ lam * H := by
      rw [div_le_iff₀ hlam0, hlogn] at hH1; linarith
    have h3 : L ^ 3 = Real.exp (3 * Real.log L) := by
      rw [← Real.exp_log (pow_pos hL0 3), Real.log_pow]; push_cast; ring_nf
    rw [h1, h3, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hqH0 : 0 ≤ q ^ H := by positivity
  -- `H`
  have hH1 : (β * Real.log n + 3 * Real.log L) / lam ≤ H := Nat.le_ceil _
  have hH2 : (H : ℝ) < (β * Real.log n + 3 * Real.log L) / lam + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hH' : (H : ℝ) ≤ β * L + 3 * Real.log L / lam + 1 := by
    have e : (β * Real.log n + 3 * Real.log L) / lam = β * L + 3 * Real.log L / lam := by
      rw [hlogn]; field_simp
    linarith
  have hqH : q ^ H * Real.exp (β * (lam * L)) * L ^ 3 ≤ 1 := by
    have h1 : q ^ H = Real.exp (-(lam * H)) := by
      rw [← Real.exp_log (pow_pos hq0 H), Real.log_pow, hlogq]; ring_nf
    have h2 : β * (lam * L) + 3 * Real.log L ≤ lam * H := by
      rw [div_le_iff₀ hlam0, hlogn] at hH1; linarith
    have h3 : L ^ 3 = Real.exp (3 * Real.log L) := by
      rw [← Real.exp_log (pow_pos hL0 3), Real.log_pow]; push_cast; ring_nf
    rw [h1, h3, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by rw [hrpow]; exact Real.exp_pos _) hN1
  have hnN : (n : ℝ) ≤ Real.exp (β * (lam * L)) * N := by
    have : (n : ℝ) = Real.exp (β * (lam * L)) * Real.exp ((1 - β) * (lam * L)) := by
      rw [← Real.exp_add, ← hexpn]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (hrpow ▸ hN1) (Real.exp_pos _).le
  have hB := s113_far (p := p) (τ := τ) hq0 hL0 hθ0 hθhalf hθup hθlow hn0 hnθ hτ2.le hNpos hnN
    (Real.one_le_exp (by positivity)) (by positivity) hqH
  have hA := s113_near (p := p) (β := β) (H := H) (sS := sS) hq0 hlam hlam0 hβ0 hL1 hn0 hlogn
    (Real.exp_pos _) (Real.log_exp _) (hrpow ▸ hL3) hθ0 hθhalf hθlow hnθ hρL hρlow hτ1 hτ2
    (hrpow ▸ hd1) (by exact_mod_cast hd2) (hrpow ▸ hN1)
    (by have : sS + (N - τ) ≤ n := by omega
        exact_mod_cast this) hH'
  linarith

end Modal.Random
