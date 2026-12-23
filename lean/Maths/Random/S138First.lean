import Maths.Random.S138Det

/-!
# S138, part 5: the sizes, `|A|` and `Pr(G_ω)`

The sizes of Theorem 138 (book: "Sizes and configurations"): `a = r = s062c30639 n` (so that
`ξ = n 2^{-r} ∈ [L/√2, √2 L]`; the book takes the smallest such integer, the same window),
`b = r - 1`, `t = r + 1`, and `v = ⌊L⌋` (the book: `⌈L⌉`; here `ψ = n 2^{-v} ∈ [1, 2)` in place of
`(1/2, 1]`, so that `v ≤ L`, as the analytic bound `s062_T_ge` needs). `M = ⌈L⌉` (the book:
`L + 1`). The vectors: case A and D `(r, r, r-1, r+1, v)`, B `(r, r-1, r, r+1, v)`,
C `(r-1, r, r, r+1, v)`.

* `s138_sizes`: the facts used below.
* `s138_alpha`: `|A| = r² + 2r(r-1) + (r+1)(r-1) + (r+1)v` in all four cases (the book's
  `F = a² + 2ab + bt + tv`).
* `s138_pi`: `Pr(G_ω) ≥ 2^{-|A|} ι e₀^{n-u}` with `ι = (1 - 3L/n)^{6u}`; `s138_ι_tendsto`: `ι → 1`.
* The first moment is in `S138Elow`.
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## The sizes -/

/-- `r` (the book's `a`). -/
noncomputable def s138r (n : ℕ) : ℕ := s062c30639 n
/-- `v = ⌊L⌋`. -/
noncomputable def s138v (n : ℕ) : ℕ := ⌊s059L n⌋₊

/-- The sizes, cases A and D. -/
noncomputable def s138sA (n : ℕ) : Fin 5 → ℕ :=
  ![s138r n, s138r n, s138r n - 1, s138r n + 1, s138v n]
/-- The sizes, case B. -/
noncomputable def s138sB (n : ℕ) : Fin 5 → ℕ :=
  ![s138r n, s138r n - 1, s138r n, s138r n + 1, s138v n]
/-- The sizes, case C. -/
noncomputable def s138sC (n : ℕ) : Fin 5 → ℕ :=
  ![s138r n - 1, s138r n, s138r n, s138r n + 1, s138v n]

/-- `|A|`. -/
def s138α (r v : ℕ) : ℕ := r * r + 2 * (r * (r - 1)) + (r + 1) * (r - 1) + (r + 1) * v

/-- `ι = (1 - 3L/n)^{6u}`. -/
noncomputable def s138ι (n : ℕ) : ℝ := (1 - 3 * s059L n / n) ^ (6 * (4 * s138r n + s138v n))

lemma s138_sizes : ∀ᶠ n : ℕ in atTop,
    128 ≤ s059L n ∧ 1 ≤ n ∧ 64 * s059L n ^ 3 ≤ n ∧
    2 ≤ s138r n ∧ (s138r n : ℝ) + 1 ≤ s059L n ∧
    s059L n - 2 * (1 + Real.log (s059L n)) ≤ s138r n ∧
    √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s138r n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s138r n ≤ √2 * s059L n ∧
    1 ≤ s138v n ∧ s059L n - 1 ≤ s138v n ∧ (s138v n : ℝ) ≤ s059L n ∧
    s059L n ≤ s121M n ∧ (s121M n : ℝ) < s059L n + 1 ∧
    s138r n + 1 ≤ s121M n ∧ s138v n ≤ s121M n ∧ 3 * s121M n ≤ 4 * s138r n ∧
    4 * s138r n + s138v n ≤ 5 * s121M n := by
  filter_upwards [s121_sizes] with n hs
  obtain ⟨hL, hn, hnL, hr2, hrL, hr3, c4, c5, -, -, -, j1, j2, hrM, hM, -⟩ := hs
  set L := s059L n
  have hr2' : 2 ≤ s138r n := hr2
  have hnL' : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  -- `r + 1 ≤ L`
  have hr1L : (s138r n : ℝ) + 1 ≤ L := by
    by_contra h
    push Not at h
    have h1 := s062_half_pow_le (i := s138r n) (x := L - 1) (by linarith)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    have h2 : (n : ℝ) * (2 : ℝ) ^ (-(L - 1)) = 2 := by
      rw [hnL', ← Real.rpow_add (by norm_num)]; ring_nf; norm_num
    have h3 : (n : ℝ) * (1 / 2 : ℝ) ^ s138r n ≤ 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2.le
    have : √2 * L / 2 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s138r n := c4
    nlinarith
  have hv1 : L - 1 < (s138v n : ℝ) := Nat.sub_one_lt_floor _
  have hv2 : (s138v n : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hv1' : 1 ≤ s138v n := by
    have : (0 : ℝ) < s138v n := by linarith
    exact_mod_cast this
  have hr1M : s138r n + 1 ≤ s121M n := by
    have : ((s138r n + 1 : ℕ) : ℝ) ≤ s121M n := by push_cast; linarith
    exact_mod_cast this
  have hvM : s138v n ≤ s121M n := by
    have : (s138v n : ℝ) ≤ s121M n := by linarith
    exact_mod_cast this
  refine ⟨hL, hn, hnL, hr2', hr1L, hr3, c4, c5, hv1', hv1.le, hv2, j1, j2, hr1M, hvM, hM, ?_⟩
  omega

/-- `2^{-k} ≤ 3L/n` for the sizes `r - 1, r, r + 1, v`. -/
lemma s138_eps : ∀ᶠ n : ℕ in atTop,
    (1 - 1 / 2 : ℝ) ^ (s138r n - 1) ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ s138r n ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ (s138r n + 1) ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ s138v n ≤ 3 * s059L n / n := by
  filter_upwards [s138_sizes] with n hs
  obtain ⟨hL, hn, -, hr2, -, -, -, c5, -, hv1, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have e : (1 / 2 : ℝ) ^ s138r n = (1 / 2 : ℝ) ^ (s138r n - 1) / 2 := by
    rw [show s138r n = s138r n - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]; ring
  have e' : (1 / 2 : ℝ) ^ (s138r n + 1) = (1 / 2 : ℝ) ^ s138r n / 2 := by
    rw [pow_succ]; ring
  have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s138r n := by positivity
  simp only [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hn0]; rw [e] at c5; nlinarith
  · rw [le_div_iff₀ hn0]; nlinarith
  · rw [le_div_iff₀ hn0, e']; nlinarith
  · have h1 := s062_half_pow_le (i := s138v n) (x := s059L n - 1) hv1
    rw [hq] at h1
    have h2 : (2 : ℝ) ^ (-(s059L n - 1)) = 2 / n := by
      rw [show -(s059L n - 1) = -s059L n + 1 by ring, Real.rpow_add (by norm_num),
        Real.rpow_one, ← s062_inv_n hn]
      ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff_of_pos_right hn0]; linarith

/-- The requirement sizes are among `r - 1, r, r + 1, v`. -/
lemma s138_eps_vec {n : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n)
    {ε : ℝ} (h0 : (1 - 1 / 2 : ℝ) ^ (s138r n - 1) ≤ ε) (h1 : (1 - 1 / 2 : ℝ) ^ s138r n ≤ ε)
    (h2 : (1 - 1 / 2 : ℝ) ^ (s138r n + 1) ≤ ε) (h3 : (1 - 1 / 2 : ℝ) ^ s138v n ≤ ε) :
    ∀ r' : Fin 6, (1 - 1 / 2 : ℝ) ^ s (s138rq r').1 ≤ ε := by
  intro r'
  rcases hs with rfl | rfl | rfl <;> fin_cases r' <;>
    first | exact h0 | exact h1 | exact h2 | exact h3

lemma s138_sum {n : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n)
    (hr : 1 ≤ s138r n) : ∑ a, s a = 4 * s138r n + s138v n := by
  rcases hs with rfl | rfl | rfl <;> simp [s138sA, s138sB, s138sC, Fin.sum_univ_five] <;> omega

/-! ## `|A|` -/

lemma s138_PA_inj (j : Fin 3) : Function.Injective (s138PA j) :=
  s137Pa_inj (by fin_cases j <;> decide)

theorem s138_alpha_A {n : ℕ} {ω : Fin 5 → Finset (Fin n)} (hr : 1 ≤ s138r n)
    (hω : ω ∈ s062Cfg n (s138sA n)) :
    (s120Forb (s138PA 2) ω).card = s138α (s138r n) (s138v n) := by
  rw [s138_card_forb (s138_PA_inj 2) hω]
  obtain ⟨k, hk⟩ : ∃ k, s138r n = k + 1 := ⟨s138r n - 1, by omega⟩
  simp only [Fin.sum_univ_five, s138PA, s137Pa, s138j, s138sA, s138α, hk]
  simp
  ring

theorem s138_alpha_B {n : ℕ} {ω : Fin 5 → Finset (Fin n)} (hr : 1 ≤ s138r n)
    (hω : ω ∈ s062Cfg n (s138sB n)) :
    (s120Forb (s138PA 1) ω).card = s138α (s138r n) (s138v n) := by
  rw [s138_card_forb (s138_PA_inj 1) hω]
  obtain ⟨k, hk⟩ : ∃ k, s138r n = k + 1 := ⟨s138r n - 1, by omega⟩
  simp only [Fin.sum_univ_five, s138PA, s137Pa, s138j, s138sB, s138α, hk]
  simp
  ring

theorem s138_alpha_C {n : ℕ} {ω : Fin 5 → Finset (Fin n)} (hr : 1 ≤ s138r n)
    (hω : ω ∈ s062Cfg n (s138sC n)) :
    (s120Forb (s138PA 0) ω).card = s138α (s138r n) (s138v n) := by
  rw [s138_card_forb (s138_PA_inj 0) hω]
  obtain ⟨k, hk⟩ : ∃ k, s138r n = k + 1 := ⟨s138r n - 1, by omega⟩
  simp only [Fin.sum_univ_five, s138PA, s137Pa, s138j, s138sC, s138α, hk]
  simp
  ring

theorem s138_alpha_D {n : ℕ} {ω : Fin 5 → Finset (Fin n)} (hr : 1 ≤ s138r n)
    (hω : ω ∈ s062Cfg n (s138sA n)) :
    (s120Forb s137Pb ω).card = s138α (s138r n) (s138v n) := by
  rw [s138_card_forb s137Pb_inj hω]
  obtain ⟨k, hk⟩ : ∃ k, s138r n = k + 1 := ⟨s138r n - 1, by omega⟩
  simp only [Fin.sum_univ_five, s137Pb, s138sA, s138α, hk]
  simp
  ring

/-! ## `Pr(G_ω)` and `ι` -/

/-- **The probability of one configuration.** -/
lemma s138_pi (P : Fin 5 → Fin 5 × Fin 5) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n)
    (hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      (s120Forb P ω).card = s138α (s138r n) (s138v n)) :
    ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s138D P n (s n)).s,
      (1 - 1 / 2 : ℝ) ^ s138α (s138r n) (s138v n) * s138ι n *
        s062e0 (1 - 1 / 2) (s138D P n (s n)).s (s138D P n (s n)).rq ^
          (n - ∑ a, (s138D P n (s n)).s a) ≤ pr (1 / 2) ((s138D P n (s n)).Good ω) := by
  filter_upwards [s138_eps, s138_sizes, hα] with n hε hz hα
  obtain ⟨hL, hn, hnL, hr2, -⟩ := hz
  obtain ⟨e0, e1, e2, e3⟩ := hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro ω hω
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h := s138_pr_ge (P := P) hω (s138_eps_vec (hs n) e0 e1 e2 e3) (by positivity)
    (by rw [div_le_one hn0]; nlinarith)
  have hsum : ∑ a, (s138D P n (s n)).s a = 4 * s138r n + s138v n := s138_sum (hs n) (by omega)
  rw [hα ω hω, hsum] at h
  rw [hsum]
  exact h

/-- **`ι → 1`.** -/
lemma s138_ι_tendsto : Tendsto s138ι atTop (𝓝 1) := by
  have h1 := s062_tendsto_L_pow 2 (b := 1) one_pos 100
  have hlim : Tendsto (fun n : ℕ => 1 - 100 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s138_sizes] with n hs
    obtain ⟨hL, hn, hnL, -, hr1, -, -, -, -, -, hv2, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hA := Modal.S045.one_sub_pow_ge hx (6 * (4 * s138r n + s138v n))
    unfold s138ι
    refine le_trans ?_ hA
    rw [one_mul, ← hinv]
    push_cast
    have hu : (6 * (4 * (s138r n : ℝ) + s138v n)) ≤ 30 * s059L n := by linarith
    have : (6 * (4 * (s138r n : ℝ) + s138v n)) * (3 * s059L n / n) ≤
        30 * s059L n * (3 * s059L n / n) := by gcongr
    have e : 30 * s059L n * (3 * s059L n / n) = 90 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
    nlinarith [sq_nonneg (s059L n), inv_nonneg.2 hn0.le, mul_nonneg (sq_nonneg (s059L n))
      (inv_nonneg.2 hn0.le)]
  · filter_upwards [s138_sizes] with n hs
    obtain ⟨hL, hn, hnL, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hx0 : 0 ≤ 3 * s059L n / n := by positivity
    unfold s138ι
    exact pow_le_one₀ (by linarith) (by linarith)

/-! ## The first moment -/

/-- The real inequality of the exponent. -/
lemma s138_exp {L ℓ r v a1 a2 a3 ρ : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hr1 : L - 2 * (1 + ℓ) ≤ r) (hv1 : L - 1 ≤ v) (hv2 : v ≤ L)
    (g1 : 0 ≤ a1) (g1' : a1 ≤ 3 / 2) (g2 : 0 ≤ a2) (g2' : a2 ≤ 3)
    (g3 : -1 ≤ a3) (g3' : a3 ≤ 1)
    (hm : 1 / 3 ≤ 2 * a1 + 2 * a2 + a3 - 5 * ρ) :
    1 / 3 * L - 18 * (1 + ℓ) - 3 ≤
      r * a1 + (r - 1) * a1 + r * a2 + (r + 1) * a2 + v * a3 - 5 * ρ * L := by
  have h1 : 0 ≤ (r - (L - 2 * (1 + ℓ))) * a1 := mul_nonneg (by linarith) g1
  have h2 : 0 ≤ (r - (L - 2 * (1 + ℓ))) * a2 := mul_nonneg (by linarith) g2
  have h3 : 0 ≤ L * (2 * a1 + 2 * a2 + a3 - 5 * ρ - 1 / 3) := mul_nonneg hL (by linarith)
  have h4 : 0 ≤ (2 * (1 + ℓ)) * (3 / 2 - a1) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (2 * (1 + ℓ)) * (3 - a2) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (L - v) * (1 - a3) := mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ (v - (L - 1)) * (1 + a3) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The concavity bound: `ln 2 + 5(1 + ln ρ - ρ) ≥ 1/3` on `[1/√2, √2]`. -/
lemma s138_main {ρ : ℝ} (h1 : √2 / 2 ≤ ρ) (h2 : ρ ≤ √2) :
    1 / 3 ≤ 2 * (1 + Real.log ρ) + 2 * (1 + Real.log (2 * ρ)) + (1 + Real.log (ρ / 2)) -
      5 * ρ := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hρ : 0 < ρ := by linarith
  have hm := s062_g_min (a := 1) (by norm_num) (by positivity) h1 h2
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  rw [e1, s062_log_sqrt2] at hm
  have hm' : -(677 / 10000) ≤ 1 + Real.log ρ - 1 * ρ := by
    refine le_trans ?_ hm
    rw [le_min_iff]; constructor <;> nlinarith
  rw [Real.log_mul (by norm_num) hρ.ne', Real.log_div hρ.ne' (by norm_num)]
  linarith

/-- The products of the binomial coefficients and `e₀`, in the three orders. -/
lemma s138_vec_facts {n : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n) :
    ∏ a, (n.choose (s a) : ℝ) = (n.choose (s138r n) : ℝ) * n.choose (s138r n) *
      n.choose (s138r n - 1) * n.choose (s138r n + 1) * n.choose (s138v n) ∧
    s062e0 (1 - 1 / 2) s s138rq = (1 - (1 / 2 : ℝ) ^ s138r n) * (1 - (1 / 2 : ℝ) ^ s138r n) *
      (1 - (1 / 2 : ℝ) ^ (s138r n - 1)) * (1 - (1 / 2 : ℝ) ^ (s138r n + 1)) *
      (1 - (1 / 2 : ℝ) ^ (s138r n + 1)) * (1 - (1 / 2 : ℝ) ^ s138v n) := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  unfold s062e0
  rw [hq, Fin.prod_univ_five, Fin.prod_univ_six]
  rcases hs with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    simp only [s138rq, s138sA, s138sB, s138sC, Fin.isValue, Matrix.cons_val] <;>
    ring

end Modal.Random
