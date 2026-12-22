import Maths.Random.S054First
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# S54, part 3: the bound at one size (`s054_bound_at`)

The three ranges of `k` of `Maths/Random/S054First.lean` put together; see there.
-/

namespace Modal.S054

open Finset

/-! ## The exponents of the main terms -/

/-- Lattice point `γ = U / L ≥ g ≥ 2` (the case `k = m - 1`). -/
lemma s054_exp_A {L U r1 r2 g : ℝ} (hL : 0 < L) (hr1 : 0 < r1) (hr2 : 0 < r2) (h1 : r1 ≤ L)
    (h2 : r2 ≤ L) (hg : 2 ≤ g) (hU : g * L ≤ U) :
    s054h r1 U + s054h r2 U - U ≤ L * s054Φ1 g := by
  have hLU : L ≤ U := by nlinarith
  have hU0 : 0 < U := by linarith
  have a1 := s054h_mono_r hr1 h1 hLU
  have a2 := s054h_mono_r hr2 h2 hLU
  have hγ : g ≤ U / L := by rw [le_div_iff₀ hL]; exact hU
  have hγ0 : 0 < U / L := by linarith
  have e : U = U / L * L := by field_simp
  have a3 : s054h L U = L * (1 + Real.log (U / L)) := by
    conv_lhs => rw [e]
    exact s054h_scale hL hγ0
  have a4 := s054Φ1_anti hg hγ
  have a5 : L * s054Φ1 (U / L) ≤ L * s054Φ1 g := mul_le_mul_of_nonneg_left a4 hL.le
  have a6 : L * s054Φ1 (U / L) = 2 * (L * (1 + Real.log (U / L))) - U := by
    unfold s054Φ1
    have : L * (U / L) = U := by field_simp
    linear_combination -this
  linarith

/-- Lattice point `γ = U / L ∈ [c₁, c₂]` (the case `k = m`). -/
lemma s054_exp_B {L U c1 c2 m r : ℝ} (hc1 : 1 / 2 ≤ c1) (hc2 : c2 ≤ 2) (hU1 : c1 * L ≤ U)
    (hU2 : U ≤ c2 * L) (hUm : U ≤ m) (hmL : m ≤ L) (hmr : m ≤ r) (hL : 0 < L) :
    s054h m U + s054h r U - U ≤ L * s054Φ1 c2 + 2 * (L - m) := by
  have hU0 : 0 < U := by nlinarith
  have hm0 : 0 < m := by linarith
  have a1 := s054h_anti_r hU0 hUm hmr
  have hγ1 : c1 ≤ U / L := by rw [le_div_iff₀ hL]; exact hU1
  have hγ2 : U / L ≤ c2 := by rw [div_le_iff₀ hL]; exact hU2
  have hγ0 : 0 < U / L := by linarith
  have hlogU : Real.log U = Real.log (U / L) + Real.log L := by
    rw [Real.log_div hU0.ne' hL.ne']; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpos : 0 ≤ 1 + Real.log (U / L) := by
    have h1 : Real.log (1 / 2) ≤ Real.log (U / L) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have a2 : s054h m U ≤ L * (1 + Real.log (U / L)) + (L - m) := by
    unfold s054h
    rw [hlogU]
    have h1 := s054_mul_log_sub_le hL hm0
    have h2 := mul_le_mul_of_nonneg_right hmL hpos
    nlinarith
  have a4 := s054Φ1_mono hγ0 hγ2 hc2
  have a5 : L * s054Φ1 (U / L) ≤ L * s054Φ1 c2 := mul_le_mul_of_nonneg_left a4 hL.le
  have a6 : L * s054Φ1 (U / L) = 2 * (L * (1 + Real.log (U / L))) - U := by
    unfold s054Φ1
    have : L * (U / L) = U := by field_simp
    linear_combination -this
  linarith

lemma s054_psi_at {L β ε j : ℝ} (hL : 0 < L) (hβ : 0 < β) (hε : ε < 1) (hβε : β ≤ 1 - ε)
    (hj : (1 - ε) * L ≤ j) : s054h j (β * L) - 2 * (β * L) ≤ L * s054Φ2e ε β := by
  have h1 : β * L ≤ (1 - ε) * L := mul_le_mul_of_nonneg_right hβε hL.le
  have := s054h_anti_r (mul_pos hβ hL) h1 hj
  rw [← s054_h_eps hL hβ hε]
  linarith

/-! ## The pieces of the bound -/

/-- The classes `C` with more than `L` points: `D` is tiny. -/
lemma s054_tiny {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n j0 : ℕ} {L ε Q A : ℝ} (hn : 1 ≤ n)
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hL0 : 0 < L) (hε1 : ε < 1)
    (hj0 : 1 ≤ j0) (hj0a : (1 - ε) * L ≤ j0) (hj0b : (j0 : ℝ) ≤ (1 - ε) * L + 1)
    (hQ0 : 0 ≤ Q) (hQA : Q ≤ A)
    (hs3 : A * L ≤ q / 2 * Real.exp (ε * (-Real.log q) * L))
    (hs4 : 2 * (Q + -Real.log q) * L ≤ -Real.log q * n)
    (hs5 : 1 + Q / (1 - ε) ≤ Real.log ((1 - ε) * L)) :
    Real.exp (-((n : ℝ) / 2 * q ^ j0)) ≤ Real.exp (-(A * L)) ∧
      ∀ k c : ℕ, L < c → s054D q n k c ≤ 3 * Real.exp (-(Q * L)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hε' : 0 < 1 - ε := by linarith
  have hX : Real.exp (-((n : ℝ) / 2 * q ^ j0)) ≤ Real.exp (-(A * L)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : q * Real.exp (ε * (-Real.log q) * L) ≤ (n : ℝ) * q ^ j0 := by
      have e1 : q * Real.exp (ε * (-Real.log q) * L) =
          Real.exp (Real.log q + ε * (-Real.log q) * L) := by
        rw [Real.exp_add, Real.exp_log hq0]
      rw [e1, hnL, s054_qpow hq0, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (j0 : ℝ) * Real.log q ≥ ((1 - ε) * L + 1) * Real.log q :=
        mul_le_mul_of_nonpos_right hj0b (by linarith)
      linarith only [h3]
    linarith only [h1, hs3]
  refine ⟨hX, fun k c hc => ?_⟩
  have h := s054D_le_small hq0 hq1 (k := k) hn hnL hj0 hc
  have hAQ : Real.exp (-(A * L)) ≤ Real.exp (-(Q * L)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hQA hL0.le
    linarith only [this]
  have t2 : Real.exp (s054h j0 1) ≤ Real.exp (-(Q * L)) := by
    refine Real.exp_le_exp.2 ?_
    unfold s054h
    rw [Real.log_one]
    have h1 : Real.log ((1 - ε) * L) ≤ Real.log j0 :=
      Real.log_le_log (mul_pos hε' hL0) hj0a
    have h2 : Q / (1 - ε) ≤ Real.log j0 - 1 := by linarith only [h1, hs5]
    have h3 : Q ≤ (Real.log j0 - 1) * (1 - ε) := by rwa [div_le_iff₀ hε'] at h2
    have h4 : 0 ≤ Real.log j0 - 1 := by
      have : 0 ≤ Q / (1 - ε) := div_nonneg hQ0 hε'.le
      linarith only [this, h2]
    have h5 : (Real.log j0 - 1) * ((1 - ε) * L) ≤ (Real.log j0 - 1) * j0 :=
      mul_le_mul_of_nonneg_left hj0a h4
    have h6 : Q * L ≤ (Real.log j0 - 1) * (1 - ε) * L :=
      mul_le_mul_of_nonneg_right h3 hL0.le
    nlinarith only [h5, h6]
  have t3 : Real.exp (-Real.log q * L - -Real.log q * ((n : ℝ) / 2)) ≤
      Real.exp (-(Q * L)) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith only [hs4]
  linarith only [h, hX.trans hAQ, t2, t3]

/-- The classes `C` with `m ≤ c ≤ L` points. -/
lemma s054_hd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m j0 : ℕ} {L c1 c2 ε M2 A : ℝ}
    (hn : 1 ≤ n) (hL0 : 0 < L)
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hc10 : 0 < c1) (hc12 : c1 ≤ c2) (hc2 : c2 ≤ 1 - ε)
    (hqc2 : 2 * (c2 * q) ≤ 1 - ε) (hj0 : 1 ≤ j0) (hj0a : (1 - ε) * L ≤ j0)
    (hj0c : (j0 : ℝ) ≤ 2 * (c1 * L)) (h2Ln : 2 * L ≤ n)
    (hM2a : s054Φ2e ε c1 ≤ M2) (hM2b : s054Φ2e ε (c2 * q) ≤ M2)
    (hX : Real.exp (-((n : ℝ) / 2 * q ^ j0)) ≤ Real.exp (-(A * L))) :
    ∀ k c : ℕ, m ≤ c → (c : ℝ) ≤ L →
      (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-(A * L)) + Real.exp (L * M2) := by
  intro k c hmc hcL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc20 : 0 < c2 := by linarith
  have h2c : 2 * c ≤ n := by
    have : (2 : ℝ) * c ≤ n := by linarith
    exact_mod_cast this
  have hqcm : q ^ c ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le hmc
  have hμm : (n : ℝ) * q ^ c ≤ (n : ℝ) * q ^ m := mul_le_mul_of_nonneg_left hqcm hn0.le
  have hμ0 : 0 < (n : ℝ) * q ^ c := mul_pos hn0 (pow_pos hq0 c)
  have hc2L : c2 * L ≤ (1 - ε) * L := mul_le_mul_of_nonneg_right hc2 hL0.le
  have hμj : (n : ℝ) * q ^ c ≤ j0 := by linarith
  have h := s054_eD_le hq0 hq1 (k := k) hn hj0 h2c hμj
  have t2 : s054h j0 ((n : ℝ) * q ^ c) - 2 * ((n : ℝ) * q ^ c) ≤ L * M2 := by
    rcases Nat.eq_or_lt_of_le hmc with hcm | hcm
    · rw [← hcm]
      have a1 := s054_psi_anti (r := (j0 : ℝ)) (mul_pos hc10 hL0) hw1 hj0c
      have a2 := s054_psi_at hL0 hc10 (by linarith) (by linarith) hj0a
      have a3 := mul_le_mul_of_nonneg_left hM2a hL0.le
      linarith
    · have hq1c : q ^ c ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0.le hq1.le hcm
      have hμ1 : (n : ℝ) * q ^ c ≤ c2 * q * L := by
        have h1 := mul_le_mul_of_nonneg_left hq1c hn0.le
        rw [pow_succ, ← mul_assoc] at h1
        have h2 := mul_le_mul_of_nonneg_right hw2 hq0.le
        linarith
      have h2μ : 2 * (c2 * q * L) ≤ (j0 : ℝ) := by
        have := mul_le_mul_of_nonneg_right hqc2 hL0.le
        linarith
      have a1 := s054_psi_mono (r := (j0 : ℝ)) hμ0 hμ1 h2μ
      have a2 := s054_psi_at hL0 (mul_pos hc20 hq0) (by linarith) (by linarith) hj0a
      have a3 := mul_le_mul_of_nonneg_left hM2b hL0.le
      linarith
  have := Real.exp_le_exp.2 t2
  linarith

/-- The exponents for `k ∈ {m - 1, m}`. -/
lemma s054_k_split {q : ℝ} (hq0 : 0 < q) {n m k : ℕ} {L c1 c2 M1 : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ k + 1) (hL0 : 0 < L)
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hc1 : 1 / 2 ≤ c1) (hc12 : c1 ≤ c2) (hc2 : c2 ≤ 1) (hqc : 2 * q ≤ c1)
    (hmL : (m : ℝ) ≤ L) (hUm : c2 * L ≤ m)
    (hM1a : s054Φ1 c2 ≤ M1) (hM1b : s054Φ1 (c1 / q) ≤ M1) :
    (s054h k ((n : ℝ) * q ^ k) ≤ L * (1 + Real.log (c2 / q))) ∧
      (∀ c : ℕ, m ≤ c → (c : ℝ) ≤ L →
        s054h k ((n : ℝ) * q ^ k) + s054h c ((n : ℝ) * q ^ k) - (n : ℝ) * q ^ k ≤
          L * M1 + 2 * (L - m)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc10 : 0 < c1 := by linarith
  have hc20 : 0 < c2 := by linarith
  have hkL : (k : ℝ) ≤ L := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hcq : 1 ≤ c2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hQ0 : 0 ≤ Real.log (c2 / q) := Real.log_nonneg hcq
  rcases Nat.eq_or_lt_of_le hkm with hkeq | hklt
  · -- `k = m`
    rw [hkeq]
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos hc20 hL0) hUm
    have hUm' : (n : ℝ) * q ^ m ≤ m := by linarith
    constructor
    · have h1 := s054h_le hm0 (mul_pos hn0 (pow_pos hq0 m))
      have h2 : c2 * L ≤ 1 * L := mul_le_mul_of_nonneg_right hc2 hL0.le
      have h3 := mul_nonneg hL0.le hQ0
      linarith
    · intro c hmc _
      have hmcR : (m : ℝ) ≤ c := by exact_mod_cast hmc
      have h1 := s054_exp_B hc1 (by linarith) hw1 hw2 hUm' hmL hmcR hL0
      have h2 := mul_le_mul_of_nonneg_left hM1a hL0.le
      linarith
  · -- `k = m - 1`
    have hkm1 : m = k + 1 := by omega
    have hUk : (n : ℝ) * q ^ k * q = (n : ℝ) * q ^ m := by rw [hkm1, pow_succ]; ring
    have hUlo : c1 / q * L ≤ (n : ℝ) * q ^ k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq0]; linarith
    have hUhi : (n : ℝ) * q ^ k ≤ c2 / q * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq0]; linarith
    have hg : 2 ≤ c1 / q := by rw [le_div_iff₀ hq0]; linarith
    have hLU : L ≤ (n : ℝ) * q ^ k := by
      have := mul_le_mul_of_nonneg_right hg hL0.le
      linarith
    constructor
    · have a1 := s054h_mono_r hk0 hkL hLU
      have a2 := s054h_mono_M hL0.le (by linarith) hUhi
      rw [s054h_scale hL0 (by linarith)] at a2
      linarith
    · intro c hmc hcL
      have hc0 : (0 : ℝ) < c := by
        have : (m : ℝ) ≤ c := by exact_mod_cast hmc
        have : (k : ℝ) + 1 = m := by rw [hkm1]; push_cast; ring
        linarith
      have h1 := s054_exp_A hL0 hk0 hc0 hkL hcL hg hUlo
      have h2 := mul_le_mul_of_nonneg_left hM1b hL0.le
      linarith

/-- `k ∈ {m - 1, m}`. -/
lemma s054_k_main {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m k : ℕ}
    {L c1 c2 η M1 M2 A ℓ E : ℝ}
    (hℓ : ℓ = -Real.log q)
    (hE : E = Real.exp (1 / ℓ + 2 * Real.log L / ℓ - η * L))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ k + 1) (hL0 : 1 ≤ L)
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hc1 : 1 / 2 ≤ c1) (hc12 : c1 ≤ c2) (hc2 : c2 ≤ 1) (hqc : 2 * q ≤ c1)
    (hmL : (m : ℝ) ≤ L) (hUm : c2 * L ≤ m) (hLm : L - m ≤ Real.log L / ℓ)
    (hW : 1 + Real.log (c2 / q) - c1 / q ≤ -η)
    (hM1a : s054Φ1 c2 ≤ M1) (hM1b : s054Φ1 (c1 / q) ≤ M1)
    (hM : M1 + M2 ≤ -η) (hη1 : η ≤ 1) (hAM : M1 + 1 ≤ A)
    (hδ : ∀ c : ℕ, L < c → s054D q n k c ≤ 3 * Real.exp (-((2 + Real.log (c2 / q)) * L)))
    (hd : ∀ c : ℕ, m ≤ c → (c : ℝ) ≤ L →
      (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-(A * L)) + Real.exp (L * M2)) :
    s054I q n k ≤ 4 * E + 2 * L * E := by
  have hl : 0 < ℓ := by rw [hℓ]; linarith [Real.log_neg hq0 hq1]
  have hL0' : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL0
  have h1l : 0 < 1 / ℓ := one_div_pos.2 hl
  have hlogLl : 0 ≤ 2 * Real.log L / ℓ := div_nonneg (by linarith) hl.le
  have hEge : Real.exp (-(η * L)) ≤ E := by rw [hE]; exact Real.exp_le_exp.2 (by linarith)
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨hs1, hs2⟩ := s054_k_split hq0 hn hk hkm hmk hL0' hw1 hw2 hc1 hc12 hc2 hqc hmL hUm
    hM1a hM1b
  have hY0 : 0 ≤ Real.exp (-(A * L)) + Real.exp (L * M2) := by positivity
  have hδ0 : 0 ≤ 3 * Real.exp (-((2 + Real.log (c2 / q)) * L)) := by positivity
  have hW1 : ∀ c : ℕ, 1 ≤ c → c < m → c1 * L / q ≤ (n : ℝ) * q ^ c := by
    intro c _ hcm
    have h1 : q ^ m ≤ q ^ (c + 1) := pow_le_pow_of_le_one hq0.le hq1.le hcm
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    rw [div_le_iff₀ hq0]
    rw [pow_succ, ← mul_assoc] at h2; linarith
  have h := s054I_le_main hq0 hq1 (m := m) hn hk hL0'.le hδ0 hY0 hs1 hs2 hW1 hδ hd
  rw [← hℓ] at h
  set H1 := L * (1 + Real.log (c2 / q)) with hH1
  have b1 : Real.exp H1 * Real.exp (-(c1 * L / q)) ≤ E := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans hEge
    have h1 := mul_le_mul_of_nonneg_left hW hL0'.le
    rw [hH1]
    have e : c1 * L / q = L * (c1 / q) := by ring
    rw [e]; linarith only [h1]
  have b2 : Real.exp H1 * (3 * Real.exp (-((2 + Real.log (c2 / q)) * L))) ≤ 3 * E := by
    have e : Real.exp H1 * (3 * Real.exp (-((2 + Real.log (c2 / q)) * L))) =
        3 * Real.exp (-L) := by
      rw [mul_left_comm, ← Real.exp_add, hH1]; ring_nf
    rw [e]
    have h1 : Real.exp (-L) ≤ Real.exp (-(η * L)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hη1 hL0'.le
      linarith only [this]
    linarith only [h1, hEge]
  have hXle : L * M1 + 2 * (L - m) + 1 / ℓ ≤ L * M1 + 1 / ℓ + 2 * Real.log L / ℓ := by
    have : 2 * Real.log L / ℓ = 2 * (Real.log L / ℓ) := by ring
    linarith only [this, hLm]
  have b3 : Real.exp (L * M1 + 2 * (L - m) + 1 / ℓ) * Real.exp (-(A * L)) ≤ E := by
    rw [← Real.exp_add, hE]
    refine Real.exp_le_exp.2 ?_
    have h1 : (M1 + 1) * L ≤ A * L := mul_le_mul_of_nonneg_right hAM hL0'.le
    have h2 : η * L ≤ 1 * L := mul_le_mul_of_nonneg_right hη1 hL0'.le
    linarith only [h1, h2, hXle]
  have b4 : Real.exp (L * M1 + 2 * (L - m) + 1 / ℓ) * Real.exp (L * M2) ≤ E := by
    rw [← Real.exp_add, hE]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hM hL0'.le
    linarith only [h1, hXle]
  have b5 : L * (Real.exp (L * M1 + 2 * (L - m) + 1 / ℓ) *
      (Real.exp (-(A * L)) + Real.exp (L * M2))) ≤ L * (2 * E) := by
    refine mul_le_mul_of_nonneg_left ?_ hL0'.le
    rw [mul_add]; linarith only [b3, b4]
  rw [mul_add] at h
  linarith only [h, b1, b2, b5]

/-- `k ≤ m - 2`. -/
lemma s054_k_far {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m k : ℕ} {L c1 η ℓ E : ℝ}
    (hℓ : ℓ = -Real.log q)
    (hE : E = Real.exp (1 / ℓ + 2 * Real.log L / ℓ - η * L))
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hfar : k + 2 ≤ m) (hL0 : 1 ≤ L)
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L))
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hmL : (m : ℝ) ≤ L)
    (hΓ : q ^ 2 ≤ c1 * (1 - q))
    (hζ : 1 + Real.log (c1 / q ^ 2) - Real.log q - (1 - q) * (c1 / q ^ 2) ≤ -η) :
    s054I q n k ≤ E := by
  have hl : 0 < ℓ := by rw [hℓ]; linarith [Real.log_neg hq0 hq1]
  have hL0' : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL0
  have hlogLl : 0 ≤ 2 * Real.log L / ℓ := div_nonneg (by linarith) hl.le
  have hkL : (k : ℝ) ≤ L := by
    have : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    linarith
  have hU : c1 / q ^ 2 * L ≤ (n : ℝ) * q ^ k := by
    have h1 : q ^ m ≤ q ^ (k + 2) := pow_le_pow_of_le_one hq0.le hq1.le hfar
    have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
    have h3 : c1 * L ≤ (n : ℝ) * q ^ k * q ^ 2 := by
      rw [pow_add, ← mul_assoc] at h2; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hq0 2)]
    exact h3
  have hΓ' : 1 ≤ c1 / q ^ 2 * (1 - q) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq0 2)]; linarith
  have h := s054I_le_far hq0 hq1 hn hk hL0' hnL hkL hΓ' hU
  refine h.trans ?_
  rw [hE, ← hℓ]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hζ hL0'.le
  linarith

/-- `k > m`. -/
lemma s054_k_hi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m k : ℕ} {L c2 ε ρ0 : ℝ}
    (hn : 1 ≤ n) (hkm : m < k) (hL0 : 0 < L) (hρ00 : 0 < ρ0)
    (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hρ : Real.exp 1 * c2 * q ≤ ρ0 * (1 - ε)) (hm : (1 - ε) * L ≤ m) :
    s054I q n k ≤ ρ0 ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine s054I_le_pow hq0 hq1 hn (by omega) ?_
  have h1 : q ^ k ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0.le hq1.le hkm
  have h2 := mul_le_mul_of_nonneg_left h1 hn0.le
  have h3 : (n : ℝ) * q ^ k ≤ c2 * L * q := by
    rw [pow_succ, ← mul_assoc] at h2
    have := mul_le_mul_of_nonneg_right hw2 hq0.le
    linarith
  have hmk : (m : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt hkm)
  have h4 : Real.exp 1 * c2 * q * L ≤ ρ0 * (1 - ε) * L := mul_le_mul_of_nonneg_right hρ hL0.le
  have h5 : ρ0 * ((1 - ε) * L) ≤ ρ0 * k := mul_le_mul_of_nonneg_left (by linarith) hρ00.le
  have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le
  linarith

/-! ## The bound -/

/-- **The first moment at one size.** If the lattice of `n = q^{-L}` has a point in
`[c₁, c₂]` (`c₁ L ≤ n q^m ≤ c₂ L`), `L` is large (the last five hypotheses) and `-η` bounds
the exponents, the sum of Proposition 30 is at most
`(7 + 1/(1-ρ₀)) L² exp (1/ℓ + 2 log L / ℓ - η L)`. -/
theorem s054_bound_at {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m : ℕ}
    {L c1 c2 ε ρ0 η M1 M2 : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L))
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hc1 : 1 / 2 ≤ c1) (hc12 : c1 ≤ c2) (hε0 : 0 < ε) (hc2 : c2 ≤ 1 - ε)
    (hqc : 2 * q ≤ c1) (hqc2 : 2 * (c2 * q) ≤ 1 - ε)
    (hρ : Real.exp 1 * c2 * q ≤ ρ0 * (1 - ε)) (hρ1 : ρ0 < 1)
    (hρη : (1 - ε) * Real.log ρ0 ≤ -η)
    (hΓ : q ^ 2 ≤ c1 * (1 - q))
    (hζ : 1 + Real.log (c1 / q ^ 2) - Real.log q - (1 - q) * (c1 / q ^ 2) ≤ -η)
    (hW : 1 + Real.log (c2 / q) - c1 / q ≤ -η)
    (hM1a : s054Φ1 c2 ≤ M1) (hM1b : s054Φ1 (c1 / q) ≤ M1)
    (hM2a : s054Φ2e ε c1 ≤ M2) (hM2b : s054Φ2e ε (c2 * q) ≤ M2)
    (hM : M1 + M2 ≤ -η) (hη1 : η ≤ 1)
    (hL1 : 1 ≤ ε * L) (hm : (1 - ε) * L ≤ m)
    (hs3 : (2 + Real.log (c2 / q) + |M1|) * L ≤ q / 2 * Real.exp (ε * (-Real.log q) * L))
    (hs4 : 2 * (2 + Real.log (c2 / q) + -Real.log q) * L ≤ -Real.log q * n)
    (hs5 : 1 + (2 + Real.log (c2 / q)) / (1 - ε) ≤ Real.log ((1 - ε) * L)) :
    s054EY q n ≤ (7 + 1 / (1 - ρ0)) * L ^ 2 *
      Real.exp (1 / (-Real.log q) + 2 * Real.log L / (-Real.log q) - η * L) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hε' : 0 < 1 - ε := by linarith
  have hL2 : 2 ≤ L := by nlinarith only [hL1, hε1, hε0]
  have hL0 : 0 < L := by linarith
  have hc10 : 0 < c1 := by linarith
  have hc20 : 0 < c2 := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hnL]; exact Real.exp_pos _
  have hn : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    omega
  have hcq : 1 ≤ c2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hQ0 : 0 ≤ Real.log (c2 / q) := Real.log_nonneg hcq
  have hρ00 : 0 < ρ0 := by
    by_contra h
    push Not at h
    have h1 : 0 < Real.exp 1 * c2 * q := by positivity
    have h2 : ρ0 * (1 - ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hε'.le
    linarith
  -- `n q^m = exp (ℓ (L - m))`
  have hμeq : (n : ℝ) * q ^ m = Real.exp (-Real.log q * (L - m)) := by
    rw [hnL, s054_qpow hq0, ← Real.exp_add]; ring_nf
  have hc1L : 1 ≤ c1 * L := by nlinarith only [hc1, hL2]
  have hc2L : c2 * L ≤ L := by nlinarith only [hc2, hε0, hL0]
  have hmL : (m : ℝ) ≤ L := by
    by_contra h
    push Not at h
    have h1 : (n : ℝ) * q ^ m < 1 := by
      rw [hμeq, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 (mul_neg_of_pos_of_neg hl (by linarith))
    linarith
  have hLm : L - m ≤ Real.log L / (-Real.log q) := by
    rw [le_div_iff₀ hl]
    have h1 : Real.exp (-Real.log q * (L - m)) ≤ L := by rw [← hμeq]; linarith
    have := (Real.le_log_iff_exp_le hL0).2 h1
    linarith
  have hUm : c2 * L ≤ m := (mul_le_mul_of_nonneg_right hc2 hL0.le).trans hm
  have h2Ln : 2 * L ≤ n := by
    have h1 : 0 ≤ (2 + Real.log (c2 / q)) * L := mul_nonneg (by linarith) hL0.le
    have h2 : -Real.log q * (2 * L) ≤ -Real.log q * n := by nlinarith only [hs4, h1]
    exact le_of_mul_le_mul_left h2 hl
  -- the size `j₀` of the class `P`
  obtain ⟨j0, hj0, hj0a, hj0b⟩ : ∃ j0 : ℕ, 1 ≤ j0 ∧ (1 - ε) * L ≤ j0 ∧
      (j0 : ℝ) ≤ (1 - ε) * L + 1 :=
    ⟨⌈(1 - ε) * L⌉₊, Nat.ceil_pos.2 (mul_pos hε' hL0), Nat.le_ceil _,
      (Nat.ceil_lt_add_one (mul_pos hε' hL0).le).le⟩
  have hj0c : (j0 : ℝ) ≤ 2 * (c1 * L) := by nlinarith only [hj0b, hL1, hc1, hL0]
  obtain ⟨hX, hδ⟩ := s054_tiny hq0 hq1 (Q := 2 + Real.log (c2 / q))
    (A := 2 + Real.log (c2 / q) + |M1|) hn hnL hL0 (by linarith) hj0 hj0a hj0b (by linarith)
    (by linarith [abs_nonneg M1]) hs3 hs4 hs5
  have hd := s054_hd hq0 hq1 hn hL0 hw1 hw2 hc10 hc12 hc2 hqc2 hj0 hj0a hj0c h2Ln hM2a
    hM2b hX
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = -Real.log q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (1 / ℓ + 2 * Real.log L / ℓ - η * L) := ⟨_, rfl⟩
  rw [← hℓ, ← hE]
  rw [← hℓ] at hLm
  have hl' : 0 < ℓ := by rw [hℓ]; exact hl
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hEge : Real.exp (-(η * L)) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 < 1 / ℓ := one_div_pos.2 hl'
    have h2 : 0 ≤ 2 * Real.log L / ℓ := div_nonneg (by linarith) hl'.le
    linarith
  have hAM : M1 + 1 ≤ 2 + Real.log (c2 / q) + |M1| := by linarith [le_abs_self M1]
  -- the bound for one `k`
  have hk_le : ∀ k ∈ Icc 1 n, s054I q n k ≤
      if k ≤ m then 5 * E + 2 * L * E else ρ0 ^ k := by
    intro k hkmem
    have hk := (mem_Icc.1 hkmem).1
    by_cases hkm : k ≤ m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkm)]
      by_cases hfar : k + 2 ≤ m
      · have := s054_k_far hq0 hq1 hℓ hE hn hk hfar (by linarith) hnL hw1 hmL hΓ hζ
        nlinarith only [this, hE0, hL0]
      · push Not at hfar
        have := s054_k_main hq0 hq1 hℓ hE hn hk hkm (by omega) (by linarith) hw1 hw2 hc1 hc12
          (by linarith) hqc hmL hUm hLm hW hM1a hM1b hM hη1 hAM (hδ k) (hd k)
        linarith only [this, hE0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkm)]
      push Not at hkm
      exact s054_k_hi hq0 hq1 hn hkm hL0 hρ00 hw2 hρ hm
  have hB0 : 0 ≤ 5 * E + 2 * L * E := by positivity
  -- the sum over `k`
  have hsum1 : ∑ k ∈ (Icc 1 n).filter (fun k => k ≤ m), (5 * E + 2 * L * E) ≤
      L * (5 * E + 2 * L * E) := by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB0
    have hsub : (Icc 1 n).filter (fun k => k ≤ m) ⊆ Icc 1 m := by
      intro k hk
      rw [mem_filter, mem_Icc] at hk
      exact mem_Icc.2 ⟨hk.1.1, hk.2⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (((Icc 1 n).filter (fun k => k ≤ m)).card : ℝ) ≤ m := by
      have : ((Icc 1 n).filter (fun k => k ≤ m)).card ≤ m := by omega
      exact_mod_cast this
    linarith
  have hsum2 : ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m), ρ0 ^ k ≤
      ρ0 ^ (m + 1) / (1 - ρ0) := by
    have hsub : (Icc 1 n).filter (fun k => ¬ k ≤ m) ⊆ Ico (m + 1) (n + 1) := by
      intro k hk
      rw [mem_filter, mem_Icc] at hk
      exact mem_Ico.2 ⟨by omega, by omega⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg hρ00.le k).trans
      (geom_sum_Ico_le_of_lt_one hρ00.le hρ1)
  have hpow : ρ0 ^ (m + 1) ≤ E := by
    have e : ρ0 ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ρ0) := by
      rw [Real.exp_natCast_mul, Real.exp_log hρ00]
    rw [e]
    refine (Real.exp_le_exp.2 ?_).trans hEge
    have hlρ : Real.log ρ0 < 0 := Real.log_neg hρ00 hρ1
    have h1 : (1 - ε) * L ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : ((m + 1 : ℕ) : ℝ) * Real.log ρ0 ≤ (1 - ε) * L * Real.log ρ0 :=
      mul_le_mul_of_nonpos_right h1 hlρ.le
    have h3 := mul_le_mul_of_nonneg_right hρη hL0.le
    nlinarith only [h2, h3]
  have h1ρ : 0 < 1 - ρ0 := by linarith
  have hLsq : 1 ≤ L ^ 2 := by nlinarith only [hL2]
  have hfin1 : ρ0 ^ (m + 1) / (1 - ρ0) ≤ 1 / (1 - ρ0) * L ^ 2 * E := by
    rw [div_eq_mul_inv, one_div, mul_comm (ρ0 ^ (m + 1)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h1ρ).le
    nlinarith only [hpow, hLsq, hE0]
  have hfin2 : L * (5 * E + 2 * L * E) ≤ 7 * L ^ 2 * E := by
    have : L * E ≤ L ^ 2 * E := by
      nlinarith only [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) hL0.le) hE0.le]
    nlinarith only [this]
  unfold s054EY
  calc ∑ k ∈ Icc 1 n, s054I q n k
      ≤ ∑ k ∈ Icc 1 n, (if k ≤ m then 5 * E + 2 * L * E else ρ0 ^ k) := sum_le_sum hk_le
    _ = ∑ k ∈ (Icc 1 n).filter (fun k => k ≤ m), (5 * E + 2 * L * E) +
          ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m), ρ0 ^ k := sum_ite _ _
    _ ≤ L * (5 * E + 2 * L * E) + ρ0 ^ (m + 1) / (1 - ρ0) := add_le_add hsum1 hsum2
    _ ≤ (7 + 1 / (1 - ρ0)) * L ^ 2 * E := by
        have : (7 + 1 / (1 - ρ0)) * L ^ 2 * E = 7 * L ^ 2 * E + 1 / (1 - ρ0) * L ^ 2 * E := by
          ring
        linarith

end Modal.S054
