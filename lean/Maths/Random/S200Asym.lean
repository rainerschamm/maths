import Maths.Random.S200W2

/-!
# S200, part 3: the second moment of `W''` tends to `1`

`s200_second_moment`: for any `0 < p < 1` and sizes `k(n)`, `c(n)` with, eventually,
`k ≤ L`, `c ≤ K L`, `U = n q^k ≤ K L` and `c ≤ K U` (`L = log_{1/q} n`, `K ≥ 1` a constant),
if `E W'' → ∞` then `E[W''²]/E[W'']² → 1`. The proof bounds the ratio of `s200_ratio_le`
(with `r = √n`) by an explicit `G(n) → 1`, and from below by `1` (`s200_ratio_ge`).
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

lemma s200_sqrt_eq (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n = Real.exp (s055β p * coverL p n / 2) := by
  rw [Real.exp_half, ← s055_n_eq hp0 hp1 hn]

lemma s200_tendsto_L_div_sqrt (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => coverL p n ^ j / Real.sqrt n) atTop (𝓝 0) := by
  have hβ := s055β_pos hp0 hp1
  have h := (s055_tendsto_pow_exp j (b := s055β p / 2) (by positivity)).comp
    (tendsto_coverL hp0 hp1)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  rw [s200_sqrt_eq hp0 hp1 hn, div_eq_mul_inv (coverL p n ^ j), ← Real.exp_neg]
  congr 2; ring

lemma s200_hr (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∀ j : ℕ, 2 * (j : ℝ) ≤ coverL p n → ((1 - p) ^ j)⁻¹ ≤ Real.sqrt n := by
  intro j hj
  have hβ := s055β_pos hp0 hp1
  rw [s200_sqrt_eq hp0 hp1 hn, s055_qpow_nat hp1, ← Real.exp_neg]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hj hβ.le
  linarith

/-- The explicit bound `G(n)` (with `t = L²/√n`, `t₃ = L³/√n`). -/
noncomputable def s200G (K t t₃ EW : ℝ) : ℝ :=
  Real.exp ((12 * K ^ 2 + 4 * K) * t) / (1 - 2 * t) +
    Real.exp (2 * K ^ 2 * t) / ((1 - K ^ 2 * Real.exp (2 * K) * t₃) * EW)

lemma s200_one_add_le_exp_pow {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : (1 + a) ^ m ≤ Real.exp (a * m) := by
  calc (1 + a) ^ m ≤ Real.exp a ^ m := pow_le_pow_left₀ (by linarith) (by
        linarith [Real.add_one_le_exp a]) m
    _ = Real.exp (a * m) := by rw [← Real.exp_natCast_mul]; ring_nf

-- the many `set` abbreviations and `nlinarith` calls need more than the default heartbeats
set_option maxHeartbeats 1000000 in
/-- **The bound at one `n`.** -/
theorem s200_ratio_le_G (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hn : 1 ≤ n) (hL0 : 0 ≤ coverL p n) (hkL : (k : ℝ) ≤ coverL p n)
    (hcL : (c : ℝ) ≤ K * coverL p n) (hU : (n : ℝ) * (1 - p) ^ k ≤ K * coverL p n)
    (hcU : (c : ℝ) ≤ K * ((n : ℝ) * (1 - p) ^ k)) (hLn : 4 * (1 + K) * coverL p n ≤ n)
    (ht1 : 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2)
    (ht2 : K ^ 2 * Real.exp (2 * K) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2)
    (hEW : 0 < s200EW p n k c) :
    s059ratio p n k c ≤ s200G K (coverL p n ^ 2 / Real.sqrt n) (coverL p n ^ 3 / Real.sqrt n)
      (s200EW p n k c) := by
  set L := coverL p n with hLdef
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hr := s200_hr hp0 hp1 hn
  rw [← hLdef, ← hq] at hr
  set sn := Real.sqrt n with hsn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hsnsq : sn * sn = n := Real.mul_self_sqrt hn0.le
  have hsn1 : 1 ≤ sn := by rw [hsn]; exact Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hsnn : sn ≤ n := by nlinarith
  set EW := s200EW p n k c with hEWdef
  set t := L ^ 2 / sn with ht
  set t₃ := L ^ 3 / sn with ht₃
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hK0 : 0 < K := by linarith
  have hqk0 : 0 < q ^ k := pow_pos hq0 k
  set U := (n : ℝ) * q ^ k with hUdef
  have hU0 : 0 < U := by positivity
  -- sizes
  have hkn4 : 4 * (k : ℝ) ≤ n := by nlinarith
  have hkcn : 4 * ((k : ℝ) + c) ≤ n := by nlinarith
  have h2k : 2 * k < n := by
    have : (2 * k : ℝ) < n := by linarith
    exact_mod_cast this
  have hc : c ≤ n - k := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : k + c ≤ n := by exact_mod_cast this
    omega
  have hqk : q ^ k ≤ 1 / 2 := by
    have : U ≤ n / 4 := by nlinarith
    rw [hUdef] at this
    have : q ^ k ≤ 1 / 4 := by
      rw [div_eq_mul_inv, mul_comm] at this
      nlinarith
    linarith
  -- casts
  have hn2k : (n : ℝ) / 2 ≤ ((n - 2 * k : ℕ) : ℝ) := by
    rw [Nat.cast_sub h2k.le]; push_cast; linarith
  have hD : (n : ℝ) / 2 ≤ ((n - k + 1 - c : ℕ) : ℝ) := by
    have e : ((n - k + 1 - c : ℕ) : ℝ) = n - k + 1 - c := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]; linarith
  have hD0 : (0 : ℝ) < ((n - k + 1 - c : ℕ) : ℝ) := by linarith
  have hNk : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  set D := ((n - k + 1 - c : ℕ) : ℝ) with hDdef
  -- x
  have hx : (k : ℝ) ^ 2 * sn / (n - 2 * k : ℕ) ≤ 2 * t := by
    rw [div_le_iff₀ (by linarith), ht]
    have hk2 : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hk0 hkL 2
    have : 2 * (L ^ 2 / sn) * ((n - 2 * k : ℕ) : ℝ) ≥ 2 * (L ^ 2 / sn) * (n / 2) :=
      mul_le_mul_of_nonneg_left hn2k (by positivity)
    have e : 2 * (L ^ 2 / sn) * (n / 2) = L ^ 2 * sn := by
      rw [← hsnsq]; field_simp
    nlinarith
  -- yθ
  have hθ : Real.exp (c * (q ^ k)⁻¹ / D) ≤ Real.exp (2 * K) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hD0]
    have h1 : (c : ℝ) * (q ^ k)⁻¹ ≤ K * n := by
      have : (c : ℝ) * (q ^ k)⁻¹ ≤ K * U * (q ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hcU (by positivity)
      rw [hUdef] at this
      calc (c : ℝ) * (q ^ k)⁻¹ ≤ K * (n * q ^ k) * (q ^ k)⁻¹ := this
        _ = K * n := by field_simp
    nlinarith
  have hy : (k : ℝ) * n * q ^ (2 * k) * sn ≤ K ^ 2 * t₃ := by
    have e : (k : ℝ) * n * q ^ (2 * k) * sn = k * U ^ 2 / sn := by
      rw [hUdef, pow_mul', sq (q ^ k)]
      field_simp
      rw [← hsnsq]; ring
    rw [e, ht₃, div_le_iff₀ hsn0]
    have hU2 : U ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ hU0.le hU 2
    have : (k : ℝ) * U ^ 2 ≤ L * (K * L) ^ 2 := mul_le_mul hkL hU2 (by positivity) hL0
    have e2 : K ^ 2 * (L ^ 3 / sn) * sn = L * (K * L) ^ 2 := by field_simp
    linarith
  have hyθ : (k : ℝ) * n * q ^ (2 * k) * sn * Real.exp (c * (q ^ k)⁻¹ / D) ≤
      K ^ 2 * Real.exp (2 * K) * t₃ := by
    have h0 : 0 ≤ (k : ℝ) * n * q ^ (2 * k) * sn := by positivity
    calc (k : ℝ) * n * q ^ (2 * k) * sn * Real.exp (c * (q ^ k)⁻¹ / D)
        ≤ K ^ 2 * t₃ * Real.exp (2 * K) := mul_le_mul hy hθ (by positivity) (by positivity)
      _ = K ^ 2 * Real.exp (2 * K) * t₃ := by ring
  -- E*
  have hE1 : (1 + 4 * q ^ (2 * k) * sn) ^ n ≤ Real.exp (4 * K ^ 2 * t) := by
    refine (s200_one_add_le_exp_pow (by positivity) n).trans (Real.exp_le_exp.2 ?_)
    have e : 4 * q ^ (2 * k) * sn * n = 4 * U ^ 2 / sn := by
      rw [hUdef, pow_mul', sq (q ^ k)]
      field_simp
      rw [← hsnsq]; ring
    rw [e, ht, div_le_iff₀ hsn0]
    have hU2 : U ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ hU0.le hU 2
    have e2 : 4 * K ^ 2 * (L ^ 2 / sn) * sn = 4 * (K * L) ^ 2 := by field_simp
    linarith
  have hE2 : ((((n - k : ℕ) : ℝ) + sn * (k + c)) / D) ^ (2 * c) ≤
      Real.exp ((8 * K ^ 2 + 4 * K) * t) := by
    have hND : ((n - k : ℕ) : ℝ) ≤ D + c := by
      rw [hDdef, Nat.cast_sub (by omega : c ≤ n - k + 1)]; push_cast; linarith
    have hb : (((n - k : ℕ) : ℝ) + sn * (k + c)) / D ≤ 1 + (sn * (k + c) + c) / D := by
      rw [one_add_div hD0.ne', div_le_div_iff_of_pos_right hD0]; linarith
    have h0 : 0 ≤ (((n - k : ℕ) : ℝ) + sn * (k + c)) / D := by positivity
    calc ((((n - k : ℕ) : ℝ) + sn * (k + c)) / D) ^ (2 * c)
        ≤ (1 + (sn * (k + c) + c) / D) ^ (2 * c) := pow_le_pow_left₀ h0 hb _
      _ ≤ Real.exp ((sn * (k + c) + c) / D * ((2 * c : ℕ) : ℝ)) :=
          s200_one_add_le_exp_pow (by positivity) _
      _ ≤ Real.exp ((8 * K ^ 2 + 4 * K) * t) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
          have hkc : (k : ℝ) + c ≤ (1 + K) * L := by nlinarith
          have h1 : (sn * (k + c) + c) * (2 * c) ≤ (sn * ((1 + K) * L) + K * L) * (2 * (K * L)) :=
            mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
          have h2 : (sn * ((1 + K) * L) + K * L) * (2 * (K * L)) ≤
              (8 * K ^ 2 + 4 * K) * t * (n / 2) := by
            rw [ht]
            have e : (8 * K ^ 2 + 4 * K) * (L ^ 2 / sn) * (n / 2) =
                (4 * K ^ 2 + 2 * K) * L ^ 2 * sn := by
              rw [← hsnsq]; field_simp; ring
            rw [e]
            calc (sn * ((1 + K) * L) + K * L) * (2 * (K * L))
                = 2 * K * (1 + K) * L ^ 2 * sn + 2 * K ^ 2 * L ^ 2 := by ring
              _ ≤ 2 * K * (1 + K) * L ^ 2 * sn + 2 * K ^ 2 * L ^ 2 * sn :=
                  add_le_add_right (le_mul_of_one_le_right
                    (by positivity : (0 : ℝ) ≤ 2 * K ^ 2 * L ^ 2) hsn1) _
              _ = (4 * K ^ 2 + 2 * K) * L ^ 2 * sn := by ring
          have h3 : (8 * K ^ 2 + 4 * K) * t * (n / 2) ≤ (8 * K ^ 2 + 4 * K) * t * D :=
            mul_le_mul_of_nonneg_left hD (by positivity)
          linarith
  have hEstar : (1 + 4 * q ^ (2 * k) * sn) ^ n *
      ((((n - k : ℕ) : ℝ) + sn * (k + c)) / D) ^ (2 * c) ≤
      Real.exp ((12 * K ^ 2 + 4 * K) * t) := by
    calc _ ≤ Real.exp (4 * K ^ 2 * t) * Real.exp ((8 * K ^ 2 + 4 * K) * t) :=
          mul_le_mul hE1 hE2 (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hΨ : Real.exp ((c : ℝ) ^ 2 / D) ≤ Real.exp (2 * K ^ 2 * t) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hD0, ht]
    have hc2 : (c : ℝ) ^ 2 ≤ (K * L) ^ 2 := pow_le_pow_left₀ hc0 hcL 2
    have : 2 * K ^ 2 * (L ^ 2 / sn) * (n / 2) = K ^ 2 * L ^ 2 * sn := by
      rw [← hsnsq]; field_simp
    have h4 : 2 * K ^ 2 * (L ^ 2 / sn) * (n / 2) ≤ 2 * K ^ 2 * (L ^ 2 / sn) * D :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    nlinarith
  -- apply the fixed-`n` bound
  have hxl : (k : ℝ) ^ 2 * sn / (n - 2 * k : ℕ) < 1 := by linarith
  have hyl : (k : ℝ) * n * q ^ (2 * k) * sn * Real.exp (c * (q ^ k)⁻¹ / D) < 1 := by linarith
  have hmain := s200_ratio_le hp0.le hp1 h2k hc hqk hkL hr hxl hyl hEW
  refine hmain.trans ?_
  unfold s200G
  have hx0 : 0 ≤ (k : ℝ) ^ 2 * sn / (n - 2 * k : ℕ) := by positivity
  refine add_le_add ?_ ?_
  · exact div_le_div₀ (by positivity) hEstar (by linarith) (by linarith)
  · refine div_le_div₀ (by positivity) hΨ (by nlinarith) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hEW.le

/-- **The second moment of `W''`** (the shared step of Theorems 55(a) and 59). For
`0 < p < 1`, a constant `K ≥ 1` and sizes `k(n)`, `c(n)` with, for all large `n`,
`k ≤ L`, `c ≤ K L`, `n q^k ≤ K L` and `c ≤ K n q^k` (`L = log_{1/q} n`, `q = 1 - p`):
if `E W'' → ∞`, then `E[W''²]/E[W'']² → 1`. -/
theorem s200_second_moment (hp0 : 0 < p) (hp1 : p < 1) (k c : ℕ → ℕ) {K : ℝ} (hK : 1 ≤ K)
    (hsz : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ coverL p n ∧ (c n : ℝ) ≤ K * coverL p n ∧
      (n : ℝ) * (1 - p) ^ k n ≤ K * coverL p n ∧ (c n : ℝ) ≤ K * ((n : ℝ) * (1 - p) ^ k n))
    (hEW : Tendsto (fun n => s200EW p n (k n) (c n)) atTop atTop) :
    Tendsto (fun n => s059ratio p n (k n) (c n)) atTop (𝓝 1) := by
  have h2 := s200_tendsto_L_div_sqrt hp0 hp1 2
  have h3 := s200_tendsto_L_div_sqrt hp0 hp1 3
  have hK0 : 0 < K := by linarith
  have hG : Tendsto (fun n : ℕ => s200G K (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n) (s200EW p n (k n) (c n))) atTop (𝓝 1) := by
    unfold s200G
    have a1 : Tendsto (fun n : ℕ => Real.exp ((12 * K ^ 2 + 4 * K) *
        (coverL p n ^ 2 / Real.sqrt n))) atTop (𝓝 1) := by
      have := ((h2.const_mul (12 * K ^ 2 + 4 * K)).rexp)
      simpa using this
    have a2 : Tendsto (fun n : ℕ => 1 - 2 * (coverL p n ^ 2 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h2.const_mul 2).const_sub 1
      simpa using this
    have a3 : Tendsto (fun n : ℕ => Real.exp (2 * K ^ 2 * (coverL p n ^ 2 / Real.sqrt n)))
        atTop (𝓝 1) := by
      have := ((h2.const_mul (2 * K ^ 2)).rexp)
      simpa using this
    have a4' : Tendsto (fun n : ℕ => 1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h3.const_mul (K ^ 2 * Real.exp (2 * K))).const_sub 1
      simpa using this
    have a4 : Tendsto (fun n : ℕ => (1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) * s200EW p n (k n) (c n)) atTop atTop :=
      a4'.pos_mul_atTop one_pos hEW
    have := (a1.div a2 one_ne_zero).add (a3.div_atTop a4)
    simpa using this
  have hLn := eventually_coverL_le hp0 hp1 (4 * (1 + K)) 0 1 one_pos
  have ht1 : ∀ᶠ n : ℕ in atTop, 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2 := by
    filter_upwards [h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n h
    linarith
  have ht2 : ∀ᶠ n : ℕ in atTop,
      K ^ 2 * Real.exp (2 * K) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2 := by
    have hc : 0 < 1 / (2 * (K ^ 2 * Real.exp (2 * K))) := by positivity
    filter_upwards [h3.eventually (ge_mem_nhds hc)] with n h
    have hpos : 0 < K ^ 2 * Real.exp (2 * K) := by positivity
    calc K ^ 2 * Real.exp (2 * K) * (coverL p n ^ 3 / Real.sqrt n)
        ≤ K ^ 2 * Real.exp (2 * K) * (1 / (2 * (K ^ 2 * Real.exp (2 * K)))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 1 / 2 := by field_simp
  have hEWpos := hEW.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · filter_upwards [hEWpos] with n h
    exact s200_ratio_ge hp0.le hp1.le h
  · filter_upwards [hsz, hLn, ht1, ht2, hEWpos, eventually_ge_atTop 1] with n hs hl h1 h2' he hn
    obtain ⟨hkL, hcL, hU, hcU⟩ := hs
    have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hL0 : 0 ≤ coverL p n := Real.logb_nonneg hb (by exact_mod_cast hn)
    exact s200_ratio_le_G hp0 hp1 hK hn hL0 hkL hcL hU hcU (by linarith) h1 h2' he

end Modal.Random
