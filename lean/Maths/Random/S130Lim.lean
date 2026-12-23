import Maths.Random.S130Prob
import Maths.Random.S130EW

/-!
# S130, part 5: the sizes, the first and second moments

The sizes for a frame with (S1)–(S4) (`S130Hyp`), `L = log₂ n`, `χ = θ(K)`:

* the parts: `cc c = ⌊θ_c L⌋` (`s130cc`), the class `c = ∑_K cc` (`s130c`);
* the seed: `k` with `(7/10)(1 + χ) L < n 2^{-k} ≤ (7/5)(1 + χ) L` (`s130k`);
* the blocks: width `⌊n/(100(m+1))⌋` (`s112w`), as in Theorem 112.

`s130_bracket`: `1 + ln γ + χ(1 + ln(γ/χ)) − γ ≥ 1/4` for `χ ∈ [2/5, 5/2]` and
`γ ∈ [(7/10)(1+χ), (7/5)(1+χ)]` (from `ln x ≥ 1 − 1/x` three times); `s130_EW`: the first moment
of `W''` tends to infinity (`s130_EW_tendsto`, the version of `s200_EW_tendsto` for `c ≤ 3L`);
`s130_ratio`: the second moment (`s200_second_moment` with `K = 5`).
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {m : ℕ}

/-! ## Gaps on finite sets -/

lemma s130_gap {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ a ∈ s, 0 < f a) :
    ∃ δ > 0, ∀ a ∈ s, δ ≤ f a := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · refine ⟨s.inf' hne f, ?_, fun a ha => inf'_le f ha⟩
    obtain ⟨a, ha, he⟩ := exists_mem_eq_inf' hne f
    rw [he]; exact h a ha

/-! ## The sizes -/

/-- The size of the part of `c`: `⌊θ_c L⌋`. -/
noncomputable def s130cc (P : S130D m) (n : ℕ) (c : Fin m) : ℕ := ⌊P.θ c * s059L n⌋₊

/-- The size of the class. -/
noncomputable def s130c (P : S130D m) (n : ℕ) : ℕ := ∑ c ∈ P.K, s130cc P n c

/-- The window of the seed. -/
noncomputable def s130W (P : S130D m) (n : ℕ) : ℝ := 7 / 5 * (1 + P.th P.K) * s059L n

/-- The size of the seed. -/
noncomputable def s130k (P : S130D m) (n : ℕ) : ℕ := s059cw n (s130W P n)

section Sizes

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}

lemma s130_th_le_sum {X : Finset (Fin m)} {n : ℕ} (hL : 0 ≤ s059L n)
    (hθ : ∀ c ∈ X, 0 ≤ P.θ c) :
    ((∑ c ∈ X, s130cc P n c : ℕ) : ℝ) ≤ P.th X * s059L n := by
  push_cast
  unfold S130D.th
  rw [Finset.sum_mul]
  refine sum_le_sum fun c hc => ?_
  unfold s130cc
  exact Nat.floor_le (mul_nonneg (hθ c hc) hL)

lemma s130_sum_ge {X : Finset (Fin m)} {n : ℕ} :
    P.th X * s059L n - m ≤ ((∑ c ∈ X, s130cc P n c : ℕ) : ℝ) := by
  push_cast
  unfold S130D.th
  rw [Finset.sum_mul]
  have h1 : ∑ c ∈ X, P.θ c * s059L n - X.card ≤ ∑ c ∈ X, (s130cc P n c : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_le_sum fun c _ => ?_
    have := Nat.lt_floor_add_one (P.θ c * s059L n)
    unfold s130cc; push_cast; linarith
  have h2 : (X.card : ℝ) ≤ m := by
    have := card_le_univ X
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  linarith

lemma s130_W_facts (H : S130Hyp RF P) : ∀ᶠ n : ℕ in atTop, 2 ≤ s130W P n ∧
    Real.log (s130W P n) ≤ 4 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  have h1 := H.χlo
  have h2 := H.χhi
  unfold s130W
  refine ⟨by nlinarith, ?_⟩
  rw [Real.log_mul (by positivity) (by linarith)]
  have : Real.log (7 / 5 * (1 + P.th P.K)) ≤ 7 / 5 * (1 + P.th P.K) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith

lemma s130_kf (H : S130Hyp RF P) : ∀ᶠ n : ℕ in atTop, 1 ≤ s130k P n ∧
    (s130k P n : ℝ) ≤ s059L n ∧ s059L n - 2 * (4 + 1 * Real.log (s059L n)) ≤ s130k P n ∧
    7 / 10 * (1 + P.th P.K) * s059L n ≤ n * (1 / 2 : ℝ) ^ s130k P n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s130k P n ≤ 7 / 5 * (1 + P.th P.K) * s059L n := by
  filter_upwards [s200_cw_facts (s130W P) 4 1 (s130_W_facts H)] with n h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, le_trans (le_of_eq (by unfold s130W; ring)) h4, h5⟩

lemma s130_ccf (H : S130Hyp RF P) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ P.K, 1 ≤ s130cc P n c := by
  obtain ⟨δ, hδ, hθ⟩ := s130_gap P.K P.θ H.θpos
  filter_upwards [s059_tendsto_L.eventually_ge_atTop (1 / δ), s200_L_ge] with n hL hL4 c hc
  unfold s130cc
  refine Nat.le_floor ?_
  have := hθ c hc
  have h1 : 1 ≤ δ * s059L n := by rw [div_le_iff₀ hδ] at hL; linarith
  push_cast
  nlinarith

lemma s130_cf (H : S130Hyp RF P) : ∀ᶠ n : ℕ in atTop, 1 ≤ s130c P n ∧
    (s130c P n : ℝ) ≤ P.th P.K * s059L n ∧ P.th P.K * s059L n - m ≤ s130c P n := by
  filter_upwards [s130_ccf H, s200_L_ge] with n hcc hL
  obtain ⟨c0, hc0⟩ := H.Kne
  refine ⟨?_, s130_th_le_sum (by linarith) fun c hc => (H.θpos c hc).le, s130_sum_ge⟩
  unfold s130c
  exact (hcc c0 hc0).trans (single_le_sum (fun _ _ => Nat.zero_le _) hc0)

/-! ## The bracket -/

lemma s130_bracket {χ γ : ℝ} (hχ1 : 2 / 5 ≤ χ) (hχ2 : χ ≤ 5 / 2)
    (hγ1 : 7 / 10 * (1 + χ) ≤ γ) (hγ2 : γ ≤ 7 / 5 * (1 + χ)) :
    1 / 4 ≤ 1 + Real.log γ + χ * (1 + Real.log (γ / χ)) - γ := by
  have hy : 0 < 1 + χ := by linarith
  have hχ0 : 0 < χ := by linarith
  set t := γ / (1 + χ) with htdef
  have ht : γ = t * (1 + χ) := by rw [htdef]; field_simp
  have ht1 : 7 / 10 ≤ t := by rw [htdef, le_div_iff₀ hy]; linarith
  have ht2 : t ≤ 7 / 5 := by rw [htdef, div_le_iff₀ hy]; linarith
  have ht0 : 0 < t := by linarith
  have l1 := Real.one_sub_inv_le_log_of_pos ht0
  have l2 := Real.one_sub_inv_le_log_of_pos hy
  have l3 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (1 + χ) / χ)
  rw [inv_div] at l3
  have e1 : Real.log γ = Real.log t + Real.log (1 + χ) := by
    rw [ht, Real.log_mul ht0.ne' hy.ne']
  have e2 : Real.log (γ / χ) = Real.log t + Real.log ((1 + χ) / χ) := by
    rw [ht, mul_div_assoc, Real.log_mul ht0.ne' (by positivity)]
  rw [e1, e2, ht]
  have p1 : (1 + χ) * (1 - t⁻¹) ≤ (1 + χ) * Real.log t := mul_le_mul_of_nonneg_left l1 hy.le
  have p2 : χ * (1 - χ / (1 + χ)) ≤ χ * Real.log ((1 + χ) / χ) :=
    mul_le_mul_of_nonneg_left l3 hχ0.le
  have id1 : (1 - (1 + χ)⁻¹) + χ * (1 - χ / (1 + χ)) = 2 * χ / (1 + χ) := by
    field_simp; ring
  have q1 : -(9 / 70) ≤ 2 - t⁻¹ - t := by
    have : t⁻¹ ≤ 149 / 70 - t := by
      rw [inv_le_iff_one_le_mul₀ ht0]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - 7 / 10)
        (by linarith : (0 : ℝ) ≤ 10 / 7 - t)]
    linarith
  have q1' : -(9 / 70) * (1 + χ) ≤ (1 + χ) * (2 - t⁻¹ - t) := by nlinarith
  have q2 : 1 / 4 + 9 / 70 * (1 + χ) ≤ 2 * χ / (1 + χ) := by
    rw [le_div_iff₀ hy]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ χ - 2 / 5) (by linarith : (0 : ℝ) ≤ 5 / 2 - χ)]
  nlinarith

/-! ## The second moment of `W''` -/

set_option maxHeartbeats 1000000 in
-- chains of real inequalities
/-- The first moment of `W''` tends to infinity. -/
lemma s130_EW (H : S130Hyp RF P) :
    Tendsto (fun n => s200EW (1 / 2) n (s130k P n) (s130c P n)) atTop atTop := by
  refine s130_EW_tendsto (p := 1 / 2) (by norm_num) (by norm_num) (s130k P) (s130c P)
    (fun n => n * (1 / 2 : ℝ) ^ s130k P n / s059L n)
    (fun n => n * (1 / 2 : ℝ) ^ s130k P n / s130c P n) (δ := 1 / 4) (A := 40 + 13 * m)
    (Γ := 5) (by norm_num) ?_
  filter_upwards [s130_kf H, s130_cf H, s200_L_ge] with n hk hc hL
  obtain ⟨hk1, hkL, hklo, hU1, hU2⟩ := hk
  obtain ⟨hc1, hcL, hclo⟩ := hc
  have hχ1 := H.χlo
  have hχ2 := H.χhi
  rw [s200_coverL_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  set χ := P.th P.K with hχdef
  set L := s059L n with hLdef
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s130k P n with hUdef
  set c : ℝ := (s130c P n : ℝ) with hcdef
  set k : ℝ := (s130k P n : ℝ) with hkdef
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by rw [hcdef]; exact_mod_cast hc1
  have hχ0 : 0 < χ := by linarith
  have hU0 : 0 < U := by nlinarith
  set γ := U / L with hγdef
  have hUL : γ * L = U := by rw [hγdef]; field_simp
  have hγ1 : 7 / 10 * (1 + χ) ≤ γ := by rw [hγdef, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 7 / 5 * (1 + χ) := by rw [hγdef, div_le_iff₀ hL0]; linarith
  have hγ0 : 0 < γ := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hχL : χ * L ≤ 5 / 2 * L := mul_le_mul_of_nonneg_right hχ2 hL0.le
  refine ⟨hk1, hc1, hkL, by linarith, hγ0, le_of_eq hUL, div_pos hU0 hc0,
    le_of_eq (by field_simp), by nlinarith, ?_⟩
  -- the terms
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have lg1 : 0 ≤ 1 + Real.log γ := by
    have := Real.one_sub_inv_le_log_of_pos hγ0
    have : γ⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hγ0]; nlinarith
    linarith
  have lg2 : 1 + Real.log γ ≤ γ := by have := Real.log_le_sub_one_of_pos hγ0; linarith
  have hgc0 : 0 < γ / χ := by positivity
  have lh1 : 0 ≤ 1 + Real.log (γ / χ) := by
    have := Real.one_sub_inv_le_log_of_pos hgc0
    have : (γ / χ)⁻¹ ≤ 2 := by
      rw [inv_div, div_le_iff₀ hγ0]; nlinarith
    linarith
  have lh2 : 1 + Real.log (γ / χ) ≤ 5 := by
    have := Real.log_le_sub_one_of_pos hgc0
    have : γ / χ ≤ 5 := by rw [div_le_iff₀ hχ0]; linarith
    linarith
  have lb : Real.log (γ / χ) ≤ Real.log (U / c) := by
    refine Real.log_le_log hgc0 ?_
    rw [div_le_div_iff₀ hχ0 hc0, ← hUL]
    nlinarith
  set e := 2 * (4 + 1 * Real.log L) with he
  have he0 : 0 ≤ e := by positivity
  have t1 : (L - e) * (1 + Real.log γ) ≤ k * (1 + Real.log γ) :=
    mul_le_mul_of_nonneg_right hklo lg1
  have t2 : e * (1 + Real.log γ) ≤ e * 5 := mul_le_mul_of_nonneg_left (by nlinarith) he0
  have t3 : c * (1 + Real.log (γ / χ)) ≤ c * (1 + Real.log (U / c)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have t4 : (χ * L - m) * (1 + Real.log (γ / χ)) ≤ c * (1 + Real.log (γ / χ)) :=
    mul_le_mul_of_nonneg_right hclo lh1
  have t5 : (m : ℝ) * (1 + Real.log (γ / χ)) ≤ m * 5 := mul_le_mul_of_nonneg_left lh2 hm0
  have hb := mul_le_mul_of_nonneg_left (s130_bracket hχ1 hχ2 hγ1 hγ2) hL0.le
  have hUγ : U = γ * L := hUL.symm
  have t6 : (0 : ℝ) ≤ 13 * m * Real.log L := by positivity
  nlinarith

lemma s130_ratio (H : S130Hyp RF P) :
    Tendsto (fun n => s059ratio (1 / 2) n (s130k P n) (s130c P n)) atTop (𝓝 1) := by
  refine s200_second_moment (p := 1 / 2) (by norm_num) (by norm_num) (s130k P) (s130c P)
    (K := 5) (by norm_num) ?_ (s130_EW H)
  filter_upwards [s130_kf H, s130_cf H, s200_L_ge] with n hk hc hL
  obtain ⟨hk1, hkL, -, hU1, hU2⟩ := hk
  obtain ⟨hc1, hcL, -⟩ := hc
  have hχ1 := H.χlo
  have hχ2 := H.χhi
  rw [s200_coverL_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  refine ⟨hkL, by nlinarith, by nlinarith, by nlinarith⟩

end Sizes

end Modal.Random
