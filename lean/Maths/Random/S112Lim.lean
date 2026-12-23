import Maths.Random.S112Est
import Maths.Statements.S200Apply

/-!
# S112, part 5: the sizes and the assembly

`s112_present`: a frame with (T1)–(T5) (`S112Hyp`) is present at `p = 1/2`. The sizes:
`k` with `6L/5 < n 2^{-k} ≤ 12L/5` (`s112k`), `c = ⌊2L/5⌋` (`s112c`), block width
`w = ⌊n/(100(m+1))⌋` (`s112w`). The second moment of `W''` (independent `k`-sets with a class
of `c` points) is `s200_half` with `κ = 2/5`, `δ = 1/5` on `[6/5, 12/5]` (`s112_phi`); the
failure event is bounded by `s112_pr_fail` and `s112_eps_le`; the partition is `s112_mapsOnto`;
all is put together by `s059_present_of_W''` (Lemma 38 with the second moment).
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {m : ℕ}

/-- `k` with `6L/5 < n 2^{-k} ≤ 12L/5`. -/
noncomputable def s112k (n : ℕ) : ℕ := s059cw n (12 / 5 * s059L n)

/-- `c = ⌊2L/5⌋`. -/
noncomputable def s112c (n : ℕ) : ℕ := ⌊2 / 5 * s059L n⌋₊

/-- The block width `⌊n/(100(m+1))⌋`. -/
def s112w (m n : ℕ) : ℕ := n / (100 * (m + 1))

lemma s112_w12 : ∀ᶠ n : ℕ in atTop, 2 ≤ 12 / 5 * s059L n ∧
    Real.log (12 / 5 * s059L n) ≤ 2 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨by linarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log (12 / 5) ≤ 12 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- `(7/5)(1 + log γ) - γ ≥ 1/5` on `[6/5, 12/5]`. -/
lemma s112_phi {γ : ℝ} (h1 : 6 / 5 ≤ γ) (h2 : γ ≤ 12 / 5) :
    1 / 5 ≤ (1 + 2 / 5) * (1 + Real.log γ) - γ := by
  have hγ0 : 0 < γ := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < γ / 2)
  rw [Real.log_div hγ0.ne' (by norm_num)] at hl
  have e2 : (γ / 2)⁻¹ = 2 * γ⁻¹ := by field_simp
  rw [e2] at hl
  have hlog2 := Real.log_two_gt_d9
  have key : 0 ≤ (7 / 5 * (2 + 0.6931471803) - 1 / 5) * γ - 14 / 5 - γ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 6 / 5) (by linarith : (0 : ℝ) ≤ 12 / 5 - γ)]
  have e : ((7 / 5 * (2 + 0.6931471803) - 1 / 5) * γ - 14 / 5 - γ ^ 2) * γ⁻¹ =
      (7 / 5 * (2 + 0.6931471803) - 1 / 5) - 14 / 5 * γ⁻¹ - γ := by
    field_simp
  have k2 := mul_nonneg key (inv_nonneg.2 hγ0.le)
  rw [e] at k2
  linarith

lemma s112_hW (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    8 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 5) := by
  set C : ℝ := 8 * (200 * ((m : ℝ) + 1)) with hC
  have hC0 : 0 < C := by positivity
  have h1 := s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 5)
  filter_upwards [s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds
    (by positivity : (0 : ℝ) < 1 / C)))] with n h
  rw [pow_one, Real.rpow_neg (by norm_num)] at h
  have e : (2 : ℝ) ^ (s059L n / 5) = 2 ^ (1 / 5 * s059L n) := by ring_nf
  rw [e]
  have hX : 0 < (2 : ℝ) ^ (1 / 5 * s059L n) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hX hC0] at h
  linarith

/-- The facts on `c`. -/
lemma s112_cf : ∀ᶠ n : ℕ in atTop, 1 ≤ s112c n ∧ (s112c n : ℝ) ≤ 2 / 5 * s059L n ∧
    2 / 5 * s059L n - 1 ≤ s112c n := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨Nat.le_floor (by push_cast; linarith), Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one (2 / 5 * s059L n)
  unfold s112c; linarith

/-- The block width: `n/(100(m+1)) - 1 ≤ w`, `m w ≤ n/100` and `m w ≤ n`. -/
lemma s112_w_facts (m n : ℕ) : (n : ℝ) / (100 * ((m : ℝ) + 1)) - 1 ≤ s112w m n ∧
    (m : ℝ) * s112w m n ≤ n / 100 ∧ m * s112w m n ≤ n := by
  set d := 100 * (m + 1) with hd
  have hd0 : 0 < d := by positivity
  have hdr : (d : ℝ) = 100 * ((m : ℝ) + 1) := by rw [hd]; push_cast; ring
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd0
  have h1' : (d : ℝ) * (n / d : ℕ) + (n % d : ℕ) = n := by exact_mod_cast h1
  have h2' : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast h2
  have hq : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hq0 : (0 : ℝ) ≤ (n / d : ℕ) := Nat.cast_nonneg _
  unfold s112w
  rw [← hd]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdr, sub_le_iff_le_add, div_le_iff₀ hd0']; nlinarith
  · have hm : (m : ℝ) * 100 ≤ d := by rw [hdr]; linarith
    have : (m : ℝ) * 100 * (n / d : ℕ) ≤ d * (n / d : ℕ) := mul_le_mul_of_nonneg_right hm hq0
    have h3 : ((n % d : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
    linarith
  · calc m * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := Nat.mul_div_le n d

/-- **Theorem 112 at `p = 1/2`**: a frame with (T1)–(T5) is present. -/
theorem s112_present {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S112D m}
    (H : S112Hyp RF P) : Modal.Present (1 / 2) RF := by
  have hkf := s200_cw_facts (fun n => 12 / 5 * s059L n) 2 1 s112_w12
  have hk' : ∀ᶠ n : ℕ in atTop, 1 ≤ s112k n ∧ (s112k n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (2 + 1 * Real.log (s059L n)) ≤ s112k n ∧
      6 / 5 * s059L n ≤ n * (1 / 2 : ℝ) ^ s112k n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s112k n ≤ 12 / 5 * s059L n := by
    filter_upwards [hkf] with n h
    unfold s112k
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, h3, by linarith, h5⟩
  obtain ⟨hpos, hsm⟩ := s200_half s112k s112c (κ := 2 / 5) (δ := 1 / 5) (γ₁ := 6 / 5)
    (γ₂ := 12 / 5) (B := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun γ h1 h2 => s112_phi h1 h2) (by
      filter_upwards [hk', s112_cf, s200_L_ge] with n hk hc hL
      obtain ⟨hk1, hkL, hklo, hU1, hU2⟩ := hk
      obtain ⟨hc1, hcL, hclo⟩ := hc
      have hlog : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
      exact ⟨hk1, hc1, hkL, by linarith, hU1, hU2, by linarith⟩)
  refine s059_present_of_W'' (by norm_num) (by norm_num) RF
    (fun n x S => S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
      ¬ s112Fail P (s112w m n) S (s055cls x S) x)
    (fun n x S h => s112_mapsOnto H h.1 h.2.1 h.2.2.1 h.2.2.2)
    (fun n S a x => s112Fail P (s112w m n) S a x) s112k s112c (fun n => s112B m n)
    (fun n S a had => s112_dep_Fail _ S a had) ?_ ?_ ?_ hpos hsm
  · filter_upwards [hk', s112_cf] with n hk hc x S hSk hF hnf
    refine ⟨?_, hF.1, ?_, hnf⟩
    · rw [← card_pos, hSk]; exact hk.1
    · rw [← card_pos, hF.2]; exact hc.1
  · filter_upwards [hk', s112_cf, s200_L_ge, s112_hW m, eventually_ge_atTop 1]
      with n hk hc hL hW hn S a hSk had hac
    obtain ⟨hk1, hkL, -, hU1, -⟩ := hk
    obtain ⟨hc1, hcL, hclo⟩ := hc
    obtain ⟨hw1, hw2, hw3⟩ := s112_w_facts m n
    set A : ℝ := 200 * ((m : ℝ) + 1) with hA
    set w := s112w m n with hwdef
    have hNL := s059_two_pow_L hn
    have hL1 : 1 ≤ s059L n := by linarith
    have hNW : (2 : ℝ) ^ (s059L n / 5) ≤ n := by
      rw [← hNL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hA0 : 200 ≤ A := by rw [hA]; have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hn8 : 8 * A * s059L n ≤ n := hW.trans hNW
    have hSa : ((S ∪ a).card : ℝ) ≤ s112k n + s112c n := by
      have := card_union_le S a
      rw [hSk, hac] at this
      exact_mod_cast this
    have hnA : (n : ℝ) / A ≥ 8 * s059L n := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
    have hRt : ∀ τ ∈ s112T' P, (n : ℝ) / A ≤ (s112R w S a τ).card := by
      intro τ _
      have hτw : (τ.val + 1) * w ≤ n :=
        (Nat.mul_le_mul_right _ (by omega : τ.val + 1 ≤ m)).trans hw3
      have h1 := s112_card_sdiff_ge (s112W (n := n) w τ) (S ∪ a)
      rw [s112_card_W τ hτw] at h1
      have e : (n : ℝ) / (100 * ((m : ℝ) + 1)) = 2 * ((n : ℝ) / A) := by
        rw [hA]; field_simp; ring
      rw [e] at hw1
      unfold s112R
      linarith
    have hR0 : 49 / 50 * (n : ℝ) ≤ (s112R0 m w S a).card := by
      have h1 := s112_card_sdiff_ge (s112Big (n := n) m w) (S ∪ a)
      rw [s112_card_Big, Nat.cast_sub hw3] at h1
      push_cast at h1
      unfold s112R0
      have h16 : 1600 * s059L n ≤ n := by nlinarith
      have : (n : ℝ) / 100 ≥ 16 * s059L n := by linarith
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine (s112_pr_fail S a (ℓ := (n : ℝ) / A) (ℓ0 := 49 / 50 * n) (by positivity)
      (by positivity) (by rw [hac]; exact hc1) (by rw [hSk]; exact hk1) hRt hR0).trans ?_
    rw [hSk, hac]
    exact s112_eps_le hn hL1 hW hk1 hkL hcL hclo hU1
  · have h1 := ((s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 20)).const_mul 5).comp
      s059_tendsto_L
    have h2 := ((s059_tendsto_pow_two 0 (by norm_num : (0 : ℝ) < 1 / 20)).const_mul
      (12 * m * (200 * ((m : ℝ) + 1)) + m + 8)).comp s059_tendsto_L
    have h3 : Tendsto (fun n => 144 / s059L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop s059_tendsto_L
    have := (h1.add h2).add h3
    rw [mul_zero, mul_zero, add_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, pow_one, pow_zero, one_mul, s112B]
    ring

end Modal.Random
