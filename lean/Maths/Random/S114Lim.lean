import Maths.Random.S114Est

/-!
# S114, part 5: the sizes and the assembly

`s114_present`: a frame with (P1)–(P4) (`S114Hyp`) is present at `p = 1/2`. The sizes:
`k` with `9L/8 < n 2^{-k} ≤ 9L/4` (`s114k`), `c = ⌊3L/25⌋` (`s114c`), `ρ` with
`L < n 2^{-ρ} ≤ 2L` and `τ = ⌈2L⌉` (Lemma 113, `s114ρ`, `s114τ`), block width
`w = ⌊n/(100(m+1))⌋` (`s112w`). The second moment of `W''` (independent `k`-sets with a class of
`c` points) is `s200_EW_tendsto` with `s200_second_moment`, with the book's bracket
`1 + ln γ + χ(1 + ln(γ/χ)) − γ ≥ 1/50` for `χ = 3/25` on `[9/8, 9/4]` (`s114_f`); the failure
event is bounded by `s114_pr_fail` and `s114_eps_le`; the partition is `s114_mapsOnto`; all is
put together by `s059_present_of_W''`.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {m : ℕ}

/-- `k` with `9L/8 < n 2^{-k} ≤ 9L/4`. -/
noncomputable def s114k (n : ℕ) : ℕ := s059cw n (9 / 4 * s059L n)

/-- `c = ⌊3L/25⌋`. -/
noncomputable def s114c (n : ℕ) : ℕ := ⌊3 / 25 * s059L n⌋₊

/-- `ρ` with `L < n 2^{-ρ} ≤ 2L` (Lemma 113). -/
noncomputable def s114ρ (n : ℕ) : ℕ := s059cw n (2 * s059L n)

/-- `τ = ⌈2L⌉` (Lemma 113). -/
noncomputable def s114τ (n : ℕ) : ℕ := ⌈2 * coverL (1 / 2) n⌉₊

lemma s114_w94 : ∀ᶠ n : ℕ in atTop, 2 ≤ 9 / 4 * s059L n ∧
    Real.log (9 / 4 * s059L n) ≤ 2 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨by linarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log (9 / 4) ≤ 9 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

lemma s114_kf : ∀ᶠ n : ℕ in atTop, 1 ≤ s114k n ∧ (s114k n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (2 + 1 * Real.log (s059L n)) ≤ s114k n ∧
    9 / 8 * s059L n ≤ n * (1 / 2 : ℝ) ^ s114k n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s114k n ≤ 9 / 4 * s059L n := by
  filter_upwards [s200_cw_facts (fun n => 9 / 4 * s059L n) 2 1 s114_w94] with n h
  unfold s114k
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, by linarith, h5⟩

lemma s114_cf : ∀ᶠ n : ℕ in atTop, 1 ≤ s114c n ∧ (s114c n : ℝ) ≤ 3 / 25 * s059L n ∧
    3 / 25 * s059L n - 1 ≤ s114c n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 9] with n hL
  refine ⟨Nat.le_floor (by push_cast; linarith), Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one (3 / 25 * s059L n)
  unfold s114c; linarith

lemma s114_ρf : ∀ᶠ n : ℕ in atTop, coverL (1 / 2) n < n * (1 - 1 / 2 : ℝ) ^ s114ρ n ∧
    (n : ℝ) * (1 - 1 / 2 : ℝ) ^ s114ρ n ≤ coverL (1 / 2) n / (1 - 1 / 2) := by
  filter_upwards [s200_w2L, s200_eventually_log 1 1, eventually_ge_atTop 1] with n hw hlog hn
  obtain ⟨hw2, hwl⟩ := hw
  have hlb : Real.logb 2 (2 * s059L n) ≤ 2 * (1 + 1 * Real.log (s059L n)) :=
    (s200_logb_le (by linarith)).trans (by linarith)
  have hlt : Real.logb 2 (2 * s059L n) < s059L n := by linarith
  obtain ⟨h1, h2⟩ := s059_window hn (by linarith) hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [s200_coverL_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  unfold s114ρ
  constructor
  · have := mul_lt_mul_of_pos_left h1 hn0
    rw [show (n : ℝ) * (2 * s059L n / (2 * n)) = s059L n by field_simp] at this
    exact this
  · have := mul_le_mul_of_nonneg_left h2 hn0.le
    rw [show (n : ℝ) * (2 * s059L n / n) = 2 * s059L n by field_simp] at this
    linarith

lemma s114_hW (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400) := by
  set C : ℝ := 24000 * (200 * ((m : ℝ) + 1)) with hC
  have hC0 : 0 < C := by positivity
  have h1 := s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 400)
  filter_upwards [s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds
    (by positivity : (0 : ℝ) < 1 / C)))] with n h
  rw [pow_one, Real.rpow_neg (by norm_num)] at h
  have e : (2 : ℝ) ^ (s059L n / 400) = 2 ^ (1 / 400 * s059L n) := by ring_nf
  rw [e]
  have hX : 0 < (2 : ℝ) ^ (1 / 400 * s059L n) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hX hC0] at h
  linarith

/-! ## The second moment of `W''` -/

set_option maxHeartbeats 1000000 in
-- chains of real inequalities
/-- The first moment of `W''` tends to infinity (the book's bracket, `χ = 3/25`). -/
lemma s114_EW : Tendsto (fun n => s200EW (1 / 2) n (s114k n) (s114c n)) atTop atTop := by
  refine s200_EW_tendsto (p := 1 / 2) (by norm_num) (by norm_num) s114k s114c
    (fun n => n * (1 / 2 : ℝ) ^ s114k n / s059L n)
    (fun n => n * (1 / 2 : ℝ) ^ s114k n / s114c n) (δ := 1 / 50) (A := 31) (Γ := 3)
    (by norm_num) ?_
  filter_upwards [s114_kf, s114_cf, s200_L_ge] with n hk hc hL
  obtain ⟨hk1, hkL, hklo, hU1, hU2⟩ := hk
  obtain ⟨hc1, hcL, hclo⟩ := hc
  rw [s200_coverL_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  set L := s059L n with hLdef
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s114k n with hUdef
  set c : ℝ := (s114c n : ℝ) with hcdef
  set k : ℝ := (s114k n : ℝ) with hkdef
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by rw [hcdef]; exact_mod_cast hc1
  have hU0 : 0 < U := by linarith
  set γ := U / L with hγdef
  have hUL : γ * L = U := by rw [hγdef]; field_simp
  have hγ1 : 9 / 8 ≤ γ := by rw [hγdef, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 9 / 4 := by rw [hγdef, div_le_iff₀ hL0]; linarith
  have hγ0 : 0 < γ := by linarith
  refine ⟨hk1, hc1, hkL, by linarith, hγ0, le_of_eq hUL, div_pos hU0 hc0,
    le_of_eq (by field_simp), by linarith, ?_⟩
  -- the bracket
  have hlg0 : 0 ≤ Real.log γ := Real.log_nonneg (by linarith)
  have hlg1 : Real.log γ ≤ γ - 1 := Real.log_le_sub_one_of_pos hγ0
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hl253 : 0 ≤ Real.log (25 / 3) := Real.log_nonneg (by norm_num)
  have hl253' : Real.log (25 / 3) ≤ 25 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  -- `log(U/c) ≥ log(25/3) + log γ`
  have hb : Real.log (25 / 3) + Real.log γ ≤ Real.log (U / c) := by
    rw [← Real.log_mul (by norm_num) hγ0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hc0, hγdef]
    have : 25 / 3 * (U / L) * c ≤ 25 / 3 * (U / L) * (3 / 25 * L) :=
      mul_le_mul_of_nonneg_left hcL (by positivity)
    have e : 25 / 3 * (U / L) * (3 / 25 * L) = U := by field_simp
    linarith
  set g := 1 + Real.log (25 / 3) + Real.log γ with hg
  have hg0 : 0 ≤ g := by linarith
  have hg11 : g ≤ 11 := by linarith
  set e := 2 * (2 + 1 * Real.log L) with he
  have he0 : 0 ≤ e := by positivity
  have h1 : (L - e) * (1 + Real.log γ) ≤ k * (1 + Real.log γ) :=
    mul_le_mul_of_nonneg_right hklo (by linarith)
  have h2 : e * (1 + Real.log γ) ≤ e * 3 := mul_le_mul_of_nonneg_left (by linarith) he0
  have h3 : c * g ≤ c * (1 + Real.log (U / c)) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h4 : (3 / 25 * L - 1) * g ≤ c * g := mul_le_mul_of_nonneg_right hclo hg0
  have hf := mul_le_mul_of_nonneg_left (s114_f hγ1 hγ2) hL0.le
  have hUγ : U = γ * L := hUL.symm
  nlinarith

lemma s114_ratio : Tendsto (fun n => s059ratio (1 / 2) n (s114k n) (s114c n)) atTop (𝓝 1) := by
  refine s200_second_moment (p := 1 / 2) (by norm_num) (by norm_num) s114k s114c (K := 3)
    (by norm_num) ?_ s114_EW
  filter_upwards [s114_kf, s114_cf, s200_L_ge] with n hk hc hL
  obtain ⟨hk1, hkL, -, hU1, hU2⟩ := hk
  obtain ⟨hc1, hcL, -⟩ := hc
  rw [s200_coverL_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  refine ⟨hkL, by linarith, by linarith, by nlinarith⟩

/-! ## Sizes of the blocks and of the pools -/

set_option maxHeartbeats 1000000 in
-- chains of real inequalities
lemma s114_blocks {P : S114D m} {n k c : ℕ} (hn : 1 ≤ n) (hL : 4 ≤ s059L n)
    (hW : 24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400))
    (hkL : (k : ℝ) ≤ s059L n) (hcL : (c : ℝ) ≤ 3 / 25 * s059L n)
    {S C : Finset (Fin n)} (hSk : S.card = k) (hac : C.card = c) :
    (∀ τ ∈ s112T' P.toP, (n : ℝ) / (200 * ((m : ℝ) + 1)) ≤ (s112R (s112w m n) S C τ).card) ∧
      49 / 50 * (n : ℝ) ≤ (s112R0 m (s112w m n) S C).card := by
  obtain ⟨hw1, hw2, hw3⟩ := s112_w_facts m n
  set A : ℝ := 200 * ((m : ℝ) + 1) with hA
  set w := s112w m n with hwdef
  have hNL := s059_two_pow_L hn
  have hNW : (2 : ℝ) ^ (s059L n / 400) ≤ n := by
    rw [← hNL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hA0 : 200 ≤ A := by rw [hA]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hn8 : 8 * A * s059L n ≤ n := by nlinarith
  have hSa : ((S ∪ C).card : ℝ) ≤ k + c := by
    have := card_union_le S C
    rw [hSk, hac] at this
    exact_mod_cast this
  have hnA : (n : ℝ) / A ≥ 8 * s059L n := by
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  refine ⟨fun τ _ => ?_, ?_⟩
  · have hτw : (τ.val + 1) * w ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : τ.val + 1 ≤ m)).trans hw3
    have h1 := s112_card_sdiff_ge (s112W (n := n) w τ) (S ∪ C)
    rw [s112_card_W τ hτw] at h1
    have e : (n : ℝ) / (100 * ((m : ℝ) + 1)) = 2 * ((n : ℝ) / A) := by
      rw [hA]; field_simp; ring
    rw [e] at hw1
    unfold s112R
    linarith
  · have h1 := s112_card_sdiff_ge (s112Big (n := n) m w) (S ∪ C)
    rw [s112_card_Big, Nat.cast_sub hw3] at h1
    push_cast at h1
    unfold s112R0
    have h16 : 1600 * s059L n ≤ n := by nlinarith
    have : (n : ℝ) / 100 ≥ 16 * s059L n := by linarith
    linarith

/-- The pools are at least `n^{151/200}` large. -/
lemma s114_pool_bound {n c : ℕ} (hn : 1 ≤ n) (hL : 4 ≤ s059L n)
    (hW : 24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400))
    (hcL : (c : ℝ) ≤ 3 / 25 * s059L n) :
    (n : ℝ) ^ (151 / 200 : ℝ) ≤
      (n : ℝ) / (200 * ((m : ℝ) + 1)) * ((1 - 1 / 2 : ℝ) ^ c) ^ 2 / 4 := by
  set A : ℝ := 200 * ((m : ℝ) + 1) with hA
  set L := s059L n with hLdef
  have hA0 : 200 ≤ A := by rw [hA]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hNL := s059_two_pow_L hn
  have ht : (1 - 1 / 2 : ℝ) ^ c = (2 : ℝ) ^ (-(c : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact s059_half_pow c
  have hvt : (2 : ℝ) ^ (-(3 / 25 * L)) ≤ (1 - 1 / 2 : ℝ) ^ c := by
    rw [ht]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hv0 : 0 < (2 : ℝ) ^ (-(3 / 25 * L)) := by positivity
  have hsq : ((2 : ℝ) ^ (-(3 / 25 * L))) ^ 2 ≤ ((1 - 1 / 2 : ℝ) ^ c) ^ 2 :=
    pow_le_pow_left₀ hv0.le hvt 2
  have hnr : (n : ℝ) ^ (151 / 200 : ℝ) = (2 : ℝ) ^ (151 / 200 * L) := by
    rw [← hNL, ← Real.rpow_mul (by norm_num), ← hLdef]; ring_nf
  have hmain : (n : ℝ) * ((2 : ℝ) ^ (-(3 / 25 * L))) ^ 2 =
      (2 : ℝ) ^ (151 / 200 * L) * (2 : ℝ) ^ (L / 200) := by
    rw [← hNL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← hLdef]
    ring_nf
  have h200 : (2 : ℝ) ^ (L / 400) ≤ (2 : ℝ) ^ (L / 200) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4A : 4 * A ≤ (2 : ℝ) ^ (L / 200) := by nlinarith
  have hX0 : 0 < (2 : ℝ) ^ (151 / 200 * L) := by positivity
  rw [hnr]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) / A * ((2 : ℝ) ^ (-(3 / 25 * L))) ^ 2 / 4 ≤
      (n : ℝ) / A * ((1 - 1 / 2 : ℝ) ^ c) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (n : ℝ) / A)
    linarith
  refine le_trans ?_ h1
  have e : (n : ℝ) / A * ((2 : ℝ) ^ (-(3 / 25 * L))) ^ 2 / 4 =
      (2 : ℝ) ^ (151 / 200 * L) * (2 : ℝ) ^ (L / 200) / (4 * A) := by
    rw [← hmain]; field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-! ## The assembly -/

/-- The failure bound. -/
noncomputable def s114ε (m n : ℕ) : ℝ :=
  s114B m n + s114e n + n * (1 / 2 : ℝ) ^ (2 * s059L n)

lemma s114_ε_tendsto (m : ℕ) : Tendsto (s114ε m) atTop (𝓝 0) := by
  have h1 := ((s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 400)).const_mul 5).comp
    s059_tendsto_L
  have h2 := ((s059_tendsto_pow_two 0 (by norm_num : (0 : ℝ) < 1 / 400)).const_mul
    (12 * m * (200 * ((m : ℝ) + 1)) + m + 8)).comp s059_tendsto_L
  have h3 : Tendsto (fun n => 144 / s059L n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop s059_tendsto_L
  have hB : Tendsto (s114B m) atTop (𝓝 0) := by
    have := (h1.add h2).add h3
    rw [mul_zero, mul_zero, add_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, pow_one, pow_zero, one_mul, s114B]
    ring
  have h4 : Tendsto (fun n => (2 : ℝ) ^ (-(1 * s059L n))) atTop (𝓝 0) := by
    have := (s059_tendsto_pow_two 0 (by norm_num : (0 : ℝ) < 1)).comp s059_tendsto_L
    simpa [Function.comp_def] using this
  have h5 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ (2 * s059L n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact s059_n_half_le' (a := 1) hn (by linarith)
  have := (hB.add s114_e_tendsto).add h5
  rw [add_zero, add_zero] at this
  exact this

/-- **Theorem 114 at `p = 1/2`**: a frame with (P1)–(P4) is present. -/
theorem s114_present {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S114D m}
    (H : S114Hyp RF P) : Modal.Present (1 / 2) RF := by
  refine s059_present_of_W'' (by norm_num) (by norm_num) RF
    (fun n x S => S.Nonempty ∧ s055Ind S x ∧ (s055cls x S).Nonempty ∧
      ¬ s112Fail P.toP (s112w m n) S (s055cls x S) x ∧
      (∃ R, s114Good (s114M P (s055cls x S) (s114pool P (s112w m n) S (s055cls x S) x P.a))
        (s114pool P (s112w m n) S (s055cls x S) x P.a)
        (s114pool P (s112w m n) S (s055cls x S) x P.b) (s114ρ n) (s114τ n) x R) ∧
      1 ≤ s114τ n ∧
      ∀ u, (P.fc P.a = false → u ∉ s055cls x S) →
        s055Sees x u (s114Pa P (s112w m n) S (s055cls x S) (s114ρ n) (s114τ n) x))
    (fun n x S h => s114_mapsOnto H h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2)
    (fun n S a x => s114Fail P (s112w m n) S a (s114ρ n) (s114τ n) x) s114k s114c (s114ε m)
    (fun n S a had => s114_dep_Fail _ S a _ _ had) ?_ ?_ (s114_ε_tendsto m)
    (by filter_upwards [s114_EW.eventually_gt_atTop 0] with n h; exact h) s114_ratio
  · filter_upwards [s114_kf, s114_cf, s200_L_ge, s114_hW m, eventually_ge_atTop 1]
      with n hk hc hL hW hn x S hSk hF hnf
    obtain ⟨hk1, hkL, -, -, -⟩ := hk
    obtain ⟨hc1, hcL, -⟩ := hc
    set C := s055cls x S with hCdef
    set w := s112w m n with hwdef
    have hCc : C.card = s114c n := hF.2
    unfold s114Fail at hnf
    simp only [not_or, not_and] at hnf
    obtain ⟨h112, h2, h3⟩ := hnf
    have hCS : Disjoint C S := Finset.disjoint_left.2 fun u hu h => (s055_mem_cls.1 hu).2 h
    obtain ⟨hRt, -⟩ := s114_blocks (P := P) hn hL hW hkL hcL hSk hCc
    have hpool := s114_pool_ge h112 (by rw [hCc]; exact hc1) (by positivity) hRt
    have hpb := s114_pool_bound (m := m) hn hL hW hcL
    rw [← hCc] at hpb
    have haT : P.a ∈ s112T' P.toP := s114_mem_T'.2 ⟨H.as, H.ac, H.af⟩
    have hbT : P.b ∈ s112T' P.toP := s114_mem_T'.2 ⟨H.bs, H.bc, H.bf⟩
    have hG2 : s114G2 P w S C (s114g2 P w S C x) :=
      ⟨hpb.trans (hpool P.a haT), hpb.trans (hpool P.b hbT), s114_pool_sub_R P.a,
        s114_pool_sub_R P.b⟩
    have h113 := h2 hG2
    unfold s114F2 at h113
    rw [not_not] at h113
    have hgood := s114_sel_spec h113
    have hPacard : (s114Pa P w S C (s114ρ n) (s114τ n) x).card = s114τ n := hgood.2.2.2
    have hτ2 : 2 * s059L n ≤ (s114τ n : ℝ) := by
      unfold s114τ; rw [s200_coverL_half]; exact Nat.le_ceil _
    have hG3 : s114G3 P w S C (s114Pa P w S C (s114ρ n) (s114τ n) x) :=
      ⟨by rw [hPacard]; exact hτ2, s114_Pa_sub.trans (s114_pool_sub_R P.a)⟩
    have hPa := h3 hG3
    unfold s114F3 at hPa
    refine ⟨?_, hF.1, ?_, h112, h113, ?_, fun u hu => ?_⟩
    · rw [← card_pos, hSk]; exact hk1
    · rw [← card_pos, hCc]; exact hc1
    · have : (1 : ℝ) ≤ s114τ n := by linarith
      exact_mod_cast this
    · by_contra hns
      refine hPa ⟨u, ?_, hns⟩
      by_cases hfa : P.fc P.a = true
      · simp [hfa]
      · simp only [Bool.not_eq_true] at hfa
        simp only [hfa, Bool.false_eq_true, ↓reduceIte, mem_compl]
        exact hu hfa
  · filter_upwards [s114_kf, s114_cf, s200_L_ge, s114_hW m, s114_ρf, eventually_ge_atTop 1]
      with n hk hc hL hW hρ hn S a hSk had hac
    obtain ⟨hk1, hkL, -, hU1, -⟩ := hk
    obtain ⟨hc1, hcL, hclo⟩ := hc
    obtain ⟨hRt, hR0⟩ := s114_blocks (P := P) hn hL hW hkL hcL hSk hac
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine (s114_pr_fail H.ab S a (ℓ := (n : ℝ) / (200 * ((m : ℝ) + 1))) (ℓ0 := 49 / 50 * n)
      (by positivity) (by positivity) (by rw [hac]; exact hc1) (by rw [hSk]; exact hk1) hRt
      hR0 hρ.1 hρ.2 rfl).trans ?_
    rw [hSk, hac]
    have := s114_eps_le (m := m) hn (by linarith) hW hk1 hkL hcL hclo hU1
    unfold s114ε
    linarith

end Modal.Random
