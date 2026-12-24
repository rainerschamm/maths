import Maths.Random.S153First
import Maths.Random.S200Asym
import Maths.Random.S149T1Asym

/-!
# S153, part 6: the close term, the second-moment ratio, presence

Theorem 153 (monograph Theorem A.31), at `p = 1/2`, with the sizes of `S153First`, `K = 6`,
`i₀ = ⌊3a/4⌋ + 1` (`s153i₀`), and the far pairs of the engine `far = (|S ∩ S'| < i₀ and
2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|})` (`s153Far`).

* `s153_facts`: the derived size facts, eventually;
* `s153_Cl_le`: the close term `s153Cl ≤ 4` (`ρ_m ≤ 1/L` as for Theorem 149);
* `s153_R_le`: the pairs of the second alternative of Lemma 152, `R ≤ E_low B` with
  `B = 8 · 344^t e^{196 U} 2^{-a²/16}`;
* `s153_ClE`: `(s153Cl + R) / E_low → 0`;
* `s153_ratio`: the second-moment ratio from the engine (`psm_ratio_half`);
* **`s153_present`**: every frame with `S153Hyp inv RF` is present at `p = 1/2`.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `i₀ = ⌊3a/4⌋ + 1`. -/
noncomputable def s153i₀ (n : ℕ) : ℕ := 3 * s153a n / 4 + 1

/-- `t = k + 2a + 2m`. -/
noncomputable def s153t (n : ℕ) : ℕ := s153k n + 2 * s153a n + 2 * s153m n

lemma s153_E0_eq (k a m : ℕ) : s153E0 k a m = (1 - (1 / 2 : ℝ) ^ k) *
    (1 - (1 / 2 : ℝ) ^ a) ^ 4 * (1 - (1 / 2 : ℝ) ^ m) ^ 2 := by
  simp [s153E0, Fin.prod_univ_seven, s153Rq, s153S]; ring

/-- **The derived size facts.** -/
lemma s153_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s153k n ∧ 1 ≤ s153a n ∧ 1 ≤ s153m n ∧ s153k n ≤ s153a n ∧ s153k n ≤ s153m n ∧
    ((s153t n + 1 : ℕ) : ℝ) ≤ 6 * s059L n ∧ 3 * s153t n ≤ n ∧ s153t n + s153k n ≤ n ∧
    1 / 2 ≤ s153ι (s153k n) (s153a n) (s153m n) ∧ s153ι (s153k n) (s153a n) (s153m n) ≤ 1 ∧
    1 - 7 * (6 * s059L n / n) ≤ s153E0 (s153k n) (s153a n) (s153m n) ∧
    49 / 64 ≤ s153E0 (s153k n) (s153a n) (s153m n) ∧
    (∀ b, (1 / 2 : ℝ) ^ s153S (s153k n) (s153a n) (s153m n) b ≤ 6 * s059L n / n) ∧
    1 - 400 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤
      s153ι (s153k n) (s153a n) (s153m n) := by
  filter_upwards [s153_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hm1, hm2, hm3, -, hL7⟩ := hs
  set L := s059L n with hLdef
  set k := s153k n with hkdef
  set a := s153a n with hadef
  set m := s153m n with hmdef
  set U := s153U n with hUdef
  have hU : U = (n : ℝ) * (1 / 2 : ℝ) ^ k := rfl
  have haR : (a : ℝ) = k + 3 := by rw [hadef, s153a]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLLn : L * L ≤ n / 1000000 := by rw [← sq]; linarith
  have ha1 : 1 ≤ a := by rw [hadef, s153a]; omega
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hka : k ≤ a := by rw [hadef, s153a]; omega
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have htR : ((s153t n : ℕ) : ℝ) = k + 2 * a + 2 * m := by
    unfold s153t; push_cast; ring
  have ht6 : ((s153t n + 1 : ℕ) : ℝ) ≤ 6 * L := by
    push_cast; rw [htR, haR]; linarith
  have ht3 : 3 * s153t n ≤ n := by
    have : ((3 * s153t n : ℕ) : ℝ) ≤ n := by push_cast; rw [htR, haR]; nlinarith
    exact_mod_cast this
  have htk : s153t n + k ≤ n := by
    have : ((s153t n + k : ℕ) : ℝ) ≤ n := by push_cast; rw [htR, haR]; nlinarith
    exact_mod_cast this
  have hqk : (1 / 2 : ℝ) ^ k ≤ 46 / 10 * L / n := by
    rw [le_div_iff₀ hn0]; rw [hU] at hU2; linarith
  have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  -- `ι`
  have hι0 : 7 * ((s153t n : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ k) ≤
      400 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
    have hinv : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by
      rw [one_mul, hLdef]; exact (s062_inv_n hn).symm
    rw [hinv]
    have ht6' : ((s153t n : ℕ) : ℝ) ≤ 6 * L := by
      have : ((s153t n + 1 : ℕ) : ℝ) = (s153t n : ℝ) + 1 := by push_cast; ring
      linarith
    calc 7 * ((s153t n : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ k) ≤ 7 * (6 * L) * (2 * (46 / 10 * L / n))
          := by gcongr
      _ = 3864 / 10 * L ^ 2 * (n : ℝ)⁻¹ := by field_simp; norm_num
      _ ≤ 400 * (L ^ 2 * (n : ℝ)⁻¹) := by
          have : 0 ≤ L ^ 2 * (n : ℝ)⁻¹ := by positivity
          nlinarith
  have hιeq : s153ι k a m = 1 - 7 * ((s153t n : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ k) := by
    unfold s153ι
    have hk' : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]; ring
    rw [hk', htR]; push_cast; ring
  have hsmall : 400 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 / 2 := by
    have hinv : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by
      rw [one_mul, hLdef]; exact (s062_inv_n hn).symm
    rw [hinv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ hn0]
    nlinarith
  have hι1 : 1 / 2 ≤ s153ι k a m := by rw [hιeq]; linarith
  have hι2 : s153ι k a m ≤ 1 := by
    rw [hιeq]; have : 0 ≤ 7 * ((s153t n : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) ^ k) := by positivity
    linarith
  -- `e₀`
  have hx : ∀ j, k ≤ j → (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ k := fun j hj =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hfac : ∀ j, k ≤ j → 1 - (1 / 2 : ℝ) ^ k ≤ 1 - (1 / 2 : ℝ) ^ j := fun j hj => by
    linarith [hx j hj]
  have hk0' : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := (s153_one_sub k).1
  have hE7 : (1 - (1 / 2 : ℝ) ^ k) ^ 7 ≤ s153E0 k a m := by
    rw [s153_E0_eq]
    have h1 := pow_le_pow_left₀ hk0' (hfac a hka) 4
    have h2 := pow_le_pow_left₀ hk0' (hfac m hkm) 2
    calc (1 - (1 / 2 : ℝ) ^ k) ^ 7 = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ k) ^ 4 *
          (1 - (1 / 2 : ℝ) ^ k) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hB : 1 - 7 * (1 / 2 : ℝ) ^ k ≤ (1 - (1 / 2 : ℝ) ^ k) ^ 7 := by
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ k) (by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) 7
    rw [← sub_eq_add_neg] at this; push_cast at this; linarith
  have hq6 : (1 / 2 : ℝ) ^ k ≤ 6 * L / n :=
    hqk.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  have hq1 : 7 * (1 / 2 : ℝ) ^ k ≤ 1 / 100 := by
    have : 46 / 10 * L / n ≤ 1 / 1000 := by
      rw [div_le_iff₀ hn0]; nlinarith
    linarith
  refine ⟨hn, hL, hk1, ha1, hm1', hka, hkm, ht6, ht3, htk, hι1, hι2, by linarith,
    by linarith, fun b => ?_, by rw [hιeq]; linarith⟩
  have hsz : k ≤ s153S k a m b := by
    fin_cases b <;> simp [s153S] <;> omega
  exact (hx _ hsz).trans hq6

/-! ## The close term -/

/-- **`s153Cl ≤ 4`**, eventually. -/
theorem s153_Cl_le : ∀ᶠ n : ℕ in atTop,
    0 ≤ s153Cl n (s153k n) (s153a n) (s153m n) (s153i₀ n) ∧
    s153Cl n (s153k n) (s153a n) (s153m n) (s153i₀ n) ≤ 4 := by
  filter_upwards [s153_sizes, s153_facts] with n hs hf
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hm1, hm2, -, hsmall, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, ht, -, -, hι1, hι2, -⟩ := hf
  set L := s059L n
  set k := s153k n
  set t := s153k n + 2 * s153a n + 2 * s153m n
  set i₀ := s153i₀ n
  have hb := s107_logb_le hL
  have haR : (s153a n : ℝ) = k + 3 := by unfold s153a; push_cast; ring
  have hi2 : 2 / 5 * L ≤ (i₀ : ℝ) := by
    have h1 : (3 * s153a n : ℝ) ≤ 4 * (i₀ : ℝ) := by
      have : 3 * s153a n ≤ 4 * i₀ := by simp only [i₀, s153i₀]; omega
      exact_mod_cast this
    rw [haR] at h1
    linarith
  have hq : (32 / 49 : ℝ) ^ i₀ ≤ 2 * (2 : ℝ) ^ (-(L / 5)) := by
    refine (s149t_pow_3249 i₀).trans ?_
    calc (2 : ℝ) ^ (-((i₀ : ℝ) / 2)) ≤ (2 : ℝ) ^ (1 + -(L / 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(L / 5)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(L / 5)) := by positivity
  have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL0 : 0 < L := by linarith
  have htR : ((t : ℕ) : ℝ) ≤ 6 * L := by
    have : ((t + 1 : ℕ) : ℝ) ≤ 6 * L := by simpa [s153t, t] using ht
    push_cast at this ⊢; linarith
  have hρ : ∀ mm ∈ (Icc 1 k).filter (fun mm => i₀ ≤ k - mm),
      0 ≤ s149tρ' n k t mm ∧ s149tρ' n k t mm ≤ 1 / L := by
    intro mm hm
    have hmi : i₀ ≤ k - mm := (mem_filter.1 hm).2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h0 : 0 ≤ s149tρ' n k t mm := by unfold s149tρ'; positivity
    refine ⟨h0, ?_⟩
    have hq' : (32 / 49 : ℝ) ^ (k - mm) ≤ 2 * (2 : ℝ) ^ (-(L / 5)) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmi).trans hq
    have htU : (t : ℝ) + n * (1 / 2 : ℝ) ^ k ≤ 11 * L := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 46 / 10 * L := hU2
      linarith
    unfold s149tρ'
    have e1 : (k : ℝ) * (64 / 49 * (32 / 49 : ℝ) ^ (k - mm) * (t + n * (1 / 2 : ℝ) ^ k)) ≤
        L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (11 * L)) := by
      gcongr
    have e2 : L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (11 * L)) ≤ 1 / L := by
      rw [le_div_iff₀ hL0]
      have : L ^ 3 * (2 : ℝ) ^ (-(L / 5)) ≤ L ^ 7 * (2 : ℝ) ^ (-(L / 5)) :=
        mul_le_mul_of_nonneg_right hL3 hr0
      nlinarith
    linarith
  have hsum : ∑ mm ∈ (Icc 1 k).filter (fun mm => i₀ ≤ k - mm), s149tρ' n k t mm ^ mm ≤ 1 := by
    have h1 : ∀ mm ∈ (Icc 1 k).filter (fun mm => i₀ ≤ k - mm),
        s149tρ' n k t mm ^ mm ≤ 1 / L := by
      intro mm hm
      obtain ⟨h0, h1⟩ := hρ mm hm
      have hm1 : 1 ≤ mm := (mem_Icc.1 (mem_filter.1 hm).1).1
      have h1L : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
      calc s149tρ' n k t mm ^ mm ≤ s149tρ' n k t mm ^ 1 :=
            pow_le_pow_of_le_one h0 (h1.trans h1L) hm1
        _ ≤ 1 / L := by rw [pow_one]; exact h1
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have hc : (((Icc 1 k).filter (fun mm => i₀ ≤ k - mm)).card : ℝ) ≤ k := by
      have := card_filter_le (Icc 1 k) (fun mm => i₀ ≤ k - mm)
      have h2 : (Icc 1 k).card = k := by simp
      exact_mod_cast h2 ▸ this
    calc (((Icc 1 k).filter (fun mm => i₀ ≤ k - mm)).card : ℝ) * (1 / L) ≤ L * (1 / L) :=
          mul_le_mul_of_nonneg_right (hc.trans hkL) (by positivity)
      _ = 1 := by field_simp
  have hs0 : 0 ≤ ∑ mm ∈ (Icc 1 k).filter (fun mm => i₀ ≤ k - mm), s149tρ' n k t mm ^ mm :=
    sum_nonneg fun mm hm => pow_nonneg (hρ mm hm).1 mm
  have hCl0 : 0 ≤ s149tCl n k t i₀ := by unfold s149tCl; linarith
  have hCl2 : s149tCl n k t i₀ ≤ 2 := by unfold s149tCl; linarith
  have hιi : (s153ι k (s153a n) (s153m n))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hιi0 : 0 ≤ (s153ι k (s153a n) (s153m n))⁻¹ := inv_nonneg.2 (by linarith)
  unfold s153Cl
  refine ⟨mul_nonneg hιi0 hCl0, ?_⟩
  calc (s153ι k (s153a n) (s153m n))⁻¹ * s149tCl n k t i₀ ≤ 2 * 2 :=
        mul_le_mul hιi hCl2 hCl0 (by norm_num)
    _ = 4 := by norm_num

/-! ## The pairs of the second alternative -/

/-- `E_low` from below by the binomial coefficients. -/
lemma s153_Elow_prod {n k a m : ℕ} (hn : 1 ≤ n) (hι : 0 ≤ s153ι k a m) :
    (∏ b, (n.choose (s153S k a m b) : ℝ)) *
      (1 - ((k + 2 * a + 2 * m : ℕ) : ℝ) ^ 2 / n) *
      ((1 / 2 : ℝ) ^ s153α k a m * s153ι k a m * s153E0 k a m ^ (n - (k + 2 * a + 2 * m))) ≤
      psmElow (1 / 2) (s153D n k a m) (s153α k a m) (s153ι k a m) := by
  unfold psmElow
  have hs : (s153D n k a m).s = s153S k a m := rfl
  have he0 : (s153D n k a m).e0 = s153E0 k a m := rfl
  rw [hs, he0, s153_sum_s, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hcard := s062_card_cfg_ge (s153S k a m) hn
  have hsum : (∑ b, (s153S k a m b : ℝ)) = ((k + 2 * a + 2 * m : ℕ) : ℝ) := by
    simp [s153S, Fin.sum_univ_five]; ring
  rw [hsum] at hcard
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ s153α k a m * s153ι k a m *
      s153E0 k a m ^ (n - (k + 2 * a + 2 * m)) := by
    have := pow_nonneg (s153_E0_nonneg k a m) (n - (k + 2 * a + 2 * m))
    positivity
  exact mul_le_mul_of_nonneg_right hcard hpos

/-- **`R ≤ E_low B`** with `B = 8 · 344^t e^{196 U} 2^{-a²/16}`. -/
theorem s153_R_le {n k a m : ℕ} (hn : 1 ≤ n) (ha : a = k + 3)
    (h3t : 3 * (k + 2 * a + 2 * m) ≤ n) (hι1 : 1 / 2 ≤ s153ι k a m)
    (he0 : 1 / 2 ≤ s153E0 k a m)
    (hF1 : 1 / 2 ≤ 1 - ((k + 2 * a + 2 * m : ℕ) : ℝ) ^ 2 / n)
    (hQ : ((k + 2 * a + 2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (a + 1) ≤ 42 * n) :
    s153R n k a m ≤ psmElow (1 / 2) (s153D n k a m) (s153α k a m) (s153ι k a m) *
      (8 * (344 : ℝ) ^ (k + 2 * a + 2 * m) * Real.exp (196 * (n * (1 / 2 : ℝ) ^ k)) *
        (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16))) := by
  set t := k + 2 * a + 2 * m with htdef
  set e0 := s153E0 k a m with he0def
  set ι := s153ι k a m with hιdef
  set PP := ∏ b, (n.choose (s153S k a m b) : ℝ) with hPP
  set T2 := (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16)) with hT2
  set q := (1 / 2 : ℝ) ^ k with hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he0p : 0 < e0 := by linarith
  have hι0 : 0 < ι := by linarith
  have hPP0 : 0 ≤ PP := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hT0 : 0 ≤ T2 := by positivity
  have hq0 : 0 ≤ q := by positivity
  -- `P ≤ PP 86^t`
  have htn : ∑ b, s153S k a m b < n := by rw [s153_sum_s]; omega
  have hP := s062_P_le (s153S k a m) (z := (2 : ℝ) ^ (a + 1)) (by positivity) htn
  rw [s153_sum_s] at hP
  have hsumR : (∑ b, (s153S k a m b : ℝ)) = (t : ℝ) := by
    rw [htdef]; simp [s153S, Fin.sum_univ_five]; ring
  rw [hsumR] at hP
  have hnt : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : ((3 * t : ℕ) : ℝ) ≤ n := by exact_mod_cast h3t
    push_cast at this; linarith
  have hQ86 : ((n : ℝ) + t * (2 : ℝ) ^ (a + 1)) / ((n - t : ℕ) : ℝ) ≤ 86 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hP' : s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1)) ≤ PP * (86 : ℝ) ^ t :=
    hP.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hQ86 t) hPP0)
  -- `e₀^{n - 3t} ≤ e₀^{n-t} 4^t`
  have he3 : e0 ^ (n - 3 * t) ≤ e0 ^ (n - t) * (4 : ℝ) ^ t := by
    have e : e0 ^ (n - t) = e0 ^ (n - 3 * t) * (e0 ^ 2) ^ t := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e]
    have h4 : 1 ≤ (e0 ^ 2) ^ t * (4 : ℝ) ^ t := by
      rw [← mul_pow]
      exact one_le_pow₀ (by nlinarith)
    have := pow_nonneg he0p.le (n - 3 * t)
    nlinarith
  -- `ι⁻¹ ≤ 4 ι`
  have hιi : ι⁻¹ ≤ 4 * ι := by
    rw [inv_le_iff_one_le_mul₀ hι0]; nlinarith
  -- `Δ ≤ e^{196 U}`
  have hΔ : s153Δ n k a m ≤ Real.exp (196 * (n * q)) := by
    unfold s153Δ s062Dl
    have h1 : (((7 : ℕ) : ℝ)) ^ 2 * q / e0 ^ 2 ≤ 196 * q := by
      have h4 : 1 / 4 ≤ e0 ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 hq0
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
    calc (1 + ((7 : ℕ) : ℝ) ^ 2 * q / e0 ^ 2) ^ n ≤ (1 + 196 * q) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ Real.exp (196 * q * n) := s200_one_add_le_exp_pow (by positivity) n
      _ = Real.exp (196 * (n * q)) := by ring_nf
  have hΔ0 := s153_Δ_nonneg n k a m
  have hE := s153_Elow_prod (k := k) (a := a) (m := m) hn hι0.le
  rw [← htdef] at hE
  have hF0 : 0 < 1 - ((t : ℕ) : ℝ) ^ 2 / n := by linarith
  have hexp0 : 0 ≤ Real.exp (196 * (n * q)) := (Real.exp_pos _).le
  have hnt2 : (n : ℝ) - ((t : ℕ) : ℝ) ^ 2 ≠ 0 := by
    have : ((t : ℕ) : ℝ) ^ 2 / n < 1 := by linarith
    rw [div_lt_one hn0] at this; linarith
  have hα0 : 0 ≤ (1 / 2 : ℝ) ^ s153α k a m := by positivity
  calc s153R n k a m = (1 / 2 : ℝ) ^ s153α k a m * e0 ^ (n - 3 * t) * ι⁻¹ * s153Δ n k a m *
        T2 * s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1)) := rfl
    _ ≤ (1 / 2 : ℝ) ^ s153α k a m * (e0 ^ (n - t) * (4 : ℝ) ^ t) * (4 * ι) *
        Real.exp (196 * (n * q)) * T2 * (PP * (86 : ℝ) ^ t) := by
        have := pow_nonneg he0p.le (n - 3 * t)
        have := inv_nonneg.2 hι0.le
        have := s062P_nonneg (n := n) (s153S k a m) (z := (2 : ℝ) ^ (a + 1)) (by positivity)
        gcongr
    _ = (PP * (1 - ((t : ℕ) : ℝ) ^ 2 / n) *
          ((1 / 2 : ℝ) ^ s153α k a m * ι * e0 ^ (n - t))) *
        (4 * (344 : ℝ) ^ t * Real.exp (196 * (n * q)) * T2 / (1 - ((t : ℕ) : ℝ) ^ 2 / n)) := by
        rw [show (344 : ℝ) ^ t = (4 : ℝ) ^ t * (86 : ℝ) ^ t by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ psmElow (1 / 2) (s153D n k a m) (s153α k a m) ι *
        (8 * (344 : ℝ) ^ t * Real.exp (196 * (n * q)) * T2) := by
        refine mul_le_mul hE ?_ (by positivity) (le_trans (by positivity) hE)
        rw [div_le_iff₀ hF0]
        have : 0 ≤ 4 * (344 : ℝ) ^ t * Real.exp (196 * (n * q)) * T2 := by positivity
        nlinarith

/-! ## The close term over the first moment -/

/-- `B ≤ 8 e^{-L}`, eventually. -/
lemma s153_B_le : ∀ᶠ n : ℕ in atTop,
    8 * (344 : ℝ) ^ s153t n * Real.exp (196 * (n * (1 / 2 : ℝ) ^ s153k n)) *
      (2 : ℝ) ^ (-((s153a n : ℝ) ^ 2 / 16)) ≤ 8 * Real.exp (-s059L n) := by
  filter_upwards [s153_sizes, s153_facts] with n hs hf
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hm1, hm2, -, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := hf
  set L := s059L n
  have hb := s107_logb_le hL
  have haR : (s153a n : ℝ) = s153k n + 3 := by unfold s153a; push_cast; ring
  have htR : ((s153t n : ℕ) : ℝ) ≤ 6 * L := by
    have : ((s153t n + 1 : ℕ) : ℝ) = (s153t n : ℝ) + 1 := by push_cast; ring
    linarith
  have h344 : (344 : ℝ) ≤ Real.exp 6 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc (344 : ℝ) ≤ 2.7182818283 ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
  have hp1 : (344 : ℝ) ^ s153t n ≤ Real.exp (36 * L) := by
    calc (344 : ℝ) ^ s153t n ≤ Real.exp 6 ^ s153t n := pow_le_pow_left₀ (by norm_num) h344 _
      _ = Real.exp (s153t n * 6) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (36 * L) := Real.exp_le_exp.2 (by nlinarith)
  have hp2 : Real.exp (196 * (n * (1 / 2 : ℝ) ^ s153k n)) ≤ Real.exp (902 * L) := by
    refine Real.exp_le_exp.2 ?_
    have : (n : ℝ) * (1 / 2 : ℝ) ^ s153k n ≤ 46 / 10 * L := hU2
    linarith
  have ha2 : L / 2 ≤ (s153a n : ℝ) := by rw [haR]; linarith
  have hp3 : (2 : ℝ) ^ (-((s153a n : ℝ) ^ 2 / 16)) ≤ Real.exp (-(L ^ 2 / 100)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 := Real.log_two_gt_d9
    have h1 : (L / 2) ^ 2 ≤ (s153a n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) ha2 2
    nlinarith
  have hL0 : 0 < L := by linarith
  calc 8 * (344 : ℝ) ^ s153t n * Real.exp (196 * (n * (1 / 2 : ℝ) ^ s153k n)) *
        (2 : ℝ) ^ (-((s153a n : ℝ) ^ 2 / 16))
      ≤ 8 * Real.exp (36 * L) * Real.exp (902 * L) * Real.exp (-(L ^ 2 / 100)) := by
        gcongr
    _ = 8 * Real.exp (36 * L + 902 * L - L ^ 2 / 100) := by
        rw [mul_assoc 8, ← Real.exp_add, mul_assoc 8, ← Real.exp_add]; ring_nf
    _ ≤ 8 * Real.exp (-L) := by
        gcongr
        nlinarith

lemma s153_div_aux {C R E L B : ℝ} (hE : Real.exp (L / 20) ≤ E) (hC : C ≤ 4)
    (hR : R ≤ E * B) (hB : B ≤ 8 * Real.exp (-L)) :
    (C + R) / E ≤ 4 * Real.exp (-(L / 20)) + 8 * Real.exp (-L) := by
  have hE0 : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hE
  rw [add_div]
  have hR' : R / E ≤ 8 * Real.exp (-L) := by
    rw [div_le_iff₀ hE0]
    calc R ≤ E * B := hR
      _ ≤ E * (8 * Real.exp (-L)) := mul_le_mul_of_nonneg_left hB hE0.le
      _ = _ := by ring
  have hC' : C / E ≤ 4 * Real.exp (-(L / 20)) := by
    rw [div_le_iff₀ hE0, Real.exp_neg]
    have h1 : 1 ≤ (Real.exp (L / 20))⁻¹ * E := by
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]; exact hE
    nlinarith
  exact add_le_add hC' hR'

/-- **`(s153Cl + R) / E_low → 0`.** -/
theorem s153_ClE :
    Tendsto (fun n => (s153Cl n (s153k n) (s153a n) (s153m n) (s153i₀ n) +
      s153R n (s153k n) (s153a n) (s153m n)) /
      psmElow (1 / 2) (s153D n (s153k n) (s153a n) (s153m n))
        (s153α (s153k n) (s153a n) (s153m n)) (s153ι (s153k n) (s153a n) (s153m n))) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * Real.exp (-(s059L n / 20)) + 8 * Real.exp (-s059L n))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(s059L n / 20)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (s059_tendsto_L.atTop_div_const (by norm_num))
    have h2 : Tendsto (fun n : ℕ => -s059L n) atTop atBot :=
      tendsto_neg_atTop_atBot.comp s059_tendsto_L
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul 4).add
      ((Real.tendsto_exp_atBot.comp h2).const_mul 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s153_Cl_le, s153_Elow_ge, s153_facts] with n hC hE hf
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hι1, -⟩ := hf
    have hE0 : 0 < psmElow (1 / 2) (s153D n (s153k n) (s153a n) (s153m n))
        (s153α (s153k n) (s153a n) (s153m n)) (s153ι (s153k n) (s153a n) (s153m n)) :=
      lt_of_lt_of_le (Real.exp_pos _) hE
    exact div_nonneg (add_nonneg hC.1 (s153_R_nonneg _ _ _ _ (by linarith))) hE0.le
  · filter_upwards [s153_Cl_le, s153_Elow_ge, s153_facts, s153_sizes, s153_B_le]
      with n hC hE hf hs hB
    obtain ⟨hn, hL, hk1, ha1, hm1, hka, hkm, ht, h3t, htk, hι1, hι2, -, he0, -⟩ := hf
    obtain ⟨-, -, -, hkL, hkge, hU1, hU2, -, -, -, -, hL7⟩ := hs
    set L := s059L n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have htR : ((s153t n : ℕ) : ℝ) ≤ 6 * L := by
      have : ((s153t n + 1 : ℕ) : ℝ) = (s153t n : ℝ) + 1 := by push_cast; ring
      linarith
    have hF1 : 1 / 2 ≤ 1 - ((s153t n : ℕ) : ℝ) ^ 2 / n := by
      have h0 : (0 : ℝ) ≤ (s153t n : ℕ) := Nat.cast_nonneg _
      have := pow_le_pow_left₀ h0 htR 2
      have : ((s153t n : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; nlinarith
      linarith
    have hQ : ((s153t n : ℕ) : ℝ) * (2 : ℝ) ^ (s153a n + 1) ≤ 42 * n := by
      have e : (2 : ℝ) ^ (s153a n + 1) = 16 / (1 / 2 : ℝ) ^ s153k n := by
        rw [s153a, show s153k n + 3 + 1 = s153k n + 4 by omega, pow_add, one_div_pow,
          div_div_eq_mul_div, div_one]; norm_num; ring
      rw [e]
      have hq0 : (0 : ℝ) < (1 / 2 : ℝ) ^ s153k n := by positivity
      have hU1' : 23 / 10 * L ≤ n * (1 / 2 : ℝ) ^ s153k n := hU1
      rw [mul_div_assoc', div_le_iff₀ hq0]
      have hL0 : 0 < L := by linarith
      nlinarith
    have hR := s153_R_le (k := s153k n) (a := s153a n) (m := s153m n) hn rfl h3t hι1
      (by linarith) hF1 hQ
    exact s153_div_aux hE hC.2 hR hB

/-! ## The ratio and presence -/

open Classical in
/-- The far pairs of the engine. -/
noncomputable def s153Far (n : ℕ) (ω ω' : Fin 5 → Finset (Fin n)) : Prop :=
  (ω 0 ∩ ω' 0).card < s153i₀ n ∧
    (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card

open Classical in
/-- **The non-far pairs.** -/
theorem s153_nonfar (n : ℕ) {k a m : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hkm : k ≤ m)
    (ha : a = s153a n) (h3t : 3 * (k + 2 * a + 2 * m) ≤ n) (htk : k + 2 * a + 2 * m + k ≤ n)
    (hι : 1 / 2 ≤ s153ι k a m) (hι1 : s153ι k a m ≤ 1) (he0 : 49 / 64 ≤ s153E0 k a m)
    (hθ : (2 : ℝ) ^ ((a : ℝ) / 4 + 1) ≤ s079θ n)
    {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s153S k a m)) :
    ∑ ω' ∈ (s062Cfg n (s153S k a m)).filter (fun ω' => ¬ s153Far n ω ω'),
      pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
        pr (1 / 2) (s153Good ω) * (s153Cl n k a m (s153i₀ n) + s153R n k a m) := by
  classical
  set C := s062Cfg n (s153S k a m)
  set f := fun ω' => pr (1 / 2 : ℝ) (fun x => s153Good ω x ∧ s153Good ω' x) with hf
  have hf0 : ∀ ω', 0 ≤ f ω' := fun ω' => pr_nonneg (by norm_num) (by norm_num) _
  set P1 := C.filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < s153i₀ n)
  set P2 := C.filter (fun ω' => 4 * (ω 0 ∩ ω' 0).card ≤ 3 * a ∧
    ¬ (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card)
  have hsub : C.filter (fun ω' => ¬ s153Far n ω ω') ⊆ P1 ∪ P2 := by
    intro ω' h
    obtain ⟨hC, hnf⟩ := mem_filter.1 h
    unfold s153Far at hnf
    by_cases hi : (ω 0 ∩ ω' 0).card < s153i₀ n
    · refine mem_union_right _ (mem_filter.2 ⟨hC, ?_, fun h' => hnf ⟨hi, h'⟩⟩)
      have : (ω 0 ∩ ω' 0).card < 3 * s153a n / 4 + 1 := hi
      rw [← ha] at this; omega
    · exact mem_union_left _ (mem_filter.2 ⟨hC, hi⟩)
  have h1 := s153_close hω hka hkm (by linarith) hι1 he0 htk (s153i₀ n)
  have h2 := s153_alt_sum hk hka hkm h3t (by linarith) hθ hω
  calc ∑ ω' ∈ C.filter (fun ω' => ¬ s153Far n ω ω'), f ω' ≤ ∑ ω' ∈ P1 ∪ P2, f ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _
    _ ≤ ∑ ω' ∈ P1, f ω' + ∑ ω' ∈ P2, f ω' := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ ω' ∈ P1 ∩ P2, f ω' := Finset.sum_nonneg fun _ _ => hf0 _
        linarith
    _ ≤ pr (1 / 2) (s153Good ω) * s153Cl n k a m (s153i₀ n) +
        pr (1 / 2) (s153Good ω) * s153R n k a m := add_le_add h1 h2
    _ = _ := by ring

/-- **The second-moment ratio.** -/
theorem s153_ratio : ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, 0 < ex (1 / 2) (psmW (s153D n (s153k n) (s153a n) (s153m n)))) ∧
    ∀ᶠ n in atTop,
      ex (1 / 2) (fun x => psmW (s153D n (s153k n) (s153a n) (s153m n)) x ^ 2) /
        ex (1 / 2) (psmW (s153D n (s153k n) (s153a n) (s153m n))) ^ 2 ≤ G n := by
  classical
  have hfacts := s153_facts
  have hι : Tendsto (fun n => s153ι (s153k n) (s153a n) (s153m n)) atTop (𝓝 1) := by
    have h1 := (s062_tendsto_L_pow 2 (b := 1) one_pos 400).const_sub 1
    simp only [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [hfacts] with n hf; exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · filter_upwards [hfacts] with n hf; exact hf.2.2.2.2.2.2.2.2.2.2.2.1
  exact psm_ratio_half (fun n => s153D n (s153k n) (s153a n) (s153m n))
    (fun n => s153α (s153k n) (s153a n) (s153m n))
    (fun n => s153ι (s153k n) (s153a n) (s153m n))
    (fun n => s153Cl n (s153k n) (s153a n) (s153m n) (s153i₀ n) +
      s153R n (s153k n) (s153a n) (s153m n)) s153Far (K := 6) (by norm_num)
    (by filter_upwards [hfacts] with n hf
        exact s153_valid hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1)
    (by filter_upwards [hfacts] with n hf
        have he : (s153D n (s153k n) (s153a n) (s153m n)).e0 =
            s153E0 (s153k n) (s153a n) (s153m n) := rfl
        rw [he]; push_cast; linarith [hf.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by filter_upwards with n ω hω
        exact s153_card_A hω)
    (by filter_upwards [hfacts] with n hf; linarith [hf.2.2.2.2.2.2.2.2.2.2.1]) hι
    (by filter_upwards [hfacts] with n hf ω hω
        exact s153_pr_good_ge hω hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1)
    (by filter_upwards [hfacts] with n hf
        have hs : ((∑ b, (s153D n (s153k n) (s153a n) (s153m n)).s b : ℕ) : ℝ) =
            ((s153t n : ℕ) : ℝ) := by
          have : (s153D n (s153k n) (s153a n) (s153m n)).s = s153S (s153k n) (s153a n)
            (s153m n) := rfl
          rw [this, s153_sum_s]; rfl
        rw [hs]
        have h := hf.2.2.2.2.2.2.2.1
        push_cast at h ⊢; linarith)
    (by filter_upwards [hfacts] with n hf r
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
    (by filter_upwards with n ω _ ω' _ hfar
        exact hfar.2)
    (by filter_upwards [s153_Cl_le, hfacts] with n hC hf
        exact add_nonneg hC.1 (s153_R_nonneg _ _ _ _ (by linarith [hf.2.2.2.2.2.2.2.2.2.2.1])))
    (by filter_upwards [hfacts, s153_sizes] with n hf hs ω hω
        obtain ⟨hn, hL, hk1, ha1, hm1, hka, hkm, ht, h3t, htk, hι1, hι2, -, he0, -⟩ := hf
        have hθ : (2 : ℝ) ^ ((s153a n : ℝ) / 4 + 1) ≤ s079θ n := by
          unfold s079θ
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have haR : (s153a n : ℝ) = s153k n + 3 := by unfold s153a; push_cast; ring
          have := hs.2.2.2.1
          rw [haR]; linarith
        exact s153_nonfar n hk1 hka hkm rfl h3t (by unfold s153t at htk; omega) hι1 hι2 he0 hθ hω)
    (by filter_upwards [s153_Elow_ge] with n h
        exact lt_of_lt_of_le (Real.exp_pos _) h)
    s153_ClE

/-- **Theorem 153**: present at `p = 1/2`. -/
theorem s153_present {inv : Fin 5 → Fin 5} {RF : Option (Fin 5) → Option (Fin 5) → Prop}
    (H : S153Hyp inv RF) : Modal.Present (1 / 2) RF := by
  obtain ⟨G, hG1, hpos, hG⟩ := s153_ratio
  refine psm_present_half RF (fun n x => s064Ev (s153t n + 1) x) hG1 hpos hG ?_
    (s153_pr_notEv_tendsto (fun n => s153t n + 1) ?_)
  · filter_upwards [s153_facts] with n hf x ω hω hGx hE
    exact s153_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hω hGx hE
  · filter_upwards [s153_facts] with n hf
    exact hf.2.2.2.2.2.2.2.1

end Modal.Random
