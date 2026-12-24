import Maths.Random.S149T1First
import Maths.Random.S149T1Map
import Maths.Random.S062E15831

/-!
# S149, `t = 1`, part 6: the close term, the event of Lemma 38, presence

Theorem 149 (monograph Theorem A.27), the case `t = 1`, at `p = 1/2`, with the sizes of
`S149T1First` and `i₀ = ⌊7L/16⌋` (`s107i₀`).

* `s149t_Cl_le`: `Cl ≤ 2` eventually (`ρ_m ≤ 21 L² 2^{-L/5} ≤ 1/L`, as `32/49 ≤ 2^{-1/2}`);
* `s149t_ClE`: `Cl / E_low → 0`;
* `s149t_notE_tendsto`: `Pr(¬ s059E15831 3 (k + c + 3 + e)) → 0`;
* `s149t_ratio`: the second-moment ratio from the engine with inside requirements
  (`psmi_ratio_half`);
* **`s149t_present`**: every frame with `S149T1Hyp η ℓ inv` is present at `p = 1/2`.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `(32/49)^j ≤ 2^{-j/2}`. -/
lemma s149t_pow_3249 (j : ℕ) : (32 / 49 : ℝ) ^ j ≤ (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
  have hs : Real.sqrt 2 < 1.4142136 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h1 : (32 / 49 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) hs0]
    linarith
  calc (32 / 49 : ℝ) ^ j ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j :=
        pow_le_pow_left₀ (by norm_num) h1 j
    _ = (2 : ℝ) ^ (-((j : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

/-- **`Cl ≤ 2`**, eventually. -/
theorem s149t_Cl_le : ∀ᶠ n : ℕ in atTop,
    0 ≤ s149tCl n (s149tk n) (s149tk n + s107c n + 3 + s107e n) (s107i₀ n) ∧
    s149tCl n (s149tk n) (s149tk n + s107c n + 3 + s107e n) (s107i₀ n) ≤ 2 := by
  filter_upwards [s149t_sizes, s149t_facts] with n hs hf
  obtain ⟨hn, hL, hk1, hkL, -, -, hU2, -, -, -, -, -, -, hsmall, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, ht, -⟩ := hf
  set L := s059L n
  set k := s149tk n
  set t := s149tk n + s107c n + 3 + s107e n
  set i₀ := s107i₀ n
  have hi2 : 7 / 16 * L - 1 ≤ (i₀ : ℝ) := by
    have := Nat.lt_floor_add_one (7 / 16 * L); unfold i₀ s107i₀; linarith
  -- `(32/49)^{i₀} ≤ 2 ⋅ 2^{-L/5}`
  have hq : (32 / 49 : ℝ) ^ i₀ ≤ 2 * (2 : ℝ) ^ (-(L / 5)) := by
    refine (s149t_pow_3249 i₀).trans ?_
    calc (2 : ℝ) ^ (-((i₀ : ℝ) / 2)) ≤ (2 : ℝ) ^ (1 + -(L / 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(L / 5)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(L / 5)) := by positivity
  have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL0 : 0 < L := by linarith
  -- each `ρ_m ≤ 1/L`
  have hρ : ∀ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      0 ≤ s149tρ' n k t m ∧ s149tρ' n k t m ≤ 1 / L := by
    intro m hm
    have hmi : i₀ ≤ k - m := (mem_filter.1 hm).2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h0 : 0 ≤ s149tρ' n k t m := by unfold s149tρ'; positivity
    refine ⟨h0, ?_⟩
    have hq' : (32 / 49 : ℝ) ^ (k - m) ≤ 2 * (2 : ℝ) ^ (-(L / 5)) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmi).trans hq
    have htU : (t : ℝ) + n * (1 / 2 : ℝ) ^ k ≤ 8 * L := by
      have : ((t : ℕ) : ℝ) ≤ 4 * L := by simpa [t] using ht
      linarith
    have hpos : 0 ≤ (t : ℝ) + n * (1 / 2 : ℝ) ^ k := by positivity
    unfold s149tρ'
    have e1 : (k : ℝ) * (64 / 49 * (32 / 49 : ℝ) ^ (k - m) * (t + n * (1 / 2 : ℝ) ^ k)) ≤
        L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (8 * L)) := by
      gcongr
    have e2 : L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (8 * L)) ≤ 1 / L := by
      rw [le_div_iff₀ hL0]
      have : L ^ 3 * (2 : ℝ) ^ (-(L / 5)) ≤ L ^ 7 * (2 : ℝ) ^ (-(L / 5)) :=
        mul_le_mul_of_nonneg_right hL3 hr0
      nlinarith
    linarith
  have hsum : ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s149tρ' n k t m ^ m ≤ 1 := by
    have h1 : ∀ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s149tρ' n k t m ^ m ≤ 1 / L := by
      intro m hm
      obtain ⟨h0, h1⟩ := hρ m hm
      have hm1 : 1 ≤ m := (mem_Icc.1 (mem_filter.1 hm).1).1
      have h1L : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
      calc s149tρ' n k t m ^ m ≤ s149tρ' n k t m ^ 1 :=
            pow_le_pow_of_le_one h0 (h1.trans h1L) hm1
        _ ≤ 1 / L := by rw [pow_one]; exact h1
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have hc : (((Icc 1 k).filter (fun m => i₀ ≤ k - m)).card : ℝ) ≤ k := by
      have := card_filter_le (Icc 1 k) (fun m => i₀ ≤ k - m)
      have h2 : (Icc 1 k).card = k := by simp
      exact_mod_cast h2 ▸ this
    calc (((Icc 1 k).filter (fun m => i₀ ≤ k - m)).card : ℝ) * (1 / L) ≤ L * (1 / L) :=
          mul_le_mul_of_nonneg_right (hc.trans hkL) (by positivity)
      _ = 1 := by field_simp
  have hs0 : 0 ≤ ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s149tρ' n k t m ^ m :=
    sum_nonneg fun m hm => pow_nonneg (hρ m hm).1 m
  unfold s149tCl
  constructor <;> linarith

/-- **`Cl / E_low → 0`.** -/
theorem s149t_ClE (η ℓ : Bool) :
    Tendsto (fun n => s149tCl n (s149tk n) (s149tk n + s107c n + 3 + s107e n) (s107i₀ n) /
      psmElow (1 / 2) (s149tD n η ℓ (s149tk n) (s107c n) (s107e n))
        (s149tα ℓ (s149tk n) (s107c n) (s107e n))
        (1 * s149tβ η ℓ (s149tk n) (s107c n) (s107e n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(s059L n / 10))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(s059L n / 10)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (s059_tendsto_L.atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s149t_Cl_le, s149t_Elow_ge η ℓ] with n hC hE
    exact div_nonneg hC.1 ((Real.exp_pos _).le.trans hE)
  · filter_upwards [s149t_Cl_le, s149t_Elow_ge η ℓ] with n hC hE
    have hpos := Real.exp_pos (s059L n / 10)
    calc _ ≤ 2 / Real.exp (s059L n / 10) := div_le_div₀ (by norm_num) hC.2 hpos hE
      _ = 2 * Real.exp (-(s059L n / 10)) := by rw [Real.exp_neg]; ring

/-- **`Pr(¬ s059E15831 3 (k + c + 3 + e)) → 0`.** -/
theorem s149t_notE_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s059E15831 3 (s149tk n + s107c n + 3 + s107e n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [s149t_facts] with n hf
  obtain ⟨hn, hL, -, -, -, -, -, -, ht, hL7⟩ := hf
  set L := s059L n with hLdef
  set m := s149tk n + s107c n + 3 + s107e n with hmdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hmR : ((m : ℕ) : ℝ) ≤ 4 * L := ht
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL4 : L ^ 4 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmn : m + 3 + 1 ≤ n := by
    have : ((m + 3 + 1 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  refine (s062_pr_notE_le (y := 3) (by norm_num) hmn).trans ?_
  have hN : (n : ℝ) / 2 ≤ ((n - 3 - 1 - m : ℕ) : ℝ) := by
    have : 3 + 1 + m ≤ n := by omega
    rw [show n - 3 - 1 - m = n - (3 + 1 + m) by omega, Nat.cast_sub this]
    push_cast
    nlinarith
  have hpow : (1 - (1 / 2 : ℝ) ^ (3 + 1)) ^ (n - 3 - 1 - m) ≤ Real.exp (-(n / 32)) := by
    calc (1 - (1 / 2 : ℝ) ^ (3 + 1)) ^ (n - 3 - 1 - m)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (3 + 1)) ^ (n - 3 - 1 - m) := by
          refine pow_le_pow_left₀ (by norm_num) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (3 + 1)); linarith
      _ = Real.exp (-((n - 3 - 1 - m : ℕ) * (1 / 2 : ℝ) ^ (3 + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / 32)) := by
          refine Real.exp_le_exp.2 ?_
          norm_num
          linarith
  have hnpow : (n : ℝ) ^ (3 + 1 + m) ≤ Real.exp (5 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((3 + 1 + m : ℕ) : ℝ) ≤ L * (5 * L) := by
      refine mul_le_mul_of_nonneg_left ?_ hL0.le
      push_cast; linarith
    nlinarith
  have hfin : 5 * Real.log 2 * L ^ 2 - n / 32 ≤ -(L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 5 * L ^ 2 ≤ n / 32 := by
      have h2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  calc 2 * (n : ℝ) ^ (3 + 1 + m) * (1 - (1 / 2 : ℝ) ^ (3 + 1)) ^ (n - 3 - 1 - m)
      ≤ 2 * Real.exp (5 * Real.log 2 * L ^ 2) * Real.exp (-(n / 32)) := by
        have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (3 + 1)) ^ (n - 3 - 1 - m) :=
          pow_nonneg (by norm_num) _
        gcongr
    _ = 2 * Real.exp (5 * Real.log 2 * L ^ 2 - n / 32) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-(L ^ 2)) := by gcongr

/-- `ε`: `2^{-s}` of the required parts (`S`, `C`, `Q`, `S`) is at most `8 L / n`. -/
lemma s149t_ε (η ℓ : Bool) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (1 - 1 / 2 : ℝ) ^ (s149tD n η ℓ (s149tk n) (s107c n) (s107e n)).s
      ((s149tD n η ℓ (s149tk n) (s107c n) (s107e n)).rq r).1 ≤ 8 * s059L n / n := by
  filter_upwards [s149t_facts] with n hs r
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hk' : (1 / 2 : ℝ) ^ s149tk n ≤ 8 * L / n :=
    hqk.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  have hc' : (1 / 2 : ℝ) ^ s107c n ≤ 8 * L / n := by
    refine hqc.trans ?_
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have he' : (1 / 2 : ℝ) ^ s107e n ≤ 8 * L / n :=
    hqe.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  simp only [one_div, inv_pow] at hk' hc' he'
  fin_cases r <;> simp [s149tD, s149tRq, s149tS] <;> assumption

/-- **The second-moment ratio.** -/
theorem s149t_ratio (η ℓ : Bool) : ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, 0 < ex (1 / 2) (psmW (s149tD n η ℓ (s149tk n) (s107c n) (s107e n)))) ∧
    ∀ᶠ n in atTop,
      ex (1 / 2) (fun x => psmW (s149tD n η ℓ (s149tk n) (s107c n) (s107e n)) x ^ 2) /
        ex (1 / 2) (psmW (s149tD n η ℓ (s149tk n) (s107c n) (s107e n))) ^ 2 ≤ G n := by
  classical
  set D : (n : ℕ) → PatData n 4 4 := fun n =>
    s149tD n η ℓ (s149tk n) (s107c n) (s107e n) with hD
  set far : (n : ℕ) → (Fin 4 → Finset (Fin n)) → (Fin 4 → Finset (Fin n)) → Prop :=
    fun n ω ω' => (ω 0 ∩ ω' 0).card < s107i₀ n with hfar
  have hfacts := s149t_facts
  have hβpos : ∀ᶠ n : ℕ in atTop, 0 < s149tβ η ℓ (s149tk n) (s107c n) (s107e n) := by
    filter_upwards [s149t_e0_big] with n he
    have h1 := s149t_β_ge η ℓ (s149tk n) (s107c n) (s107e n)
    have h2 : 0 < 7 / 8 * s149tE0 (s149tk n) (s107c n) (s107e n) := by linarith
    exact lt_of_lt_of_le (pow_pos h2 _) h1
  exact psmi_ratio_half D
    (fun n => s149tα ℓ (s149tk n) (s107c n) (s107e n)) (fun _ => 1)
    (fun n => s149tCl n (s149tk n) (s149tk n + s107c n + 3 + s107e n) (s107i₀ n))
    (fun n => s149tβ η ℓ (s149tk n) (s107c n) (s107e n)) far (K := 8)
    (by norm_num)
    (by filter_upwards [hfacts] with n hf
        exact s149t_valid η ℓ hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1)
    (by filter_upwards [s149t_e0_ge] with n h
        have he : (D n).e0 = s149tE0 (s149tk n) (s107c n) (s107e n) := rfl
        rw [he]; push_cast; linarith)
    (by filter_upwards with n ω hω
        exact s149t_card_A hω)
    (Eventually.of_forall fun _ => one_pos) tendsto_const_nhds
    hβpos
    (by filter_upwards with n ω hω
        have hs : (∑ a, (D n).s a) = s149tk n + s107c n + 3 + s107e n :=
          s149t_sum_s _ _ _
        rw [hs, mul_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact (s149t_pr_good hω).symm.le)
    (by filter_upwards [hfacts] with n hf
        have hs : ((∑ a, (D n).s a : ℕ) : ℝ) = ((s149tk n + s107c n + 3 + s107e n : ℕ) : ℝ) := by
          rw [hD]; exact_mod_cast s149t_sum_s _ _ _
        rw [hs]
        linarith [hf.2.2.2.2.2.2.2.2.1])
    (s149t_ε η ℓ)
    (by filter_upwards [s149t_sizes, s149t_e0_big] with n hs he ω hω ω' hω' hfar'
        obtain ⟨hn, hL, hk1, hkL, -⟩ := hs
        have hi1 : (s107i₀ n : ℝ) ≤ 7 / 16 * s059L n := Nat.floor_le (by linarith)
        exact s149t_far hω hω' (by linarith) hfar' (by linarith))
    (by filter_upwards [s149t_Cl_le] with n h; exact h.1)
    (by filter_upwards [s149t_e0_big] with n he ω hω
        have hfilt : (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω') =
            (s062Cfg n (s149tS (s149tk n) (s107c n) (s107e n))).filter
              (fun ω' => ¬ (ω 0 ∩ ω' 0).card < s107i₀ n) := rfl
        rw [hfilt]
        exact s149t_close hω (by linarith) (s107i₀ n))
    (by filter_upwards [s149t_Elow_ge η ℓ] with n h
        exact lt_of_lt_of_le (Real.exp_pos _) h)
    (s149t_ClE η ℓ)

/-- **Theorem 149, the case `t = 1`**: present at `p = 1/2`. -/
theorem s149t_present {η ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149T1Hyp η ℓ inv RF) :
    Modal.Present (1 / 2) RF := by
  obtain ⟨G, hG1, hpos, hG⟩ := s149t_ratio η ℓ
  refine psm_present_half RF
    (fun n x => s059E15831 3 (s149tk n + s107c n + 3 + s107e n) x) hG1 hpos hG ?_
    s149t_notE_tendsto
  filter_upwards [s149t_facts] with n hf x ω hω hGx hE
  exact s149t_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 le_rfl hω hGx hE

end Modal.Random
