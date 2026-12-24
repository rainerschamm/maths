import Maths.Random.S150First
import Maths.Random.S150Map
import Maths.Random.S149T1Asym

/-!
# S150, part 6: the close term, the event `E_*`, presence

Theorem 150 (monograph Theorem A.51), at `p = 1/2`, with the sizes of `S150First`, `K = 32`
and `i₀ = ⌊7L/16⌋` (`s107i₀`).

* `s150_Cl_le`: `Cl ≤ 2 (18 L)³` eventually (`ρ_m ≤ 1/L` as for Theorem 149, and
  `C(c + 3, 3) ≤ (c + 3)³`);
* `s150_ClE`: `Cl / E_low → 0` (`E_low ≥ e^{L/10}`);
* `s150_notEv_tendsto`: `Pr(¬ E_*) → 0`;
* `s150_ratio`: the second-moment ratio from the engine with inside requirements
  (`psmi_ratio_half`);
* **`s150_present`**: every frame with `S150Hyp σ ℓ inv` is present at `p = 1/2`.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- **`Cl ≤ 2 (18 L)³`**, eventually. -/
theorem s150_Cl_le (σ : Bool) : ∀ᶠ n : ℕ in atTop,
    0 ≤ s150Cl n (s150k n) (s150c n) (s150k n + s150c n + 3 + s150e σ n) (s107i₀ n) ∧
    s150Cl n (s150k n) (s150c n) (s150k n + s150c n + 3 + s150e σ n) (s107i₀ n) ≤
      2 * (18 * s059L n) ^ 3 := by
  filter_upwards [s150_sizes, s150_facts σ] with n hs hf
  obtain ⟨hn, hL, hk1, hkL, -, -, hU2, -, hc2, -, -, -, -, hsmall, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, ht, -⟩ := hf
  set L := s059L n
  set k := s150k n
  set t := s150k n + s150c n + 3 + s150e σ n
  set i₀ := s107i₀ n
  have hi2 : 7 / 16 * L - 1 ≤ (i₀ : ℝ) := by
    have := Nat.lt_floor_add_one (7 / 16 * L); unfold i₀ s107i₀; linarith
  have hq : (32 / 49 : ℝ) ^ i₀ ≤ 2 * (2 : ℝ) ^ (-(L / 5)) := by
    refine (s149t_pow_3249 i₀).trans ?_
    calc (2 : ℝ) ^ (-((i₀ : ℝ) / 2)) ≤ (2 : ℝ) ^ (1 + -(L / 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(L / 5)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(L / 5)) := by positivity
  have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL0 : 0 < L := by linarith
  have hρ : ∀ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      0 ≤ s149tρ' n k t m ∧ s149tρ' n k t m ≤ 1 / L := by
    intro m hm
    have hmi : i₀ ≤ k - m := (mem_filter.1 hm).2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h0 : 0 ≤ s149tρ' n k t m := by unfold s149tρ'; positivity
    refine ⟨h0, ?_⟩
    have hq' : (32 / 49 : ℝ) ^ (k - m) ≤ 2 * (2 : ℝ) ^ (-(L / 5)) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmi).trans hq
    have htU : (t : ℝ) + n * (1 / 2 : ℝ) ^ k ≤ 41 * L := by
      have : ((t : ℕ) : ℝ) ≤ 21 * L := by simpa [t] using ht
      have : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 20 * L := hU2
      linarith
    have hpos : 0 ≤ (t : ℝ) + n * (1 / 2 : ℝ) ^ k := by positivity
    unfold s149tρ'
    have e1 : (k : ℝ) * (64 / 49 * (32 / 49 : ℝ) ^ (k - m) * (t + n * (1 / 2 : ℝ) ^ k)) ≤
        L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (41 * L)) := by
      gcongr
    have e2 : L * (64 / 49 * (2 * (2 : ℝ) ^ (-(L / 5))) * (41 * L)) ≤ 1 / L := by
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
  have hCl0 : 0 ≤ s149tCl n k t i₀ := by unfold s149tCl; linarith
  have hCl2 : s149tCl n k t i₀ ≤ 2 := by unfold s149tCl; linarith
  have hb : (((s150c n + 3).choose 3 : ℕ) : ℝ) ≤ (18 * L) ^ 3 := by
    have h1 : (((s150c n + 3).choose 3 : ℕ) : ℝ) ≤ ((s150c n + 3 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow (s150c n + 3) 3
    have h2 : ((s150c n + 3 : ℕ) : ℝ) ≤ 18 * L := by push_cast; linarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 3)
  have hb0 : (0 : ℝ) ≤ (((s150c n + 3).choose 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold s150Cl
  refine ⟨mul_nonneg hb0 hCl0, ?_⟩
  calc (((s150c n + 3).choose 3 : ℕ) : ℝ) * s149tCl n k t i₀ ≤ (18 * L) ^ 3 * 2 :=
        mul_le_mul hb hCl2 hCl0 (by positivity)
    _ = 2 * (18 * L) ^ 3 := by ring

/-- **`Cl / E_low → 0`.** -/
theorem s150_ClE (σ ℓ : Bool) :
    Tendsto (fun n => s150Cl n (s150k n) (s150c n) (s150k n + s150c n + 3 + s150e σ n)
      (s107i₀ n) /
      psmElow (1 / 2) (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n))
        (s150α ℓ (s150k n) (s150c n) (s150e σ n))
        (1 * s150β σ ℓ (s150k n) (s150c n) (s150e σ n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * 180 ^ 3 *
      ((s059L n / 10) ^ 3 * Real.exp (-(s059L n / 10)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => s059L n / 10) atTop atTop :=
      s059_tendsto_L.atTop_div_const (by norm_num)
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h1).const_mul
      (2 * 180 ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s150_Cl_le σ, s150_Elow_ge σ ℓ] with n hC hE
    exact div_nonneg hC.1 ((Real.exp_pos _).le.trans hE)
  · filter_upwards [s150_Cl_le σ, s150_Elow_ge σ ℓ] with n hC hE
    have hpos := Real.exp_pos (s059L n / 10)
    calc _ ≤ 2 * (18 * s059L n) ^ 3 / Real.exp (s059L n / 10) :=
          div_le_div₀ (hC.1.trans hC.2) hC.2 hpos hE
      _ = 2 * 180 ^ 3 * ((s059L n / 10) ^ 3 * Real.exp (-(s059L n / 10))) := by
          rw [Real.exp_neg]; field_simp; ring

/-- **`Pr(¬ E_*) → 0`.** -/
theorem s150_notEv_tendsto (σ : Bool) : Tendsto (fun n => pr (1 / 2)
    (fun x : Fin n × Fin n → Bool =>
      ¬ s150Ev (s150k n + s150c n + 3 + s150e σ n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 3 * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 3
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [s150_facts σ] with n hf
  obtain ⟨hn, hL, -, -, -, -, -, -, -, ht, hL7⟩ := hf
  set L := s059L n with hLdef
  set m := s150k n + s150c n + 3 + s150e σ n with hmdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hmR : ((m : ℕ) : ℝ) ≤ 21 * L := ht
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmn : m + 4 ≤ n := by
    have : ((m + 4 : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  refine (s150_pr_notEv_le hn hmn).trans ?_
  have hN : (n : ℝ) / 2 ≤ ((n - 4 - m : ℕ) : ℝ) := by
    rw [show n - 4 - m = n - (4 + m) by omega, Nat.cast_sub (by omega)]
    push_cast
    nlinarith
  have hpow : (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m) ≤ Real.exp (-(n / 256)) := by
    calc (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ 7) ^ (n - 4 - m) := by
          refine pow_le_pow_left₀ (by norm_num) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 7); linarith
      _ = Real.exp (-((n - 4 - m : ℕ) * (1 / 2 : ℝ) ^ 7)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / 256)) := by
          refine Real.exp_le_exp.2 ?_
          norm_num
          linarith
  have hnpow : (n : ℝ) ^ (4 + m) ≤ Real.exp (25 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((4 + m : ℕ) : ℝ) ≤ L * (25 * L) := by
      refine mul_le_mul_of_nonneg_left ?_ hL0.le
      push_cast; linarith
    nlinarith
  have hfin : 25 * Real.log 2 * L ^ 2 - n / 256 ≤ -(L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 20 * L ^ 2 ≤ n / 256 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  calc 3 * (n : ℝ) ^ (4 + m) * (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m)
      ≤ 3 * Real.exp (25 * Real.log 2 * L ^ 2) * Real.exp (-(n / 256)) := by
        have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ 7) ^ (n - 4 - m) := pow_nonneg (by norm_num) _
        gcongr
    _ = 3 * Real.exp (25 * Real.log 2 * L ^ 2 - n / 256) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 3 * Real.exp (-(L ^ 2)) := by gcongr

/-- `ε`: `2^{-s}` of the required parts (`S`, `C`, `Q` if `σ`) is at most `32 L / n`. -/
lemma s150_ε (σ ℓ : Bool) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (1 - 1 / 2 : ℝ) ^ (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n)).s
      ((s150D n σ ℓ (s150k n) (s150c n) (s150e σ n)).rq r).1 ≤ 32 * s059L n / n := by
  filter_upwards [s150_facts σ] with n hs r
  obtain ⟨hn, hL, hk1, hc1, he1, he0, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hk' : (1 / 2 : ℝ) ^ s150k n ≤ 32 * L / n :=
    hqk.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  have hc' : (1 / 2 : ℝ) ^ s150c n ≤ 32 * L / n := by
    refine hqc.trans ?_
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  simp only [one_div, inv_pow] at hk' hc'
  cases σ
  · fin_cases r <;> simp [s150D, s150Rq, s150S] <;> assumption
  · have he' : (1 / 2 : ℝ) ^ s150e true n ≤ 32 * L / n :=
      (hqe rfl).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
    simp only [one_div, inv_pow] at he'
    fin_cases r <;> simp [s150D, s150Rq, s150S] <;> assumption

/-- **The second-moment ratio.** -/
theorem s150_ratio (σ ℓ : Bool) : ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 1) ∧
    (∀ᶠ n in atTop,
      0 < ex (1 / 2) (psmW (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n)))) ∧
    ∀ᶠ n in atTop,
      ex (1 / 2) (fun x => psmW (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n)) x ^ 2) /
        ex (1 / 2) (psmW (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n))) ^ 2 ≤ G n := by
  classical
  set D : (n : ℕ) → PatData n 4 4 := fun n =>
    s150D n σ ℓ (s150k n) (s150c n) (s150e σ n) with hD
  set far : (n : ℕ) → (Fin 4 → Finset (Fin n)) → (Fin 4 → Finset (Fin n)) → Prop :=
    fun n ω ω' => (ω 0 ∩ ω' 0).card < s107i₀ n with hfar
  have hfacts := s150_facts σ
  have hβpos : ∀ᶠ n : ℕ in atTop, 0 < s150β σ ℓ (s150k n) (s150c n) (s150e σ n) := by
    filter_upwards [s150_e0_big σ] with n he
    have h1 := s150_β_ge σ ℓ (s150k n) (s150c n) (s150e σ n)
    have h2 : 0 < 7 / 8 * s150E0 σ (s150k n) (s150c n) (s150e σ n) := by linarith
    exact lt_of_lt_of_le (pow_pos h2 _) h1
  exact psmi_ratio_half D
    (fun n => s150α ℓ (s150k n) (s150c n) (s150e σ n)) (fun _ => 1)
    (fun n => s150Cl n (s150k n) (s150c n) (s150k n + s150c n + 3 + s150e σ n) (s107i₀ n))
    (fun n => s150β σ ℓ (s150k n) (s150c n) (s150e σ n)) far (K := 32)
    (by norm_num)
    (by filter_upwards [hfacts] with n hf
        exact s150_valid σ ℓ hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1)
    (by filter_upwards [s150_e0_ge σ] with n h
        have he : (D n).e0 = s150E0 σ (s150k n) (s150c n) (s150e σ n) := rfl
        rw [he]; push_cast; linarith)
    (by filter_upwards with n ω hω
        exact s150_card_A hω)
    (Eventually.of_forall fun _ => one_pos) tendsto_const_nhds
    hβpos
    (by filter_upwards with n ω hω
        have hs : (∑ a, (D n).s a) = s150k n + s150c n + 3 + s150e σ n :=
          s150_sum_s _ _ _
        rw [hs, mul_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact (s150_pr_good hω).symm.le)
    (by filter_upwards [hfacts] with n hf
        have hs : ((∑ a, (D n).s a : ℕ) : ℝ) =
            ((s150k n + s150c n + 3 + s150e σ n : ℕ) : ℝ) := by
          rw [hD]; exact_mod_cast s150_sum_s _ _ _
        rw [hs]
        linarith [hf.2.2.2.2.2.2.2.2.2.1])
    (s150_ε σ ℓ)
    (by filter_upwards [s150_sizes, s150_e0_big σ] with n hs he ω hω ω' hω' hfar'
        obtain ⟨hn, hL, hk1, hkL, -⟩ := hs
        have hi1 : (s107i₀ n : ℝ) ≤ 7 / 16 * s059L n := Nat.floor_le (by linarith)
        exact s150_far hω hω' (by linarith) hfar' (by linarith))
    (by filter_upwards [s150_Cl_le σ] with n h; exact h.1)
    (by filter_upwards [s150_e0_big σ, hfacts] with n he hf ω hω
        have hfilt : (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω') =
            (s062Cfg n (s150S (s150k n) (s150c n) (s150e σ n))).filter
              (fun ω' => ¬ (ω 0 ∩ ω' 0).card < s107i₀ n) := rfl
        rw [hfilt]
        exact s150_close hω (by linarith) hf.2.2.2.2.2.1 (s107i₀ n))
    (by filter_upwards [s150_Elow_ge σ ℓ] with n h
        exact lt_of_lt_of_le (Real.exp_pos _) h)
    (s150_ClE σ ℓ)

/-- **Theorem 150**: present at `p = 1/2`. -/
theorem s150_present {σ ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S150Hyp σ ℓ inv RF) :
    Modal.Present (1 / 2) RF := by
  obtain ⟨G, hG1, hpos, hG⟩ := s150_ratio σ ℓ
  refine psm_present_half RF
    (fun n x => s150Ev (s150k n + s150c n + 3 + s150e σ n) x) hG1 hpos hG ?_
    (s150_notEv_tendsto σ)
  filter_upwards [s150_facts σ] with n hf x ω hω hGx hE
  exact s150_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 le_rfl hω hGx hE

end Modal.Random
