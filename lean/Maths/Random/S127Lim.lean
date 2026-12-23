import Maths.Random.S127Close

/-!
# S127, part 4: the assembly

The sizes, `ι`, `ε`, the first moment and the constant of the close pairs are those of
Theorem 126 (`S126Est`, `S126Lim`): the first moment depends on the data only through the sizes
and the requirement, which are the same. `s127_present`: class 16117239 is present at `p = 1/2`,
by `s123_present_half` as for Theorem 126.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The data at size `n`. -/
noncomputable def s127Dn (n : ℕ) : S062Data n 3 1 := s127D n (s126k n) (s126k n) (s126y n)

lemma s127_e0 (n k c y : ℕ) :
    s062e0 (1 - 1 / 2) (s127D n k c y).s (s127D n k c y).rq = 1 - (1 - 1 / 2 : ℝ) ^ k :=
  s126_e0 n k c y

lemma s127_t (n k c y : ℕ) : ∑ a, (s127D n k c y).s a = k + c + y := s126_t n k c y

lemma s127_Elow_eq {n : ℕ} :
    s062Elow (1 / 2) (s127Dn n) (s126αn n) (s126ιn n) = s126Elow n := rfl

lemma s127_ClE : Tendsto (fun n => s126Cl n / s062Elow (1 / 2) (s127Dn n) (s126αn n)
    (s126ιn n)) atTop (𝓝 0) := s126_ClE

/-- The bound of the close pairs at a fixed `n`. -/
lemma s127_close_le {n : ℕ} (hs1 : 1 ≤ s126k n) (hs2 : 1 ≤ s126y n) (hyk : s126y n ≤ s126k n)
    (hN : s126k n + s126k n + s126y n + (s126k n + s126y n) ≤ n)
    (hι : 0 < s126ιn n) (hε1 : s126eps n (s126k n) (s126k n) (s126y n) ≤ 1)
    (hC : s062Close (1 / 2) n (s126k n) (s126k n + s126k n + s126y n) (s062i15831 n) 1 ≤ 2)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s127Dn n).s) :
    ∑ ω' ∈ (s062Cfg n (s127Dn n).s).filter
        (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ s062i15831 n),
      pr (1 / 2) (fun x => (s127Dn n).Good ω x ∧ (s127Dn n).Good ω' x) ≤
      pr (1 / 2) ((s127Dn n).Good ω) * s126Cl n := by
  set k := s126k n
  set y := s126y n
  set t := k + k + y
  have h := s127_close_sum (k := k) (c := k) (y := y) (i₂ := s062i15831 n) hω
  have hG := s127_pr_G_ge hyk hyk hω
  have hP := s126_pr_P_ge (k := k) (c := k) (y := y) hs1 hs2 (by omega) (s127_cfg126 hω)
  have hgood : pr (1 / 2) ((s127Dn n).Good ω) =
      pr (1 / 2) (s127G ω) * pr (1 / 2) (s126P ω) := s127_pr_good hω
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hG
  set a := (1 / 2 : ℝ) ^ (k ^ 2 + k * k + y * (k + y))
  set e := 1 - (1 / 2 : ℝ) ^ k
  set B := ((k + k + y + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k
  have hB : B = s126B n := rfl
  have he0 : 0 < e := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
        _ = 1 / 2 := by norm_num
    show 0 < 1 - (1 / 2 : ℝ) ^ k; linarith
  have hB0 : 0 ≤ B := by positivity
  have hsplit : e ^ (n - t) = e ^ (n - t - (k + y)) * e ^ (k + y) := by
    rw [← pow_add]; congr 1; omega
  have hlow : a * e ^ (n - t - (k + y)) * (2 * B ^ y) ≤
      pr (1 / 2) ((s127Dn n).Good ω) * s126Cl n := by
    have hι' : s126ιn n = (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y) := by
      show (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y) = _
      norm_num
    have hpr : a * s126ιn n * e ^ (n - t) ≤ pr (1 / 2) ((s127Dn n).Good ω) := by
      rw [hgood, hι']
      have h1 : 0 ≤ 1 - s126eps n k k y := by linarith
      have h2 : 0 ≤ a * (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * e ^ (n - t) := by
        have : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have : 0 ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
        positivity
      calc a * ((1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y)) * e ^ (n - t)
          = (a * (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * e ^ (n - t)) * (1 - s126eps n k k y) := by
            ring
        _ ≤ pr (1 / 2) (s127G ω) * pr (1 / 2) (s126P ω) :=
            mul_le_mul hG hP h1 (pr_nonneg (by norm_num) (by norm_num) _)
    have hCl : s126Cl n = 2 * B ^ y / (s126ιn n * e ^ (k + y)) := rfl
    have hden : 0 < s126ιn n * e ^ (k + y) := by positivity
    have hCl0 : 0 ≤ s126Cl n := by rw [hCl]; positivity
    calc a * e ^ (n - t - (k + y)) * (2 * B ^ y)
        = (a * s126ιn n * e ^ (n - t)) * s126Cl n := by
          rw [hCl, hsplit]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpr hCl0
  refine le_trans h (le_trans ?_ hlow)
  have : 0 ≤ a * e ^ (n - t - (k + y)) := by positivity
  calc a * e ^ (n - t - (k + y)) *
        s062Close (1 / 2) n k t (s062i15831 n) 1 * B ^ y
      ≤ a * e ^ (n - t - (k + y)) * 2 * B ^ y := by gcongr
    _ = _ := by ring

/-- **Class 16117239 is present at `p = 1/2`.** -/
theorem s127_present : Modal.Present (1 / 2) (s017codeFrame 5 16117239) := by
  have hz := s062_ev_small 2 (b := 3 / 5) (by norm_num) (2 * 4 ^ 2) (c := 1 / 4) (by norm_num)
  have hz' := s062_ev_small 1 (b := 1 / 5) (by norm_num) (2 * 4) (c := 1 / 4) (by norm_num)
  have hε0 := s126_tendsto_bound.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine s123_present_half (s017codeFrame 5 16117239) s127Dn (c := 4 / 5) (by norm_num)
    (by norm_num) (fun _ _ => True) s126αn s126ιn s126Cl
    (fun n ω ω' => (ω 0 ∩ ω' 0).card ≤ s062i15831 n) (K := 4) (by norm_num)
    (Eventually.of_forall fun n => s127_valid _ _ _) ?_ ?_ s126_ι_tendsto ?_ ?_ ?_ ?_ ?_ ?_
    ?_ s127_ClE ?_ ?_
  · exact Eventually.of_forall fun n ω hω => s127_card_A hω
  · filter_upwards [s126_ι_half] with n h; linarith
  · -- `hπ`
    filter_upwards [s126_sizes, s126_eps_ev, hε0] with n hs he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, -, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n < n := by
      have : ((s126k n + s126k n + s126y n : ℕ) : ℝ) < n := by
        push_cast; linarith
      exact_mod_cast this
    have hG := s127_pr_G_ge hyk hyk hω
    have hP := s126_pr_P_ge (k := s126k n) (c := s126k n) (y := s126y n) k1 y1 hN (s127_cfg126 hω)
    show (1 - 1 / 2 : ℝ) ^ s126αn n * s126ιn n *
      s062e0 (1 - 1 / 2) (s127Dn n).s (s127Dn n).rq ^ (n - ∑ a, (s127Dn n).s a) ≤
      pr (1 / 2) ((s127Dn n).Good ω)
    rw [s127Dn, s127_e0, s127_t,
      show pr (1 / 2) ((s127D n (s126k n) (s126k n) (s126y n)).Good ω) = _ from s127_pr_good hω]
    unfold s126αn s126α s126ιn s126ι
    have h1 : 0 ≤ 1 - s126eps n (s126k n) (s126k n) (s126y n) := by linarith
    have hy : (1 - 1 / 2 : ℝ) ^ s126y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk : (1 - 1 / 2 : ℝ) ^ s126k n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126y n := by linarith
    have h3 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126k n := by linarith
    calc (1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n + s126y n * (s126k n + s126y n)) *
          ((1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n))) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))
        = ((1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n +
            s126y n * (s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n)) := by ring
      _ ≤ pr (1 / 2) (s127G ω) * pr (1 / 2) (s126P ω) :=
          mul_le_mul hG hP h1 (pr_nonneg (by norm_num) (by norm_num) _)
  · -- `ht`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, k2, -, -, -, -, -, -, -, -, -, -, -, -, hyL⟩ := hs
    rw [s127Dn, s127_t]; push_cast; linarith
  · -- `hε`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, -, -, -, k5, -, -, -, -, -, -, -, hn, -, -⟩ := hs
    intro r
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (s127Dn n).s ((s127Dn n).rq r).1 = s126k n := by
      fin_cases r; rfl
    rw [this, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    linarith
  · -- `hΛ`
    have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
      s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
    filter_upwards [s126_sizes, h1] with n hs hl
    obtain ⟨-, -, -, -, -, -, y3, -, -, hL, -, -, -, -, -⟩ := hs
    intro ω hω ω' hω' hi
    have hL0 : 0 < s059L n := by linarith
    rw [div_le_iff₀ hL0] at hl
    have hΛ := s127_Lam hω hω'
    have hi' : ((s062i15831 n : ℕ) : ℝ) < 3 / 5 * s059L n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hexp : ((ω 0 ∩ ω' 0).card + 2 * s126y n : ℝ) ≤ 4 / 5 * (s059L n + 1) := by
      have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i15831 n := by exact_mod_cast hi
      have : (s126y n : ℝ) ≤ 3 * Real.log (s059L n) + 1 := y3
      linarith
    unfold s123θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hΛR : ((s127A ω ∩ s127A ω').card : ℝ) ≤
        (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := by
      exact_mod_cast hΛ
    calc (((s127Dn n).A ω ∩ (s127Dn n).A ω').card : ℝ)
        ≤ (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := hΛR
      _ ≤ 4 / 5 * (s059L n + 1) * (s062U ω ∩ s062U ω').card :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
  · filter_upwards [s126_Cl_le] with n h; exact h.1
  · -- `hclose`
    filter_upwards [s126_sizes, hz, hz', s126_ι_half, s126_eps_ev, hε0] with n hs hz hz' hι he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, hn, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n + (s126k n + s126y n) ≤ n := by
      have : ((s126k n + s126k n + s126y n + (s126k n + s126y n) : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
    have hC : s062Close (1 / 2) n (s126k n) (s126k n + s126k n + s126y n) (s062i15831 n) 1 ≤ 2 :=
      s062_close_le_two hn (K := 4) (by norm_num) (by norm_num) (by linarith)
        (by push_cast; linarith) (Nat.le_ceil _) (by linarith)
    exact s127_close_le k1 y1 hyk hN (by linarith) (by linarith) hC hω
  · filter_upwards [s126_Elow_exp] with n h
    exact (Real.exp_pos _).trans_le (h.trans_eq s127_Elow_eq.symm)
  · -- `hmap`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨k1, -, -, -, -, y1, -, -, -, -, -, -, -, -, -⟩ := hs
    intro x ω hω hG _
    exact s127_map k1 k1 y1 hω hG
  · simp only [not_true_eq_false]; simp [pr]

end Modal.Random
