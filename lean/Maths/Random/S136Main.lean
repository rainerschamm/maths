import Maths.Random.S136Gen

/-!
# S136, part 3: presence of class 20971231

`s136_present`: the frame `s017codeFrame 5 20971231` is present at `p = 1/2`.

The second moment is `s123_present_half` with `c = 4/5`, `θ = 2^{(4/5)(L+1)}`: by the lemma of
Theorem 136 (`s136_lemma136`, with `M = k ≤ L`), `|A ∩ A'| ≤ ⅘ k |U ∩ U'|` for **every** pair, so
every pair is far (`far = True`) and the close sum is empty (`Cl = 0`), as in the book. The sizes
are `k = ⌊L⌋` for all five sets (the book: the smallest `k` with `n 2^{-k} ≤ L`); with them
`2^{-k} ≤ 2/n`, so the requirements cost only a constant factor and `ι = (1 - 2/n)^{25k} → 1`.
The partition is `s136_map` on the event `s064Ev (5k + 1)` (every pair `(w, v)` has more than
`5k` points `z` with `w → z → v`, in particular every point has more than `5k` successors), whose
failure probability tends to `0` (`s136_notEv_tendsto`, `s064_notEv_tendsto` with `6L` for `4L`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- The size of each set: `k = ⌊L⌋`. -/
noncomputable def s136k (n : ℕ) : ℕ := ⌊s059L n⌋₊

/-- The parameter of `Ev`: `5k + 1`. -/
noncomputable def s136M (n : ℕ) : ℕ := 5 * s136k n + 1

/-- `ι = (1 - 2/n)^{25k}`. -/
noncomputable def s136ι (n : ℕ) : ℝ := (1 - 2 / n) ^ (5 * ∑ a, s136s (s136k n) a)

lemma s136_sum (k : ℕ) : ∑ a, s136s k a = 5 * k := by
  simp [s136s]

/-- The sizes. -/
lemma s136_sizes : ∀ᶠ n : ℕ in atTop, 8 ≤ s059L n ∧ 1 ≤ n ∧ 1000 * s059L n ^ 2 ≤ n ∧
    1 ≤ s136k n ∧ (s136k n : ℝ) ≤ s059L n ∧ s059L n - 1 ≤ s136k n ∧
    (1 - 1 / 2 : ℝ) ^ s136k n ≤ 2 / n := by
  filter_upwards [s062_ev_small 2 (b := 1) one_pos 1000 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 8, eventually_ge_atTop 1] with n h hL hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h1000 : 1000 * s059L n ^ 2 ≤ n := by
    rw [one_mul, ← hinv] at h
    have := mul_le_mul_of_nonneg_right h hn0.le
    rwa [mul_assoc, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one, one_mul] at this
  have hkL : (s136k n : ℝ) ≤ s059L n := Nat.floor_le (by linarith)
  have hkL' : s059L n - 1 ≤ s136k n := by
    have := Nat.lt_floor_add_one (s059L n); unfold s136k; linarith
  refine ⟨hL, hn, h1000, ?_, hkL, hkL', ?_⟩
  · have : (1 : ℝ) ≤ s136k n := by linarith
    exact_mod_cast this
  · refine (s062_half_pow_le hkL').trans (le_of_eq ?_)
    rw [show -(s059L n - 1) = -s059L n + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one,
      ← hinv]
    field_simp

/-- **`ι → 1`.** -/
lemma s136_ι_tendsto : Tendsto s136ι atTop (𝓝 1) := by
  have h1 := s062_tendsto_L_pow 1 (b := 1) one_pos 50
  have hlim : Tendsto (fun n : ℕ => 1 - 50 * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n)))) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, hn, hnL, -, hkL, -, -⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hA := Modal.S045.one_sub_pow_ge hx (5 * ∑ a, s136s (s136k n) a)
    unfold s136ι
    refine le_trans ?_ hA
    rw [s136_sum, one_mul, pow_one, ← s062_inv_n hn]
    push_cast
    have : (5 * (5 * (s136k n : ℝ))) * (2 / n) ≤ 50 * (s059L n * (n : ℝ)⁻¹) := by
      rw [div_eq_mul_inv]; nlinarith [inv_pos.2 hn0]
    linarith
  · filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, hn, hnL, -⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hx0 : 0 ≤ 2 / (n : ℝ) := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)

/-- `2 n² n^M (3/4)^{n-2-M} → 0` when `M ≤ 6 log₂ n` (`s064_notEv_tendsto` with `6L`). -/
theorem s136_notEv_tendsto (M : ℕ → ℕ) (hM : ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ 6 * s059L n) :
    Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-((n : ℝ) / 8))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -((n : ℝ) / 8)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  have e1 := s062_ev_small 2 (b := 1) one_pos 64 (c := 1 / 2) (by norm_num)
  filter_upwards [hM, e1, s059_tendsto_L.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with n hMn h1 hL hn
  set L := s059L n with hL'
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h64 : 64 * L ^ 2 ≤ (n : ℝ) / 2 := by
    have hinv : (2 : ℝ) ^ (-L) = (n : ℝ)⁻¹ := by rw [hL']; exact (s062_inv_n hn).symm
    simp only [one_mul] at h1
    rw [hinv] at h1
    have : 64 * (L ^ 2 * (n : ℝ)⁻¹) * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right h1 hn0.le
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one] at this
    linarith
  have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ M n ≤ Real.exp ((M n + 2) * L) := by
    rw [← pow_add, hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (0 : ℝ) ≤ L * ((2 + M n : ℕ) : ℝ) := by positivity
    have h' := mul_le_mul_of_nonneg_right hl2 this
    push_cast at h' ⊢
    linarith
  have h34 : (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
    have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    calc (3 / 4 : ℝ) ^ (n - 2 - M n) ≤ Real.exp (-(1 / 4)) ^ (n - 2 - M n) :=
          pow_le_pow_left₀ (by norm_num) this _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hj : (n : ℝ) - 2 - M n ≤ ((n - 2 - M n : ℕ) : ℝ) := by
    have : ((n - 2 - M n : ℕ) : ℝ) ≥ (n : ℝ) - 2 - M n := by
      rcases le_or_gt (2 + M n) n with h | h
      · rw [show n - 2 - M n = n - (2 + M n) by omega, Nat.cast_sub h]; push_cast; linarith
      · have : ((2 + M n : ℕ) : ℝ) > n := by exact_mod_cast h
        push_cast at this
        have : (0 : ℝ) ≤ ((n - 2 - M n : ℕ) : ℝ) := by positivity
        linarith
    linarith
  have hM0 : (0 : ℝ) ≤ M n := by positivity
  have hkey : (M n + 2) * L - ((n - 2 - M n : ℕ) : ℝ) / 4 ≤ -((n : ℝ) / 8) := by
    have hML : (M n : ℝ) * L ≤ 6 * L * L := mul_le_mul_of_nonneg_right hMn (by linarith)
    nlinarith
  calc 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ M n * (3 / 4 : ℝ) ^ (n - 2 - M n))
      = 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ M n) * (3 / 4 : ℝ) ^ (n - 2 - M n) := by ring
    _ ≤ 2 * Real.exp ((M n + 2) * L) * Real.exp (-(((n - 2 - M n : ℕ) : ℝ) / 4)) := by
        gcongr
    _ = 2 * Real.exp ((M n + 2) * L - ((n - 2 - M n : ℕ) : ℝ) / 4) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-((n : ℝ) / 8)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hkey) (by norm_num)

/-- `Pr(¬ s064Ev (5k + 1)) → 0`. -/
lemma s136_ev_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s064Ev (s136M n) x)) atTop (𝓝 0) := by
  have hM : ∀ᶠ n : ℕ in atTop, (s136M n : ℝ) ≤ 6 * s059L n := by
    filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, -, -, -, hkL, -⟩ := hz
    unfold s136M; push_cast; linarith
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ (s136_notEv_tendsto s136M hM)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact s064_pr_not_Ev hn _

/-- **The far pairs** (all pairs): `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{(4/5)(L+1)}`. -/
theorem s136_Lam {n k : ℕ} (hkL : (k : ℝ) ≤ s059L n + 1)
    {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s136s k))
    (hω' : ω' ∈ s062Cfg n (s136s k)) :
    (2 : ℝ) ^ (s120Forb s136P ω ∩ s120Forb s136P ω').card ≤
      s123θ (4 / 5) n ^ (s062U ω ∩ s062U ω').card := by
  have hc := (s062_mem_cfg.1 hω).1
  have hc' := (s062_mem_cfg.1 hω').1
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have h := s136_lemma136 hd hd' (M := k) (fun i => (hc i).le) (fun i => (hc' i).le)
  rw [s120_tot_eq hd hd'] at h
  set Λ := (s120Forb s136P ω ∩ s120Forb s136P ω').card
  set σ := (s062U ω ∩ s062U ω').card
  change 5 * Λ ≤ 4 * k * σ at h
  have hR : (5 * Λ : ℝ) ≤ 4 * k * σ := by exact_mod_cast h
  have hσ0 : (0 : ℝ) ≤ σ := by positivity
  have hk : (k : ℝ) * σ ≤ (s059L n + 1) * σ := mul_le_mul_of_nonneg_right hkL hσ0
  have hΛ : (Λ : ℝ) ≤ 4 / 5 * (s059L n + 1) * σ := by linarith
  unfold s123θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- **Theorem 136**: class 20971231 is present at `p = 1/2`. -/
theorem s136_present : Modal.Present (1 / 2) (s017codeFrame 5 20971231) := by
  have hι := s136_ι_tendsto
  have hπv : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s136D n (s136k n)).s,
      (1 - 1 / 2 : ℝ) ^ (4 * s136k n ^ 2) * s136ι n *
        s062e0 (1 - 1 / 2) (s136D n (s136k n)).s (s136D n (s136k n)).rq ^
          (n - ∑ a, (s136D n (s136k n)).s a) ≤ pr (1 / 2) ((s136D n (s136k n)).Good ω) := by
    filter_upwards [s136_sizes] with n hz ω hω
    obtain ⟨hL, hn, hnL, -, -, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; nlinarith
    exact s136_pr_ge hω h2 (by positivity) hx
  refine s123_present_half (m := 5) (R := 5) (s017codeFrame 5 20971231)
    (fun n => s136D n (s136k n)) (c := 4 / 5) (by norm_num) (by norm_num)
    (fun n x => s064Ev (s136M n) x) (fun n => 4 * s136k n ^ 2) s136ι (fun _ => 0)
    (fun _ _ _ => True) (K := 6) (by norm_num)
    (Eventually.of_forall fun n => s136_valid n _)
    (Eventually.of_forall fun n ω hω => s136_card_A hω)
    (hι.eventually (lt_mem_nhds one_pos)) hι hπv ?_ ?_ ?_
    (Eventually.of_forall fun _ => le_refl _) ?_ ?_ ?_ ?_ s136_ev_tendsto
  · -- `∑ s ≤ K L`
    filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, -, -, -, hkL, -⟩ := hz
    change ((∑ a, s136s (s136k n) a : ℕ) : ℝ) ≤ 6 * s059L n
    rw [s136_sum]; push_cast; linarith
  · -- `2^{-k} ≤ K L / n`
    filter_upwards [s136_sizes] with n hz r
    obtain ⟨hL, hn, -, -, -, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    change (1 - 1 / 2 : ℝ) ^ s136k n ≤ 6 * s059L n / n
    refine h2.trans ?_
    rw [div_le_div_iff_of_pos_right hn0]; linarith
  · -- every pair is far
    filter_upwards [s136_sizes] with n hz ω hω ω' hω' _hf
    obtain ⟨-, -, -, -, hkL, -⟩ := hz
    exact s136_Lam (k := s136k n) (by linarith) hω hω'
  · -- no close pairs
    refine Eventually.of_forall fun n ω hω => ?_
    rw [Finset.filter_false_of_mem (fun _ _ => not_not.2 trivial), Finset.sum_empty, mul_zero]
  · -- `E_low > 0`
    filter_upwards [s136_sizes] with n hz
    obtain ⟨hL, hn, hnL, hk1, hkL, -, h2⟩ := hz
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold s062Elow
    have hcard : (0 : ℝ) < ((s062Cfg n (s136D n (s136k n)).s).card : ℝ) := by
      refine lt_of_lt_of_le ?_ (s062_card_cfg_ge (s136D n (s136k n)).s hn)
      have hkn : s136k n ≤ n := by
        have : (s136k n : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      have hp : 0 < ∏ a, (n.choose ((s136D n (s136k n)).s a) : ℝ) :=
        Finset.prod_pos fun a _ => by
          change (0 : ℝ) < (n.choose (s136k n) : ℝ)
          exact_mod_cast Nat.choose_pos hkn
      have hsq : (∑ a, ((s136D n (s136k n)).s a : ℝ)) ^ 2 / n < 1 := by
        change (∑ a : Fin 5, ((s136k n : ℕ) : ℝ)) ^ 2 / n < 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, div_lt_one hn0]
        simp only [nsmul_eq_mul]; push_cast
        nlinarith
      exact mul_pos hp (by linarith)
    have hι0 : 0 < s136ι n := by
      unfold s136ι
      have : 2 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; nlinarith
      exact pow_pos (by linarith) _
    have he0 : 0 < s062e0 (1 - 1 / 2) (s136D n (s136k n)).s (s136D n (s136k n)).rq := by
      unfold s062e0
      refine Finset.prod_pos fun r _ => ?_
      change 0 < 1 - (1 - 1 / 2 : ℝ) ^ s136k n
      have : (1 - 1 / 2 : ℝ) ^ s136k n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    positivity
  · simp only [zero_div]; exact tendsto_const_nhds
  · -- the partition
    filter_upwards [s136_sizes] with n hz x ω hω hG hEv
    obtain ⟨-, -, -, hk1, -⟩ := hz
    exact s136_map (k := s136k n) hω hk1 (show 5 * s136k n < s136M n by unfold s136M; omega) hG
      hEv

end Modal.Random
