import Maths.Random.S187CFirst
import Maths.Random.S187CLam
import Maths.Random.S187CAsym
import Maths.Random.S184Mid

/-!
# S187C, part 7: the second moment with the tiny cluster (Theorem 184 as the base)

`s187c_S184_gen`: the proof of Theorem 184 (`S184`, `s187b_S184_gen`) for the configurations with
the cluster `P_t` of `j = s187bJ n` points (`s187cD`), with the frame `RP` (`ℱ` without the
hosts) and any target frame `RG` reached through a partition event. Changes against Theorem 184:

* sizes `T⁺ = T + j ≤ (K₀ + 1) L`; `ε = (K₀ + 1) L/n`;
* `ι⁺ = (1-ε)^{RT⁺} (1 - RT⁺ε - T⁺ 2^{-j}) → 1` (the new inner requirement; `2^{-j} L² ≤ 1`);
* `α⁺ = α + j k_Y (+ j²)` (`s187c_card_A`);
* the first moment `E_low⁺ ≥ E_low · 2^{-2j²}` (`s187c_Elow_ge`, `s187c_X_ge`), with
  `2^{-2j²} ≥ e^{-δL}` (`s187c_J_small`): so `E_low⁺ → ∞` and the middle range is as before;
  this needs `n 2^{-k_Y} ≥ 1/2` (hypothesis `hYk`; true when `Y` is critical, or a leaf whose
  source has window start at most `-1`, `s187c_Yk`);
* the far pairs: `|A ∩ A'| ≤ (2i + τ(L+1) + 2j)|U ∩ U'|` (`s187c_card_AA_le`) and `2j ≤ (1-τ)L/8`
  eventually; the parameter `c = (1+τ)/2` is unchanged.

The close pairs and the middle range are those of the generic second moment
(`s184_present_half`), unchanged.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {k : ℕ}

lemma s187c_8j (j : ℕ) (hj : 6 ≤ j) : 8 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    omega

/-- `2 j² ≤ δ L` eventually. -/
lemma s187c_jj_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 2 * ((s187bJ n : ℝ) * s187bJ n) ≤ δ * s059L n := by
  filter_upwards [s187c_J4, s059_tendsto_L.eventually_ge_atTop (4 / δ ^ 2 + 1)] with n hJ hL
  obtain ⟨-, hJ4⟩ := hJ
  set L := s059L n
  set j : ℝ := (s187bJ n : ℝ) with hj
  have hL0 : 0 < L := by
    have : 0 ≤ 4 / δ ^ 2 := by positivity
    linarith
  by_contra hc
  push Not at hc
  have h1 : δ * L < 2 * j ^ 2 := by nlinarith
  have h2 : (δ * L) ^ 2 < 4 * (j ^ 2 * j ^ 2) := by
    have : 0 ≤ δ * L := by positivity
    nlinarith
  have h4 : δ ^ 2 * L < 4 := by
    by_contra h4
    push Not at h4
    nlinarith
  have h5 : 4 / δ ^ 2 * δ ^ 2 = 4 := by field_simp
  nlinarith

/-- `n 2^{-k_Y} ≥ 1/2` eventually, if `Y` is critical or a leaf whose source has window start at
most `-1` (the book's compatibility condition). -/
lemma s187c_Yk (sc : S184Scheme k) (a : Fin k → ℝ) {Y : Fin k}
    (hY : sc.Crit Y ∨ a (sc.par Y) ≤ -1) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n Y := by
  filter_upwards [s184_facts sc a, s059_tendsto_L.eventually_ge_atTop
    (1 / (2 : ℝ) ^ a Y + 1)] with n F hL
  have hn : 1 ≤ n := F.n1
  have hnL : (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n Y =
      (2 : ℝ) ^ (s059L n - s184k sc a n Y) := by
    rw [← s059_two_pow_L hn, Real.rpow_sub (by norm_num), Real.rpow_natCast, one_div, inv_pow,
      div_eq_mul_inv]
  by_cases hc : sc.Crit Y
  · rw [F.crit_nx Y hc]
    have hβ := (F.crit_β Y hc).1
    have h2 : 0 < (2 : ℝ) ^ a Y := by positivity
    have : 1 ≤ (2 : ℝ) ^ a Y * s059L n := by
      have h3 : 1 / (2 : ℝ) ^ a Y ≤ s059L n := by linarith
      rw [div_le_iff₀ h2] at h3; linarith
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    nlinarith
  · have ha : a (sc.par Y) ≤ -1 := hY.resolve_left hc
    rw [hnL]
    by_cases hb : s184β a (sc.par Y) n < 1
    · have := (F.leaf1 Y hc hb).2
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · push Not at hb
      have hcp : sc.Crit (sc.par Y) := Or.inr ⟨Y, (s184_crit_par hc).1, rfl⟩
      have hβ := (F.crit_β _ hcp).2
      have h1 : (2 : ℝ) ^ (a (sc.par Y) + 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hβ1 : s184β a (sc.par Y) n = 1 := by linarith
      have := (F.leaf2 Y hc hb).1
      rw [hβ1, one_mul] at this
      calc (1 / 2 : ℝ) ≤ 1 := by norm_num
        _ = (2 : ℝ) ^ (0 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

-- many real-number estimates in one proof
set_option maxHeartbeats 2000000 in
/-- **Theorem 184 with the tiny cluster and any target frame.** -/
theorem s187c_S184_gen (RF : Option (Fin k) → Option (Fin k) → Prop) [DecidableRel RF]
    (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) [DecidableRel RP] (Y : Fin k)
    (hX : S187cExt RF RP Y) (sc : S184Scheme k) (hsc : S184IsScheme RF sc)
    (hYZ : ¬ sc.HasZ Y) (a : Fin k → ℝ)
    (hYk : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n Y) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β a t n)) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ)
    {β : Type*} (RG : β → β → Prop) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s187cS (s187bJ n) (s184k sc a n)),
      s187cGood RP sc ω x → Ev n x → Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RG) :
    Modal.Present (1 / 2) RG := by
  classical
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set K₀ : ℝ := (k + 1) * (2 : ℝ) ^ (A + 1) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set K₁ : ℝ := K₀ + 1 with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set j : ℕ → ℕ := fun n => s187bJ n with hj
  set T : ℕ → ℕ := fun n => ∑ t, s184k sc a n t with hT
  set T₁ : ℕ → ℕ := fun n => ∑ b, s187cS (j n) (s184k sc a n) b with hT₁
  have hT₁e : ∀ n, T₁ n = T n + j n := fun n => s187c_sum_S _ _
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₁ * s059L n / n with hε
  set ι : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T₁ n) *
    (1 - ((R * T₁ n : ℕ) : ℝ) * ε n - (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) with hι
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s187cD RP sc n (s187cS (j n) (s184k sc a n)) with hD
  set lp := RP (some (Fin.last k)) (some (Fin.last k)) with hlp
  set α₀ : ℕ → ℕ := fun n => ∑ t, s184k sc a n t * s184k sc a n (sc.Y t) with hα₀
  set α : ℕ → ℕ := fun n => α₀ n + j n * s184k sc a n Y + (if lp then 0 else j n * j n)
    with hα
  have hF := s184_facts sc a
  -- the total size
  have hTK0 : ∀ᶠ n in atTop, (T n : ℝ) ≤ K₀ * s059L n := by
    filter_upwards [hF] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have h1 : ∀ t, (s184k sc a n t : ℝ) ≤ (2 : ℝ) ^ (A + 1) * s059L n := fun t => by
      have := F.kK t
      have e : (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have : (T n : ℝ) ≤ k * ((2 : ℝ) ^ (A + 1) * s059L n) := by
      simp only [hT]; push_cast
      calc ∑ t, (s184k sc a n t : ℝ) ≤ ∑ _t : Fin k, (2 : ℝ) ^ (A + 1) * s059L n :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by simp
    have hL0 : 0 ≤ s059L n := by linarith
    nlinarith
  have hTK : ∀ᶠ n in atTop, (T₁ n : ℝ) ≤ K₁ * s059L n := by
    filter_upwards [hTK0, s187b_J_facts, hF] with n h0 hJ F
    obtain ⟨hj1, hjj, -⟩ := hJ
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have hj1' : (1 : ℝ) ≤ j n := by exact_mod_cast hj1
    have : (j n : ℝ) ≤ s059L n := by
      have : (j n : ℝ) * j n ≤ s059L n / 4 := hjj
      nlinarith
    rw [hT₁e]; push_cast; rw [hK₁]; linarith
  -- the requirements
  have hεr : ∀ᶠ n in atTop, ∀ t, (1 - 1 / 2 : ℝ) ^ s184k sc a n t ≤ ε n := by
    filter_upwards [hF] with n F t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have h := F.nx t
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε]
    simp only
    rw [le_div_iff₀ hn0, mul_comm]
    have : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₁ * s059L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      have : (0 : ℝ) ≤ k * (2 : ℝ) ^ (A + 1) := by positivity
      rw [hK₁, hK₀]; nlinarith
    linarith
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by
    have := s184_L_nonneg n
    simp only [hε]; positivity
  -- `R T ε → 0` and `T 2^{-j} → 0`
  have hRTε : Tendsto (fun n => ((R * T₁ n : ℕ) : ℝ) * ε n) atTop (𝓝 0) := by
    have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K₁ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := s184_L_nonneg n
      simp only [hε]; positivity
    · filter_upwards [hTK, eventually_ge_atTop 1] with n hTn hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2]
      simp only [hε]
      push_cast
      have hL0 := s184_L_nonneg n
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have : (R : ℝ) * (T₁ n : ℝ) * (K₁ * s059L n) ≤ R * (K₁ * s059L n) * (K₁ * s059L n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTn hR0) (by positivity)
      calc (R : ℝ) * (T₁ n : ℝ) * (K₁ * s059L n / n)
          = (R : ℝ) * (T₁ n : ℝ) * (K₁ * s059L n) * (n : ℝ)⁻¹ := by ring
        _ ≤ R * (K₁ * s059L n) * (K₁ * s059L n) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = R * K₁ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
  have hTj : Tendsto (fun n => (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => K₁ / s059L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop s059_tendsto_L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n; positivity
    · filter_upwards [hTK, s187b_J_facts, s059_tendsto_L.eventually_ge_atTop 1]
        with n hTn hJ hL1
      obtain ⟨-, -, hjL⟩ := hJ
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      rw [le_div_iff₀ (by linarith)]
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ j n := by positivity
      have : (T₁ n : ℝ) * (1 / 2) ^ j n * s059L n ≤ K₁ * s059L n * (1 / 2) ^ j n * s059L n := by
        have := mul_le_mul_of_nonneg_right hTn h0
        nlinarith
      have h2 : K₁ * s059L n * (1 / 2) ^ j n * s059L n = K₁ * ((1 / 2) ^ j n * s059L n ^ 2) := by
        ring
      have h3 : K₁ * ((1 / 2 : ℝ) ^ j n * s059L n ^ 2) ≤ K₁ :=
        mul_le_of_le_one_right hK₁0.le hjL
      linarith
  have hz : Tendsto (fun n => ((R * T₁ n : ℕ) : ℝ) * ε n + (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n)
      atTop (𝓝 0) := by simpa using hRTε.add hTj
  have hεsmall : ∀ᶠ n in atTop, ε n ≤ 1 / 2 := by
    have hlim := s062_tendsto_L_pow 1 (b := 1) one_pos K₁
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hn hn1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn1]
    rw [e2, pow_one] at hn
    simp only [hε]
    calc K₁ * s059L n / n = K₁ * (s059L n * (n : ℝ)⁻¹) := by ring
      _ ≤ 1 / 2 := hn
  -- `ι → 1`
  have hιbd : ∀ᶠ n in atTop, (1 - (((R * T₁ n : ℕ) : ℝ) * ε n +
      (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n)) ^ 2 ≤ ι n ∧ ι n ≤ 1 := by
    filter_upwards [hz.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have hy0 : 0 ≤ (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n := by positivity
    have hx0 : 0 ≤ ((R * T₁ n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
    have h0 : 0 ≤ 1 - (((R * T₁ n : ℕ) : ℝ) * ε n + (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) := by
      linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T₁ n)
    have h2 : (1 - ε n) ^ (R * T₁ n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    simp only [hι]
    push_cast at h1 h0 hx0 ⊢
    constructor
    · rw [sq]
      have h3 : 1 - ((R : ℝ) * (T₁ n : ℝ) * ε n + (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) ≤
          (1 - ε n) ^ (R * T₁ n) := by linarith
      have := mul_le_mul_of_nonneg_right h3 h0
      linarith
    · have h4 : 1 - (R : ℝ) * (T₁ n : ℝ) * ε n - (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n ≤ 1 := by
        linarith
      have h5 : 0 ≤ (1 - ε n) ^ (R * T₁ n) := pow_nonneg (by linarith) _
      calc (1 - ε n) ^ (R * T₁ n) * (1 - (R : ℝ) * (T₁ n : ℝ) * ε n -
            (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) ≤ 1 * 1 :=
            mul_le_mul h2 h4 (by linarith) zero_le_one
        _ = 1 := one_mul 1
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - (((R * T₁ n : ℕ) : ℝ) * ε n +
        (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n)) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hιbd] with n h; exact h.1
    · filter_upwards [hιbd] with n h; exact h.2
  have hιh : ∀ᶠ n in atTop, 1 / 2 ≤ ι n := hιlim.eventually (le_mem_nhds (by norm_num))
  -- the old sizes, as in Theorem 184
  have hT2 : ∀ᶠ n in atTop, ((T n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (2 * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hTK0, hlim, eventually_ge_atTop 1] with n hTn hs hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2] at hs
    have hb : 2 * K₀ ^ 2 * s059L n ^ 2 ≤ n := by
      have : 2 * K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have hT0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have : ((T n : ℕ) : ℝ) ^ 2 ≤ (K₀ * s059L n) ^ 2 := pow_le_pow_left₀ hT0 hTn 2
    nlinarith
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (4 * k * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hF, hlim] with n F hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2] at hs
    have hL0 := s184_L_nonneg n
    have h1 : ∀ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤
        K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ := by
      intro t
      have hx := F.nx t
      have hK : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
        refine mul_le_mul_of_nonneg_right ?_ hL0
        have : (0 : ℝ) ≤ k * (2 : ℝ) ^ (A + 1) := by positivity
        rw [hK₀]; nlinarith
      have hx' : (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤ K₀ * s059L n := hx.trans hK
      have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t := by positivity
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ (K₀ * s059L n) ^ 2 :=
        pow_le_pow_left₀ hx0 hx' 2
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
          = ((n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 * (n : ℝ)⁻¹ := by
            field_simp
        _ ≤ (K₀ * s059L n) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
        ≤ 4 * ∑ _t : Fin k, K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 4 * k * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by simp; ring
      _ ≤ 1 := hs
  -- `err ≤ φ L`
  have herr : ∀ φ : ℝ, 0 < φ → ∀ c₀ : ℝ, ∀ᶠ n in atTop,
      c₀ + k * s184err a (s059L n) ≤ φ * s059L n := by
    intro φ hφ c₀
    filter_upwards [s184_ev_sqrt (c₀ + k * (s184Aa a * s184Bb a + s184Bb a + 3))
      (k * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a))) hφ,
      s059_tendsto_L.eventually_ge_atTop 1] with n h hL1
    have := s184_err_le a hL1
    have hm : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  -- the factor of the tiny cluster
  have hX2 : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ (2 * (j n * j n)) ≤
      (((n - T n).choose (j n) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j n * s184k sc a n Y + j n * j n) := by
    filter_upwards [hT2, hYk, s187c_J4, s187b_J_facts, hTK0,
      s062_ev_small 1 (b := 1) one_pos (4 * K₀ + 4) (c := 1) one_pos,
      eventually_ge_atTop 1] with n hTn hYn hJ4 hJ hTK0n hs hn
    obtain ⟨hj6, -⟩ := hJ4
    obtain ⟨hj1, hjj, -⟩ := hJ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2, pow_one] at hs
    have hb : (4 * K₀ + 4) * s059L n ≤ n := by
      have : (4 * K₀ + 4) * s059L n * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have hL0 := s184_L_nonneg n
    have hj1' : (1 : ℝ) ≤ j n := by exact_mod_cast hj1
    have hjL : (j n : ℝ) ≤ s059L n := by
      have : (j n : ℝ) * j n ≤ s059L n / 4 := hjj
      nlinarith
    have hTle : T n ≤ n := by
      have : (T n : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    refine s187c_X_ge (n := n) ?_ ?_ hYn (s187c_8j _ hj6) hj1
    · rw [Nat.cast_sub hTle]; nlinarith
    · nlinarith
  -- the first moment
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  have hEold : ∀ᶠ n in atTop, s062Elow (1 / 2) (s184D RF sc n (s184k sc a n)) (α₀ n) (ι n) *
      (1 / 2 : ℝ) ^ (2 * (j n * j n)) ≤ Elow n := by
    filter_upwards [hιh, hX2] with n hιn hXn
    have hαle : α n ≤ α₀ n + j n * s184k sc a n Y + j n * j n := by
      simp only [hα]; split_ifs <;> omega
    have h := s187c_Elow_ge (RF := RF) (RP := RP) (sc := sc) (n := n) (j n) (s184k sc a n)
      (α₀ n) (α n) Y hαle (ι := ι n) (by linarith)
    have hE0 : 0 ≤ s062Elow (1 / 2) (s184D RF sc n (s184k sc a n)) (α₀ n) (ι n) := by
      unfold s062Elow
      have h0 := s062e0_nonneg (q := 1 - 1 / 2) (by norm_num) (by norm_num) (s184k sc a n)
        (s184rq sc)
      have h1 : 0 ≤ ι n := by linarith
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
        h1) (pow_nonneg h0 _))
    calc s062Elow (1 / 2) (s184D RF sc n (s184k sc a n)) (α₀ n) (ι n) *
          (1 / 2 : ℝ) ^ (2 * (j n * j n))
        ≤ s062Elow (1 / 2) (s184D RF sc n (s184k sc a n)) (α₀ n) (ι n) *
          ((((n - T n).choose (j n) : ℕ) : ℝ) *
            (1 / 2 : ℝ) ^ (j n * s184k sc a n Y + j n * j n)) :=
          mul_le_mul_of_nonneg_left hXn hE0
      _ ≤ Elow n := by rw [← mul_assoc]; exact h
  have hE : Tendsto Elow atTop atTop := by
    have hlim : Tendsto (fun n : ℕ => 1 / 4 * Real.exp (φ₀ / 4 * s059L n)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (s059_tendsto_L.const_mul_atTop (by positivity)))
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [hF, hιh, hT2, hsmall, hΦ, herr (φ₀ / 2) (by positivity) (2 * k + 1),
      s187c_J_small (δ := φ₀ / 4) (by positivity), hEold] with n F hιn hTn hsn hΦn hen hJs hEo
    have h1 := s184_Elow_Phi hsc F hιn hTn hsn
    have hL0 := s184_L_nonneg n
    have h2 : 1 / 4 * Real.exp (φ₀ / 2 * s059L n) ≤
        1 / 4 * Real.exp (s059L n * s184Phi sc (fun c => s184β a c n) -
          k * s184err a (s059L n) - 2 * k - 1) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      have : φ₀ * s059L n ≤ s059L n * s184Phi sc (fun c => s184β a c n) := by nlinarith
      linarith
    have h3 : 1 / 4 * Real.exp (φ₀ / 4 * s059L n) =
        1 / 4 * Real.exp (φ₀ / 2 * s059L n) * Real.exp (-(φ₀ / 4 * s059L n)) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    rw [h3]
    calc 1 / 4 * Real.exp (φ₀ / 2 * s059L n) * Real.exp (-(φ₀ / 4 * s059L n))
        ≤ s062Elow (1 / 2) (s184D RF sc n (s184k sc a n)) (α₀ n) (ι n) *
          (1 / 2 : ℝ) ^ (2 * (j n * j n)) :=
          mul_le_mul (h2.trans h1) hJs (Real.exp_pos _).le (le_trans (by positivity) h1)
      _ ≤ Elow n := hEo
  have hDs : ∀ n, (D n).s (D n).a0 = s184k sc a n sc.s := fun n => s187cS_cs _ _ _
  have hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      Elow n ^ 2) atTop (𝓝 0) := by
    simp only [hDs]
    refine s184_Mid_tendsto (fun n => s184k sc a n sc.s) i₁ i₂ Elow (c₁ := ε₁)
      (C := k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3 + 1) hε₁0 (by
        have := s184_A_pos a; unfold s184Bb; positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with n F
      exact ⟨F.k1 _, (F.crit_L _ (Or.inl rfl)).1⟩
    · filter_upwards with n
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (Nat.ceil_lt_add_one (by have := s184_L_nonneg n; positivity)).le
    · filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0, s187c_J_small (δ := 1) one_pos,
        hEold] with n F hιn hTn hsn hen hJs hEo
      have hm : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hen' : s184err a (s059L n) ≤ s059L n := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · exact absurd sc.s.isLt (by omega)
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have he0 : 0 ≤ s184err a (s059L n) := by
          unfold s184err
          have := s184_A_pos a
          have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
          have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
          have : 0 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (s059L n + 1) + 1)) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ Real.exp 1 := by
                have := Real.add_one_le_exp (1 : ℝ); linarith
              have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
              nlinarith)
          unfold s184Bb; positivity
        nlinarith
      have hT := s184_Elow_Tk hsc F hιn hTn hsn hen'
      refine ⟨-((k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3) * s059L n) -
        1 * s059L n, by nlinarith [s184_L_nonneg n], ?_⟩
      rw [show Real.exp (-((k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3) *
          s059L n) - 1 * s059L n) = Real.exp (-((k * (s184Bb a + 1) + 2 * k *
          (2 : ℝ) ^ s184Aa a + 2 * k + 3) * s059L n)) * Real.exp (-(1 * s059L n)) by
        rw [← Real.exp_add]; ring_nf, ← mul_assoc]
      refine le_trans ?_ hEo
      refine mul_le_mul (le_trans (le_of_eq (by ring)) hT) hJs (Real.exp_pos _).le
        (le_trans (by positivity) hT)
  -- assemble
  refine s184_present_half RG D (c := c) (by rw [hc]; linarith) (by rw [hc]; linarith)
    Ev α ι i₁ i₂ (K := K₁) hK₁0
    (Eventually.of_forall fun n => s187c_valid hsc hX hYZ n _) ?_ ?_ hιlim ?_ hTK ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) hE hMid hmap hEv
  · -- the number of forbidden arrows
    filter_upwards with n ω hω₀
    have hω : ω ∈ s062Cfg n (s187cS (j n) (s184k sc a n)) := hω₀
    have h1 := s187c_card_A hX hω
    have hr := s187c_res_mem hω
    simp only [s187cS_cs] at hr
    have h2 := s184_card_A hsc hr
    simp only [s187cS_last, s187cS_cs] at h1
    show (s184A RP ω).card = α n
    rw [h1, h2]
  · filter_upwards [hιh] with n h; linarith
  · -- the probability of one configuration
    filter_upwards [hεr, hεsmall, hF] with n hr hεn F ω hω₀
    have hω : ω ∈ s062Cfg n (s187cS (j n) (s184k sc a n)) := hω₀
    have h := s187c_pr_good_ge (RP := RP) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num)
      hω (ε := ε n) (fun r => by simp only [s187cRq, s187cS_cs]; exact hr _) (hε0 n)
      (by linarith)
    have hA := s187c_card_A hX hω
    have hr' := s187c_res_mem hω
    simp only [s187cS_cs] at hr'
    have h2 := s184_card_A hsc hr'
    simp only [s187cS_last, s187cS_cs] at hA
    rw [hA, h2] at h
    simp only [s187cS_last] at h
    exact h
  · filter_upwards [hεr] with n hr r
    show (1 - 1 / 2 : ℝ) ^ s187cS (j n) (s184k sc a n) (s187cRq sc r).1 ≤ K₁ * s059L n / n
    simp only [s187cRq, s187cS_cs]
    exact hr _
  · -- the far pairs
    filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop (8 * τ / (1 - τ) + 1),
      s187c_jj_le (δ := (1 - τ) / 8) (by linarith), s187b_J_facts] with n F hLb hjj hJ
      ω hω ω' hω' hi
    obtain ⟨hj1, -, -⟩ := hJ
    have hL0 := s184_L_nonneg n
    have hM : (0 : ℝ) < s059L n + 1 := by linarith
    have h := s187c_card_AA_le hX hω hω' sc.s hτ hτ0 hM (fun t => F.kκ t)
    have hi' : ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) ≤ ε₁ * s059L n := by
      have : ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) ≤ (i₁ n : ℝ) := by
        exact_mod_cast hi
      exact this.trans (Nat.floor_le (by positivity))
    have hj1' : (1 : ℝ) ≤ j n := by exact_mod_cast hj1
    have hjle : 2 * (j n : ℝ) ≤ (1 - τ) / 8 * s059L n := by
      have : (j n : ℝ) ≤ (j n : ℝ) * j n := by nlinarith
      have h' : 2 * ((j n : ℝ) * j n) ≤ (1 - τ) / 8 * s059L n := hjj
      linarith
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hcoef : 2 * ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) + τ * (s059L n + 1) +
        2 * (j n : ℝ) ≤ c * s059L n := by
      have h1 : τ ≤ (1 - τ) / 8 * s059L n := by
        have : 8 * τ / (1 - τ) ≤ s059L n := by linarith
        rw [div_le_iff₀ (by linarith)] at this
        nlinarith
      rw [hc]; rw [hε₁] at hi'; nlinarith
    have hcard : (((D n).A ω ∩ (D n).A ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef hU0)
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard

end Modal.Random
