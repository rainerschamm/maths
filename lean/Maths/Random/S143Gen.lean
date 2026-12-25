import Maths.Random.S143Prob
import Maths.Random.S187CGen

/-!
# S143, part 5: the second moment with the thin anchor (Theorem 184 as the base)

`s143_S184_gen`: the proof of Theorem 187 with a source (`s187c_S184_gen`) for the
configurations of Theorem 143 (`s143D`: the clusters of the scheme of frame 215, the cluster
`P_y` of `j = s187bJ n` points with exactly one absent arrow between `y` and the old points, at
`X`, and the cap with `capN = ⌈L²⌉`). Changes against `s187c_S184_gen`:

* the multiplicity: the good configurations with a given seed set differ only in `P_y`, which
  lies in a set `Q(S, x)` of at most `K_q L²` points (hypotheses `hQ`, `hQb`), so there are at
  most `M = ⌊K_q L²⌋^j + 1 ≤ 2 e^{δL}` of them for every `δ > 0` (`s143_M_le`); the engine
  `s143_present_half` replaces `E_low` by `E_low / M` in the middle and close terms;
* `ι = ι₀ (1 - η)` with `η = ∑_c n 2^{-k_c}/(capN + 1) = O(1/L)` (the cap);
* `α⁺ = α + j k_X (+ j²)` with `P_y × P_X` or `P_X × P_y` forbidden (`s143_card_A`);
* the far pairs: `|A ∩ A'| ≤ (2i + τ(L+1) + 4j)|U ∩ U'|` (`s143_card_AA_le`);
* `i₁ < k_S` (`s143_i1_lt`), needed since two configurations with the same seed set are no
  longer equal.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {k : ℕ}

/-- The cap: `⌈L²⌉`. -/
noncomputable def s143capN (n : ℕ) : ℕ := ⌈s059L n ^ 2⌉₊

/-- **The multiplicity is subexponential in `L`**: `⌊K L²⌋^j + 1 ≤ 2 e^{δL}`. -/
lemma s143_M_le (Kq : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((⌊Kq * s059L n ^ 2⌋₊ ^ s187bJ n + 1 : ℕ) : ℝ) ≤
      2 * Real.exp (δ * s059L n) := by
  set c₀ : ℕ := ⌈Kq⌉₊ with hc₀
  have hKc : Kq ≤ (2 : ℝ) ^ c₀ := by
    have h1 : Kq ≤ (c₀ : ℝ) := Nat.le_ceil _
    have h2 : (c₀ : ℝ) ≤ (2 : ℝ) ^ c₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  filter_upwards [s187b_J_facts, s187c_J_small hδ,
    s059_tendsto_L.eventually_ge_atTop ((2 : ℝ) ^ c₀ + 1)] with n hJ hJs hL
  obtain ⟨hj1, -, hjL⟩ := hJ
  set L := s059L n with hLdef
  set j := s187bJ n with hjdef
  have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ c₀ := one_le_pow₀ (by norm_num)
  have hL1 : 1 ≤ L := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hLj : L ^ 2 ≤ (2 : ℝ) ^ j := by
    have e : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have h0 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    nlinarith
  have hjc : c₀ ≤ j := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ c₀ := pow_le_pow_right₀ (by norm_num) hc.le
    linarith
  set Q := ⌊Kq * L ^ 2⌋₊ with hQ
  have hQle : (Q : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
    have h1 : (Q : ℝ) ≤ (2 : ℝ) ^ c₀ * L ^ 2 := by
      by_cases h0 : 0 ≤ Kq * L ^ 2
      · have := Nat.floor_le h0
        have : Kq * L ^ 2 ≤ (2 : ℝ) ^ c₀ * L ^ 2 :=
          mul_le_mul_of_nonneg_right hKc (by positivity)
        linarith
      · push Not at h0
        rw [hQ, Nat.floor_eq_zero.2 (by linarith)]
        push_cast; positivity
    have h2 : (2 : ℝ) ^ c₀ * L ^ 2 ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ j :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hjc) hLj (by positivity) (by positivity)
    rw [two_mul, pow_add]; linarith
  have hQj : (Q : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * (j * j)) := by
    calc (Q : ℝ) ^ j ≤ ((2 : ℝ) ^ (2 * j)) ^ j := pow_le_pow_left₀ (by positivity) hQle j
      _ = (2 : ℝ) ^ (2 * (j * j)) := by rw [← pow_mul]; ring_nf
  have h2e : (2 : ℝ) ^ (2 * (j * j)) ≤ Real.exp (δ * L) := by
    have e : (2 : ℝ) ^ (2 * (j * j)) * (1 / 2 : ℝ) ^ (2 * (j * j)) = 1 := by
      rw [← mul_pow]; norm_num
    have e2 : Real.exp (δ * L) * Real.exp (-(δ * L)) = 1 := by
      rw [← Real.exp_add]; simp
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (j * j)) := by positivity
    have h0' : 0 < Real.exp (-(δ * L)) := Real.exp_pos _
    nlinarith
  have h1e : (1 : ℝ) ≤ Real.exp (δ * L) := Real.one_le_exp (by positivity)
  push_cast
  linarith

/-- `i₁ = ⌊ε₁ L⌋ < k_S` eventually, for `ε₁ ≤ 1/4`. -/
lemma s143_i1_lt (sc : S184Scheme k) (a : Fin k → ℝ) {ε₁ : ℝ} (h0 : 0 ≤ ε₁) (hε : ε₁ ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ⌊ε₁ * s059L n⌋₊ < s184k sc a n sc.s := by
  filter_upwards [s184_facts sc a, s184_ev_sqrt (s184Aa a) 3 (φ := 1 / 2) (by norm_num),
    s059_tendsto_L.eventually_ge_atTop 1] with n F h hL1
  obtain ⟨-, h2⟩ := F.crit_L sc.s (Or.inl rfl)
  set L := s059L n with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.logb 2 L ≤ 3 * Real.sqrt L := by
    have h1 := Real.log_le_rpow_div hL0 (ε := 1 / 2) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hl2 := Real.log_two_gt_d9
    have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have hk : L / 2 ≤ (s184k sc a n sc.s : ℝ) := by linarith
  have hf : (⌊ε₁ * L⌋₊ : ℝ) ≤ ε₁ * L := Nat.floor_le (by positivity)
  have : (⌊ε₁ * L⌋₊ : ℝ) < s184k sc a n sc.s := by nlinarith
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
-- many real-number estimates in one proof
/-- **Theorem 143's second moment** (Theorem 184 as the base, the thin anchor `P_y`, multiplicity
from the choices of `P_y` inside a set `Q(S, x)` of `O(L²)` points). -/
theorem s143_S184_gen (RF : Option (Fin k) → Option (Fin k) → Prop) [DecidableRel RF]
    (RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop) [DecidableRel RP] (X : Fin k)
    (hX : S143Ext RF RP X) (sc : S184Scheme k) (hsc : S184IsScheme RF sc) (a : Fin k → ℝ)
    (hXk : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n X) {φ₀ : ℝ}
    (hφ₀ : 0 < φ₀) (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β a t n)) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S184Overlap RF sc.s (s184κ sc a) τ)
    (Qf : (n : ℕ) → Finset (Fin n) → (Fin n × Fin n → Bool) → Finset (Fin n)) {Kq : ℝ}
    (hQ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (s187cS (s187bJ n) (s184k sc a n)), ∀ x,
      s143Good RP sc (s143capN n) ω x → ω (Fin.last k) ⊆ Qf n (ω sc.s.castSucc) x)
    (hQb : ∀ᶠ n in atTop, ∀ S x, ((Qf n S x).card : ℝ) ≤ Kq * s059L n ^ 2)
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
  set ι₀ : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T₁ n) *
    (1 - ((R * T₁ n : ℕ) : ℝ) * ε n - (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) with hι₀
  set ε₁ : ℝ := (1 - τ) / 8 with hε₁
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊ε₁ * s059L n⌋₊ with hi₁
  set i₂ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₂
  set D := fun n => s143D RP sc (s143capN n) n (s187cS (j n) (s184k sc a n)) with hD
  set lp := RP (some (Fin.last k)) (some (Fin.last k)) with hlp
  set α₀ : ℕ → ℕ := fun n => ∑ t, s184k sc a n t * s184k sc a n (sc.Y t) with hα₀
  set α : ℕ → ℕ := fun n => α₀ n +
    ((if RP (some (Fin.last k)) (some X.castSucc) then 0 else j n * s184k sc a n X) +
      (if RP (some X.castSucc) (some (Fin.last k)) then 0 else s184k sc a n X * j n)) +
    (if lp then 0 else j n * j n) with hα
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
  -- `ι₀ → 1`
  have hι₀bd : ∀ᶠ n in atTop, (1 - (((R * T₁ n : ℕ) : ℝ) * ε n +
      (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n)) ^ 2 ≤ ι₀ n ∧ ι₀ n ≤ 1 := by
    filter_upwards [hz.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have hy0 : 0 ≤ (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n := by positivity
    have hx0 : 0 ≤ ((R * T₁ n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
    have h0 : 0 ≤ 1 - (((R * T₁ n : ℕ) : ℝ) * ε n + (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n) := by
      linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T₁ n)
    have h2 : (1 - ε n) ^ (R * T₁ n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    simp only [hι₀]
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
  have hι₀lim : Tendsto ι₀ atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - (((R * T₁ n : ℕ) : ℝ) * ε n +
        (T₁ n : ℝ) * (1 - 1 / 2 : ℝ) ^ j n)) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hι₀bd] with n h; exact h.1
    · filter_upwards [hι₀bd] with n h; exact h.2
    -- the cap
  set capN : ℕ → ℕ := fun n => s143capN n with hcapN
  set η : ℕ → ℝ := fun n => ∑ c : Fin k, (n : ℝ) * (1 - 1 / 2 : ℝ) ^
    s187cS (j n) (s184k sc a n) c.castSucc / ((capN n : ℕ) + 1) with hη
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (k : ℝ) * K₀ / s059L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop s059_tendsto_L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      exact Finset.sum_nonneg fun c _ => by positivity
    · filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop 1] with n F hL1
      have hL0 : (0 : ℝ) < s059L n := by linarith
      have hcap : s059L n ^ 2 ≤ ((capN n : ℕ) : ℝ) := Nat.le_ceil _
      have hterm : ∀ c : Fin k, (n : ℝ) * (1 - 1 / 2 : ℝ) ^
          s187cS (j n) (s184k sc a n) c.castSucc / ((capN n : ℕ) + 1) ≤ K₀ / s059L n := by
        intro c
        simp only [s187cS_cs]
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have hx := F.nx c
        have hK : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
          refine mul_le_mul_of_nonneg_right ?_ hL0.le
          have : (0 : ℝ) ≤ k * (2 : ℝ) ^ (A + 1) := by positivity
          rw [hK₀]; nlinarith
        rw [div_le_div_iff₀ (by positivity) hL0]
        have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n c * s059L n ≤ K₀ * s059L n * s059L n :=
          mul_le_mul_of_nonneg_right (hx.trans hK) hL0.le
        have h2 : K₀ * s059L n ^ 2 ≤ K₀ * (((capN n : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hK₀0.le
        nlinarith
      calc ∑ c : Fin k, (n : ℝ) * (1 - 1 / 2 : ℝ) ^
            s187cS (j n) (s184k sc a n) c.castSucc / ((capN n : ℕ) + 1)
          ≤ ∑ _c : Fin k, K₀ / s059L n := Finset.sum_le_sum fun c _ => hterm c
        _ = (k : ℝ) * K₀ / s059L n := by simp; ring
  set ι : ℕ → ℝ := fun n => ι₀ n * (1 - η n) with hι
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    simpa using hι₀lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim)
  have hιh : ∀ᶠ n in atTop, 1 / 2 ≤ ι n := hιlim.eventually (le_mem_nhds (by norm_num))
  have hη1 : ∀ᶠ n in atTop, η n ≤ 1 := hηlim.eventually (ge_mem_nhds (by norm_num))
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
      (((n - T n).choose (j n) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j n * s184k sc a n X + j n * j n) := by
    filter_upwards [hT2, hXk, s187c_J4, s187b_J_facts, hTK0,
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
    have hαle : α n ≤ α₀ n + j n * s184k sc a n X + j n * j n := by
      have h1 := hX.one
      have hc' := Nat.mul_comm (s184k sc a n X) (j n)
      simp only [hα]; split_ifs <;> first | omega | (exfalso; tauto)
    have h := s187c_Elow_ge (RF := RF) (RP := RP) (sc := sc) (n := n) (j n) (s184k sc a n)
      (α₀ n) (α n) X hαle (ι := ι n) (by linarith)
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
            (1 / 2 : ℝ) ^ (j n * s184k sc a n X + j n * j n)) :=
          mul_le_mul_of_nonneg_left hXn hE0
      _ ≤ Elow n := by rw [← mul_assoc]; exact h
  have hElow_ge : ∀ᶠ n in atTop, 1 / 4 * Real.exp (φ₀ / 4 * s059L n) ≤ Elow n := by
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
  -- the multiplicity
  set Qb : ℕ → ℕ := fun n => ⌊Kq * s059L n ^ 2⌋₊ with hQbdef
  set M : ℕ → ℕ := fun n => Qb n ^ j n + 1 with hMdef
  have hMexp : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (M n : ℝ) ≤ 2 * Real.exp (δ * s059L n) :=
    fun δ hδ => s143_M_le Kq hδ
  set Elm := fun n => Elow n / M n with hElm
  have hE : Tendsto Elm atTop atTop := by
    have hlim : Tendsto (fun n : ℕ => 1 / 8 * Real.exp (φ₀ / 8 * s059L n)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (s059_tendsto_L.const_mul_atTop (by positivity)))
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [hElow_ge, hMexp (φ₀ / 8) (by positivity)] with n hEn hMn
    have hM0 : (0 : ℝ) < M n := by simp only [hMdef]; positivity
    simp only [hElm]
    rw [le_div_iff₀ hM0]
    have e : Real.exp (φ₀ / 4 * s059L n) = Real.exp (φ₀ / 8 * s059L n) *
        Real.exp (φ₀ / 8 * s059L n) := by rw [← Real.exp_add]; ring_nf
    have hx : 0 ≤ Real.exp (φ₀ / 8 * s059L n) := (Real.exp_pos _).le
    calc 1 / 8 * Real.exp (φ₀ / 8 * s059L n) * M n
        ≤ 1 / 8 * Real.exp (φ₀ / 8 * s059L n) * (2 * Real.exp (φ₀ / 8 * s059L n)) :=
          mul_le_mul_of_nonneg_left hMn (by positivity)
      _ = 1 / 4 * Real.exp (φ₀ / 4 * s059L n) := by rw [e]; ring
      _ ≤ Elow n := hEn
  have hDs : ∀ n, (D n).s (D n).a0 = s184k sc a n sc.s := fun n => s187cS_cs _ _ _
  have hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      Elm n ^ 2) atTop (𝓝 0) := by
    simp only [hDs]
    refine s184_Mid_tendsto (fun n => s184k sc a n sc.s) i₁ i₂ Elm (c₁ := ε₁)
      (C := k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3 + 1 + 2) hε₁0 (by
        have := s184_A_pos a; unfold s184Bb; positivity) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with n F
      exact ⟨F.k1 _, (F.crit_L _ (Or.inl rfl)).1⟩
    · filter_upwards with n
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards with n
      exact (Nat.ceil_lt_add_one (by have := s184_L_nonneg n; positivity)).le
    · filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0, s187c_J_small (δ := 1) one_pos,
        hEold, hMexp 1 one_pos] with n F hιn hTn hsn hen hJs hEo hMn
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
      set Y₀ := -((k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3) * s059L n) -
        1 * s059L n with hY₀
      have hY : ((n.choose (s184k sc a n sc.s) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s * Real.exp Y₀ ≤ Elow n := by
        rw [hY₀, show Real.exp (-((k * (s184Bb a + 1) + 2 * k * (2 : ℝ) ^ s184Aa a + 2 * k + 3) *
            s059L n) - 1 * s059L n) = Real.exp (-((k * (s184Bb a + 1) + 2 * k *
            (2 : ℝ) ^ s184Aa a + 2 * k + 3) * s059L n)) * Real.exp (-(1 * s059L n)) by
          rw [← Real.exp_add]; ring_nf, ← mul_assoc]
        refine le_trans ?_ hEo
        refine mul_le_mul (le_trans (le_of_eq (by ring)) hT) hJs (Real.exp_pos _).le
          (le_trans (by positivity) hT)
      have hl2 : Real.log 2 ≤ 1 := s187b_log2
      have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
      refine ⟨Y₀ - 1 * s059L n - Real.log 2, by rw [hY₀]; nlinarith [s184_L_nonneg n], ?_⟩
      have hM0 : (0 : ℝ) < M n := by simp only [hMdef]; positivity
      simp only [hElm]
      rw [le_div_iff₀ hM0]
      have e : Real.exp (Y₀ - 1 * s059L n - Real.log 2) * (2 * Real.exp (1 * s059L n)) =
          Real.exp Y₀ := by
        rw [show Y₀ - 1 * s059L n - Real.log 2 = Y₀ + (-(1 * s059L n)) + (-Real.log 2) by ring,
          Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log two_pos]
        field_simp
      have hC0 : (0 : ℝ) ≤ ((n.choose (s184k sc a n sc.s) : ℕ) : ℝ) *
          ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s := by positivity
      calc ((n.choose (s184k sc a n sc.s) : ℕ) : ℝ) *
            ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s *
            Real.exp (Y₀ - 1 * s059L n - Real.log 2) * M n
          ≤ ((n.choose (s184k sc a n sc.s) : ℕ) : ℝ) *
            ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s *
            Real.exp (Y₀ - 1 * s059L n - Real.log 2) * (2 * Real.exp (1 * s059L n)) :=
            mul_le_mul_of_nonneg_left hMn (by positivity)
        _ = ((n.choose (s184k sc a n sc.s) : ℕ) : ℝ) *
            ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s * Real.exp Y₀ := by
            rw [mul_assoc _ (Real.exp _), e]
        _ ≤ Elow n := hY
  -- assemble
  have hval : ∀ᶠ n in atTop, S143Val (D n) (M n) := by
    filter_upwards [hQ, hQb] with n hQn hQbn
    refine s143_valid hsc hX (s143capN n) n _ (M n) fun S x T hT => ?_
    have h := s143_mult hsc hX.cc (Qf n) (Qb := Qb n)
      (fun S x => Nat.le_floor (hQbn S x)) hQn S x T hT
    simp only [s187cS_last] at h
    exact h.trans (Nat.le_succ _)
  have hi₁k : ∀ᶠ n in atTop, i₁ n < (D n).s (D n).a0 := by
    filter_upwards [s143_i1_lt sc a hε₁0.le (by rw [hε₁]; linarith)] with n h
    rw [hDs]; exact h
  refine s143_present_half RG D M (Eventually.of_forall fun n => by simp [hMdef]) (c := c)
    (by rw [hc]; linarith) (by rw [hc]; linarith)
    Ev α ι i₁ i₂ (K := K₁) hK₁0 hval hi₁k ?_ ?_ hιlim ?_ hTK ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) hE hMid ?_ hEv
  · -- the number of forbidden arrows
    filter_upwards with n ω hω₀
    have hω : ω ∈ s062Cfg n (s187cS (j n) (s184k sc a n)) := hω₀
    have h1 := s143_card_A hX hω
    have hr := s187c_res_mem hω
    simp only [s187cS_cs] at hr
    have h2 := s184_card_A hsc hr
    simp only [s187cS_last, s187cS_cs] at h1
    change (s184A RP ω).card = α n
    rw [h1, h2]
  · filter_upwards [hιh] with n h; linarith
  · -- the probability of one configuration
    filter_upwards [hεr, hεsmall, hF, hη1] with n hr hεn F hη1n ω hω₀
    have hω : ω ∈ s062Cfg n (s187cS (j n) (s184k sc a n)) := hω₀
    have h := s143_pr_good_ge (RP := RP) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num)
      hω (ε := ε n) (fun r => by simp only [s187cRq, s187cS_cs]; exact hr _) (hε0 n)
      (by linarith) (s143capN n) hη1n
    have hA := s143_card_A hX hω
    have hr' := s187c_res_mem hω
    simp only [s187cS_cs] at hr'
    have h2 := s184_card_A hsc hr'
    simp only [s187cS_last, s187cS_cs] at hA
    rw [hA, h2] at h
    simp only [s187cS_last] at h
    exact h
  · filter_upwards [hεr] with n hr r
    change (1 - 1 / 2 : ℝ) ^ s187cS (j n) (s184k sc a n) (s187cRq sc r).1 ≤ K₁ * s059L n / n
    simp only [s187cRq, s187cS_cs]
    exact hr _
  · -- the far pairs
    filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop (8 * τ / (1 - τ) + 1),
      s187c_jj_le (δ := (1 - τ) / 8) (by linarith), s187c_J4] with n F hLb hjj hJ
      ω hω ω' hω' hi
    obtain ⟨hj1, -⟩ := hJ
    have hL0 := s184_L_nonneg n
    have hM : (0 : ℝ) < s059L n + 1 := by linarith
    have h := s143_card_AA_le hX.cc hω hω' sc.s hτ hτ0 hM (fun t => F.kκ t)
    have hi' : ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) ≤ ε₁ * s059L n := by
      have : ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) ≤ (i₁ n : ℝ) := by
        exact_mod_cast hi
      exact this.trans (Nat.floor_le (by positivity))
    have hj1' : (6 : ℝ) ≤ j n := by exact_mod_cast hj1
    have hjle : 4 * (j n : ℝ) ≤ (1 - τ) / 8 * s059L n := by
      have : 2 * (j n : ℝ) ≤ (j n : ℝ) * j n := by nlinarith
      have h' : 2 * ((j n : ℝ) * j n) ≤ (1 - τ) / 8 * s059L n := hjj
      linarith
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hcoef : 2 * ((ω sc.s.castSucc ∩ ω' sc.s.castSucc).card : ℝ) + τ * (s059L n + 1) +
        4 * (j n : ℝ) ≤ c * s059L n := by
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
  · filter_upwards [hmap] with n h x ω hω hG hE
    exact h x ω hω hG.1 hE

end Modal.Random
