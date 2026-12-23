import Maths.Random.S079Asym

/-!
# S123, part 0: `s079_present_half` with a general far-pair parameter

`s123_present_half` is `s079_present_half` (configurations not determined by one set, the close
pairs bounded by the caller) with `θ = 2^{c(L+1)}` for any `0 ≤ c < 1` in place of
`2^{(31/32)(L+1)}`, and `θ' = 2^{(1-c)L/2}`, `x₀ = ⌊L/2⌋`. Needed for Theorem 123, where
Lemma 122 gives only `|A ∩ A'| ≤ (63/64) M |U ∩ U'|` for the far pairs. The proof is that of
`s079_present_half` with the constants replaced (the pattern of `s184_present_half`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {m R : ℕ}

/-- The parameters. -/
noncomputable def s123θ (c : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (c * (s059L n + 1))
noncomputable def s123θ' (c : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ ((1 - c) / 2 * s059L n)

lemma s123_two_rpow_le {c : ℝ} (hc : c ≤ 1) : (2 : ℝ) ^ c ≤ 2 := by
  calc (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 2 := Real.rpow_one 2

lemma s123_θ_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) {n : ℕ} (hL : 0 ≤ s059L n) :
    s123θ c n + 1 ≤ 4 * (2 : ℝ) ^ (c * s059L n) := by
  unfold s123θ
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * s059L n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hc0 hL)
  have h2 : (2 : ℝ) ^ (c * (s059L n + 1)) ≤ 2 * (2 : ℝ) ^ (c * s059L n) := by
    rw [show c * (s059L n + 1) = c * s059L n + c by ring, Real.rpow_add (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right (s123_two_rpow_le hc) (by positivity)
  linarith

lemma s123_θθ_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1) {n : ℕ} (hL : 0 ≤ s059L n) :
    s123θ c n * s123θ' c n + 1 ≤ 4 * (2 : ℝ) ^ ((1 + c) / 2 * s059L n) := by
  unfold s123θ s123θ'
  rw [← Real.rpow_add (by norm_num)]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + c) / 2 * s059L n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hL)
  have h2 : (2 : ℝ) ^ (c * (s059L n + 1) + (1 - c) / 2 * s059L n) ≤
      2 * (2 : ℝ) ^ ((1 + c) / 2 * s059L n) := by
    rw [show c * (s059L n + 1) + (1 - c) / 2 * s059L n = (1 + c) / 2 * s059L n + c by ring,
      Real.rpow_add (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right (s123_two_rpow_le hc) (by positivity)
  linarith

/-- The explicit bound `G(n) → 1` (without the close term). -/
noncomputable def s123G (c : ℝ) (R : ℕ) (K L ι : ℝ) : ℝ :=
  ι⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
      (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
    (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
        Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) +
      Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2))

set_option maxHeartbeats 1000000 in -- many real estimates, as in `s079_present_half`
/-- **Presence at `p = 1/2`**, `s079_present_half` with `θ = 2^{c(L+1)}`. -/
theorem s123_present_half {F : Type*} (RF : F → F → Prop) (D : (n : ℕ) → S062Data n m R)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) (α : ℕ → ℕ) (ι : ℕ → ℝ) (Cl : ℕ → ℝ)
    (far : (n : ℕ) → (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop)
    [∀ n, DecidableRel (far n)] {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, S079Valid (D n))
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s123θ c n ^ (s062U ω ∩ s062U ω').card)
    (hCl0 : ∀ᶠ n in atTop, 0 ≤ Cl n)
    (hclose : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s,
      ∑ ω' ∈ (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω'),
        pr (1 / 2) (fun x => (D n).Good ω x ∧ (D n).Good ω' x) ≤ pr (1 / 2) ((D n).Good ω) * Cl n)
    (hE : ∀ᶠ n in atTop, 0 < s062Elow (1 / 2) (D n) (α n) (ι n))
    (hClE : Tendsto (fun n => Cl n / s062Elow (1 / 2) (D n) (α n) (ι n)) atTop (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set G := fun n : ℕ => s123G c R K (s059L n) (ι n) + Cl n / Elow n with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (8 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
      (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (8 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-((1 - c) * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 * (1 - c) / 4 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have := hA.add hClE
    have h10 : (1 : ℝ) + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => rfl
  refine s062_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap ?_ G ?_ hG1 hEv
  · -- `E W > 0`
    filter_upwards [hE, hπ] with n hpos hπn
    calc 0 < Elow n := hpos
      _ ≤ ex (1 / 2) (s062W (D n)) := by
          rw [s062_ex_W]
          simp only [Elow, s062Elow]
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ω hω => hπn ω hω
  · -- the ratio is at most `G`
    have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
    have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
    have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
    have e4 := s062_ev_small 2 (b := (1 - c) / 2) (by linarith) (8 * K ^ 2) (c := 1) one_pos
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hCl0, hclose, hE, e1, e2, e3, e4, e7,
      eventually_ge_atTop 1] with n hv hαn hι0n hπn htn hεn hΛn hCl0n hclosen hEn h1 h2 h3 h4 h7 hn
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set e0 := s062e0 (1 - 1 / 2) (D n).s (D n).rq with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have ht2 : (t : ℝ) ^ 2 < n := by
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have h2' : K ^ 2 * L ^ 2 ≤ 1 / 2 * n := by
        rw [← hinv] at h2
        have hn' : (n : ℝ) ≠ 0 := hn0.ne'
        calc K ^ 2 * L ^ 2 = K ^ 2 * (L ^ 2 * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
          _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith
    have h2t : 2 * t ≤ n := by
      have : 2 * (t : ℝ) ≤ n := by
        have h3' : 2 * K * L ≤ 1 / 2 * n := by
          rw [← hinv] at h3
          have hn' : (n : ℝ) ≠ 0 := hn0.ne'
          calc 2 * K * L = 2 * K * (L * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
            _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h3 hn0.le
        nlinarith
      exact_mod_cast this
    -- `e₀`
    set ε := K * L / n with hεdef
    have hε0 : 0 ≤ ε := by positivity
    have hx : (R : ℝ) * ε ≤ 1 / 2 := by
      rw [hεdef, div_eq_mul_inv, hinv]
      have : (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) ≤ 4 * R * K * (L * (2 : ℝ) ^ (-L)) := by
        have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
        nlinarith
      linarith
    have he0ge : 1 - R * ε ≤ e0 := s062_e0_ge (by norm_num) (by norm_num) _ _ hεn
    have he0h : 1 / 2 ≤ e0 := by linarith
    have he0 : 0 < e0 := by linarith
    have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
    -- the ratio bound
    have hθ : 0 ≤ s123θ c n := by unfold s123θ; positivity
    have hθ' : 1 ≤ s123θ' c n := by
      unfold s123θ'; exact Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hL0)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s123θ c n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := s079_ratio_le (D n) hv (by norm_num) (by norm_num) hαn hι0n hπn he0 (s062x0 n)
      hε0 hεn hθ hθ' (far n) hΛ' hCl0n hclosen h2t ht2
    refine hr.trans ?_
    simp only [G, s123G]
    rw [← he0def]
    -- the pieces
    have hp1 : e0⁻¹ ^ (2 * t) ≤ Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) := by
      have hxR : (R : ℝ) * ε ≤ 1 / 2 := hx
      have h1' : e0⁻¹ ≤ (1 - R * ε)⁻¹ := inv_anti₀ (by nlinarith) he0ge
      have h2' := s062_inv_le_exp (by positivity) hxR
      calc e0⁻¹ ^ (2 * t) ≤ (Real.exp (2 * (R * ε))) ^ (2 * t) :=
            pow_le_pow_left₀ (by positivity) (h1'.trans h2') _
        _ = Real.exp (4 * t * (R * ε)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            rw [hεdef, div_eq_mul_inv, hinv]
            have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
            have e : 4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) =
                4 * (K * L) * (R * (K * L * (2 : ℝ) ^ (-L))) := by ring_nf
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) this
    have hp2 : (t : ℝ) ^ 2 / n ≤ K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
      rw [div_eq_mul_inv, hinv]
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have e : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        ring_nf
      rw [e]; exact mul_le_mul_of_nonneg_right this h2L.le
    have hb1 : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) < 1 := by
      have : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-L)) := by
        ring_nf
      rw [this]; linarith
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by linarith
    -- `D₁`
    have hD1 : s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 ≤
        Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have hx0 : (2 : ℝ) ^ s062x0 n ≤ (2 : ℝ) ^ (L / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, hεdef]
      have hnε : (n : ℝ) * (K * L / n) ^ 2 = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        rw [← hinv]; field_simp
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ((K * L / n) ^ 2 * 2 ^ s062x0 n) / e0 ^ 2)
          = (R : ℝ) ^ 2 * ((n : ℝ) * (K * L / n) ^ 2) * 2 ^ s062x0 n * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 2) * 4 := by
            rw [hnε]; gcongr
        _ = 4 * R ^ 2 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L / 2))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `Q₁`
    have hnt : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * t : ℝ) ≤ n := by exact_mod_cast h2t
      linarith
    have hntpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by linarith
    have hQ : ∀ z : ℝ, 0 ≤ z → (((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (2 * t * (t * z + t) / n) := by
      intro z hz
      have e : ((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ) = 1 + (t * z + t) / ((n - t : ℕ) : ℝ) := by
        have hne : ((n - t : ℕ) : ℝ) ≠ 0 := hntpos.ne'
        field_simp
        rw [Nat.cast_sub (by omega)]; ring
      rw [e]
      refine (one_add_pow_le_exp (by positivity) t).trans (Real.exp_le_exp.2 ?_)
      have : (t * z + t) / ((n - t : ℕ) : ℝ) ≤ 2 * ((t * z + t) / n) := by
        rw [div_le_iff₀ hntpos]
        rw [show 2 * ((t * z + t) / (n : ℝ)) * ((n - t : ℕ) : ℝ) =
          (t * z + t) * (2 * ((n - t : ℕ) : ℝ) / n) by field_simp]
        have : 1 ≤ 2 * ((n - t : ℕ) : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
        have h0 : 0 ≤ (t : ℝ) * z + t := by positivity
        nlinarith
      rw [show 2 * (t : ℝ) * (t * z + t) / n = t * (2 * ((t * z + t) / n)) by ring]
      exact mul_le_mul_of_nonneg_left this ht0
    have hθ2 : s123θ c n + 1 ≤ 4 * (2 : ℝ) ^ (c * L) := s123_θ_le hc0 hc1.le hL0
    have hQ1 : (((n : ℝ) + t * s123θ c n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s123θ c n + t) / n = 2 * t ^ 2 * (s123θ c n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s123θ c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ (c * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (c * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `D₂ Q₂ / θ'^{x₀+1}`
    have hD2 : s062Dl R n ε e0 ≤ Real.exp (4 * R ^ 2 * K * L) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ε / e0 ^ 2) = (R : ℝ) ^ 2 * (n * ε) * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K * L) * 4 := by
            rw [hεdef, show (n : ℝ) * (K * L / n) = K * L by field_simp]; gcongr
        _ = _ := by ring
    have hQ2 : (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s123θ c n * s123θ' c n) + t) / n =
          2 * t ^ 2 * (s123θ c n * s123θ' c n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s123θ c n * s123θ' c n + 1 ≤ 4 * (2 : ℝ) ^ ((1 + c) / 2 * L) :=
        s123_θθ_le hc0 hc1.le hL0
      calc 2 * (t : ℝ) ^ 2 * (s123θ c n * s123θ' c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ ((1 + c) / 2 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ ((1 + c) / 2 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) / 2 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) ≤ s123θ' c n ^ (s062x0 n + 1) := by
      unfold s123θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : (1 - c) / 2 * L * (L / 2) ≤ (1 - c) / 2 * L * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg (by linarith) hL0)
      have := mul_le_mul_of_nonneg_left this hl2.le
      push_cast at this ⊢
      nlinarith
    have hp6 : s062Dl R n ε e0 / s123θ' c n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2) := by
      have hpos : 0 < s123θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s123θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) *
            Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elow n := by
      simp only [Elow, s062Elow]; positivity
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s123θ c n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s123θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s123θ c n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s123θ' c n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s123θ c n * s123θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s123θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have e_cl : Cl n / s062Elow (1 / 2) (D n) (α n) (ι n) = Cl n / Elow n := rfl
    rw [e_cl]
    linarith

end Modal.Random
