import Maths.Random.S118Core

/-!
# S118, part 3: the sizes and the first moment

The sizes (`L = log₂ n`): `|Q| = k`, `|R| = c` as for frame 30639 (`n 2^{-k} ∈ [√2 L, 2√2 L]`,
`n 2^{-c} ∈ [L/√2, √2 L]`, so `c = k + 1`, the book's `r = q + 1` with `ρ = n 2^{-r}`), and
`|T| = b = ⌊2L/5⌋` (the book's `t = ⌊0.4 L⌋`); `M = j = ⌈L⌉`.

**The first moment** (`s118_Elow_ge`): `E_low ≥ e^{L/5 - 13 ln L - 31}`. As in the book,
`E W'' ≥ (1/8) C(n,k) (2^{-c})^k · C(n,c) (2^{-k})^c · C(n,b) (2^{-k})^b · e₀^n`, and with
`γ = n 2^{-k}/L ∈ [√2, 2√2]`, `β = n 2^{-c}/L ∈ [1/√2, √2]` the exponent is at least
`L ((1 + ln β - β) + (7/5)(1 + ln γ - (5/7) γ) + (2/5) ln 2) - O(log L)`, and
`1 + ln β - β ≥ -0.07`, `1 + ln γ - (5/7)γ ≥ 0.019` (concavity, the values at the ends), so the
bracket is at least `0.23 > 1/5`. (The book has `0.325`, using `L/b ≥ 2.5` where this uses
`L/b ≥ 2`, and treats `ρ = β` and `γ = 2β` together; any positive constant is enough here.)

`s118_ClE`: the close term `Cl = 8M ι⁻¹ e₀^{-(c+k)}` is `O(L)`, so `Cl / E_low → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The data at size `n` -/

/-- `|T| = ⌊2L/5⌋`. -/
noncomputable def s118b (n : ℕ) : ℕ := ⌊2 / 5 * s059L n⌋₊

/-- The total size `t = k + c + b`. -/
noncomputable def s118t (n : ℕ) : ℕ := s062k30639 n + s062c30639 n + s118b n

/-- The configurations at size `n`. -/
noncomputable def s118Dn (n : ℕ) : S062Data n 4 2 :=
  s118D n (s062k30639 n) (s062c30639 n) (s118b n)

/-- The number of forbidden arrows `2ck + bk`. -/
def s118α (k c b : ℕ) : ℕ := 2 * c * k + b * k

noncomputable def s118αn (n : ℕ) : ℕ := s118α (s062k30639 n) (s062c30639 n) (s118b n)

/-- `ι = (1 - 3L/n)^{2t} (1 - 2^{-b})^t`. -/
noncomputable def s118ι (n : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (2 * s118t n) * (1 - (1 / 2 : ℝ) ^ s118b n) ^ s118t n

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})`. -/
noncomputable def s118e0 (n : ℕ) : ℝ :=
  s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s118b n, 0] s118rq

/-- The lower bound for the first moment. -/
noncomputable def s118Elow (n : ℕ) : ℝ := s062Elow (1 / 2) (s118Dn n) (s118αn n) (s118ι n)

/-- The close term `Cl = 8M ι⁻¹ e₀^{-(c+k)}`. -/
noncomputable def s118Cl (n : ℕ) : ℝ :=
  8 * s062j30639 n * (s118ι n)⁻¹ * (s118e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)

/-! ## The size of `T` -/

lemma s118_b_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s118b n ∧ (s118b n : ℝ) ≤ 2 / 5 * s059L n ∧
    2 / 5 * s059L n - 1 ≤ s118b n ∧ (1 / 2 : ℝ) ^ s118b n ≤ 2 * (2 : ℝ) ^ (-(2 / 5 * s059L n)) := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 5] with n hL
  have h0 : 0 ≤ 2 / 5 * s059L n := by positivity
  have hf := Nat.floor_le h0
  have hf' := Nat.lt_floor_add_one (2 / 5 * s059L n)
  unfold s118b
  refine ⟨Nat.le_floor (by push_cast; linarith), hf, by linarith, ?_⟩
  have := s062_half_pow_le (i := ⌊2 / 5 * s059L n⌋₊) (x := 2 / 5 * s059L n - 1) (by linarith)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
  refine this.trans (le_of_eq ?_)
  rw [show -(2 / 5 * s059L n - 1) = -(2 / 5 * s059L n) + 1 by ring,
    Real.rpow_add (by norm_num), Real.rpow_one]; ring

/-- `t ≤ 3L`, `b ≤ L`, `b ≤ M`. -/
lemma s118_t_le : ∀ᶠ n : ℕ in atTop, ((s118t n : ℕ) : ℝ) ≤ 3 * s059L n ∧
    s118b n ≤ s062j30639 n ∧ s062k30639 n ≤ s062j30639 n ∧ s062c30639 n ≤ s062j30639 n := by
  filter_upwards [s062_sizes30639, s118_b_facts, s059_tendsto_L.eventually_ge_atTop 1]
    with n hs hb hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -, ⟨j1, -⟩⟩ := hs
  obtain ⟨-, b2, -, -⟩ := hb
  refine ⟨by unfold s118t; push_cast; linarith, ?_, ?_, ?_⟩
  · have : (s118b n : ℝ) ≤ s062j30639 n := by linarith
    exact_mod_cast this
  · exact_mod_cast k2.trans j1
  · exact_mod_cast c2.trans j1

/-! ## `e₀` and `ι` -/

lemma s118_e0_eq (n : ℕ) : s118e0 n =
    (1 - (1 / 2 : ℝ) ^ s062k30639 n) * (1 - (1 / 2 : ℝ) ^ s062c30639 n) := by
  have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [s118e0, s062e0, Fin.prod_univ_two, s118rq, h, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- `2^{-|X|} ≤ 3L/n` for the two requirement sets. -/
lemma s118_eps : ∀ᶠ n : ℕ in atTop, ∀ r : Fin 2,
    (1 - 1 / 2 : ℝ) ^ (![s062k30639 n, s062c30639 n, s118b n, 0] : Fin 4 → ℕ) (s118rq r).1 ≤
      3 * s059L n / n := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hs hL hn
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, -, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro r
  rw [hq, le_div_iff₀ hn0]
  fin_cases r
  · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 3 * s059L n; nlinarith

/-- `e₀ > 0` and `e₀⁻¹^{c+k} ≤ 3`. -/
lemma s118_e0_facts : ∀ᶠ n : ℕ in atTop, 0 < s118e0 n ∧
    (s118e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) ≤ 3 := by
  filter_upwards [s118_eps, s062_sizes30639, s062_ev_small 2 (b := 1) one_pos 60 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hε hs h60 hL hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h60' : 60 * s059L n ^ 2 ≤ n := by
    have : 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h60
    rw [one_mul, ← hinv] at this
    have e : 60 * s059L n ^ 2 = 60 * (s059L n ^ 2 * (n : ℝ)⁻¹) * n := by field_simp
    rw [e]; nlinarith
  have hx : (6 : ℝ) * s059L n / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; nlinarith
  have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
    ![s062k30639 n, s062c30639 n, s118b n, 0] s118rq hε
  push_cast at h
  have he : 1 - 6 * s059L n / n ≤ s118e0 n := by
    unfold s118e0; rw [show (6 : ℝ) * s059L n / n = 2 * (3 * s059L n / n) by ring]; exact h
  have hx0 : (0 : ℝ) ≤ 6 * s059L n / n := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : (s118e0 n)⁻¹ ≤ Real.exp (2 * (6 * s059L n / n)) :=
    (inv_anti₀ (by linarith) he).trans (s062_inv_le_exp hx0 hx)
  have hck : ((s062c30639 n + s062k30639 n : ℕ) : ℝ) ≤ 2 * s059L n := by push_cast; linarith
  calc (s118e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ Real.exp (2 * (6 * s059L n / n)) ^ (s062c30639 n + s062k30639 n) :=
        pow_le_pow_left₀ (by have : 0 < s118e0 n := by linarith
                             positivity) h1 _
    _ = Real.exp (((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (6 * s059L n / n))) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc ((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (6 * s059L n / n))
            ≤ 2 * s059L n * (2 * (6 * s059L n / n)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = 24 * s059L n ^ 2 / n := by ring
          _ ≤ 1 := by rw [div_le_one hn0]; nlinarith
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- **`ι → 1`.** -/
lemma s118_ι_tendsto : Tendsto s118ι atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 18 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) -
      6 * (s059L n ^ 1 * (2 : ℝ) ^ (-(2 / 5 * s059L n)))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (s062_tendsto_L_pow 2 one_pos 18)).sub
      (s062_tendsto_L_pow 1 (by norm_num : (0 : ℝ) < 2 / 5) 6)
  have hx : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 * s059L n / n ∧ 3 * s059L n / n ≤ 1 := by
    filter_upwards [s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1] with n hL h3 hn
    have hinv := s062_inv_n hn
    refine ⟨by positivity, ?_⟩
    rw [div_eq_mul_inv, hinv]
    have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
    simp only [one_mul] at this
    have h : s059L n ≤ s059L n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hx, s118_t_le, s118_b_facts, eventually_ge_atTop 1] with n hx ht hb hn
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨b1, -, -, b4⟩ := hb
    have hinv := s062_inv_n hn
    set L := s059L n
    have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    set t := s118t n
    have ht' := ht.1
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s118b n := by positivity
    have hy1 : (1 / 2 : ℝ) ^ s118b n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := one_sub_pow_ge hx1 (2 * t)
    have h2 := one_sub_pow_ge hy1 t
    have e1 : ((2 * t : ℕ) : ℝ) * (3 * L / n) ≤ 18 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
      rw [one_mul, ← hinv, div_eq_mul_inv]; push_cast
      have := mul_le_mul_of_nonneg_right ht' (by positivity : (0 : ℝ) ≤ 6 * L * (n : ℝ)⁻¹)
      nlinarith
    have e2 : (t : ℝ) * (1 / 2 : ℝ) ^ s118b n ≤ 6 * (L ^ 1 * (2 : ℝ) ^ (-(2 / 5 * L))) := by
      rw [pow_one]
      calc (t : ℝ) * (1 / 2 : ℝ) ^ s118b n ≤ (3 * L) * (2 * (2 : ℝ) ^ (-(2 / 5 * L))) :=
            mul_le_mul ht' b4 hy0 (by positivity)
        _ = _ := by ring
    have hA : 0 ≤ 1 - ((2 * t : ℕ) : ℝ) * (3 * L / n) ∨
        1 - ((2 * t : ℕ) : ℝ) * (3 * L / n) < 0 := le_or_gt _ _
    have hp1 : 0 ≤ (1 - 3 * L / n) ^ (2 * t) := pow_nonneg (by linarith) _
    have hp2 : (1 - 3 * L / n) ^ (2 * t) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq1 : 0 ≤ (1 - (1 / 2 : ℝ) ^ s118b n) ^ t := pow_nonneg (by linarith) _
    unfold s118ι
    change 1 - 18 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) - 6 * (L ^ 1 * (2 : ℝ) ^ (-(2 / 5 * L))) ≤
      (1 - 3 * L / n) ^ (2 * t) * (1 - (1 / 2 : ℝ) ^ s118b n) ^ t
    have hd0 : (0 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) ^ s118b n := by positivity
    have k1 := mul_le_mul_of_nonneg_left h2 hp1
    have k2 := mul_le_of_le_one_left hd0 hp2
    have k3 : (1 - 3 * L / n) ^ (2 * t) * (1 - (t : ℝ) * (1 / 2 : ℝ) ^ s118b n) =
        (1 - 3 * L / n) ^ (2 * t) - (1 - 3 * L / n) ^ (2 * t) * ((t : ℝ) * (1 / 2 : ℝ) ^ s118b n) :=
      by ring
    linarith
  · filter_upwards [hx] with n hx
    unfold s118ι
    have hy1 : (1 / 2 : ℝ) ^ s118b n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s118b n := by positivity
    have hp2 : (1 - 3 * s059L n / n) ^ (2 * s118t n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq2 : (1 - (1 / 2 : ℝ) ^ s118b n) ^ s118t n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq1 : 0 ≤ (1 - (1 / 2 : ℝ) ^ s118b n) ^ s118t n := pow_nonneg (by linarith) _
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp2 hq2 hq1 (by norm_num)
      _ = 1 := one_mul 1

/-! ## The first moment -/

/-- `E_low ≥ (1 - t²/n) ι · C(n,k) (2^{-c})^k · C(n,c) (2^{-k})^c · C(n,b) (2^{-k})^b · e₀^n`. -/
lemma s118_Elow_prod {n k c b : ℕ} (hn : 1 ≤ n) (ht2 : ((k + c + b : ℕ) : ℝ) ^ 2 ≤ n)
    {ι : ℝ} (hι : 0 ≤ ι) :
    (1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n) * ι *
      ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) *
      ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) *
      s062e0 (1 - 1 / 2) ![k, c, b, 0] s118rq ^ n ≤
      s062Elow (1 / 2) (s118D n k c b) (s118α k c b) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q ![k, c, b, 0] s118rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s118D n k c b).s hn
  have hprod : ∏ a, (n.choose ((s118D n k c b).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose b := by
    simp [s118D, Fin.prod_univ_four]
  have hsum : ∑ a, ((s118D n k c b).s a : ℝ) = ((k + c + b : ℕ) : ℝ) := by
    simp [s118D, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  have ht : ∑ a, (s118D n k c b).s a = k + c + b := by simp [s118D, Fin.sum_univ_four]
  rw [ht]
  have hα : q ^ s118α k c b = ((1 / 2 : ℝ) ^ c) ^ k * ((1 / 2 : ℝ) ^ k) ^ c *
      ((1 / 2 : ℝ) ^ k) ^ b := by
    unfold s118α
    rw [hq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add]
    congr 1; ring
  rw [hα]
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + b)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s118D n k c b).s).card : ℝ)
  set P := ((1 / 2 : ℝ) ^ c) ^ k * ((1 / 2 : ℝ) ^ k) ^ c * ((1 / 2 : ℝ) ^ k) ^ b
  have hP : 0 ≤ P := by positivity
  set X := (n.choose k : ℝ) * n.choose c * n.choose b
  set F := 1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n
  have hrq : (s118D n k c b).rq = s118rq := rfl
  have hs : (s118D n k c b).s = ![k, c, b, 0] := rfl
  rw [hrq, hs]
  calc F * ι * ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) * ((n.choose c : ℝ) *
        ((1 / 2 : ℝ) ^ k) ^ c) * ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) * e0 ^ n
      = (X * F) * (P * ι * e0 ^ n) := by ring
    _ ≤ N * (P * ι * e0 ^ (n - (k + c + b))) := by
        refine mul_le_mul (by simpa [hs] using hcfg) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (by positivity)

/-- `1 + ln γ - (5/7) γ ≥ 0.019` on `[√2, 2√2]`. -/
lemma s118_f4_ge {γ : ℝ} (h1 : √2 ≤ γ) (h2 : γ ≤ 2 * √2) :
    19 / 1000 ≤ 1 + Real.log γ - 5 / 7 * γ := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hm := s062_g_min (a := 5 / 7) (by norm_num) (by positivity) h1 h2
  rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2] at hm
  refine le_trans ?_ hm
  rw [le_min_iff]; constructor <;> nlinarith

/-- The exponent of `E W''` (real-number step). -/
lemma s118_exp {L ℓ k c b γ β l2 : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * (1 + ℓ) ≤ c) (hb : 2 / 5 * L - 1 ≤ b)
    (g1 : 1 ≤ 1 + Real.log γ) (g3 : 1 + Real.log γ ≤ 3) (b0 : 0 ≤ 1 + Real.log β)
    (b2 : 1 + Real.log β ≤ 2) (hl2 : 693 / 1000 ≤ l2) (hl2' : l2 ≤ 7 / 10)
    (f2 : -7 / 100 ≤ 1 + Real.log β - β) (f4 : 19 / 1000 ≤ 1 + Real.log γ - 5 / 7 * γ) :
    L / 5 - 10 * ℓ - 18 ≤ k * (1 + Real.log β) + c * (1 + Real.log γ) +
      b * (1 + l2 + Real.log γ) - (γ + β) * L := by
  have h1 : 0 ≤ (k - (L - 2 * (2 + ℓ))) * (1 + Real.log β) := mul_nonneg (by linarith) b0
  have h2 : 0 ≤ (2 * (2 + ℓ)) * (2 - (1 + Real.log β)) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (c - (L - 2 * (1 + ℓ))) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (2 * (1 + ℓ)) * (3 - (1 + Real.log γ)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (b - (2 / 5 * L - 1)) * (1 + l2 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ L * ((1 + Real.log β - β) + 7 / 5 * (1 + Real.log γ - 5 / 7 * γ) +
    2 / 5 * l2 - 1 / 5) := mul_nonneg hL (by linarith)
  nlinarith

-- many real-number estimates in one proof (as in `s062_Elow30639_ev`)
set_option maxHeartbeats 1600000 in
/-- **The first moment**: `E_low ≥ e^{L/5 - 13 ln L - 31}`. -/
theorem s118_Elow_ge : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 5 - 13 * Real.log (s059L n) - 31) ≤ s118Elow n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e1 := s062_ev_small 2 (b := 1) one_pos 200 (c := 1) one_pos
  have e2 := s062_ev_small 1 (b := 2 / 5) (by norm_num) 24 (c := 1) one_pos
  filter_upwards [s062_sizes30639, s118_b_facts, s118_t_le, e1, e2,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hs hb ht h1 h2 hL100 hn
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨c1, c2, c3, c4, c5⟩, -, -⟩ := hs
  obtain ⟨b1, b2, b3, b4⟩ := hb
  set L := s059L n with hL
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s118b n
  have h1' : 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : 200 * L ^ 2 ≤ n := by
    have e : 200 * L ^ 2 = 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; linarith)
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L + 1 → 2 * s ^ 2 ≤ n := by
    intro s hs
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast; nlinarith
    exact_mod_cast this
  -- the parameters
  set γ := (n : ℝ) * (1 / 2 : ℝ) ^ k / L with hγ
  set β := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hβ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hβ1 : √2 / 2 ≤ β := by rw [hβ, le_div_iff₀ hL0]; linarith
  have hβ2 : β ≤ √2 := by rw [hβ, div_le_iff₀ hL0]; linarith
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ]; field_simp
  have hβn : (n : ℝ) * (1 / 2 : ℝ) ^ c = β * L := by rw [hβ]; field_simp
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lb0 : 0 ≤ 1 + Real.log β := by
    have h := Real.log_le_log (by positivity) hβ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at h; linarith
  have lb2 : 1 + Real.log β ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β); linarith
  -- the factors
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ c) (ρ := β) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hβn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    c1 (hsn c (by linarith)) (by linarith) hγn c2
  have Tb := s062_T_ge (n := n) (s := b) (x := (1 / 2 : ℝ) ^ k) (ρ := 2 * γ) (L := L / 2)
    (by positivity) b1 (hsn b (by linarith)) (by linarith) (by rw [hγn]; ring) (by linarith)
  have hlog2γ : Real.log (2 * γ) = Real.log 2 + Real.log γ :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hlog2γ] at Tb
  -- `e₀^n`
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L → (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤
      1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ 9 * L ^ 2 := by
      have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
      nlinarith
    nlinarith
  have hE0 : Real.exp (-(γ + β) * L - 1) ≤ s118e0 n ^ n := by
    rw [s118_e0_eq, mul_pow]
    have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
    have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c c1) n
    have q1 := hx3 k (by nlinarith)
    have q2 := hx3 c (by nlinarith)
    have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
      intro s
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) n
    have hprod := mul_le_mul a1 a2 (Real.exp_pos _).le (hp k)
    refine le_trans ?_ hprod
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    nlinarith [hγn, hβn, q1, q2]
  -- `(1 - t²/n) ι ≥ 1/8`
  have ht' : ((k + c + b : ℕ) : ℝ) ≤ 3 * L := ht.1
  have ht0 : (0 : ℝ) ≤ ((k + c + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht2 : ((k + c + b : ℕ) : ℝ) ^ 2 ≤ n / 2 := by nlinarith
  have hFι : 1 / 8 ≤ (1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n) * s118ι n := by
    have h3L : 3 * L / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hb' := one_sub_pow_ge h3L (2 * (k + c + b))
    have h5 : ((2 * (k + c + b) : ℕ) : ℝ) * (3 * L / n) ≤ 1 / 2 := by
      have : ((2 * (k + c + b) : ℕ) : ℝ) = 2 * ((k + c + b : ℕ) : ℝ) := by push_cast; ring
      rw [this, mul_div_assoc', div_le_iff₀ hn0]
      nlinarith
    have hy1 : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb'' := one_sub_pow_ge hy1 (k + c + b)
    have h6 : ((k + c + b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b ≤ 1 / 2 := by
      have h24 : 24 * (L ^ 1 * (2 : ℝ) ^ (-(2 / 5 * L))) ≤ 1 := h2
      rw [pow_one] at h24
      have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
      calc ((k + c + b : ℕ) : ℝ) * (1 / 2 : ℝ) ^ b ≤ 3 * L * (2 * (2 : ℝ) ^ (-(2 / 5 * L))) :=
            mul_le_mul ht' b4 hy0 (by positivity)
        _ ≤ 1 / 2 := by nlinarith
    have hι1 : 1 / 2 ≤ (1 - 3 * L / n) ^ (2 * (k + c + b)) := by linarith
    have hι2 : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ b) ^ (k + c + b) := by linarith
    have hfr : 1 / 2 ≤ 1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n := by
      rw [le_sub_comm, div_le_iff₀ hn0]; linarith
    have hι : 1 / 4 ≤ s118ι n := by
      unfold s118ι
      calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul hι1 hι2 (by norm_num) (by linarith)
    calc (1 / 8 : ℝ) = 1 / 2 * (1 / 4) := by norm_num
      _ ≤ _ := mul_le_mul hfr hι (by norm_num) (by linarith)
  have hι0 : 0 ≤ s118ι n := by
    unfold s118ι
    have h3L : 3 * L / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hy1 : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ 3 * L / n := by positivity
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have hlow := s118_Elow_prod (k := k) (c := c) (b := b) hn (by linarith) hι0
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (L + 1))
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlb : Real.log (2 * Real.exp 1 * b) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hLg := s062_Lg_le (L := L) (by linarith only [hL100])
  have h8 : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hex := s118_exp (L := L) (ℓ := Real.log L) (k := k) (c := c) (b := b) (γ := γ) (β := β)
    (l2 := Real.log 2) hL0.le (by linarith only [hlog1]) (by linarith only [k3])
    (by linarith only [c3]) b3 lg1 lg3 lb0 lb2 (by linarith) (by linarith)
    (s062_f2_ge hβ1 hβ2) (s118_f4_ge hγ1 hγ2)
  set E0 := s118e0 n ^ n
  set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k
  set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
  set Tb' := (n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b
  have hE0' : 0 ≤ E0 := le_trans (Real.exp_pos _).le hE0
  have hprod : Real.exp (k * (1 + Real.log β) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (b * (1 + (Real.log 2 + Real.log γ)) - Real.log (2 * Real.exp 1 * b)) *
      Real.exp (-(γ + β) * L - 1) ≤ Tk' * Tc' * Tb' * E0 :=
    mul_le_mul (mul_le_mul (mul_le_mul Tk Tc (Real.exp_pos _).le (by positivity)) Tb
      (Real.exp_pos _).le (by positivity)) hE0 (Real.exp_pos _).le (by positivity)
  have hP : 0 ≤ Tk' * Tc' * Tb' * E0 := by positivity
  have hlow' : 1 / 8 * (Tk' * Tc' * Tb' * E0) ≤ s118Elow n := by
    refine le_trans ?_ hlow
    calc 1 / 8 * (Tk' * Tc' * Tb' * E0)
        ≤ (1 - ((k + c + b : ℕ) : ℝ) ^ 2 / n) * s118ι n * (Tk' * Tc' * Tb' * E0) :=
          mul_le_mul_of_nonneg_right hFι hP
      _ = _ := by unfold E0 s118e0; ring
  refine le_trans ?_ hlow'
  rw [show (1 / 8 : ℝ) = Real.exp (-Real.log 8) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e3 : (b : ℝ) * (1 + (Real.log 2 + Real.log γ)) = b * (1 + Real.log 2 + Real.log γ) := by
    ring
  rw [e3]
  linarith only [hex, hlk, hlc, hlb, hLg, h8]

/-! ## `Cl / E_low → 0` -/

lemma s118_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 < s118ι n :=
  s118_ι_tendsto.eventually (lt_mem_nhds (by norm_num))

lemma s118_Cl_le : ∀ᶠ n : ℕ in atTop, 0 ≤ s118Cl n ∧ s118Cl n ≤ 48 * (s059L n + 1) := by
  filter_upwards [s118_e0_facts, s118_ι_half, s062_sizes30639, eventually_ge_atTop 1]
    with n he hι hs hn
  obtain ⟨-, -, -, ⟨-, j2⟩⟩ := hs
  have hL0 : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hι0 : 0 < s118ι n := by linarith
  have hinvι : (s118ι n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hι0 (by norm_num)]; linarith
  have he0 := he.1
  have hpos : (0 : ℝ) ≤ (s118e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) := by positivity
  unfold s118Cl
  refine ⟨by positivity, ?_⟩
  have hj : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2.le
  have : 0 ≤ (s118ι n)⁻¹ := by positivity
  calc 8 * (s062j30639 n : ℝ) * (s118ι n)⁻¹ * (s118e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ 8 * (s059L n + 1) * 2 * 3 := by
        have a1 : 8 * (s062j30639 n : ℝ) * (s118ι n)⁻¹ ≤ 8 * (s059L n + 1) * 2 :=
          mul_le_mul (by linarith) hinvι this (by linarith)
        exact mul_le_mul a1 he.2 hpos (by linarith)
    _ = 48 * (s059L n + 1) := by ring

/-- **`Cl / E_low → 0`.** -/
lemma s118_ClE : Tendsto (fun n => s118Cl n / s118Elow n) atTop (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 1 / 10) (by norm_num) 13 31).comp s059_tendsto_L
  have hlim : Tendsto (fun n : ℕ => 48 * Real.exp (-(1 / 10 * s059L n -
      13 * Real.log (s059L n) ^ 2 - 31))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul 48)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s118_Cl_le, s118_Elow_ge] with n h1 h2
    exact div_nonneg h1.1 ((Real.exp_pos _).le.trans h2)
  · filter_upwards [s118_Cl_le, s118_Elow_ge, s059_tendsto_L.eventually_ge_atTop 200]
      with n h1 h2 hL
    set L := s059L n
    have hE0 : 0 < Real.exp (L / 5 - 13 * Real.log L - 31) := Real.exp_pos _
    have hq := Real.quadratic_le_exp_of_nonneg (x := L / 10) (by positivity)
    have hL1 : L + 1 ≤ Real.exp (L / 10) := by nlinarith
    have hlog1 : 1 ≤ Real.log L := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9; linarith)
    have hsq : Real.log L ≤ Real.log L ^ 2 := le_self_pow₀ hlog1 (by norm_num)
    calc s118Cl n / s118Elow n
        ≤ 48 * Real.exp (L / 10) / Real.exp (L / 5 - 13 * Real.log L - 31) :=
          div_le_div₀ (by positivity) (h1.2.trans (by linarith)) hE0 h2
      _ = 48 * Real.exp (-(1 / 10 * L - 13 * Real.log L - 31)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
      _ ≤ 48 * Real.exp (-(1 / 10 * L - 13 * Real.log L ^ 2 - 31)) := by
          gcongr

end Modal.Random
