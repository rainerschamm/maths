import Maths.Random.S104Eng

/-!
# S104, part 7: the ratio and presence at `p = 1/2` (generic)

Copies of `s143_ratio_le` and `s143_present_half` (`Maths/Random/S143Eng.lean`) adapted to the
engine `s104_ex_W_sq_le`:

* the close range is `(i₂, i₃]` (`s104Cl`), and the pairs with `i₃ < |S ∩ S'| < k` are excluded
  by a hypothesis;
* the pairs with the same first set are a separate term `s104Same` (the sum over all of them of
  `Pr(Good ω ∧ Good ω')`);
* in `s104_present_half` the hypothesis `E_low / M → ∞` of `s143_present_half` is dropped (for
  frame 16119775 the multiplicity `M = C(b,m) C(r,d)` is larger than `E_low`); instead the close
  term `Cl / (ι E_low / M)` and the same-seed term `Same / E_low²` are asked to tend to `0`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The close sum over `i₂ < i ≤ i₃`. -/
noncomputable def s104Cl (p : ℝ) (n k t i₂ i₃ : ℕ) (e : ℝ) : ℝ :=
  ∑ i ∈ Ioc i₂ i₃, (k.choose i : ℝ) *
    ((((t : ℝ) * (1 - p) ^ i + n * (1 - p) ^ (2 * i)) / e) ^ (k - i) / (k - i).factorial)

/-- The pairs of configurations with the same first set. -/
noncomputable def s104Same (p : ℝ) (D : S062Data n m R) : ℝ :=
  ∑ ω ∈ s062Cfg n D.s, ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => ω' D.a0 = ω D.a0),
    pr p (fun x => D.Good ω x ∧ D.Good ω' x)

section ratio

variable (D : S062Data n m R)

/-- **The ratio at a fixed `n`**, with the close range cut at `i₃` and the same-seed pairs. -/
theorem s104_ratio_le {M : ℕ} (hD : S143Val D M) (hM1 : 1 ≤ M) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ i₃ : ℕ) (hi₁ : i₁ < D.s D.a0)
    (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n)
    (hK : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, i₃ < (ω D.a0 ∩ ω' D.a0).card →
      (ω D.a0 ∩ ω' D.a0).card < D.s D.a0 → ∀ x, ¬ (D.Good ω x ∧ D.Good ω' x)) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      s062Mid p n (D.s D.a0) i₁ i₂ / ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)) / M) ^ 2 +
      s104Cl p n (D.s D.a0) (∑ a, D.s a) i₂ i₃ (s062e0 (1 - p) D.s D.rq) /
        (ι * ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)) / M)) +
      s104Same p D / ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a))) ^ 2 := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  have htR : ((t : ℕ) : ℝ) = ∑ a, (D.s a : ℝ) := by rw [ht]; push_cast; rfl
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) ht2
    exact_mod_cast this
  have htn' : t < n := by
    have : ((t : ℕ) : ℝ) < n := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; push_cast; exact_mod_cast hn1
      · have : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast h
          nlinarith
        linarith
    exact_mod_cast this
  set π := q ^ α * ι * e0 ^ (n - t) with hπdef
  have hπ0 : 0 < π := by positivity
  set N := ((s062Cfg n D.s).card : ℝ) with hN
  set Cp := ∏ a, (n.choose (D.s a) : ℝ) with hCp
  have hCp0 : 0 < Cp := Finset.prod_pos fun a _ => by
    have : D.s a ≤ n := (Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _)
      (mem_univ a)).trans htn'.le
    exact_mod_cast Nat.choose_pos this
  have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one (by exact_mod_cast hn1)]; exact ht2
  have hNge := s062_card_cfg_ge D.s hn1
  rw [← hCp, ← htR] at hNge
  have hN0 : 0 < N := lt_of_lt_of_le (mul_pos hCp0 hfrac) hNge
  have hEW : N * π ≤ ex p (s062W D) := by
    rw [s062_ex_W]
    calc N * π = ∑ ω ∈ s062Cfg n D.s, π := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω => hπ ω hω
  have hEW0 : 0 < ex p (s062W D) := lt_of_lt_of_le (mul_pos hN0 hπ0) hEW
  have hmain := s104_ex_W_sq_le D hD hp hp1 hα hι hπ he0 x₀ i₁ i₂ i₃ hi₁ hε0 hε hθ hθ' hΛ htn hK
  rw [← hq, ← he0def, ← hN, ← ht] at hmain
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set Mid := s062Mid p n (D.s D.a0) i₁ i₂
  set Cl := s104Cl p n (D.s D.a0) t i₂ i₃ e0
  set Sm := s104Same p D
  have hMid0 : 0 ≤ Mid := by
    unfold Mid s062Mid
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hCl0 : 0 ≤ Cl := Finset.sum_nonneg fun i _ => by positivity
  have hmain' : ex p (fun x => s062W D x ^ 2) ≤
      N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + (M : ℝ) ^ 2 * Mid +
        M * (ex p (s062W D) / ι * Cl) + Sm := by
    convert hmain using 3 <;> rfl
  -- the far part
  have hP1 := s062_P_le D.s hθ htn'
  have hP2 := s062_P_le D.s hθθ htn'
  rw [← hCp, ← ht, ← htR] at hP1 hP2
  set Q1 := (((n : ℝ) + (t : ℝ) * θ) / ((n - t : ℕ) : ℝ)) ^ t
  set Q2 := (((n : ℝ) + (t : ℝ) * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
  have hnt0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  have hQ1 : 0 ≤ Q1 := by positivity
  have hQ2 : 0 ≤ Q2 := by positivity
  have he2t : e0 ^ (2 * (n - 2 * t)) = e0 ^ (2 * (n - t)) * e0⁻¹ ^ (2 * t) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
    congr 1; omega
  have hfar : N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2
        ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity)
            (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hmid : (M : ℝ) ^ 2 * Mid / ex p (s062W D) ^ 2 ≤ Mid / (N * π / M) ^ 2 := by
    rw [show Mid / (N * π / M) ^ 2 = (M : ℝ) ^ 2 * Mid / (N * π) ^ 2 by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hEW 2)
  have hcl : M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 ≤ Cl / (ι * (N * π / M)) := by
    rw [show M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 =
      M * Cl / (ι * ex p (s062W D)) by field_simp,
      show Cl / (ι * (N * π / M)) = M * Cl / (ι * (N * π)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hEW hι.le)
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun ω' _ =>
    pr_nonneg hp.le hp1.le _
  have hsm : Sm / ex p (s062W D) ^ 2 ≤ Sm / (N * π) ^ 2 :=
    div_le_div_of_nonneg_left hSm0 (by positivity) (pow_le_pow_left₀ (by positivity) hEW 2)
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + (M : ℝ) ^ 2 * Mid +
          M * (ex p (s062W D) / ι * Cl) + Sm) /
          ex p (s062W D) ^ 2 := div_le_div_of_nonneg_right hmain' (by positivity)
    _ = N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 +
        (M : ℝ) ^ 2 * Mid / ex p (s062W D) ^ 2 +
        M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 + Sm / ex p (s062W D) ^ 2 := by
        rw [add_div, add_div, add_div]
    _ ≤ _ := by
        have := add_le_add (add_le_add (add_le_add hfar hmid) hcl) hsm
        convert this using 2

end ratio

set_option maxHeartbeats 1000000 in
-- many real-number estimates in one proof
/-- **Presence at `p = 1/2` from a configuration with multiplicity at most `M`**, with the close
range cut at `i₃` and the same-seed pairs as separate terms. -/
theorem s104_present_half {F : Type*} (RF : F → F → Prop) (D : (n : ℕ) → S062Data n m R)
    (M : ℕ → ℕ) (hM1 : ∀ᶠ n in atTop, 1 ≤ M n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) (α : ℕ → ℕ) (ι : ℕ → ℝ)
    (i₁ i₂ i₃ : ℕ → ℕ)
    {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, S143Val (D n) (M n))
    (hi₁k : ∀ᶠ n in atTop, i₁ n < (D n).s (D n).a0)
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
      (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s184θ c n ^ (s062U ω ∩ s062U ω').card)
    (hKk : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
      i₃ n < (ω (D n).a0 ∩ ω' (D n).a0).card → (ω (D n).a0 ∩ ω' (D n).a0).card < (D n).s (D n).a0 →
        ∀ x, ¬ ((D n).Good ω x ∧ (D n).Good ω' x))
    (hE : ∀ᶠ n in atTop, 0 < s062Elow (1 / 2) (D n) (α n) (ι n))
    (hCl : Tendsto (fun n => s104Cl (1 / 2) n ((D n).s (D n).a0) (∑ a, (D n).s a) (i₂ n) (i₃ n)
      (s062e0 (1 - 1 / 2) (D n).s (D n).rq) /
        (ι n * (s062Elow (1 / 2) (D n) (α n) (ι n) / M n))) atTop (𝓝 0))
    (hSm : Tendsto (fun n => s104Same (1 / 2) (D n) / s062Elow (1 / 2) (D n) (α n) (ι n) ^ 2)
      atTop (𝓝 0))
    (hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      (s062Elow (1 / 2) (D n) (α n) (ι n) / M n) ^ 2) atTop (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set Elm := fun n => Elow n / M n with hElm
  set Mid := fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) with hMiddef
  set Cl3 := fun n => s104Cl (1 / 2) n ((D n).s (D n).a0) (∑ a, (D n).s a) (i₂ n) (i₃ n)
    (s062e0 (1 - 1 / 2) (D n).s (D n).rq) with hCl3
  set Sm := fun n => s104Same (1 / 2) (D n) with hSmdef
  set G := fun n : ℕ => s184G c R K (s059L n) (ι n) (Mid n) (Elm n) - 2 / (ι n * Elm n) +
    Cl3 n / (ι n * Elm n) + Sm n / Elow n ^ 2 with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (4 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
      (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (4 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-((1 - c) * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 * (1 - c) / 4 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have := ((hA.add hMid).add hCl).add hSm
    have h10 : (1 : ℝ) + 0 + 0 + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => by simp only [G, s184G, Elm, Elow, Mid, Cl3, Sm]; ring
  refine s062_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap ?_ G ?_ hG1 hEv
  · -- `E W > 0`
    filter_upwards [hE, hπ] with n hpos' hπn
    calc 0 < Elow n := hpos'
      _ ≤ ex (1 / 2) (s062W (D n)) := by
          rw [s062_ex_W]
          simp only [Elow, s062Elow]
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ω hω => hπn ω hω
  · -- the ratio is at most `G`
    have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
    have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
    have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
    have e4 := s062_ev_small 2 (b := (1 - c) / 2) (by linarith) (4 * K ^ 2) (c := 1) one_pos
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hKk, e1, e2, e3, e4, e7,
      eventually_ge_atTop 1, hM1, hi₁k] with n hv hαn hι0n hπn htn hεn hΛn hKn h1 h2 h3 h4
      h7 hn hMn hi₁n
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set k := (D n).s (D n).a0 with hkdef
    set e0 := s062e0 (1 - 1 / 2) (D n).s (D n).rq with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
    have hkt : (k : ℝ) ≤ t := by
      have : k ≤ t := Finset.single_le_sum (f := (D n).s) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact_mod_cast this
    have hkK : (k : ℝ) ≤ K * L := hkt.trans htn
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
    have hθ : 0 ≤ s184θ c n := by unfold s184θ; positivity
    have hθ' : 1 ≤ s184θ' c n := by
      unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
        (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s184θ c n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := s104_ratio_le (D n) hv hMn (by norm_num) (by norm_num) hαn hι0n hπn he0 (s062x0 n)
      (i₁ n) (i₂ n) (i₃ n) hi₁n hε0 hεn hθ hθ' hΛ' h2t ht2 hKn
    refine hr.trans ?_
    simp only [G, s184G]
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
    have hθ2 : s184θ c n + 1 ≤ 2 * (2 : ℝ) ^ (c * L) := by
      unfold s184θ
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (c * L) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hQ1 : (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s184θ c n + t) / n = 2 * t ^ 2 * (s184θ c n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s184θ c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ (c * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (c * L) * (2 : ℝ) ^ (-L))) := by ring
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
    have hQ2 : (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s184θ c n * s184θ' c n) + t) / n =
          2 * t ^ 2 * (s184θ c n * s184θ' c n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s184θ c n * s184θ' c n + 1 ≤ 2 * (2 : ℝ) ^ ((1 + c) / 2 * L) := by
        unfold s184θ s184θ'
        rw [← Real.rpow_add (by norm_num)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + c) / 2 * L) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have e2 : c * L + (1 - c) / 2 * L = (1 + c) / 2 * L := by ring
        rw [e2]; linarith
      calc 2 * (t : ℝ) ^ 2 * (s184θ c n * s184θ' c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ ((1 + c) / 2 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ ((1 + c) / 2 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) / 2 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) ≤ s184θ' c n ^ (s062x0 n + 1) := by
      unfold s184θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc' : 0 ≤ (1 - c) / 2 * L := mul_nonneg (by linarith) hL0
      have : (1 - c) / 2 * L * (L / 2) ≤ (1 - c) / 2 * L * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx hc'
      have := mul_le_mul_of_nonneg_left this hl2.le
      calc Real.log 2 * (1 - c) / 4 * L ^ 2 = Real.log 2 * ((1 - c) / 2 * L * (L / 2)) := by ring
        _ ≤ _ := this
    have hp6 : s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2) := by
      have hpos : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) *
              Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elm n := by
      simp only [Elm, Elow, s062Elow]; positivity
    have hMid0 : 0 ≤ Mid n := by
      simp only [Mid, s062Mid]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have e_mid : s062Mid (1 / 2) n k (i₁ n) (i₂ n) /
        ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t)) / M n) ^ 2 =
        Mid n / Elm n ^ 2 := rfl
    have e_cl : s104Cl (1 / 2) n k t (i₂ n) (i₃ n) e0 /
        (ι n * ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t)) /
          M n)) = Cl3 n / (ι n * Elm n) := rfl
    have e_sm : s104Same (1 / 2) (D n) /
        ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t))) ^ 2 =
        Sm n / Elow n ^ 2 := rfl
    rw [e_mid, e_cl, e_sm]
    linarith

end Modal.Random

