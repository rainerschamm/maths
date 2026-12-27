import Maths.Random.S229SEBigSum
import Maths.Random.S229SLim
import Maths.Random.S229SAFirst
import Maths.Random.S229SKConst
import Maths.Random.S229SLRealise
import Maths.Random.S229SFRestore
import Maths.Random.S093Part

/-!
# S229 (monograph chapter 14, Theorem 14.29(a), `\stno{229}`), sharp form: inside the window
`τ₂` is realised with probability at least `0.0725`

Source: `thesis/statements/229-the-bounded-type-is-realised-with-positive-probability.md`, the
monograph, chapter 14, and the plan `Maths/Random/S229SPlan.lean`. `p = 1/2`.

## Statements

* **Theorem 229(a), sharp** (`s229s_final : s229s_Final`): for all large `k`, at
  `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}` (`s229s_n`),
  `0.0725 ≤ prob (1/2) (fun E : Config n*_k => Realises tau2 E)`.
* **Corollary (a)** (`s229s_Pn_le`): for all large `k`,
  `Pn (1/2) n*_k phiTau2 ≤ 0.9275`, i.e. `P_n(¬τ̂₂ valid) ≤ 0.9275` along `n*_k`.

## Proof (the book's)

Paley–Zygmund for `Z*` (`s093_pz`) with `E[Z*²] ≤ E[Y₀²]` (`0 ≤ Z* ≤ Y₀` pointwise):
`P(Z* ≠ 0) ≥ E[Z*]²/E[Y₀²]`, and `Z* ≠ 0` gives `τ₂` (Stage L, `s229s_stageL`). With
Stage A (`s229s_stageA`: `E[Z] = s229s_EZ k`, `E[Y₀] = s229s_EY0 k`), Stage B (`S229S_lemma2`:
these are `S₁(a₀) + o(1)` and `S₀(a₀) + o(1)`), Stage F (`s229s_stageF`:
`E[Z*] = E[Z] - o(1)`) and Stage E (`s229se_stageE`: `E[Y₀²] ≤ E[Y₀] + (1+δ_k)E[Y₀]² + δ_k`):
`E[Z*] ≥ S₁(a₀) - o(1)` and `E[Y₀²] ≤ S₀(a₀) + S₀(a₀)² + o(1)`. Since `a₀ = a₀(k) ∈ [1, 2)`
moves with `k`, the strict inequality of Stage K (`s229s_stageK`) is made uniform
(`s229ss_margin`): `a ↦ S₁(a)² - 0.0725 (S₀(a) + S₀(a)²)` is continuous on `[1, 2]`
(`S₁` is a uniformly convergent series, `continuousOn_tsum`) and positive, so it has a positive
minimum `ε` there. The arithmetic is `s229ss_real`.

## Not formalised

Nothing of part (a) with its corollary is left out; part (b) (the first moment and its mean
`1/(2π ln 2)`) is Stages C and D of the plan, proved elsewhere. Not covered here: the bound
`1 - 0.2297 - o(1)` from below along `n*_k` and the siblings `τ₂'`, `τ₂''` (Theorem 231).
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228 Modal.S229

/-! ## The uniform margin of Stage K -/

lemma s229ss_tsum_le (a : ℝ) (ha : 0 ≤ a) : ∑' j, s229sk_u a j ≤ 2 := by
  rw [← tsum_geometric_two]
  exact Summable.tsum_le_tsum (s229sk_u_le a ha) (s229sk_u_summable a ha)
    summable_geometric_two

lemma s229ss_S1_bounds {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    0 ≤ s229s_S1 a ∧ s229s_S1 a ≤ 1 := by
  obtain ⟨h1, h2⟩ := ha
  rw [s229sk_S1_eq]
  have ht := s229ss_tsum_le a (by linarith)
  have ht0 : 0 ≤ ∑' j, s229sk_u a j := tsum_nonneg (s229sk_u_nonneg a)
  have hpi := Real.pi_gt_three
  have hq : a / (4 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  constructor
  · positivity
  · calc a / (4 * π) * ∑' j, s229sk_u a j ≤ 1 / 2 * 2 :=
        mul_le_mul hq ht ht0 (by norm_num)
      _ = 1 := by norm_num

lemma s229ss_S0_bounds {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    0 ≤ s229s_S0 a ∧ s229s_S0 a ≤ 1 := by
  obtain ⟨h1, h2⟩ := ha
  have hpi := Real.pi_gt_three
  unfold s229s_S0
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; linarith

lemma s229ss_S1_cont : ContinuousOn s229s_S1 (Set.Icc (1 : ℝ) 2) := by
  have h : ContinuousOn (fun a => ∑' j, s229sk_u a j) (Set.Icc (1 : ℝ) 2) := by
    refine continuousOn_tsum (u := fun j => (1 / 2 : ℝ) ^ j) (fun j => ?_)
      summable_geometric_two (fun j a ha => ?_)
    · unfold s229sk_u; fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (s229sk_u_nonneg a j)]
      exact s229sk_u_le a (by linarith [ha.1]) j
  have e : s229s_S1 = fun a => a / (4 * π) * ∑' j, s229sk_u a j := funext s229sk_S1_eq
  rw [e]
  exact (continuousOn_id.div_const _).mul h

/-- **The uniform margin**: some `ε > 0` with `0.0725 (S₀ + S₀²) + ε ≤ S₁²` on `[1, 2]`. -/
lemma s229ss_margin : ∃ ε > 0, ∀ a ∈ Set.Icc (1 : ℝ) 2,
    0.0725 * (s229s_S0 a + s229s_S0 a ^ 2) + ε ≤ s229s_S1 a ^ 2 := by
  set f : ℝ → ℝ := fun a => s229s_S1 a ^ 2 - 0.0725 * (s229s_S0 a + s229s_S0 a ^ 2) with hf
  have hc : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by
    have h0 : ContinuousOn s229s_S0 (Set.Icc (1 : ℝ) 2) := by
      unfold s229s_S0; exact continuousOn_id.div_const _
    exact (s229ss_S1_cont.pow 2).sub (continuousOn_const.mul (h0.add (h0.pow 2)))
  obtain ⟨a', ha', hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hc
  have hpos : 0 < f a' := by
    have hK := s229s_stageK a' ha'
    have hS0 : 0 < s229s_S0 a' := by
      unfold s229s_S0; have := Real.pi_pos; have := ha'.1; positivity
    rw [lt_div_iff₀ (by positivity)] at hK
    simp only [hf]; linarith
  refine ⟨f a', hpos, fun a ha => ?_⟩
  have h1 : f a' ≤ f a := hmin ha
  simp only [hf] at h1 ⊢
  linarith

/-! ## The arithmetic -/

/-- The final inequality from the estimates. -/
lemma s229ss_real {s0 s1 ey ez ey2 P δ η ε : ℝ} (hs1 : 0 ≤ s1) (hs1u : s1 ≤ 1)
    (hs0 : 0 ≤ s0) (hs0u : s0 ≤ 1) (hK : 0.0725 * (s0 + s0 ^ 2) + ε ≤ s1 ^ 2)
    (hη : 0 < η) (hηε : 10 * η ≤ ε) (hey0 : 0 ≤ ey) (hey : ey ≤ s0 + η)
    (hez : s1 - 2 * η ≤ ez) (h2 : ey2 ≤ ey + (1 + δ) * ey ^ 2 + δ) (hδ : |δ| ≤ η)
    (hPZ : ez ^ 2 ≤ ey2 * P) (hP0 : 0 ≤ P) : 0.0725 ≤ P := by
  have hε1 : ε ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := by linarith
  have hδ' := abs_le.1 hδ
  have hey2 : ey ≤ 2 := by linarith
  have hsq : ey ^ 2 ≤ s0 ^ 2 + 3 * η := by nlinarith
  have hsq' : δ * ey ^ 2 ≤ 4 * η := by
    have : ey ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ey]
  have hY : ey2 ≤ s0 + s0 ^ 2 + 9 * η := by nlinarith
  have hs1e : 2 * η ≤ s1 := by nlinarith
  have hZ : s1 ^ 2 - 4 * η ≤ ez ^ 2 := by nlinarith
  have hlt : 0.0725 * ey2 < ez ^ 2 := by nlinarith
  have hey2pos : 0 < ey2 := by
    by_contra h
    push Not at h
    nlinarith
  by_contra hP
  push Not at hP
  nlinarith

/-! ## Theorem 229(a), sharp -/

lemma s229ss_Z_le_Y0 (n k m0 : ℕ) (x : Fin n × Fin n → Bool) :
    s229s_Zs n k m0 x ≤ s229s_Y0 n k m0 x := by
  classical
  unfold s229s_Zs s229s_Y0
  refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
  obtain ⟨h0, h1, h2, -, -⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨h0, h1, h2⟩

/-- `E[Z*]² ≤ E[Y₀²] P(𝒢_n realises τ₂)`. -/
lemma s229ss_pz (n k m0 : ℕ) :
    ex (1 / 2) (s229s_Zs n k m0) ^ 2 ≤
      ex (1 / 2) (fun x => s229s_Y0 n k m0 x ^ 2) *
        prob (1 / 2) (fun E : Config n => Realises tau2 E) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (s093_pz (s229s_Zs n k m0)).trans ?_
  refine mul_le_mul (s229se_ex_mono fun x => ?_) ?_ (pr_nonneg hp hp1 _) ?_
  · have h0 : 0 ≤ s229s_Zs n k m0 x := by unfold s229s_Zs; positivity
    exact pow_le_pow_left₀ h0 (s229ss_Z_le_Y0 n k m0 x) 2
  · rw [prob_eq_pr]
    exact pr_mono hp hp1 fun x hx => s229s_stageL n k m0 x hx
  · unfold ex
    exact sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)

/-- **Theorem 229(a), sharp**: `p_{n*_k}(τ₂) ≥ 0.0725` for all large `k`. -/
theorem s229s_final : s229s_Final := by
  obtain ⟨ε, hε, hm⟩ := s229ss_margin
  obtain ⟨δ, hδ, hE⟩ := s229se_stageE
  obtain ⟨hBZ, hBY⟩ := S229S_lemma2
  set η := ε / 10 with hηdef
  have hη : 0 < η := by positivity
  have ev : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → ∀ᶠ k in atTop, |f k| ≤ η := fun h =>
    (h.abs.eventually (ge_mem_nhds (by rw [abs_zero]; exact hη)))
  filter_upwards [ev hBZ, ev hBY, ev hδ, ev s229s_stageF, hE, eventually_ge_atTop 1]
    with k hZk hYk hδk hFk hEk hk
  set n := s229s_n k
  set m0 := s229s_m0 k
  have hA := s229s_stageA n k m0 hk (s229se_m0_ge hk) (s229se_four_k hk)
  have ha := s229s_a0_mem hk
  have ha' : s229s_a0 k ∈ Set.Icc (1 : ℝ) 2 := ⟨ha.1, ha.2.le⟩
  have hY0 : 0 ≤ ex (1 / 2) (s229s_Y0 n k m0) := s229se_ex_nonneg n k m0
  have hEZ : ex (1 / 2) (s229s_Z n k m0) = s229s_EZ k := hA.2
  have hEY : ex (1 / 2) (s229s_Y0 n k m0) = s229s_EY0 k := hA.1
  rw [abs_le] at hZk hYk hFk
  have hP0 : 0 ≤ prob (1 / 2) (fun E : Config n => Realises tau2 E) :=
    prob_nonneg (by norm_num) (by norm_num) _
  exact s229ss_real (s229ss_S1_bounds ha').1 (s229ss_S1_bounds ha').2
    (s229ss_S0_bounds ha').1 (s229ss_S0_bounds ha').2 (hm _ ha') hη
    (by rw [hηdef]; linarith) hY0 (by rw [hEY]; linarith) (by rw [hEZ] at hFk; linarith)
    hEk hδk (s229ss_pz n k m0) hP0

/-- **Corollary (a)**: `P_n(¬τ̂₂) ≤ 0.9275` along `n*_k`, for all large `k`. -/
theorem s229s_Pn_le : ∀ᶠ k in atTop, Pn (1 / 2) (s229s_n k) phiTau2 ≤ 0.9275 := by
  filter_upwards [s229s_final] with k hk
  rw [Pn_phiTau2]; linarith

end Modal.S229S
