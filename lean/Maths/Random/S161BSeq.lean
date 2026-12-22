import Maths.Random.S161BPart4
import Maths.Random.S161BUp
import Maths.Random.S161BFirst

/-!
# S161, part B5: the limits along sequences of sizes, and the upper limit

* `s161b_window_in_box`: for `q 2^q ≤ n ≤ 3 q 2^q` the window `{q+1} × {q} × I_A` lies in the
  box `[K₁, B]³` of Theorem 159.
* `s161b_ks_tendsto`: if `n_j → ∞` and `(n_j 2^{-k_j-1} - k_j)/√k_j` converges, then `k_j → ∞`.
* `s161b_lower_seq` ((P1)–(P3) only) and `s161b_upper_seq` (hypotheses of Theorem 159): along
  every sequence of sizes `n_j → ∞` with integers `k_j ≥ 1` such that
  `(n_j 2^{-k_j-1} - k_j)/√k_j → a`, the probability of a partition is eventually
  `≥ 1 - e^{-λ(a)} - ε`, respectively `≤ 1 - e^{-λ(a)} + ε`; `s161b_tendsto_seq`: it tends to
  `1 - e^{-λ(a)}` (part 1 of Theorem 161, for the probability).
* `s161b_upper_all`: `Pr(𝒢_n ↠ ℱ) ≤ 1 - e^{-λ*} + ε` for all large `n` (part 2 with `λ*` in
  place of `λ(a_n)`), by `S159_part3_far` and a convergent subsequence of the parameters.

The upper side: `s161b_bound` gives `Pr ≤ P(W > 0) - E[W] + (λ(a) + o(1))`, Chen–Stein
(`s161b_zero`) gives `P(W > 0) ≤ 1 - e^{-E W} + o(1)`, and `E[W] ≥ λ(a) - o(1) - (λ - λ_A)`
(`s161b_EW_liminf_seq`); `x ↦ e^{-x} + x` is increasing on `x ≥ 0`.
-/

namespace Modal.Random

open Real Finset Filter Topology

/-! ## The window lies in the box -/

lemma s161b_window_in_box {M n q A : ℕ} {δ : ℝ} (hM : 1 ≤ M) (hL : S159Large M n)
    (F : S160Facts A δ q) (hn1 : q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) :
    q ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) ∧
    q + 1 ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) ∧
    ∀ t ∈ s160I A q, t ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hL4, hcτ, hε2, hτ1'⟩ := hL
  obtain ⟨hb3, -, -, hτ1, -, -, -, hKlt, -, hτeq, -⟩ :=
    s088_param_facts hp0 hp1 hM le_rfl hL4 hcτ hε2 hτ1'
  have hq := s160_q_ge F
  have hMw := s160_M_le F
  have hω := s088ω_pos hp0 hp1
  have hn : 1 ≤ n := le_trans (Nat.one_le_iff_ne_zero.2 (by positivity)) hn1
  have hnexp := s088_n_eq hp0 hp1 hn
  have hω2 : s088ω (1 / 2 : ℝ) = Real.log 2 := by unfold s088ω; norm_num
  clear hcτ hε2 hτ1'
  generalize s087L (1 - 1 / 2) n = L at *
  generalize s088τ (1 / 2) M n M = τ at *
  generalize s088K1 (1 / 2) M n M = K at *
  generalize s088B (1 / 2) M n M = B at *
  generalize s088ω (1 / 2 : ℝ) = ω at *
  have hlogn : Real.log n = ω * L := by rw [hnexp, Real.log_exp]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  -- `q ≤ L`
  have hqL : (q : ℝ) ≤ L := by
    have h2q : (2 : ℝ) ^ q ≤ n := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans hn1
    have h1 : Real.log ((2 : ℝ) ^ q) ≤ Real.log n := Real.log_le_log (by positivity) h2q
    rw [Real.log_pow, hlogn, ← hω2] at h1
    exact le_of_mul_le_mul_left (by linarith : ω * q ≤ ω * L) hω
  have hL0 : 0 ≤ L := by linarith
  have hB0 : (0 : ℝ) ≤ B := by positivity
  -- `τ ≥ 3q`
  have hτ3 : 3 * (q : ℝ) ≤ τ := by
    have hlog2 : (1 / 2 : ℝ) ≤ ω := by rw [hω2]; linarith [Real.log_two_gt_d9]
    have hpow : (1 / 2 : ℝ) ^ (2 * M) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h1 : 2 * (M : ℝ) * B * ω * L ≤ τ / 2 := by
      rw [← hτeq]
      have : (1 / 2 : ℝ) ^ (2 * M) * τ ≤ 1 * τ :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      linarith
    have h2 : 3 * L * (1 / 2) ≤ (M : ℝ) * B * ω := by
      calc 3 * L * (1 / 2) ≤ B * ω := mul_le_mul hb3 hlog2 (by norm_num) hB0
        _ = 1 * (B * ω) := by ring
        _ ≤ M * (B * ω) := mul_le_mul_of_nonneg_right hM' (mul_nonneg hB0 hω.le)
        _ = M * B * ω := by ring
    have h3 : 3 * L * (1 / 2) * L ≤ (M : ℝ) * B * ω * L := mul_le_mul_of_nonneg_right h2 hL0
    have h4 : (q : ℝ) ≤ L * L := by nlinarith
    linarith
  -- `K ≤ q`
  have hKq : K ≤ q := by
    have hn2' : (n : ℝ) ≤ 3 * q * 2 ^ q := by exact_mod_cast hn2
    have hn_le : (n : ℝ) ≤ τ * 2 ^ q :=
      hn2'.trans (mul_le_mul_of_nonneg_right hτ3 (by positivity))
    have h1 : Real.log n ≤ Real.log (τ * 2 ^ q) := Real.log_le_log hn0 hn_le
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hlogn, ← hω2] at h1
    have h2 : L - q ≤ Real.log τ / ω := by
      rw [le_div_iff₀ hω]
      linarith
    have h3 : (K : ℝ) < q + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)
  have h2B : 2 * q ≤ B := by
    have : ((2 * q : ℕ) : ℝ) ≤ B := by push_cast; linarith
    exact_mod_cast this
  refine ⟨mem_Icc.2 ⟨hKq, by omega⟩, mem_Icc.2 ⟨by omega, by omega⟩, fun t ht => ?_⟩
  simp only [s160I, mem_Icc, s160t0] at ht
  exact mem_Icc.2 ⟨by omega, by omega⟩

/-! ## The integers `k_j` tend to infinity -/

lemma s161b_ks_tendsto {ns ks : ℕ → ℕ} {a : ℝ} (hns : Tendsto ns atTop atTop)
    (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) : Tendsto ks atTop atTop := by
  rw [tendsto_atTop]
  intro K0
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = |a| + 1 := ⟨_, rfl⟩
  have hc : a + 1 ≤ c := by have := le_abs_self a; linarith
  have hc0 : 0 ≤ c := by have := abs_nonneg a; linarith
  filter_upwards [ha.eventually (eventually_lt_nhds (lt_add_one a)),
    hns.eventually (eventually_ge_atTop ⌈(2 : ℝ) ^ K0 * (K0 + c * K0)⌉₊)] with j h1 h2
  by_contra hlt
  push Not at hlt
  have hk1 := hks j
  generalize ks j = k at h1 hlt hk1
  generalize ns j = n at h1 h2
  have hn : (2 : ℝ) ^ K0 * (K0 + c * K0) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkK : (k : ℝ) ≤ K0 := by exact_mod_cast hlt.le
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsk_le : √(k : ℝ) ≤ K0 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hpow : (1 / 2 : ℝ) ^ K0 ≤ (1 / 2) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e : (1 / 2 : ℝ) ^ K0 * 2 ^ K0 = 1 := by rw [← mul_pow]; norm_num
  have h3 : (K0 : ℝ) + c * K0 ≤ n * (1 / 2) ^ (k + 1) := by
    calc (K0 : ℝ) + c * K0 = (K0 + c * K0) * ((1 / 2) ^ K0 * 2 ^ K0) := by rw [e, mul_one]
      _ = (2 ^ K0 * (K0 + c * K0)) * (1 / 2) ^ K0 := by ring
      _ ≤ n * (1 / 2) ^ K0 := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ n * (1 / 2) ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have h4 : c ≤ ((n : ℝ) * (1 / 2) ^ (k + 1) - k) / √(k : ℝ) := by
    rw [le_div_iff₀ hsk]
    have : c * √(k : ℝ) ≤ c * K0 := mul_le_mul_of_nonneg_left hsk_le hc0
    linarith
  linarith

/-! ## Auxiliary facts -/

/-- `P(some event holds) = 1 - P(none holds)`. -/
lemma s161b_pr_exists {ι κ : Type*} [Fintype ι] [DecidableEq ι] (Cs : Finset κ)
    (Hh : κ → (ι → Bool) → Prop) :
    pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, Hh ω x) =
      1 - pr (1 / 2 : ℝ) (fun x => ∀ ω ∈ Cs, ¬ Hh ω x) := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x => ∀ ω ∈ Cs, ¬ Hh ω x)
  have e : pr (1 / 2 : ℝ) (fun x => ¬ ∀ ω ∈ Cs, ¬ Hh ω x) =
      pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ Cs, Hh ω x) :=
    pr_congr fun x => by push Not; rfl
  linarith

/-- `x ↦ e^{-x} + x` is increasing on `x ≥ 0`, with a defect. -/
lemma s161b_exp_add_mono {E l η : ℝ} (hE : 0 ≤ E) (hl : 0 ≤ l) (hη : 0 ≤ η) (h : l - η ≤ E) :
    exp (-l) + l - η ≤ exp (-E) + E := by
  rcases le_total l E with h1 | h1
  · have := s159_exp_lip hl hE
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  · have : exp (-l) ≤ exp (-E) := exp_le_exp.2 (by linarith)
    linarith

/-- The width of the window: `λ(a) - η ≤ λ_A(a)` for a suitable `A`. -/
lemma s161b_width (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ A : ℕ, s159lam a - η ≤ s160lamA a A := by
  obtain ⟨C, hC⟩ := s160_Phi_neg_small (ε := η / 2) (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, C + a ≤ A := exists_nat_ge (C + a)
  have hΦ : s159Phi (a - A) ≤ η / 2 := by
    have := hC (A - a) (by linarith)
    rwa [neg_sub] at this
  refine ⟨A, ?_⟩
  unfold s159lam s160lamA
  have hc0 : 0 ≤ exp (-a ^ 2) / (2 * π) := by positivity
  have hc1 : exp (-a ^ 2) / (2 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : exp (-a ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
    nlinarith [pi_gt_three]
  nlinarith [mul_le_mul_of_nonneg_left hΦ hc0]

lemma s161b_lam_le (a : ℝ) : s159lam a ≤ 1 / 6 := by
  refine (s159lam_le a).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_gt_three]

/-! ## The lower side along a sequence ((P1)–(P3) only) -/

section Lower

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Part 1, lower side, along a sequence** (also part 4 for general sequences). -/
theorem s161b_lower_seq (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) (ns ks : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 1 - exp (-s159lam a) - ε ≤ s071pi (1 / 2) RF (ns j) := by
  classical
  intro η hη
  set β : Fin 4 → Bool := ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy),
    decide (RF ct cy)] with hβ
  have hkt := s161b_ks_tendsto hns hks ha
  obtain ⟨A, hlamA⟩ := s161b_width a (η := η / 4) (by positivity)
  have hlam0 := s159lam_nonneg a
  have hlam1 := s161b_lam_le a
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 42) (1 / 100) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; exact min_le_right _ _
  have hδη : 21 * δ ≤ η / 2 := by
    have : δ ≤ η / 42 := by rw [hδ]; exact min_le_left _ _
    linarith
  filter_upwards [hkt.eventually (s160_facts_ev A hδ0), s161b_n_range hkt ha,
    s161b_EW_liminf_seq a A β hkt ha (ε := η / 4) (by positivity)] with j F hr hE
  have hE0 := s160_EW_nonneg (n := ns j) β (ks j) (s160I A (ks j))
  have hpi0 : 0 ≤ s071pi (1 / 2) RF (ns j) := prob_nonneg (by norm_num) (by norm_num) _
  unfold s071pi at hpi0 ⊢
  have hP := s161b_prob_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2
  have hP2 := s160_pi_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2
  generalize ex (1 / 2 : ℝ) (s093W (n := ns j) β (ks j) (s160I A (ks j))) = E at hE hE0 hP hP2
  generalize prob (1 / 2 : ℝ) (fun E : Config (ns j) => Modal.MapsOnto (rel E) RF) = P
    at hpi0 hP hP2 ⊢
  rcases le_or_gt E 1 with h1 | h1
  · have hexp := s161b_exp_le hE0 hlam0 (ε := η / 2) (by positivity) (by linarith)
    have hE2 : E ^ 2 ≤ 1 := by nlinarith
    have h3 : 3 * δ * E + 18 * δ * E ^ 2 ≤ 21 * δ := by nlinarith
    linarith
  · have h2 : (1 - δ) ^ 2 * E ≤ P * (3 * E) := by
      refine hP2.trans (mul_le_mul_of_nonneg_left ?_ hpi0)
      nlinarith
    have h3 : (1 - δ) ^ 2 ≤ P * 3 := by
      have : (1 - δ) ^ 2 * E ≤ (P * 3) * E := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have h4 : (0.98 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
    have := s161b_one_sub_exp_le (s159lam a)
    linarith

end Lower

/-! ## The upper side along a sequence -/

section Upper

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- **Part 1, upper side, along a sequence**: `limsup Pr ≤ 1 - e^{-λ(a)}`. -/
theorem s161b_upper_seq (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    (a : ℝ) (ns ks : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, s071pi (1 / 2) RF (ns j) ≤ 1 - exp (-s159lam a) + ε := by
  intro ε hε
  have hM : 1 ≤ Fintype.card X := Fintype.card_pos_iff.2 ⟨cx⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = s159β RF cy cr cq ct := ⟨_, rfl⟩
  have hkt := s161b_ks_tendsto hns hks ha
  -- the constants
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (ε / 8) (1 / 8) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 8 := by rw [hηdef]; exact min_le_right _ _
  have hηε : 8 * η ≤ ε := by
    have : η ≤ ε / 8 := by rw [hηdef]; exact min_le_left _ _
    linarith
  obtain ⟨A, hlamA⟩ := s161b_width a hη0
  have hlam0 := s159lam_nonneg a
  have hlam1 := s161b_lam_le a
  obtain ⟨δc, hδc⟩ : ∃ δc : ℝ, δc = min (η / 20) 1 := ⟨_, rfl⟩
  have hδc0 : 0 < δc := by rw [hδc]; exact lt_min (by positivity) one_pos
  have hδc1 : δc ≤ 1 := by rw [hδc]; exact min_le_right _ _
  have h20 : 20 * δc ≤ η := by
    have : δc ≤ η / 20 := by rw [hδc]; exact min_le_left _ _
    linarith
  obtain ⟨δw, hδw⟩ : ∃ δw : ℝ, δw = min 1 (η / (4 * |a| + 6)) := ⟨_, rfl⟩
  have hden : 0 < 4 * |a| + 6 := by positivity
  have hδw0 : 0 < δw := by rw [hδw]; exact lt_min one_pos (by positivity)
  have hδw1 : δw ≤ 1 := by rw [hδw]; exact min_le_left _ _
  have hδwη : δw * (4 * |a| + 6) ≤ η := by
    have : δw ≤ η / (4 * |a| + 6) := by rw [hδw]; exact min_le_right _ _
    calc δw * (4 * |a| + 6) ≤ η / (4 * |a| + 6) * (4 * |a| + 6) :=
          mul_le_mul_of_nonneg_right this hden.le
      _ = η := by field_simp
  obtain ⟨T0, hT0def⟩ : ∃ T0 : ℝ, T0 = s159lam a + δw * (4 * |a| + 6) := ⟨_, rfl⟩
  have hT00 : 0 ≤ T0 := by rw [hT0def]; positivity
  have hT01 : T0 ≤ 1 := by rw [hT0def]; linarith
  obtain ⟨η0, hη0', hev⟩ := s161b_bound H hH1 hforced hcrit
  obtain ⟨e, he0, hrhs⟩ := s161b_rhs_le (Fintype.card X) hM hη0' hT00 hT01 hη0
  have hnear := s159_near_window (Fintype.card X) hM a hδw0 hδw1 he0
  have hclose : ∀ᶠ j in atTop,
      |((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ) - a| ≤ δw := by
    have := (Metric.tendsto_nhds.1 ha) δw hδw0
    exact this.mono fun j h => by rw [Real.dist_eq] at h; exact h.le
  filter_upwards [hns.eventually hev, hns.eventually hrhs, hns.eventually hnear, hclose,
    hkt.eventually (s160_facts_ev A hδc0), s161b_n_range hkt ha,
    s161b_EW_liminf_seq a A β hkt ha hη0] with j hb hr hnr hcl F hrange hE
  obtain ⟨hL, hbound⟩ := hb
  have hT := hnr ⟨ks j, hks j, hcl⟩
  have hbox := s161b_window_in_box hM hL F hrange.1 hrange.2
  obtain ⟨hA1, hA2⟩ := hbound (T0 + e) (by positivity)
    (fun q hq hN => by rw [hT0def]; exact hT q hq hN) (ks j) (s160I A (ks j)) hbox.1 hbox.2.1
    hbox.2.2
  have hR := hr hL
  rw [← hβ] at hA1 hA2
  have hz := s161b_zero (n := ns j) F hδc0 hδc1 hrange.1 hrange.2 β
  have hE0 := s160_EW_nonneg (n := ns j) β (ks j) (s160I A (ks j))
  rw [s161b_pr_exists] at hA1
  generalize ex (1 / 2 : ℝ) (s093W (n := ns j) β (ks j) (s160I A (ks j))) = E
    at hE hE0 hA1 hA2 hz
  generalize pr (1 / 2 : ℝ) (fun x => ∀ ω ∈ s093Cs (ns j) (ks j) (s160I A (ks j)),
    ¬ s093H β ω x) = P0 at hA1 hz
  have hE1 : E ≤ 1 := by linarith
  have hlow := (abs_le.1 hz).1
  have hmono := s161b_exp_add_mono hE0 hlam0 (η := 2 * η) (by positivity) (by linarith)
  have hE2 : E ^ 2 ≤ 1 := by nlinarith
  have h3 : 2 * δc * E + 18 * δc * E ^ 2 ≤ 20 * δc := by nlinarith
  linarith

/-- **Part 1 of Theorem 161 for the probability**: along every sequence of sizes `n_j → ∞`
with integers `k_j ≥ 1` such that `(n_j 2^{-k_j-1} - k_j)/√k_j → a`, the probability of a
partition tends to `1 - e^{-λ(a)}`. -/
theorem s161b_tendsto_seq (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    (a : ℝ) (ns ks : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) :
    Tendsto (fun j => s071pi (1 / 2) RF (ns j)) atTop (𝓝 (1 - exp (-s159lam a))) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [s161b_lower_seq H a ns ks hns hks ha ((1 - exp (-s159lam a) - b) / 2)
      (by linarith)] with j hj
    linarith
  · intro b hb
    filter_upwards [s161b_upper_seq H hH1 hforced hcrit a ns ks hns hks ha
      ((b - (1 - exp (-s159lam a))) / 2) (by linarith)] with j hj
    linarith

/-- **Part 2 of Theorem 161 with `λ*`**: `Pr(𝒢_n ↠ ℱ) ≤ 1 - e^{-λ*} + ε` for all large `n`. -/
theorem s161b_upper_all (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      s071pi (1 / 2) RF n ≤ 1 - exp (-s159lamStar) + ε := by
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨A0, hA0, hfar⟩ := S159_part3_far H hH1 hforced hcrit hε
  have hstar0 : 0 ≤ 1 - exp (-s159lamStar) := by
    have := exp_le_one_iff.2 (neg_nonpos.2 s159lamStar_nonneg)
    linarith
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (∃ k : ℕ, 1 ≤ k ∧ |(n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k| ≤ A0 * √(k : ℝ)) ∧
        1 - exp (-s159lamStar) + ε < s071pi (1 / 2) RF n := by
    refine (hcon.and_eventually hfar).mono fun n hn => ?_
    obtain ⟨h1, h2⟩ := hn
    have h1' := not_le.1 h1
    refine ⟨?_, h1'⟩
    by_contra hno
    push Not at hno
    have := h2 hno
    linarith
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
  choose ks hks using fun j => (hP j).1
  have hbad := fun j => (hP j).2
  have hb : ∀ j, ((φ j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ) ∈
      Set.Icc (-A0) A0 := fun j => by
    obtain ⟨h1, h2⟩ := hks j
    have hs : 0 < √(ks j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h1)
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    constructor
    · rw [le_div_iff₀ hs]; linarith
    · rw [div_le_iff₀ hs]; linarith
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hup := s161b_upper_seq H hH1 hforced hcrit a (φ ∘ ψ) (ks ∘ ψ)
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop) (fun j => (hks (ψ j)).1) hlim ε hε
  obtain ⟨j, hj⟩ := hup.exists
  have h1 := hbad (ψ j)
  have h2 : exp (-s159lamStar) ≤ exp (-s159lam a) :=
    exp_le_exp.2 (by linarith [s159lam_le_star a])
  simp only [Function.comp] at hj
  linarith

end Upper

end Modal.Random
