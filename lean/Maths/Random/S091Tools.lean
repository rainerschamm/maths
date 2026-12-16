import Maths.Statements.S090
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# S91, S106, S111, S145: the framework for a single failing set

Tools for the tie theorems of the monograph, chapter 5, section "Ties at the margin"
(`sec:ties`). In each of them the criterion of Theorem 90 holds for every set `S ⊊ V` except one
set `S₀`, and `S₀` is bounded by a separate, finer count.

* `s091_absent_of_S0`: if every `S ⊊ V`, `S ≠ S₀`, is excluded, crudely bounded, or sharply
  bounded with leaves (Theorem 90), and the events of `S₀` (configurations for `(S₀, B_j)` with
  (N1)–(N4)) have probability at most `f n → 0` uniformly in `j ≤ M`, then
  `Pr(𝒢_n ↠ ℱ) ≤ (M + 1) f n + n^{-η}` for large `n`, and `ℱ` is absent. This is the proof of
  Theorem 90 (`S090`) with `S₀` taken out of the union bound.
* `s091_reduce`: for a set `S` that is not excluded, the event of `(S, B_j)` has probability at
  most `1/n` (the bad configurations, `s088_bad`) plus a sum over the sizes of the good
  configurations of `2 q^{∑_D k_c k_u} ∏_{t ∈ R} e^{-n q^{k_t}} ∏_{(t,u) ∈ Pins} (1-q^{k_u})^{k_t}`
  (`s090_good_core`), for any set `D` of absent pairs, any set `R` of forced points and any set
  `Pins` of present pairs in `S`; together with the facts about `b = B_j`, `τ`, `K₁` used later.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section absent

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The event of `(S, B_j)` with (N1)–(N4). -/
def s091Ev (RF : V → V → Prop) [DecidableRel RF] (p : ℝ) (S : Finset V) (n j : ℕ)
    (E : Config n) : Prop :=
  ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
    s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E

open Classical in
/-- **Absence from a single failing set.** If every `S ⊊ V` other than `S₀` is excluded,
crudely bounded or sharply bounded with leaves for `p`, and the events of `S₀` have probability
at most `f n` for all `j ≤ M` and large `n`, then for some `η > 0` and all large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ (M + 1) f n + n^{-η}`. -/
theorem s091_bound_of_S0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S0 : Finset V)
    (hcrit : ∀ S : Finset V, S ≠ univ → S ≠ S0 →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S)
    (f : ℕ → ℝ) (hf0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V, prob p (s091Ev RF p S0 n j) ≤ f n) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * f n + (n : ℝ) ^ (-η) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hf0] with n hn hfn
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun E _ => ?_
      have : ¬ MapsOnto (rel E) RF := fun ⟨f, _, _⟩ => hE.elim (f ⟨0, hn⟩)
      simp [this]
    rw [this]; positivity
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  set Ss' := Ss.erase S0 with hSs'
  have hSev : ∀ S ∈ Ss', ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      prob p (s091Ev RF p S n j) ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨hS0, hS⟩ := Finset.mem_erase.1 hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hcrit S hSne hS0 with h | h | ⟨hnex, d, hd⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inl h) hE1⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inr h) hE1⟩
    · exact s090_sharp_ev hp0 hp1 hM hnex hd
  obtain ⟨η0, hη0, hev⟩ := s090_uniform Ss' M (fun S n j => prob p (s091Ev RF p S n j)) hSev
  set η := min η0 (1 / 2) with hη
  have hη : 0 < η := lt_min hη0 (by norm_num)
  refine ⟨η / 2, by positivity, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hev, hLt.eventually (s088_large_L hp0 hp1 hM),
    s090_rpow_large (2 * (1 + ((M : ℝ) + 1) * 2 ^ M)) (show 0 < η / 2 by positivity),
    eventually_ge_atTop 1, hf, hf0] with n hn hLn hbig hn1 hfn hf0n
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  have hnexp : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  rw [← hnexp] at hMb'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := s087L (1 - p) n with hL
  set B := s088B p M n with hB
  have hBmono : Monotone B := s088B_mono hp0 hp1 hM (by linarith)
  obtain ⟨hBM3, hBMmax, -⟩ := s088_param_facts hp0 hp1 hM (le_refl M) hL4 hcτL hε2 hτ1'
  have hmaster : M * B M < n := by
    have h1 : (M : ℝ) * B M ≤ M * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hBMmax (by positivity)
    have h2 : ((M * B M : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast h2
  have hA : prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ 1 / n := by
    refine (s088_prob_A hp0.le hp1.le (B 0)).trans ?_
    rw [s088_q_eq hp1]
    exact s088_A_tiny hω hnexp (by linarith) (by simpa [hB, s088B] using Nat.le_ceil (3 * L))
  have hSs : (Ss'.card : ℝ) ≤ 2 ^ M := by
    have : Ss'.card ≤ 2 ^ M := by
      calc Ss'.card ≤ Ss.card := Finset.card_erase_le
        _ ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  have hnη : (n : ℝ) ^ (-η0) ≤ (n : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by have := min_le_left η0 (1 / 2); linarith)
  have hn1η : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-η) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by have := min_le_right η0 (1 / 2); linarith)
  have hsplit : (n : ℝ) ^ (-η) = (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (-(η / 2)) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have hnη2 : (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (η / 2) = 1 := by
    rw [← Real.rpow_add hnpos]; simp
  -- the sum over `S ∈ Ss` splits into `S₀` and the others
  have hS0part : ∀ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (s091Ev RF p S n j) ≤
      f n + ∑ S ∈ Ss', prob p (s091Ev RF p S n j) := by
    intro j hj
    have hjM : j ≤ M := by have := Finset.mem_range.1 hj; omega
    by_cases h0 : S0 ∈ Ss
    · rw [← Finset.add_sum_erase Ss _ h0]
      exact add_le_add (hfn j hjM) le_rfl
    · rw [hSs', Finset.erase_eq_of_notMem h0]; linarith
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss,
            s091Ev RF p S n j E) :=
        prob_mono hp0.le hp1.le fun E h => s090_master RF B hBmono hmaster E h
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (s091Ev RF p S n j) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
        refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact prob_exists_le hp0.le hp1.le _ _
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), (f n + ∑ _S ∈ Ss', (n : ℝ) ^ (-η)) := by
        gcongr with j hj
        refine (hS0part j hj).trans (add_le_add le_rfl (Finset.sum_le_sum fun S hS => ?_))
        exact (hn S hS j (by have := Finset.mem_range.1 hj; omega)).trans hnη
    _ = 1 / n + (M + 1) * f n + (M + 1) * (Ss'.card * (n : ℝ) ^ (-η)) := by
        simp; ring
    _ ≤ (M + 1) * f n + (1 + (M + 1) * 2 ^ M) * (n : ℝ) ^ (-η) := by
        have h0 : 0 ≤ (n : ℝ) ^ (-η) := by positivity
        have : (Ss'.card : ℝ) * (n : ℝ) ^ (-η) ≤ 2 ^ M * (n : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_right hSs h0
        have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hM1]
    _ ≤ (M + 1) * f n + (n : ℝ) ^ (-(η / 2)) := by
        refine add_le_add le_rfl ?_
        rw [hsplit]
        have h0 : 0 ≤ (n : ℝ) ^ (-(η / 2)) := by positivity
        have : (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2)) ≤ 1 := by
          calc (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2))
              ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (-(η / 2)) :=
                mul_le_mul_of_nonneg_right (by
                  have : 0 ≤ ((M : ℝ) + 1) * 2 ^ M := by positivity
                  linarith) h0
            _ = 1 := by rw [mul_comm]; exact hnη2
        nlinarith

/-- **Absence from a single failing set**: with `f n → 0`, the frame is absent. -/
theorem s091_absent_of_S0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S0 : Finset V)
    (hcrit : ∀ S : Finset V, S ≠ univ → S ≠ S0 →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S)
    (f : ℕ → ℝ) (hf0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) (hflim : Tendsto f atTop (𝓝 0))
    (hf : ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V, prob p (s091Ev RF p S0 n j) ≤ f n) :
    Absent p RF := by
  obtain ⟨η, hη, hb⟩ := s091_bound_of_S0 hp0 hp1 S0 hcrit f hf0 hf
  have hlim : Tendsto (fun n : ℕ => ((Fintype.card V : ℝ) + 1) * f n + (n : ℝ) ^ (-η))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-η)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
    simpa using (hflim.const_mul ((Fintype.card V : ℝ) + 1)).add h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) hb

end absent

section reduce

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The bound of `s090_good_core` as a function of the sizes. -/
noncomputable def s091W (p : ℝ) (n : ℕ) (R : Finset V) (D Pins : Finset (V × V)) (k : V → ℕ) :
    ℝ :=
  (1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) * (∏ t ∈ R, Real.exp (-(n * (1 - p) ^ k t))) *
    ∏ tu ∈ Pins, (1 - (1 - p) ^ k tu.2) ^ k tu.1

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Reduction to the good configurations** for a set `S` that is not excluded, with the facts
about the parameters. For all large `n` and `j ≤ M`, with `L = log_{1/q} n`, `b = B_j`,
`τ = τ_j`, `K₁ = K₁(j)`, `K = ⌊L - log_{1/q} L⌋`: the facts below hold, and the event of
`(S, B_j)` has probability at most `1/n + ∑_{sizes} ∏_t C(n, k_t) · 2 W(k)`. -/
theorem s091_reduce {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {S : Finset V} (hS : ¬ s088Excluded RF S) (R : Finset V) (D Pins : Finset (V × V))
    (hR : R ⊆ s088Forced RF S) (hD : ∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2)
    (hPins : ∀ tu ∈ Pins, tu.1 ∈ S ∧ tu.2 ∈ S ∧ RF tu.1 tu.2) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      1 ≤ n ∧ 4 ≤ s087L (1 - p) n ∧
      (n : ℝ) * (1 - p) ^ s088K1 p (Fintype.card V) n j ≤ s088τ p (Fintype.card V) n j ∧
      1 ≤ s088τ p (Fintype.card V) n j ∧
      s088τ p (Fintype.card V) n j ≤
        s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3) ∧
      3 * s087L (1 - p) n ≤ s088B p (Fintype.card V) n j ∧
      (s088B p (Fintype.card V) n j : ℝ) ≤ s088bmax p (Fintype.card V) (s087L (1 - p) n) ∧
      s087L (1 - p) n / 2 ≤ s088K1 p (Fintype.card V) n j ∧
      s088K1 p (Fintype.card V) n j ≤ s087K (1 - p) n ∧
      s087L (1 - p) n - Real.log (s088τ p (Fintype.card V) n j) / s088ω p ≤
        s088K1 p (Fintype.card V) n j ∧
      (Fintype.card V : ℝ) * s088B p (Fintype.card V) n j ≤ n / 2 ∧
      prob p (s091Ev RF p S n j) ≤ 1 / n +
        ∑ k ∈ Fintype.piFinset (s088gBx S (s088Forced RF S) (s088K1 p (Fintype.card V) n j)
          (s088B p (Fintype.card V) n j)),
          (∏ t, (n.choose (k t) : ℝ)) * (2 * s091W p n R D Pins k) := by
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s090_L_ge hq0 hq1 (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)),
    eventually_ge_atTop 1] with n hLn hLc hn1
  intro j hj
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hτL : L * Real.exp (2 * ω) ≤ 12 * M * ω * L ^ 2 / p ^ (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hLc
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLc hL0]
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτL hε2 hτ1'
  set b := s088B p M n j with hb
  set B' := s088B p M n (j + 1) with hB'
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  set K := s087K (1 - p) n with hKdef
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hτ0 : 0 ≤ τ := by linarith
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hbbm : (M : ℝ) * b ≤ M * s088bmax p M L := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hfac : (M : ℝ) * (M * b) * (τ / n) ≤ Real.log 2 := by
    rw [show (M : ℝ) * (M * b) * (τ / n) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hτmax hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKgt : L - Real.log L / ω < K + 1 := by
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.lt_floor_add_one _
  have hK1K : K1 ≤ K := by
    have hτL' : L * Real.exp (2 * ω) ≤ τ := by
      refine hτL.trans ?_
      have : (12 : ℝ) * M * ω * L ^ 2 / p ^ (2 * M) = 4 * M * (3 * L) * ω * L / p ^ (2 * M) := by
        ring
      rw [this, hτ, s088τ]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : (0 : ℝ) ≤ 4 * M := by positivity
      have := mul_le_mul_of_nonneg_left hb3 h4
      have hωL : 0 ≤ ω * L := by positivity
      rw [← hωdef, ← hL]
      nlinarith
    have hlt : Real.log L + 2 * ω ≤ Real.log τ := by
      have := Real.log_le_log (by positivity) hτL'
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    have : (K1 : ℝ) < K + 1 := by
      have h1 : Real.log τ / ω ≥ Real.log L / ω + 2 := by
        rw [ge_iff_le, div_add' _ _ _ hω.ne', div_le_div_iff_of_pos_right hω]; linarith
      linarith
    exact_mod_cast (show K1 < K + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  have hK1half : L / 2 ≤ K1 := by
    have : Real.log τ / ω ≤ L / 2 := by
      refine le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  -- the bad configurations
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hT1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr (by positivity) hτ0 hτeq
  refine ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMbr, ?_⟩
  set cfg := s088Configs n b S with hcfg
  set good := cfg.filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hgood
  set bad := cfg.filter (fun P => ¬ ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hbad
  have hbadp : prob p (fun E : Config n => ∃ P ∈ bad, s088Ev RF S P B' E) ≤ 1 / n := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ hT1
    calc ∑ P ∈ bad, prob p (s088Ev RF S P B') ≤ ∑ _P ∈ cfg,
          Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          refine le_trans (Finset.sum_le_sum fun P hP => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le)
          obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
          push Not at hPb
          obtain ⟨t, ht, hkt⟩ := hPb
          exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hPc ht hkt
      _ = cfg.card * Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
  -- the good configurations
  have hW0 : ∀ k, 0 ≤ 2 * s091W p n R D Pins k := by
    intro k
    have : ∀ m : ℕ, 0 ≤ 1 - (1 - p) ^ m := fun m => by
      have := pow_le_one₀ (n := m) hq0.le hq1.le; linarith
    unfold s091W
    have h2 : 0 ≤ ∏ tu ∈ Pins, (1 - (1 - p) ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun tu _ => pow_nonneg (this _) _
    positivity
  have hDsub : D ⊆ S ×ˢ S := fun cu h => Finset.mem_product.2 ⟨(hD cu h).1, (hD cu h).2.1⟩
  have hPsub : Pins ⊆ S ×ˢ S := fun tu h =>
    Finset.mem_product.2 ⟨(hPins tu h).1, (hPins tu h).2.1⟩
  have hDP : Disjoint D Pins := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (hD e he).2.2 (hPins e he').2.2
  have hRS : R ⊆ S := fun t ht => (Finset.mem_filter.1 (hR ht)).1
  have hgoodp : prob p (fun E : Config n => ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) ≤
      ∑ k ∈ Fintype.piFinset (s088gBx S (s088Forced RF S) K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * (2 * s091W p n R D Pins k) := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ (s088_good_sum (n := n) (b := b) (K1 := K1) S (s088Forced RF S) _ hW0)
    rw [hgood, Finset.sum_filter]
    refine Finset.sum_le_sum fun P hP => ?_
    by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
    · have hng : ¬ ∃ t ∈ s088Forced RF S, (P t).card < K1 := by
        push Not; exact hg
      rw [if_pos hg, if_neg hng]
      have hdisj : s088Disj S P := (Finset.mem_filter.1 hP).2
      have hU : (S.biUnion P).card ≤ M * b := s088_card_U hP
      have hRc : (R.card : ℝ) ≤ M := by exact_mod_cast Finset.card_le_univ _
      have hfac2 : (R.card : ℝ) * ((M * b : ℕ) : ℝ) * (τ / n) ≤ Real.log 2 := by
        have hτn0 : 0 ≤ τ / n := div_nonneg hτ0 hnpos.le
        push_cast
        refine le_trans ?_ hfac
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRc (by positivity)) hτn0
      refine le_trans (prob_mono hp0.le hp1.le fun E hE => ?_)
        (s090_good_core hp0 hp1 hτK1 hn1 S R D Pins P hdisj hRS hDsub hPsub hDP hU hfac2
          (fun t ht => hg t (hR ht)))
      obtain ⟨hEv, hN4⟩ := hE
      refine ⟨fun cu hcu a ha b hb => hEv.1 _ (hD cu hcu).1 _ (hD cu hcu).2.1 (hD cu hcu).2.2
        a ha b hb, fun z hz t ht => ?_, fun tu htu a ha =>
          hN4 _ (hPins tu htu).1 _ (hPins tu htu).2.1 (hPins tu htu).2.2 a ha⟩
      obtain ⟨htS, htf⟩ := Finset.mem_filter.1 (hR ht)
      obtain ⟨a, ha, hpat, -⟩ := hEv.2.1 z hz
      have hat : RF a t := by
        by_contra hat
        exact hS (Or.inr (Or.inr ⟨t, htS, htf, a, ha, Or.inl hat⟩))
      exact (hpat t htS).2 hat
    · have hng : ∃ t ∈ s088Forced RF S, (P t).card < K1 := by
        push Not at hg; obtain ⟨t, ht, h⟩ := hg; exact ⟨t, ht, h⟩
      rw [if_neg hg, if_pos hng]
  calc prob p (s091Ev RF p S n j)
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ?_
        by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
        · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv, hN4⟩
        · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
    _ ≤ _ := (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp hgoodp)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Reduction to the good configurations, without bounding them** (as `s091_reduce`, for any
`S`): for all large `n` and `j ≤ M` the same facts about the parameters hold, and the event of
`(S, B_j)` has probability at most `1/n` (the bad configurations) plus the probability that some
good configuration satisfies (N1)–(N4). -/
theorem s091_reduce_good {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    (S : Finset V) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      1 ≤ n ∧ 4 ≤ s087L (1 - p) n ∧
      (n : ℝ) * (1 - p) ^ s088K1 p (Fintype.card V) n j ≤ s088τ p (Fintype.card V) n j ∧
      1 ≤ s088τ p (Fintype.card V) n j ∧
      s088τ p (Fintype.card V) n j ≤
        s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3) ∧
      3 * s087L (1 - p) n ≤ s088B p (Fintype.card V) n j ∧
      (s088B p (Fintype.card V) n j : ℝ) ≤ s088bmax p (Fintype.card V) (s087L (1 - p) n) ∧
      s087L (1 - p) n / 2 ≤ s088K1 p (Fintype.card V) n j ∧
      s088K1 p (Fintype.card V) n j ≤ s087K (1 - p) n ∧
      s087L (1 - p) n - Real.log (s088τ p (Fintype.card V) n j) / s088ω p ≤
        s088K1 p (Fintype.card V) n j ∧
      (Fintype.card V : ℝ) * s088B p (Fintype.card V) n j ≤ n / 2 ∧
      prob p (s091Ev RF p S n j) ≤ 1 / n + prob p (fun E : Config n =>
        ∃ P ∈ (s088Configs n (s088B p (Fintype.card V) n j) S).filter
          (fun P => ∀ t ∈ s088Forced RF S, s088K1 p (Fintype.card V) n j ≤ (P t).card),
          s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) := by
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s090_L_ge hq0 hq1 (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)),
    eventually_ge_atTop 1] with n hLn hLc hn1
  intro j hj
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hτL : L * Real.exp (2 * ω) ≤ 12 * M * ω * L ^ 2 / p ^ (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hLc
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLc hL0]
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτL hε2 hτ1'
  set b := s088B p M n j with hb
  set B' := s088B p M n (j + 1) with hB'
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  set K := s087K (1 - p) n with hKdef
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hτ0 : 0 ≤ τ := by linarith
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hbbm : (M : ℝ) * b ≤ M * s088bmax p M L := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hfac : (M : ℝ) * (M * b) * (τ / n) ≤ Real.log 2 := by
    rw [show (M : ℝ) * (M * b) * (τ / n) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hτmax hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKgt : L - Real.log L / ω < K + 1 := by
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.lt_floor_add_one _
  have hK1K : K1 ≤ K := by
    have hτL' : L * Real.exp (2 * ω) ≤ τ := by
      refine hτL.trans ?_
      have : (12 : ℝ) * M * ω * L ^ 2 / p ^ (2 * M) = 4 * M * (3 * L) * ω * L / p ^ (2 * M) := by
        ring
      rw [this, hτ, s088τ]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : (0 : ℝ) ≤ 4 * M := by positivity
      have := mul_le_mul_of_nonneg_left hb3 h4
      have hωL : 0 ≤ ω * L := by positivity
      rw [← hωdef, ← hL]
      nlinarith
    have hlt : Real.log L + 2 * ω ≤ Real.log τ := by
      have := Real.log_le_log (by positivity) hτL'
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    have : (K1 : ℝ) < K + 1 := by
      have h1 : Real.log τ / ω ≥ Real.log L / ω + 2 := by
        rw [ge_iff_le, div_add' _ _ _ hω.ne', div_le_div_iff_of_pos_right hω]; linarith
      linarith
    exact_mod_cast (show K1 < K + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  have hK1half : L / 2 ≤ K1 := by
    have : Real.log τ / ω ≤ L / 2 := by
      refine le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  -- the bad configurations
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hT1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr (by positivity) hτ0 hτeq
  refine ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMbr, ?_⟩
  set cfg := s088Configs n b S with hcfg
  set good := cfg.filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hgood
  set bad := cfg.filter (fun P => ¬ ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hbad
  have hbadp : prob p (fun E : Config n => ∃ P ∈ bad, s088Ev RF S P B' E) ≤ 1 / n := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ hT1
    calc ∑ P ∈ bad, prob p (s088Ev RF S P B') ≤ ∑ _P ∈ cfg,
          Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          refine le_trans (Finset.sum_le_sum fun P hP => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le)
          obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
          push Not at hPb
          obtain ⟨t, ht, hkt⟩ := hPb
          exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hPc ht hkt
      _ = cfg.card * Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
  calc prob p (s091Ev RF p S n j)
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ?_
        by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
        · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv, hN4⟩
        · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
    _ ≤ _ := (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp le_rfl)

end reduce


/-! ## Poisson weights -/

section poisson

/-- The Poisson weight `π(x, k) = x^k e^{-x} / k!`. -/
noncomputable def s091pi (x : ℝ) (k : ℕ) : ℝ := x ^ k * Real.exp (-x) / (k ! : ℝ)

lemma s091pi_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ s091pi x k := by
  unfold s091pi; positivity

/-- `∑_{k ∈ S} π(x, k) ≤ 1`. -/
lemma s091pi_sum_le {x : ℝ} (hx : 0 ≤ x) (S : Finset ℕ) : ∑ k ∈ S, s091pi x k ≤ 1 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ range N := ⟨S.sup id + 1, fun k hk => Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
  calc ∑ k ∈ S, s091pi x k ≤ ∑ k ∈ range N, s091pi x k :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ => s091pi_nonneg hx k
    _ = (∑ k ∈ range N, x ^ k / (k ! : ℝ)) * Real.exp (-x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by unfold s091pi; ring
    _ ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hx N) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma s091pi_le_one {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : s091pi x k ≤ 1 := by
  simpa using s091pi_sum_le hx {k}

/-- `k! ≥ (k/e)^k`. -/
lemma s091_factorial_ge (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  have h := Stirling.le_factorial_stirling k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * k) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.two_le_pi]
  have h0 : (0 : ℝ) ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
  nlinarith

/-- `x^k e^{-x} ≤ k^k e^{-k}` for `x ≥ 0`, `k ≥ 1`. -/
lemma s091_pow_exp_le {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k * Real.exp (-x) ≤ (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
  rcases hx.lt_or_eq with hx | rfl
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog : Real.log (x / k) ≤ x / k - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hx.ne' hkpos.ne'] at hlog
    have hk' : (k : ℝ) * (Real.log x - Real.log k) ≤ x - k := by
      have := mul_le_mul_of_nonneg_left hlog hkpos.le
      rw [mul_sub (k : ℝ) (x / k), mul_div_cancel₀ _ hkpos.ne', mul_one] at this
      linarith
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hx,
      Real.rpow_def_of_pos hkpos, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [zero_pow (by omega), zero_mul]; positivity

/-- **Stirling**: `π(x, k) ≤ 1/√(2πk)` for `k ≥ 1`. -/
lemma s091pi_le_stirling {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    s091pi x k ≤ 1 / √(2 * Real.pi * k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hst := Stirling.le_factorial_stirling k
  have hs0 : 0 < √(2 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
  have hke : ((k : ℝ) / Real.exp 1) ^ k * Real.exp k = (k : ℝ) ^ k := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_mul_cancel₀ _ (by positivity)]
  unfold s091pi
  rw [div_le_div_iff₀ (by positivity) hs0, one_mul]
  calc x ^ k * Real.exp (-x) * √(2 * Real.pi * k)
      ≤ (k : ℝ) ^ k * Real.exp (-(k : ℝ)) * √(2 * Real.pi * k) :=
        mul_le_mul_of_nonneg_right (s091_pow_exp_le hx hk) hs0.le
    _ = √(2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k := by
        have he : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        rw [← hke]
        calc ((k : ℝ) / Real.exp 1) ^ k * Real.exp k * Real.exp (-(k : ℝ)) *
              √(2 * Real.pi * k) = ((k : ℝ) / Real.exp 1) ^ k *
              (Real.exp k * Real.exp (-(k : ℝ))) * √(2 * Real.pi * k) := by ring
          _ = _ := by rw [he]; ring
    _ ≤ k ! := hst

/-- `π(x, k) ≤ x^k / k! ≤ (e x / k)^k`. -/
lemma s091pi_le_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    s091pi x k ≤ (Real.exp 1 * x / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hf := s091_factorial_ge k
  have hf0 : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  unfold s091pi
  rw [div_le_iff₀ (by positivity)]
  calc x ^ k * Real.exp (-x) ≤ x ^ k := by
        have := Real.exp_le_one_iff.2 (show -x ≤ 0 by linarith)
        have h0 : 0 ≤ x ^ k := by positivity
        nlinarith
    _ = (Real.exp 1 * x / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

/-- `π(x, k) ≤ 2^{-k}` when `8 x ≤ k`. -/
lemma s091pi_le_half {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) (hxk : 8 * x ≤ k) :
    s091pi x k ≤ (1 / 2) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine (s091pi_le_pow hx hk).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  rw [div_le_iff₀ hkpos]
  have := Real.exp_one_lt_d9
  nlinarith

/-- `π(x, k) ≤ e^{-k/4}` when `x ≥ 2k`, `k ≥ 1`. -/
lemma s091pi_le_ratio {x : ℝ} {k : ℕ} (hk : 1 ≤ k) (hxk : 2 * k ≤ x) :
    s091pi x k ≤ Real.exp (-(k : ℝ) / 4) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < x := by linarith
  have hf := s091_factorial_ge k
  have hf0 : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  -- `φ(x/k) ≥ φ(2) = 1 - ln 2 ≥ 1/4`
  have hr : 2 ≤ x / k := by rw [le_div_iff₀ hkpos]; linarith
  have hphi : s087phi 2 ≤ s087phi (x / k) := s087phi_mono (by norm_num) hr
  have hphi2 : (1 : ℝ) / 4 ≤ s087phi 2 := by
    unfold s087phi; have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hkey : (k : ℝ) * Real.log x - x + k - k * Real.log k ≤ -(k : ℝ) / 4 := by
    have h1 : s087phi (x / k) = x / k - 1 - (Real.log x - Real.log k) := by
      unfold s087phi; rw [Real.log_div hx.ne' hkpos.ne']
    have h2 : (1 : ℝ) / 4 ≤ x / k - 1 - (Real.log x - Real.log k) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hkpos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hkpos.ne'] at h3
    linarith
  unfold s091pi
  rw [div_le_iff₀ (by positivity)]
  calc x ^ k * Real.exp (-x) = Real.exp (k * Real.log x - x) := by
        rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv, Real.exp_natCast_mul, Real.exp_log hx]
    _ ≤ Real.exp (-(k : ℝ) / 4) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [div_pow, ← Real.exp_natCast_mul, mul_one, ← Real.exp_log (show (0 : ℝ) < (k : ℝ) ^ k
          by positivity), Real.log_pow, ← Real.exp_sub, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le

end poisson

/-! ## Sums over boxes with four non-trivial coordinates -/

section box

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A product over all points of a function with value `1` at `0`, for a family vanishing off
four points. -/
lemma s091_prod4 {s c b y : V} (hsc : s ≠ c) (hsb : s ≠ b) (hsy : s ≠ y) (hcb : c ≠ b)
    (hcy : c ≠ y) (hby : b ≠ y) (f : ℕ → ℝ) (hf : f 0 = 1) (k : V → ℕ)
    (hk : ∀ t, t ∉ ({s, c, b, y} : Finset V) → k t = 0) :
    ∏ t, f (k t) = f (k s) * f (k c) * f (k b) * f (k y) := by
  rw [← Finset.prod_subset (Finset.subset_univ ({s, c, b, y} : Finset V)) (fun t _ ht => by
    rw [hk t ht, hf])]
  rw [Finset.prod_insert (by simp [hsc, hsb, hsy]), Finset.prod_insert (by simp [hcb, hcy]),
    Finset.prod_insert (by simp [hby]), Finset.prod_singleton]
  ring

/-- **A box sum with four non-trivial coordinates.** If the box is `{0}` off four points and the
summand is a function `G ≥ 0` of the four coordinates, the sum is at most the iterated sum. -/
lemma s091_box4 {s c b y : V} (hsc : s ≠ c) (hsb : s ≠ b) (hsy : s ≠ y) (hcb : c ≠ b)
    (hcy : c ≠ y) (hby : b ≠ y) (Bx : V → Finset ℕ)
    (hBx : ∀ t, t ∉ ({s, c, b, y} : Finset V) → Bx t = {0})
    (F : (V → ℕ) → ℝ) (G : ℕ → ℕ → ℕ → ℕ → ℝ) (hG : ∀ a c d e, 0 ≤ G a c d e)
    (hFG : ∀ k ∈ Fintype.piFinset Bx, F k ≤ G (k s) (k c) (k b) (k y)) :
    ∑ k ∈ Fintype.piFinset Bx, F k ≤
      ∑ a ∈ Bx s, ∑ a' ∈ Bx c, ∑ d ∈ Bx b, ∑ e ∈ Bx y, G a a' d e := by
  set f : (V → ℕ) → ℕ × ℕ × ℕ × ℕ := fun k => (k s, k c, k b, k y) with hf
  have hinj : Set.InjOn f ↑(Fintype.piFinset Bx) := by
    intro k hk k' hk' h
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    funext t
    by_cases ht : t ∈ ({s, c, b, y} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · have e1 := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hk) t
      have e2 := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hk') t
      rw [hBx t ht, Finset.mem_singleton] at e1 e2
      rw [e1, e2]
  calc ∑ k ∈ Fintype.piFinset Bx, F k
      ≤ ∑ k ∈ Fintype.piFinset Bx, G (f k).1 (f k).2.1 (f k).2.2.1 (f k).2.2.2 :=
        Finset.sum_le_sum hFG
    _ = ∑ x ∈ (Fintype.piFinset Bx).image f, G x.1 x.2.1 x.2.2.1 x.2.2.2 :=
        (Finset.sum_image (f := fun x : ℕ × ℕ × ℕ × ℕ => G x.1 x.2.1 x.2.2.1 x.2.2.2) hinj).symm
    _ ≤ ∑ x ∈ Bx s ×ˢ (Bx c ×ˢ (Bx b ×ˢ Bx y)), G x.1 x.2.1 x.2.2.1 x.2.2.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hG _ _ _ _)
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        have := Fintype.mem_piFinset.1 hk
        simp only [hf, Finset.mem_product]
        exact ⟨this s, this c, this b, this y⟩
    _ = _ := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_product]

end box

/-! ## Limits in `L` -/

section limits

/-- `C L^d e^{-cL} → 0`. -/
lemma s091_poly_exp (C : ℝ) (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => C * L ^ d * Real.exp (-(c * L))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h1.const_mul (C / c ^ d)
  rw [mul_zero] at h2
  refine h2.congr fun L => ?_
  simp only [Function.comp_apply, id]
  have hcd : c ^ d ≠ 0 := pow_ne_zero _ hc.ne'
  rw [mul_pow]
  field_simp

/-- `(A + B log L)/√L → 0`. -/
lemma s091_log_div_sqrt (A B : ℝ) :
    Tendsto (fun L : ℝ => (A + B * Real.log L) / √L) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun L : ℝ => A / L ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_div_atTop A
  have h3 := h2.add (h1.const_mul B)
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [Real.sqrt_eq_rpow, add_div, mul_div_assoc]

end limits

/-! ## `K` at `p = 1/2` -/

section Kfacts

/-- At `q = 1/2`: `K ≤ L` and `L ≤ n 2^{-K} ≤ 2L`, for `L = log₂ n ≥ 1`. -/
lemma s091_K_facts {n : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ s087L (1 / 2) n) :
    (s087K (1 / 2) n : ℝ) ≤ s087L (1 / 2) n ∧
      s087L (1 / 2) n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s087K (1 / 2) n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s087K (1 / 2) n ≤ 2 * s087L (1 / 2) n := by
  set L := s087L (1 / 2) n with hLdef
  set K := s087K (1 / 2) n with hKdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h12 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    rw [hLdef, s087L, h12, mul_div_cancel₀ _ hl2.ne', Real.exp_log hnpos]
  have hlogb : Real.logb (1 / (1 / 2)) L = Real.log L / Real.log 2 := by rw [h12]; rfl
  have hKfl : K = ⌊L - Real.log L / Real.log 2⌋₊ := by rw [hKdef, s087K, ← hLdef, hlogb]
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hq : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = Real.exp (-(Real.log 2 * m)) := fun m => by
    rw [show -(Real.log 2 * (m : ℝ)) = (m : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  -- `log L < L log 2` for `L ≥ 1`
  have hlogLt : Real.log L < Real.log 2 * L := by
    have hs : 0 < √L := Real.sqrt_pos.2 (by linarith)
    have hss : √L * √L = L := Real.mul_self_sqrt (by linarith)
    have h1 : Real.log √L ≤ √L - 1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log L = 2 * Real.log √L := by
      rw [← Real.log_rpow hs, Real.rpow_two, sq, hss]
    have hl : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    nlinarith [sq_nonneg (√L - 1.45)]
  have hexp : (n : ℝ) * (1 / 2 : ℝ) ^ K = Real.exp (Real.log 2 * (L - K)) := by
    rw [hnL, hq, ← Real.exp_add]; ring_nf
  have hKlt : L - Real.log L / Real.log 2 < K + 1 := by rw [hKfl]; exact Nat.lt_floor_add_one _
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt 0 (L - Real.log L / Real.log 2) with h | h
    · have := Nat.floor_le h
      rw [← hKfl] at this
      have : 0 ≤ Real.log L / Real.log 2 := div_nonneg hlogL hl2.le
      linarith
    · have : K = 0 := by rw [hKfl]; exact Nat.floor_eq_zero.2 (by linarith)
      rw [this]; push_cast; linarith
  · rw [hexp]
    have hK0 : (K : ℝ) ≤ L - Real.log L / Real.log 2 := by
      rcases le_or_gt 0 (L - Real.log L / Real.log 2) with h | h
      · have := Nat.floor_le h; rwa [← hKfl] at this
      · -- then `L < log₂ L`, impossible for `L ≥ 1`
        exfalso
        rw [sub_neg, lt_div_iff₀ hl2] at h; linarith
    calc L = Real.exp (Real.log L) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (by
          have : Real.log L / Real.log 2 ≤ L - K := by linarith
          rw [div_le_iff₀ hl2] at this; linarith)
  · rw [hexp]
    calc Real.exp (Real.log 2 * (L - K)) ≤ Real.exp (Real.log L + Real.log 2) :=
          Real.exp_le_exp.2 (by
            have : L - K ≤ Real.log L / Real.log 2 + 1 := by linarith
            have := mul_le_mul_of_nonneg_left this hl2.le
            rw [mul_add, mul_div_cancel₀ _ hl2.ne'] at this; linarith)
      _ = 2 * L := by rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log two_pos]; ring

end Kfacts

/-! ## Checking crude boundedness on a concrete frame -/

section crudecheck

variable {ι : Type*} [DecidableEq ι]

/-- `f_H` with integer values, at integer `β`. -/
def s091fZ (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι) (β : ℤ) : ℤ :=
  ∑ u ∈ In, (if u ∈ H then β else if u ∈ F then 1 else 0) -
    ∑ cu ∈ P, (if cu.1 ∈ H then β else if cu.1 ∈ F then 1 else 0) *
      (if cu.2 ∈ H then β else if cu.2 ∈ F then 1 else 0)

lemma s091fZ_cast (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι) (β : ℤ) :
    s088f In F P H (β : ℝ) = ((s091fZ In F P H β : ℤ) : ℝ) := by
  unfold s088f s088Q s088pt s091fZ
  push_cast
  congr 1

/-- (U3) for one `H` from three integer values: `f(2) ≤ -1`, `f(3) ≤ f(1)` (so `f'(2) ≤ 0`)
and `f(3) ≠ f(2)` if `H ≠ ∅`. -/
lemma s091_formCond (In F : Finset ι) (P : Finset (ι × ι)) (H : Finset ι)
    (h2 : s091fZ In F P H 2 ≤ -1) (h31 : s091fZ In F P H 3 ≤ s091fZ In F P H 1)
    (h32 : H.Nonempty → s091fZ In F P H 3 ≠ s091fZ In F P H 2) :
    s088FormCond In F P H := by
  obtain ⟨a, c, d, -, hf⟩ := s088f_poly In F P H
  have e1 := s091fZ_cast In F P H 1
  have e2 := s091fZ_cast In F P H 2
  have e3 := s091fZ_cast In F P H 3
  push_cast at e1 e2 e3
  rw [hf] at e1 e2 e3
  have h2' : (s091fZ In F P H 2 : ℝ) ≤ -1 := by exact_mod_cast h2
  have h31' : (s091fZ In F P H 3 : ℝ) ≤ s091fZ In F P H 1 := by exact_mod_cast h31
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, s091fZ_cast]; exact h2'
  · intro x hx y hy hxy
    rw [hf, hf]
    have hx2 : (2 : ℝ) ≤ x := hx
    have hslope : (c : ℝ) - 4 * a ≤ 0 := by nlinarith
    have hy2 : (2 : ℝ) ≤ y := hy
    have key : (-(a : ℝ) * y ^ 2 + c * y + d) - (-(a : ℝ) * x ^ 2 + c * x + d) =
        (y - x) * ((c : ℝ) - a * (x + y)) := by ring
    have h1 : (c : ℝ) - a * (x + y) ≤ 0 := by nlinarith
    have h2 : 0 ≤ y - x := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h2 h1]
  · intro hH
    refine ⟨3, 2, ?_⟩
    rw [show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num,
      s091fZ_cast, s091fZ_cast]
    exact_mod_cast h32 hH

end crudecheck

section crudecheck2

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

omit [Fintype V] [DecidableEq V] in
lemma s091_noReturn {U : Finset V} {α : V → V} (h : ∀ u ∈ U, α u ∉ U) : s088NoReturn U α := by
  intro u hu i hi hj
  rcases Nat.lt_or_ge 1 i with h1 | h1
  · exact absurd (hj 1 h1) (by simpa using h u hu)
  · have : i = 1 := by omega
    subst this
    simp only [Function.iterate_one]
    intro he
    have := h u hu
    rw [he] at this
    exact this hu

/-- **Crude boundedness from finite checks**: pendants `U` with anchors `α` outside `U`, and
(U3) checked through integer values of `f_H`. -/
lemma s091_crude_of (S U : Finset V) (α : V → V) (hnex : ¬ s088Excluded RF S) (hU : U ⊆ S)
    (h1 : ∀ u ∈ U, α u ∈ s088Forced RF S ∧ α u ≠ u ∧ (¬ RF u (α u) ∨ ¬ RF (α u) u))
    (h2 : ∀ x ∈ U, ∀ y ∈ U, α x = α y → x = y) (h3 : ∀ u ∈ U, α u ∉ U)
    (h4 : ∀ H ∈ (S \ U).powerset, (∀ u ∈ H, ¬ (u ∈ s088Forced RF S ∧ ¬ RF u u)) →
      s091fZ (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H 2 ≤ -1 ∧
      s091fZ (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H 3 ≤
        s091fZ (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H 1 ∧
      (H.Nonempty → s091fZ (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H 3 ≠
        s091fZ (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H 2)) :
    s088Crude RF S := by
  refine ⟨hnex, U, hU, α, h1, fun x hx y hy h => h2 x hx y hy h, s091_noReturn h3,
    fun H hH hHc => ?_⟩
  obtain ⟨a, b, c⟩ := h4 H (Finset.mem_powerset.2 hH) hHc
  exact s091_formCond _ _ _ H a b c

end crudecheck2

section others

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- Hypothesis (4) from finite checks: every `S ⊊ V` other than `S₀` and `S₁` is excluded, and
`S₁` is crudely bounded. -/
lemma s091_others_of {p : ℝ} (S0 S1 : Finset V)
    (hEx : ∀ S : Finset V, S ≠ univ → S ≠ S0 → S ≠ S1 → s088Excluded RF S)
    (hC : s088Crude RF S1) :
    ∀ S : Finset V, S ≠ univ → S ≠ S0 →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S := by
  intro S hS hS0
  by_cases h1 : S = S1
  · subst h1; exact Or.inr (Or.inl hC)
  · exact Or.inl (hEx S hS hS0 h1)

end others

/-- A map moving one point. -/
def s091α1 {V : Type*} [DecidableEq V] (u t : V) : V → V := fun v => if v = u then t else v

/-- A map moving two points. -/
def s091α2 {V : Type*} [DecidableEq V] (u t u' t' : V) : V → V :=
  fun v => if v = u then t else if v = u' then t' else v

section limits2

/-- `C L^d e^{-cL} e^{e (A + B log L)²} → 0` for `c > 0`, `C, e ≥ 0`. -/
lemma s091_quasi {C : ℝ} (hC : 0 ≤ C) (d : ℕ) {c : ℝ} (hc : 0 < c) (A B : ℝ) {e : ℝ}
    (he : 0 ≤ e) :
    Tendsto (fun L : ℝ => C * L ^ d * Real.exp (-(c * L)) * Real.exp (e * (A + B * Real.log L) ^ 2))
      atTop (𝓝 0) := by
  have h1 := s091_log_div_sqrt A B
  set δ : ℝ := √(c / (2 * (e + 1))) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hev : ∀ᶠ L : ℝ in atTop, e * (A + B * Real.log L) ^ 2 ≤ c / 2 * L := by
    filter_upwards [h1.eventually (Metric.ball_mem_nhds 0 hδ0), eventually_gt_atTop (0 : ℝ)]
      with L hL hL0
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at hL
    have hs : 0 < √L := Real.sqrt_pos.2 hL0
    have hss : √L ^ 2 = L := Real.sq_sqrt hL0.le
    obtain ⟨h1, h2⟩ := hL
    rw [div_lt_iff₀ hs] at h2
    rw [lt_div_iff₀ hs] at h1
    have hsq : (A + B * Real.log L) ^ 2 ≤ δ ^ 2 * L := by
      calc (A + B * Real.log L) ^ 2 ≤ (δ * √L) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        _ = δ ^ 2 * L := by rw [mul_pow, hss]
    have hδ2 : δ ^ 2 = c / (2 * (e + 1)) := Real.sq_sqrt (by positivity)
    rw [hδ2] at hsq
    have : e * (c / (2 * (e + 1)) * L) ≤ c / 2 * L := by
      rw [show e * (c / (2 * (e + 1)) * L) = (e / (e + 1)) * (c / 2 * L) by field_simp]
      have : e / (e + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : 0 ≤ c / 2 * L := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq he]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s091_poly_exp C d (half_pos hc))
    ((eventually_ge_atTop (0 : ℝ)).mono fun L hL => by positivity) ?_
  · filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    have h0 : 0 ≤ C * L ^ d := by positivity
    calc C * L ^ d * Real.exp (-(c * L)) * Real.exp (e * (A + B * Real.log L) ^ 2)
        ≤ C * L ^ d * Real.exp (-(c * L)) * Real.exp (c / 2 * L) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hL) (by positivity)
      _ = C * L ^ d * Real.exp (-(c / 2 * L)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- `(A + B log L)³ (8L + 1)/√L³ → 0`. -/
lemma s091_log_cube (A B : ℝ) :
    Tendsto (fun L : ℝ => (A + B * Real.log L) ^ 3 * (1 / √L) ^ 3 * (8 * L + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun L : ℝ => A / L ^ (1 / 6 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_div_atTop A
  have h3 := (h2.add (h1.const_mul B)).pow 3
  have h4 : Tendsto (fun L : ℝ => (8 * L + 1) / L) atTop (𝓝 8) := by
    have : Tendsto (fun L : ℝ => (8 : ℝ) + L⁻¹) atTop (𝓝 8) := by
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).add tendsto_inv_atTop_zero
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    field_simp
  have h5 := h3.mul h4
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hr : (L ^ (1 / 6 : ℝ)) ^ 3 = √L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Real.sqrt_eq_rpow]; norm_num
  have hr0 : 0 < L ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hL _
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  rw [show (A / L ^ (1 / 6 : ℝ) + B * (Real.log L / L ^ (1 / 6 : ℝ))) =
    (A + B * Real.log L) / L ^ (1 / 6 : ℝ) by field_simp, div_pow, hr]
  have hsq : √L * √L = L := Real.mul_self_sqrt hL.le
  field_simp
  ring_nf
  rw [Real.sq_sqrt hL.le]

end limits2

end Modal.Random
