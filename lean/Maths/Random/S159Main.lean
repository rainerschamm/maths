import Maths.Random.S159Sum
import Maths.Random.S159Red
import Maths.Statements.S071

/-!
# S159, part 7: the assembly

For a frame with (P1)–(P3) of Theorem 93 (`S093Hyp`), (H1) (`t ↛ y`, and `r ↛ y` or
`q' ↛ y`), the points `r, q', t` forced for `S₀ = {y, r, q', t}`, and (H2) (every other
`S ⊊ V` excluded, crudely bounded or sharply bounded with leaves):

* `s159_bound`: for all large `n`,
  `Pr(𝒢_n ↠ ℱ) ≤ e^Δ (T + (B+1)² τ e^{-K/200}) + (B+1)⁴ e² τ⁴ ((3/4)^K + τ²/n) + n^{-η}`,
  where `K = K₁(M)`, `B = B_M`, `τ = τ_M` (Theorem 88's parameters at `j = M`),
  `Δ = 3Bτ/n`, and `T` is any bound for the near term `μ p_μ(q) p_μ(q+1) Ψ_q`.
* `s159_part1`: `limsup Pr ≤ 1/(2π)`: for every `ε > 0`, `Pr(𝒢_n ↠ ℱ) ≤ 1/(2π) + ε` for all
  large `n`.
-/

namespace Modal.Random

open Real Finset Filter Topology
open scoped Nat

section main

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- The event of case (D) on the box `[K, B]³`. -/
def s159D (β : Fin 4 → Bool) (K B : ℕ) {n : ℕ} (E : Config n) : Prop :=
  ∃ r ∈ Icc K B, ∃ q ∈ Icc K B, ∃ t ∈ Icc K B, ∃ ω ∈ s062Cfg n (s159sz 1 r q t),
    s093H β ω (fun e => E e.1 e.2)

/-- The event of case (C) on the box. -/
def s159Cev (β : Fin 4 → Bool) (K B : ℕ) {n : ℕ} (E : Config n) : Prop :=
  ∃ k ∈ Icc 2 B, ∃ r ∈ Icc K B, ∃ q ∈ Icc K B, ∃ t ∈ Icc K B,
    ∃ ω ∈ s062Cfg n (s159sz k r q t), s159C β ω (fun e => E e.1 e.2)

/-- `Pr` of an event on `x` read on `E`. -/
lemma s159_prob_eq {n : ℕ} (A : (Fin n × Fin n → Bool) → Prop) :
    prob (1 / 2 : ℝ) (fun E : Config n => A (fun e => E e.1 e.2)) = pr (1 / 2 : ℝ) A := by
  rw [prob_eq_pr]

/-- **The first moment of (D).** -/
theorem s159_prob_D (β : Fin 4 → Bool) (K B n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => s159D β K B E) ≤
      ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  unfold s159D
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun ω hω => by rw [s159_prob_eq, s159_pr_H_eq β hω],
    Finset.sum_const, nsmul_eq_mul]

/-- **The first moment of (C).** -/
theorem s159_prob_C (β : Fin 4 → Bool) (K B n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => s159Cev β K B E) ≤
      ∑ k ∈ Icc 2 B, ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  unfold s159Cev
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  refine (prob_exists_le h0 h1 _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun ω _ => s159_prob_eq _

/-- `K₁(M) ≤ K₁(j)` and `B_j ≤ B_M`. -/
lemma s159_K1_anti {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M n j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M)
    (hL4 : 4 ≤ s087L (1 - p) n) (hcτ : s088cτ p M ≤ s087L (1 - p) n)
    (hε2 : ((M : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤ s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * M * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * M)) :
    s088K1 p M n M ≤ s088K1 p M n j := by
  have hω := s088ω_pos hp0 hp1
  obtain ⟨-, -, -, hτj, -⟩ := s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  have hB : s088B p M n j ≤ s088B p M n M := s088B_mono hp0 hp1 hM (by linarith) hj
  have hτ : s088τ p M n j ≤ s088τ p M n M := by
    unfold s088τ
    have : (s088B p M n j : ℝ) ≤ s088B p M n M := by exact_mod_cast hB
    have hL : 0 ≤ s087L (1 - p) n := by linarith
    gcongr
  unfold s088K1
  refine Nat.ceil_mono ?_
  have := Real.log_le_log (by linarith) hτ
  have := div_le_div_of_nonneg_right this hω.le
  linarith

/-- The facts about the parameters at `j = M` for large `n` (`p = 1/2`). -/
structure S159Large (M n : ℕ) : Prop where
  L4 : 4 ≤ s087L (1 - 1 / 2) n
  cτ : s088cτ (1 / 2) M ≤ s087L (1 - 1 / 2) n
  ε2 : ((M : ℝ) + 4) * Real.log (s087L (1 - 1 / 2) n) / s088ω (1 / 2) ≤ s087L (1 - 1 / 2) n / 2
  τ1 : 1 ≤ 12 * M * s088ω (1 / 2) * s087L (1 - 1 / 2) n ^ 2 / (1 / 2 : ℝ) ^ (2 * M)

/-- The parameters at `j = M`: `K ≥ L/2`, `B ≤ b_max`, `1 ≤ τ ≤ c_τ L^{M+3}`, `n 2^{-K} ≤ τ`. -/
lemma s159_params {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (h : S159Large M n) :
    s087L (1 - 1 / 2) n / 2 ≤ s088K1 (1 / 2) M n M ∧
    (s088B (1 / 2) M n M : ℝ) ≤ s088bmax (1 / 2) M (s087L (1 - 1 / 2) n) ∧
    1 ≤ s088τ (1 / 2) M n M ∧
    s088τ (1 / 2) M n M ≤ s088cτ (1 / 2) M * s087L (1 - 1 / 2) n ^ (M + 3) ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s088K1 (1 / 2) M n M ≤ s088τ (1 / 2) M n M := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hL4, hcτ, hε2, hτ1'⟩ := h
  obtain ⟨hb3, hbmax, -, hτ1, hτmax, hlogτ, hK1ge, -, -, -, -⟩ :=
    s088_param_facts hp0 hp1 hM le_rfl hL4 hcτ hε2 hτ1'
  have hω := s088ω_pos hp0 hp1
  set L := s087L (1 - 1 / 2) n
  set τ := s088τ (1 / 2) M n M
  set K := s088K1 (1 / 2) M n M
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨?_, hbmax, hτ1, hτmax, ?_⟩
  · have : Real.log τ / s088ω (1 / 2) ≤ L / 2 :=
      le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  · have hn' : (n : ℝ) = Real.exp (s088ω (1 / 2) * L) := s088_n_eq hp0 hp1 hn
    have hq : (1 / 2 : ℝ) ^ K = (1 - 1 / 2) ^ K := by norm_num
    rw [hq, s088_qpow hp1, hn', ← Real.exp_add]
    calc Real.exp (s088ω (1 / 2) * L + -(s088ω (1 / 2) * K)) ≤ Real.exp (Real.log τ) :=
          Real.exp_le_exp.2 (by
            have : L - K ≤ Real.log τ / s088ω (1 / 2) := by linarith
            have := (le_div_iff₀' hω).1 this
            linarith)
      _ = τ := Real.exp_log (by linarith)

/-- `C L^m e^{-cL} → 0`. -/
lemma s159_pe (C : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => C * L ^ m * Real.exp (-(c * L))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul (C / c ^ m)
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp_apply, id]
  rw [mul_pow]
  field_simp

/-- `C L^m e^{-cL} ≤ ε` eventually in `n`, with `L = log₂ n`. -/
lemma s159_pe_ev (C : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * s087L (1 - 1 / 2) n ^ m * Real.exp (-(c * s087L (1 - 1 / 2) n)) ≤ ε :=
  (s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)).eventually
    ((s159_pe C m hc).eventually (ge_mem_nhds hε))

set_option maxHeartbeats 1000000 in
/-- **The bound of Theorem 159** for large `n`, with any bound `T` for the near term. -/
theorem s159_bound (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, S159Large (Fintype.card X) n ∧
      ∀ T : ℝ, 0 ≤ T →
      (∀ q ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
          (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)), s159Near n (q + 1) q →
        ((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
          s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) *
          s159Psi n (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
            (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)) q ≤ T) →
      s071pi (1 / 2) RF n ≤
        exp (3 * s088B (1 / 2) (Fintype.card X) n (Fintype.card X) *
            s088τ (1 / 2) (Fintype.card X) n (Fintype.card X) / n) *
          (T + ((s088B (1 / 2) (Fintype.card X) n (Fintype.card X) : ℝ) + 1) ^ 2 *
            s088τ (1 / 2) (Fintype.card X) n (Fintype.card X) *
            exp (-((s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X) : ℝ) / 200))) +
        ((s088B (1 / 2) (Fintype.card X) n (Fintype.card X) : ℝ) + 1) ^ 4 *
          (exp 2 * s088τ (1 / 2) (Fintype.card X) n (Fintype.card X) ^ 4 *
            ((3 / 4 : ℝ) ^ s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X) +
              s088τ (1 / 2) (Fintype.card X) n (Fintype.card X) ^ 2 / n)) +
        (n : ℝ) ^ (-η) := by
  classical
  set M := Fintype.card X with hMdef
  have hM : 1 ≤ M := Fintype.card_pos_iff.2 ⟨cx⟩
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set S0 : Finset X := {cy, cr, cq, ct} with hS0
  set β := s159β RF cy cr cq ct with hβ
  set G : (n : ℕ) → Config n → Prop := fun n E => ¬ S159Large M n ∨
    s159D β (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) E ∨
    s159Cev β (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) E with hG
  have hGimp : ∀ n j : ℕ, j ≤ M → ∀ E : Config n,
      ∀ P ∈ s088Configs n (s088B (1 / 2) M n j) S0,
      (∀ t ∈ s088Forced RF S0, s088K1 (1 / 2) M n j ≤ (P t).card) →
      s088Ev RF S0 P (s088B (1 / 2) M n (j + 1)) E → s090N4 RF S0 P E → G n E := by
    intro n j hj E P hP hgood hEv hN4
    by_cases hL : S159Large M n
    swap
    · exact Or.inl hL
    right
    have hK := s159_K1_anti hp0 hp1 hM hj hL.L4 hL.cτ hL.ε2 hL.τ1
    have hBm : s088B (1 / 2) M n j ≤ s088B (1 / 2) M n M :=
      s088B_mono hp0 hp1 hM (by linarith [hL.L4]) hj
    have hbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hP).1
    have hsz : ∀ c ∈ S0, 1 ≤ (P c).card ∧ (P c).card ≤ s088B (1 / 2) M n M := by
      intro c hc
      have := hbox c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, ↓reduceIte,
        Finset.mem_Icc] at this
      exact ⟨this.1, this.2.trans hBm⟩
    have hmem : ∀ c, (c = cy ∨ c = cr ∨ c = cq ∨ c = ct) → c ∈ S0 := fun c hc => by
      simp only [hS0, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hlow : ∀ c ∈ s088Forced RF S0, s088K1 (1 / 2) M n M ≤ (P c).card :=
      fun c hc => hK.trans (hgood c hc)
    have hr : (P cr).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow cr hforced.1, (hsz cr (hmem cr (by tauto))).2⟩
    have hq : (P cq).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow cq hforced.2.1, (hsz cq (hmem cq (by tauto))).2⟩
    have ht : (P ct).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow ct hforced.2.2, (hsz ct (hmem ct (by tauto))).2⟩
    have hω := s159_cfg H hP hEv hN4
    obtain ⟨hy1, hyB⟩ := hsz cy (hmem cy (by tauto))
    rcases Nat.lt_or_ge (P cy).card 2 with h1 | h2
    · have h1' : (P cy).card = 1 := by omega
      left
      refine ⟨_, hr, _, hq, _, ht, s159ω P cy cr cq ct, ?_, s159_good_H H hP hEv hN4 h1'⟩
      rw [← h1']; exact hω
    · right
      exact ⟨_, Finset.mem_Icc.2 ⟨h2, hyB⟩, _, hr, _, hq, _, ht, s159ω P cy cr cq ct, hω,
        s159_good_C H hP hEv hN4⟩
  obtain ⟨η, hη, hev⟩ := s159_reduce hp0 hp1 (S0 := S0) hcrit G hGimp
  refine ⟨η, hη, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, S159Large M n := by
    filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM)] with n hn
    exact ⟨hn.1, hn.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩
  -- the remaining facts for large `n`
  set ω := s088ω (1 / 2 : ℝ) with hωd
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set cτ := s088cτ (1 / 2) M with hcτd
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1) with hcbd
  have hτsq := s159_pe_ev (cτ ^ 2) (2 * (M + 3)) hω one_pos
  have hBτ := s159_pe_ev (4 * cb * cτ) ((M + 2) + (M + 3)) hω one_pos
  filter_upwards [hev, hlarge, eventually_ge_atTop 1, hLt.eventually (eventually_ge_atTop 20),
    hτsq, hBτ] with n h1 hL hn hL20 hτsq hBτ
  refine ⟨hL, fun T hT0 hT => ?_⟩
  obtain ⟨hKL, hBb, hτ1, hτc, hτK⟩ := s159_params hM hn hL
  set L := s087L (1 - 1 / 2) n with hLd
  set K := s088K1 (1 / 2) M n M with hKd
  set B := s088B (1 / 2) M n M with hBd
  set τ := s088τ (1 / 2) M n M with hτd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnexp : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn
  have hnL : ∀ x : ℝ, x * Real.exp (-(ω * L)) ≤ 1 → x ≤ n := fun x hx => by
    rw [hnexp]
    have : Real.exp (-(ω * L)) * Real.exp (ω * L) = 1 := by rw [← Real.exp_add]; simp
    have h0 := Real.exp_pos (ω * L)
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  have hK10 : 10 ≤ K := by
    have : (10 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hcτ0 : 0 ≤ cτ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hL0 (M + 3))
    linarith
  have hτn : τ ^ 2 ≤ n := by
    refine hnL _ (le_trans ?_ hτsq)
    have : τ ^ 2 ≤ cτ ^ 2 * L ^ (2 * (M + 3)) := by
      have := pow_le_pow_left₀ (by linarith) hτc 2
      calc τ ^ 2 ≤ (cτ * L ^ (M + 3)) ^ 2 := this
        _ = cτ ^ 2 * L ^ (2 * (M + 3)) := by ring
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hBn : 4 * (B : ℝ) * τ ≤ n := by
    refine hnL _ (le_trans ?_ hBτ)
    have hbm : s088bmax (1 / 2) M L = cb * L ^ (M + 2) := by rw [s088bmax]
    have hB0 : (0 : ℝ) ≤ B := by positivity
    have : 4 * (B : ℝ) * τ ≤ 4 * cb * cτ * L ^ ((M + 2) + (M + 3)) := by
      rw [pow_add]
      have h1 : (B : ℝ) ≤ cb * L ^ (M + 2) := hbm ▸ hBb
      have := mul_le_mul h1 hτc (by linarith) (le_trans hB0 h1)
      nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  -- the probability
  have hGle : prob (1 / 2 : ℝ) (fun E : Config n => G n E) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => s159D β K B E) +
        prob (1 / 2 : ℝ) (fun E : Config n => s159Cev β K B E) := by
    refine le_trans (prob_mono hp0.le hp1.le fun E h => ?_) (prob_or_le hp0.le hp1.le _ _)
    rcases h with h | h
    · exact absurd hL h
    · exact h
  have hΔ : ∀ r ∈ Icc K B, ∀ q ∈ Icc K B, ∀ t ∈ Icc K B,
      (q : ℝ) * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q ≤ 3 * B * τ / n := by
    intro r hr q hq t ht
    simp only [Finset.mem_Icc] at hr hq ht
    have hu : ∀ x, K ≤ x → (1 / 2 : ℝ) ^ x ≤ τ / n := fun x hx => by
      rw [le_div_iff₀ hn0]
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hx
      nlinarith
    have hqB : (q : ℝ) ≤ B := by exact_mod_cast hq.2
    have hrtB : (r : ℝ) + t ≤ 2 * B := by
      have : r + t ≤ 2 * B := by omega
      exact_mod_cast this
    have h1 := mul_le_mul hqB (hu r hr.1) (by positivity) (by positivity)
    have h2 := mul_le_mul hrtB (hu q hq.1) (by positivity) (by positivity)
    have e : (B : ℝ) * (τ / n) + 2 * B * (τ / n) = 3 * B * τ / n := by ring
    linarith
  have hD := (s159_prob_D β K B n).trans (s159_Dsum_gen hn hK10 hτK hΔ hT0 hT)
  have hβ : (β 2 = false ∧ β 3 = false) ∨ (β 1 = false ∧ β 3 = false) := by
    have h3 : β 3 = false := by simp [hβ, s159β, hH1.1]
    rcases hH1.2 with h | h
    · right; exact ⟨by simp [hβ, s159β, h], h3⟩
    · left; exact ⟨by simp [hβ, s159β, h], h3⟩
  have hC := (s159_prob_C β K B n).trans
    (s159_Csum β hβ hn (by omega) hτ1 hτK hτn hBn)
  unfold s071pi
  calc prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob (1 / 2 : ℝ) (fun E : Config n => G n E) + (n : ℝ) ^ (-η) := h1
    _ ≤ _ := by linarith

end main

end Modal.Random

namespace Modal.Random

open Real Finset Filter Topology

section limsup

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- The near term `μ p_μ(q) p_μ(q+1) Ψ_q` at size `n`. -/
noncomputable def s159Tn (M n q : ℕ) : ℝ :=
  ((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
    s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) *
    s159Psi n (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) q

set_option maxHeartbeats 1000000 in
/-- **From a bound for the near term to a bound for the upper limit.** If, for every `ε' > 0`,
the near term is eventually at most `T₀ + ε'`, then `Pr(𝒢_n ↠ ℱ) ≤ T₀ + ε` eventually, for
every `ε > 0`. -/
theorem s159_limsup_of_near_P (Pn : ℕ → Prop) (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hT1 : T0 ≤ 1)
    (hnear : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop, Pn n →
      ∀ q ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
        (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)),
        s159Near n (q + 1) q → s159Tn (Fintype.card X) n q ≤ T0 + ε') :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Pn n → s071pi (1 / 2) RF n ≤ T0 + ε := by
  intro ε hε
  obtain ⟨η, hη, hev⟩ := s159_bound H hH1 hforced hcrit
  set M := Fintype.card X with hMdef
  have hM : 1 ≤ M := Fintype.card_pos_iff.2 ⟨cx⟩
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set e := min (ε / 8) 1 with he
  have he0 : 0 < e := lt_min (by positivity) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have he6 : 8 * e ≤ ε := by have := min_le_left (ε / 8) 1; linarith
  set ω := s088ω (1 / 2 : ℝ) with hωd
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set cτ := s088cτ (1 / 2) M with hcτd
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1) with hcbd
  have hcb0 : 0 ≤ cb := by
    rw [hcbd]; have : 0 ≤ s088c1 (1 / 2) M := s088c1_nonneg hp0 hp1; positivity
  set c43 := Real.log (4 / 3) / 2 with hc43
  have hc43p : 0 < c43 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    rw [hc43]; positivity
  set δ := Real.log (1 + e) with hδ
  have hδ0 : 0 < δ := Real.log_pos (by linarith)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hev, hnear e he0, eventually_ge_atTop 1, hLt.eventually (eventually_ge_atTop 20),
    s159_pe_ev (3 * cb * cτ) ((M + 2) + (M + 3)) hω hδ0,
    s159_pe_ev ((cb + 1) ^ 2 * cτ) (2 * (M + 2) + (M + 3)) (by norm_num : (0 : ℝ) < 1 / 400) he0,
    s159_pe_ev ((cb + 1) ^ 4 * exp 2 * cτ ^ 4) (4 * (M + 2) + 4 * (M + 3)) hc43p
      (by positivity : (0 : ℝ) < e / 2),
    s159_pe_ev ((cb + 1) ^ 4 * exp 2 * cτ ^ 6) (4 * (M + 2) + 6 * (M + 3)) hω
      (by positivity : (0 : ℝ) < e / 2),
    s159_pe_ev 1 0 (mul_pos hη hω) he0] with n hb hT hn hL20 hΔ hX2 hX3a hX3b hX4 hPn
  replace hT := hT hPn
  obtain ⟨hL, hbound⟩ := hb
  have hTb := hbound (T0 + e) (by positivity) hT
  obtain ⟨hKL, hBb, hτ1, hτc, hτK⟩ := s159_params hM hn hL
  set L := s087L (1 - 1 / 2) n with hLd
  set K := s088K1 (1 / 2) M n M with hKd
  set B := s088B (1 / 2) M n M with hBd
  set τ := s088τ (1 / 2) M n M with hτd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnexp : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hcτ0 : 0 ≤ cτ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hL0 (M + 3))
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hbm : s088bmax (1 / 2) M L = cb * L ^ (M + 2) := by rw [s088bmax]
  have hBc : (B : ℝ) ≤ cb * L ^ (M + 2) := hbm ▸ hBb
  have hB1 : (B : ℝ) + 1 ≤ (cb + 1) * L ^ (M + 2) := by
    have : (1 : ℝ) ≤ L ^ (M + 2) := one_le_pow₀ hL1
    nlinarith
  have hinvn : 1 / (n : ℝ) = Real.exp (-(ω * L)) := by
    rw [hnexp, one_div, ← Real.exp_neg]
  -- (i) the factor `e^Δ`
  have hΔ' : Real.exp (3 * B * τ / n) ≤ 1 + e := by
    have h1 : 3 * (B : ℝ) * τ / n ≤ δ := by
      refine le_trans ?_ hΔ
      rw [div_eq_mul_one_div, hinvn, pow_add]
      have := mul_le_mul hBc hτc hτ0 (by positivity)
      have h3 : 3 * (B : ℝ) * τ ≤ 3 * cb * cτ * (L ^ (M + 2) * L ^ (M + 3)) := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    calc Real.exp (3 * B * τ / n) ≤ Real.exp δ := Real.exp_le_exp.2 h1
      _ = 1 + e := Real.exp_log (by linarith)
  -- (ii)
  have hK2 : (L / 2 : ℝ) ≤ K := hKL
  have hX2' : ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200)) ≤ e := by
    refine le_trans ?_ hX2
    have e1 : Real.exp (-((K : ℝ) / 200)) ≤ Real.exp (-(1 / 400 * L)) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : ((B : ℝ) + 1) ^ 2 ≤ ((cb + 1) * L ^ (M + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB1 2
    calc ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200))
        ≤ ((cb + 1) * L ^ (M + 2)) ^ 2 * (cτ * L ^ (M + 3)) * Real.exp (-(1 / 400 * L)) := by
          gcongr
      _ = _ := by ring
  -- (iii)
  have h34 : (3 / 4 : ℝ) ^ K ≤ Real.exp (-(c43 * L)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4), ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have hl : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    rw [hl, hc43]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    nlinarith
  have hτn : τ ^ 2 / n ≤ cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)) := by
    rw [div_eq_mul_one_div, hinvn]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := pow_le_pow_left₀ hτ0 hτc 2
    calc τ ^ 2 ≤ (cτ * L ^ (M + 3)) ^ 2 := this
      _ = _ := by ring
  have hX3' : ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n)) ≤ e := by
    have e2 : ((B : ℝ) + 1) ^ 4 ≤ ((cb + 1) * L ^ (M + 2)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hB1 4
    have e3 : τ ^ 4 ≤ (cτ * L ^ (M + 3)) ^ 4 := pow_le_pow_left₀ hτ0 hτc 4
    have hsum : (3 / 4 : ℝ) ^ K + τ ^ 2 / n ≤
        Real.exp (-(c43 * L)) + cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)) :=
      add_le_add h34 hτn
    calc ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n))
        ≤ ((cb + 1) * L ^ (M + 2)) ^ 4 * (exp 2 * (cτ * L ^ (M + 3)) ^ 4 *
            (Real.exp (-(c43 * L)) + cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)))) := by
          gcongr
      _ = (cb + 1) ^ 4 * exp 2 * cτ ^ 4 * L ^ (4 * (M + 2) + 4 * (M + 3)) *
            Real.exp (-(c43 * L)) +
          (cb + 1) ^ 4 * exp 2 * cτ ^ 6 * L ^ (4 * (M + 2) + 6 * (M + 3)) *
            Real.exp (-(ω * L)) := by ring
      _ ≤ e / 2 + e / 2 := add_le_add hX3a hX3b
      _ = e := by ring
  -- (iv)
  have hX4' : (n : ℝ) ^ (-η) ≤ e := by
    refine le_trans (le_of_eq ?_) hX4
    rw [hnexp, ← Real.exp_mul]; simp only [pow_zero, one_mul, mul_one]; ring_nf
  -- the total
  have hX20 : 0 ≤ ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200)) := by positivity
  calc s071pi (1 / 2) RF n ≤ _ := hTb
    _ ≤ (1 + e) * (T0 + e + e) + e + e := by
        gcongr
    _ ≤ T0 + ε := by nlinarith

/-- The version without a restriction on the sizes. -/
theorem s159_limsup_of_near (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hT1 : T0 ≤ 1)
    (hnear : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
        (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)),
        s159Near n (q + 1) q → s159Tn (Fintype.card X) n q ≤ T0 + ε') :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) RF n ≤ T0 + ε := fun ε hε =>
  (s159_limsup_of_near_P (fun _ => True) H hH1 hforced hcrit hT0 hT1
    (fun ε' hε' => (hnear ε' hε').mono fun _ h _ => h) ε hε).mono fun _ h => h trivial

end limsup

end Modal.Random
