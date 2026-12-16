import Maths.Random.S092Sharp
import Maths.Statements.S090

/-!
# S92: one `j` and one set that is sharply bounded with equality

`s092_j_sharp` is `s090_j_sharp` (`Maths/Statements/S090.lean`) for `ValidE` (no requirement
(S)) with one core point `t₀` of weight `ρ_{t₀} = 1/2` (a capped or a tied leaf, or `Θ = 1/2`):
the bound carries the additional factor `e^{-K g(n)}`, `g = s092g (1 - p) c₅` with
`0 ≤ c₅ ≤ c/2`, `c = min(ω²/(2(s+1)), ω/2)`, by `s092_single_sum` for `t₀` (in place of
`s087_single_sum`). The proof is the original's with `sharp_total_gen` in place of
`sharp_total`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section onej

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

set_option maxHeartbeats 2000000 in
open Classical in
/-- **One `j ≤ M` and one set `S` that is sharply bounded with leaves** (data `d`): the
probability that the clusters of `S` form a configuration satisfying (N1)–(N4) is at most
`1/n + 2 ∏_{t ∈ R0} (2^{c₂+1} τ_m^{|Gv|} n^{δ_t} C₈₇) ∏_{u paid} (⌈γ_u⌉+2) τ_m^{…} n^{-γ_u}`,
for `n` large in the sense of the hypotheses (`τ_m = c_τ L^{M+3}` bounds every `τ`). -/
theorem s092_j_sharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {n j : ℕ} (hj : j ≤ Fintype.card V) (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p (Fintype.card V) ≤ s087L (1 - p) n)
    (hε2 : ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤
      s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hfac' : (Fintype.card V : ℝ) ^ 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) *
      (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
      (Fintype.card V ^ 2) ≤ n)
    (hMb' : Fintype.card V * s088bmax p (Fintype.card V) (s087L (1 - p) n) ≤ n / 2)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    {S : Finset V} (hS : ¬ s088Excluded RF S) {d : S090Data V} (hd : d.ValidE RF p S)
    (s c2 : ℕ) (hs : ∀ t ∈ d.R0, Real.exp (-s088ω p * s) ≤ d.ρc p t)
    (hbigs : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * (s + 1))) (s088ω p / 2) / 2 * s087K (1 - p) n)
    (h4τ : 4 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^ 2 ≤ n)
    (hτL : s087L (1 - p) n * Real.exp (2 * s088ω p) ≤
      12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hc2 : (1 - p) ^ c2 * (4 * Real.exp (s088ω p + 2)) ≤ 1)
    {t0 : V} (ht0 : t0 ∈ d.R0) (hρt0 : d.ρc p t0 = 1 / 2) {c5 : ℝ} (hc5 : 0 ≤ c5)
    (hc5c : c5 ≤ min (s088ω p ^ 2 / (2 * (s + 1))) (s088ω p / 2) / 2) :
    prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
      1 / n + 2 * ((∏ t ∈ d.R0, (2 ^ (c2 + 1) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^ d.Gv.card *
          (n : ℝ) ^ (d.δ t) * s090C87 (s088ω p) s ((Fintype.card V : ℝ) + 4) (s087L (1 - p) n))) *
        Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) *
        ∏ u ∈ d.Pd, ((⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
            (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
            (((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
              Real.log (1 / (1 - p)))) *
          (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card))) := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  set b := s088B p M n j with hb
  set B' := s088B p M n (j + 1) with hB'
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  set K := s087K (1 - p) n with hKdef
  set A := K - K1 with hA
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set τm := s088cτ p M * L ^ (M + 3) with hτm
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hLpos : 0 < L := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hττm : τ ≤ τm := hτmax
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
    exact mul_le_mul h1 hττm hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hLn : Real.log n = ω * L := by rw [hn, Real.log_exp]
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKle : (K : ℝ) ≤ L - Real.log L / ω := by
    have harg : 0 ≤ L - Real.log L / ω := by linarith
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.floor_le harg
  have hKgt : L - Real.log L / ω < K + 1 := by
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.lt_floor_add_one _
  have hKL : (K : ℝ) ≤ L := by have := div_nonneg hlogL0 hω.le; linarith
  have hKA : K - A ≤ K1 := by omega
  have hAL : ω * (A : ℝ) ≤ ((M : ℝ) + 4) * Real.log L := by
    rcases le_or_gt K K1 with h | h
    · have : A = 0 := by omega
      rw [this]; simp; positivity
    · have hAc : (A : ℝ) = K - K1 := by rw [hA, Nat.cast_sub h.le]
      rw [hAc]
      have h1 : (K : ℝ) - K1 ≤ Real.log τ / ω := by
        have := div_nonneg hlogL0 hω.le
        linarith
      have h2 := (le_div_iff₀' hω).1 h1
      linarith
  -- `K₁ ≤ K`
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
  -- `k* = K + c₂`
  have hK1half : L / 2 ≤ K1 := by
    have : Real.log τ / ω ≤ L / 2 := by
      refine le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  have hks : (n : ℝ) * (1 - p) ^ (K + c2) ≤ K1 / Real.exp 2 := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hnqK : (n : ℝ) * (1 - p) ^ K ≤ 2 * Real.exp ω * K := by
      rw [s088_qpow hp1]
      have := hμ2
      rw [div_le_iff₀ hKpos] at this
      convert this using 2; rw [← hωdef]; ring_nf
    have hqc : (1 - p) ^ c2 ≤ 1 / (4 * Real.exp (ω + 2)) := by
      rw [le_div_iff₀ (by positivity)]; exact hc2
    calc (n : ℝ) * (1 - p) ^ (K + c2) = ((n : ℝ) * (1 - p) ^ K) * (1 - p) ^ c2 := by
          rw [pow_add]; ring
      _ ≤ (2 * Real.exp ω * K) * (1 / (4 * Real.exp (ω + 2))) :=
          mul_le_mul hnqK hqc (by positivity) (by positivity)
      _ = K / (2 * Real.exp 2) := by
          rw [Real.exp_add]; field_simp; ring
      _ ≤ K1 / Real.exp 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (K : ℝ) ≤ 2 * K1 := by linarith
          nlinarith [Real.exp_pos 2]
  have h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4 := by
    have hqK1 : (1 - p) ^ K1 ≤ τ / n := by rw [le_div_iff₀ hnpos]; linarith
    calc (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ τ * (τ / n) :=
          mul_le_mul hτK1 hqK1 (by positivity) hτ0
      _ ≤ τm * (τm / n) := mul_le_mul hττm (div_le_div_of_nonneg_right hττm hnpos.le)
          (by positivity) (by linarith)
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  -- the bad configurations
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hT1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr (by positivity) hτ0 hτeq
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
  have hgoodp := hd.good_union hp0 hp1 hS (B' := B') hτK1 hn1 hfac
  -- the sum over the sizes
  set c := min (ω ^ 2 / (2 * (s + 1))) (ω / 2) with hcdef
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  have hKr : (0 : ℝ) ≤ K := by positivity
  have hKbig2 : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤ c / 2 * K := by
    have : 2 * ω * (A : ℝ) ≤ 2 * ((M : ℝ) + 4) * Real.log L := by linarith only [hAL]
    linarith only [this, hbigs]
  have hKbig : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤ c * K := by
    have : c / 2 * K ≤ c * K := by nlinarith
    linarith
  -- the factor of the tie
  set G := s092g (1 - p) c5 n with hGdef
  have hKn : 1 ≤ s087K (1 - p) n := hK
  have hG0 : 0 ≤ G := s092g_nonneg (by linarith) hc5 hn1 hKn
  have hGc : G ≤ c / 2 := (s092g_le_c5 _ _ _).trans hc5c
  have hGφ : ∀ k : ℕ, K - A ≤ k →
      G ≤ s087phi (d.ρc p t0 * μ * Real.exp (-ω * ((k : ℝ) - K))) := by
    intro k _
    rw [hρt0, hμ, s092_half_arg (ω := ω) (n := n) (k := k) hK, ← s088_q_eq hp1]
    exact s092g_le_phi (by linarith) hn1 hKn (k : ℤ)
  have hρle : ∀ t ∈ d.R0, d.ρc p t ≤ 1 := by
    intro t _
    unfold S090Data.ρc
    split_ifs with h1 h2
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
        (s090leaves d.Lf d.α t).card)]
    · have : 0 ≤ d.Θ (1 - p) t := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · norm_num
  set Bnd : V → ℝ := fun t => if t = t0 then s090C87 ω s ((M : ℝ) + 4) L * Real.exp (-(K * G))
    else s090C87 ω s ((M : ℝ) + 4) L with hBnd
  have hB : ∀ t ∈ d.R0, ∑ k ∈ Icc (K - A) b,
      s087g K (Real.log (1 / (1 - p))) A μ (d.ρc p t) ((k : ℝ) - K) ≤ Bnd t := by
    intro t ht
    by_cases h : t = t0
    · subst h
      simp only [hBnd, ↓reduceIte]
      exact s092_single_sum (K := K) (A := A) (μ := μ) (ρ := d.ρc p t) (c0 := (M : ℝ) + 4)
        (L := L) s hω hK hμ1 hμ2 (hs t ht) (hρle t ht) (by linarith) (by positivity) hAL
        hKbig2 hG0 hGc hGφ b
    · simp only [hBnd, h, ↓reduceIte]
      exact s087_single_sum (K := K) (A := A) (μ := μ) (ρ := d.ρc p t) (c0 := (M : ℝ) + 4)
        (L := L) s hω hK hμ1 hμ2 (hs t ht) (hρle t ht) (by linarith) (by positivity) hAL
        hKbig b
  have hst := hd.sharp_total_gen (b := b) (ks := K + c2) (s := s) hp0 hp1 hn1
    hK11 hK hKA hks h4 hμ hμ1 hμ2 hs Bnd hB
  have hC87 : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
  have hτm1 : 1 ≤ τm := hτ1.trans hττm
  have heG : 0 ≤ Real.exp (-(K * G)) := (Real.exp_pos _).le
  -- the core points
  have hcore : ∀ t ∈ d.R0, d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log (1 / d.ρc p t)) *
      Bnd t ≤ 2 ^ (c2 + 1) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L *
        (if t = t0 then Real.exp (-(K * G)) else 1) := by
    intro t ht
    have hbase : d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log (1 / d.ρc p t)) *
        s090C87 ω s ((M : ℝ) + 4) L ≤
        2 ^ (c2 + 1) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L := by
      refine mul_le_mul_of_nonneg_right ?_ hC87
      refine (hd.cost_le hp0 hp1 hn1 hn hKL hK1K hτK1 hτ1 ht).trans ?_
      have : τ ^ d.Gv.card ≤ τm ^ d.Gv.card := pow_le_pow_left₀ hτ0 hττm _
      have h0 : (0 : ℝ) ≤ 2 ^ (c2 + 1) := by positivity
      have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (d.δ t) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
    by_cases h : t = t0
    · simp only [hBnd, h, ↓reduceIte]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h ▸ hbase) heG
    · simp only [hBnd, h, ↓reduceIte, mul_one]
      exact hbase
  have hprodE : ∏ t ∈ d.R0, (2 ^ (c2 + 1) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
      s090C87 ω s ((M : ℝ) + 4) L * (if t = t0 then Real.exp (-(K * G)) else 1)) =
      (∏ t ∈ d.R0, (2 ^ (c2 + 1) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) *
      s090C87 ω s ((M : ℝ) + 4) L)) * Real.exp (-(K * G)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' d.R0 t0, if_pos ht0]
  -- the paid points
  have hpaid : ∀ u ∈ d.Pd, ∑ x ∈ d.box RF S K1 b u, d.fP RF S p n K1 u x ≤
      (⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) *
        τm ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) *
        τm ^ (((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
          Real.log (1 / (1 - p)))) *
        (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card) := by
    intro u hu
    have he2 := hd.paid_two u hu
    have heM : d.dcnt u ≤ M ^ 2 := by
      have := Finset.card_le_univ (d.Gv.filter fun e => d.rcv e = u)
      simpa [S090Data.dcnt, s090cnt, Fintype.card_prod, hMdef, sq] using this
    have hτn : 2 * τ ^ d.dcnt u ≤ n := by
      have h1 : τ ^ d.dcnt u ≤ τm ^ (M ^ 2) :=
        (pow_le_pow_right₀ hτ1 heM).trans (pow_le_pow_left₀ hτ0 hττm _)
      linarith
    have huML : u ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) hu
    have huR : u ∉ d.Reps := fun h => huML (hd.reps_ML h)
    have hbox : ∀ x ∈ d.box RF S K1 b u, 1 ≤ x := by
      intro x hx
      simp only [S090Data.box, huR, huML, ↓reduceIte, s088gBx, hd.pd_S hu] at hx
      split_ifs at hx <;> simp only [Finset.mem_Icc] at hx <;> omega
    have hγ : ∀ k : ℕ, 1 ≤ k → s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card ≤
        k * ((d.dcnt u : ℝ) - 1) + (d.pins RF S u).card *
          (Real.log (1 / (1 - (1 - p) ^ k)) / Real.log (1 / (1 - p))) :=
      fun k hk => s090_gain_le hp0 hp1 (by omega) hk
    have hsum := s090_paid_sum (q := 1 - p) (τ := τ) (L := L) (by linarith) (by linarith)
      (n := n) (K1 := K1) (e := d.dcnt u) (i := (d.pins RF S u).card) hn1
      (by rw [hLn]; rfl) he2 hτ1 hτK1 hK1ge hτn
      (s090_gain_nonneg hp0 hp1 (by omega)) hγ _ hbox
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hsum.trans ?_)
    · simp only [S090Data.fP]; ring_nf
    · have hlam : 0 ≤ ((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
          Real.log (1 / (1 - p))) := by
        have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this)
          (s088ω_pos hp0 hp1).le)
      have h1 : τ ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) ≤
          τm ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) :=
        pow_le_pow_left₀ hτ0 hττm _
      have h2 := Real.rpow_le_rpow hτ0 hττm hlam
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card) := by
        positivity
      have h4 : (0 : ℝ) ≤ (⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) := by
        positivity
      gcongr
  have hXc0 : ∀ t, 0 ≤ d.Xc RF S p K1 (K + c2) t := fun t => by
    unfold S090Data.Xc; split_ifs <;> positivity
  have hfP0 : ∀ u x, 0 ≤ d.fP RF S p n K1 u x := fun u x => by
    unfold S090Data.fP
    have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 (by linarith); linarith
    positivity
  -- together
  calc prob p (fun E : Config n => ∃ P ∈ cfg, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ?_
        by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
        · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv, hN4⟩
        · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
    _ ≤ 1 / n + _ := (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp hgoodp)
    _ ≤ _ := by
        refine add_le_add le_rfl (hst.trans (mul_le_mul_of_nonneg_left (mul_le_mul
          ((Finset.prod_le_prod₀ (fun t _ => ?_) hcore).trans (le_of_eq hprodE))
          (Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun x _ => ?_) hpaid)
          (Finset.prod_nonneg fun u _ => Finset.sum_nonneg fun x _ => ?_)
          (mul_nonneg (Finset.prod_nonneg fun t _ => ?_) heG)) (by norm_num)))
        · have : 0 ≤ Bnd t := by
            simp only [hBnd]; split_ifs
            · exact mul_nonneg hC87 heG
            · exact hC87
          exact mul_nonneg (mul_nonneg (hXc0 t) (Real.exp_pos _).le) this
        · exact hfP0 _ _
        · exact hfP0 _ _
        · exact mul_nonneg (by positivity) hC87

end onej

end Modal.Random

/-! ## A set that is sharply bounded with equality, for all large `n` -/

namespace Modal.Random

open Finset Filter Topology

section eqev

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

set_option maxHeartbeats 2000000 in
open Classical in
/-- **A set that is sharply bounded with equality** (data `d` with `∑ δ = ∑ γ` and a core point
`t₀` of weight `1/2`): there are `c_max > 0` and `D` such that for all large `n`, every
`c₅ ∈ [0, c_max]` and every `j ≤ M`, the probability that the clusters of `S` form a
configuration satisfying (N1)–(N4) is at most `1/n + 2 L^D e^{-K g(n)}`,
`g = s092g (1 - p) c₅`. -/
theorem s092_eq_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {S : Finset V} (hS : ¬ s088Excluded RF S) {d : S090Data V} (hd : d.ValidE RF p S)
    (heq : ∑ t ∈ d.R0, d.δ t = ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card)
    {t0 : V} (ht0 : t0 ∈ d.R0) (hρt0 : d.ρc p t0 = 1 / 2) :
    ∃ cmax : ℝ, 0 < cmax ∧ ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ c5 : ℝ, 0 ≤ c5 → c5 ≤ cmax →
      ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        1 / n + 2 * s087L (1 - p) n ^ D *
          Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) := by
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  -- the weights and `s`
  have hρpos : ∀ t ∈ d.R0, 0 < d.ρc p t := by
    intro t ht
    unfold S090Data.ρc
    split_ifs with h1 h2
    · positivity
    · linarith [(hd.pl_spec h2).2.2.1]
    · norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ t ∈ d.R0, Real.exp (-ω * s) ≤ d.ρc p t := by
    have h : Tendsto (fun s : ℕ => Real.exp (-ω * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -ω < 0 by linarith))
      simpa [Function.comp_def] using this
    exact ((eventually_all_finset d.R0).2 fun t ht =>
      h.eventually (ge_mem_nhds (hρpos t ht))).exists
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, (1 - p) ^ c2 * (4 * Real.exp (ω + 2)) ≤ 1 := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    obtain ⟨c2, hc2⟩ := (h.eventually (ge_mem_nhds (show (0 : ℝ) <
      1 / (4 * Real.exp (ω + 2)) by positivity))).exists
    exact ⟨c2, by rw [le_div_iff₀ (by positivity)] at hc2; exact hc2⟩
  set c := min (ω ^ 2 / (2 * (s + 1))) (ω / 2) with hcdef
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c / 2, by positivity, ?_⟩
  set γs := ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card with hγs
  set δs := ∑ t ∈ d.R0, d.δ t with hδs
  set a1 := ⌈2 + 4 / ω⌉₊ + s with ha1
  set Acst : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hAcst
  set γu : V → ℝ := fun u => s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card with hγu
  set bu : V → ℝ := fun u => ((d.pins RF S u).card : ℝ) *
    (Real.log (1 / (1 - (1 - p))) / Real.log (1 / (1 - p))) with hbu
  have hbu0 : ∀ u, 0 ≤ bu u := fun u => by
    have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this) hω.le)
  set Dc : ℝ := ((c2 + 1 + (M + 4) * d.Gv.card + 1 : ℕ) : ℝ) + 2 * ((M : ℝ) + 4) * a1 with hDc
  set Du : V → ℝ := fun u => ((1 + (M + 4) * (d.dcnt u * ⌈γu u⌉₊) : ℕ) : ℝ) +
    ((M : ℝ) + 4) * bu u with hDu
  refine ⟨d.R0.card * Dc + ∑ u ∈ d.Pd, Du u, ?_⟩
  set D0 := Real.log (2 * Real.exp ω) with hD0
  have hD00 : 0 ≤ D0 := Real.log_nonneg (by have := Real.add_one_le_exp ω; linarith)
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) hq0 hq1 (c0 := (M : ℝ) + 4) (by positivity) s,
    s087_eventually (q := 1 - p) hq0 hq1 (c0 := 2 * ((M : ℝ) + 4) + D0 + 1) (by positivity) s,
    hLt.eventually (s088_poly_le_exp (4 * s088cτ p M ^ 2) (2 * (M + 3)) hω),
    s090_L_ge hq0 hq1 (max (Real.exp 1)
      (max Acst (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)))),
    (eventually_all_finset d.Pd).2 (fun u _ => s090_L_ge hq0 hq1 ((⌈γu u⌉₊ : ℝ) + 2)),
    eventually_ge_atTop 1]
    with n hLn hK hK' h4 hLc hLu hn1
  intro c5 hc50 hc5c j hj
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4 h4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, -, -⟩ := hK
  obtain ⟨-, -, -, -, -, -, hbig', -⟩ := hK'
  have hLe : Real.exp 1 ≤ L := le_trans (le_max_left _ _) hLc
  have hL2 : 2 ≤ L := le_trans (by have := Real.add_one_le_exp 1; linarith) hLe
  have hlogL : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hLA : Acst ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLc
  have hLτ : Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLc
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hτL : L * Real.exp (2 * ω) ≤ 12 * M * ω * L ^ 2 / p ^ (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hLτ
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLτ hL0]
  have h4τ : 4 * (s088cτ p M * L ^ (M + 3)) ^ 2 ≤ n := by
    rw [mul_pow, ← pow_mul, mul_comm (M + 3) 2]; linarith
  have hbig : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((M : ℝ) + 4) * Real.log L + 1 ≤ c / 2 * s087K (1 - p) n := by
    have hK0 : (0 : ℝ) ≤ s087K (1 - p) n := Nat.cast_nonneg _
    have : 2 * (D0 + 1) * 1 ≤ 2 * (D0 + 1) * Real.log L :=
      mul_le_mul_of_nonneg_left hlogL (by positivity)
    have hb2 : D0 + 2 * (2 * ((M : ℝ) + 4) + D0 + 1) * Real.log L + 1 ≤
        c * s087K (1 - p) n := hbig'
    show D0 + 2 * ((M : ℝ) + 4) * Real.log L + 1 ≤ c / 2 * s087K (1 - p) n
    nlinarith
  have hj' := s092_j_sharp hp0 hp1 hM hj hn1 hL4 hωL hcτL hε2 hτ1' hfac' hτn' hMb' hK1 hμ1 hμ2
    hS hd s c2 hs hbig h4τ hτL hc2 ht0 hρt0 hc50 hc5c
  refine hj'.trans ?_
  -- the factors
  have hcτ0 : 0 ≤ s088cτ p M := by
    have := s088c1_nonneg (M := M) hp0 hp1; rw [s088cτ]; positivity
  have hLpos : 0 < L := by linarith
  have hT : ∀ t ∈ d.R0, 2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L ≤ L ^ Dc * (n : ℝ) ^ (d.δ t) := by
    intro t _
    have := s090_core_factor (c2 := c2) (G := d.Gv.card) (M := M) (a := a1) (ω := ω) hcτ0
      (by positivity : (0 : ℝ) ≤ (M : ℝ) + 4) hL2 hcτL hLA
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (d.δ t) := by positivity
    calc _ = (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
          s090C87 ω s ((M : ℝ) + 4) L) * (n : ℝ) ^ (d.δ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this h0
  have hP : ∀ u ∈ d.Pd, ((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u) ≤
      L ^ Du u * (n : ℝ) ^ (-γu u) := by
    intro u hu
    have := s090_paid_factor (M := M) (a := d.dcnt u * ⌈γu u⌉₊) hcτ0 (by linarith) hcτL
      (hLu u hu) (hbu0 u)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hprod1 : ∏ t ∈ d.R0, (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L) ≤
      L ^ (d.R0.card * Dc) * (n : ℝ) ^ δs := by
    refine (Finset.prod_le_prod₀ (fun t _ => ?_) hT).trans (le_of_eq ?_)
    · have : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
      positivity
    · rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hnpos, Finset.prod_const,
        ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1; ring_nf
  have hprod2 : ∏ u ∈ d.Pd, (((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u)) ≤
      L ^ (∑ u ∈ d.Pd, Du u) * (n : ℝ) ^ (-γs) := by
    refine (Finset.prod_le_prod₀ (fun u _ => by positivity) hP).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hnpos, ← Real.rpow_sum_of_pos hLpos,
      Finset.sum_neg_distrib]
  have hdiff : δs = γs := heq
  have hnn : (n : ℝ) ^ δs * (n : ℝ) ^ (-γs) = 1 := by
    rw [← Real.rpow_add hnpos, hdiff, add_neg_cancel, Real.rpow_zero]
  set eG := Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  have hfin : (∏ t ∈ d.R0, (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L)) * eG *
      ∏ u ∈ d.Pd, (((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u)) ≤
      L ^ (d.R0.card * Dc + ∑ u ∈ d.Pd, Du u) * eG := by
    have h1 := mul_le_mul_of_nonneg_right hprod1 heG0
    have h2 := mul_le_mul h1 hprod2 (Finset.prod_nonneg fun u _ => by positivity)
      (mul_nonneg (by positivity) heG0)
    refine h2.trans (le_of_eq ?_)
    rw [Real.rpow_add hLpos]
    calc L ^ ((d.R0.card : ℝ) * Dc) * (n : ℝ) ^ δs * eG * (L ^ (∑ u ∈ d.Pd, Du u) *
          (n : ℝ) ^ (-γs)) = L ^ ((d.R0.card : ℝ) * Dc) * L ^ (∑ u ∈ d.Pd, Du u) * eG *
          ((n : ℝ) ^ δs * (n : ℝ) ^ (-γs)) := by ring
      _ = _ := by rw [hnn, mul_one]
  have := mul_le_mul_of_nonneg_left hfin (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end eqev

end Modal.Random
