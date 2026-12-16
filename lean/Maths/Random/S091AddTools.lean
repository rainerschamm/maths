import Maths.Statements.S108
import Maths.Random.S091Tools

/-!
# The addendum to Theorem 109: the framework for a single failing set, refined criterion

The tie theorems (`Maths/Random/S091Tools.lean`) bound the sets other than `S₀` by Theorems 88
and 90 at the thresholds `B_j = s088B p |V| n j`. The addendum to Theorem 109 (monograph,
chapter 5, proof of `thm:joint-pairs`) lets the other sets satisfy the refined criterion of
Theorems 108–110 and 144 (`s108Criterion`), which needs the wide gaps of
`s108B p |V| n j = s088B p M' n (ix j)` (`M' = s108Mp |V|`). Here:

* `s091A_reduce_good`, `s091A_reduce`: `s091_reduce_good`, `s091_reduce` for any threshold
  constant `Mp ≥ |V|`, any index `i ≤ Mp` and any upper threshold `B'` (the facts are those of
  `s091_reduce` with `Mp` in place of `|V|`);
* `s091AOk`: a set satisfying one of the disjuncts of the refined criterion;
* `s091A_bound_of_S0`, `s091A_absent_of_S0`: if every `S ⊊ V`, `S ≠ S₀`, satisfies `s091AOk`
  and the events of `S₀` at the gaps of `s108B` have probability at most `f n → 0`, the frame is
  absent, with `Pr(𝒢_n ↠ ℱ) ≤ (|V| + 1) f n + n^{-η}`.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section reduceA

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The event of `(S, b, B')` with (N1)–(N4), `b = s088B p Mp n i`. -/
def s091AEv (RF : V → V → Prop) [DecidableRel RF] (p : ℝ) (Mp : ℕ) (S : Finset V) (n i B' : ℕ)
    (E : Config n) : Prop :=
  ∃ P ∈ s088Configs n (s088B p Mp n i) S, s088Ev RF S P B' E ∧ s090N4 RF S P E

set_option maxHeartbeats 2000000 in
open Classical in
/-- **`s091_reduce_good` for a threshold constant `Mp ≥ |V|`**: for all large `n`, `i ≤ Mp` and
every `B'`, the facts about the parameters (for `Mp`) hold, and the event has probability at
most `1/n` plus the probability that a good configuration satisfies (N1)–(N4). -/
theorem s091A_reduce_good {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V)
    {Mp : ℕ} (hMp : Fintype.card V ≤ Mp) (S : Finset V) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ Mp, ∀ B' : ℕ,
      1 ≤ n ∧ 4 ≤ s087L (1 - p) n ∧
      (n : ℝ) * (1 - p) ^ s088K1 p Mp n i ≤ s088τ p Mp n i ∧
      1 ≤ s088τ p Mp n i ∧
      s088τ p Mp n i ≤ s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3) ∧
      3 * s087L (1 - p) n ≤ s088B p Mp n i ∧
      (s088B p Mp n i : ℝ) ≤ s088bmax p Mp (s087L (1 - p) n) ∧
      s087L (1 - p) n / 2 ≤ s088K1 p Mp n i ∧
      s088K1 p Mp n i ≤ s087K (1 - p) n ∧
      s087L (1 - p) n - Real.log (s088τ p Mp n i) / s088ω p ≤ s088K1 p Mp n i ∧
      (Mp : ℝ) * s088B p Mp n i ≤ n / 2 ∧
      prob p (s091AEv RF p Mp S n i B') ≤ 1 / n + prob p (fun E : Config n =>
        ∃ P ∈ (s088Configs n (s088B p Mp n i) S).filter
          (fun P => ∀ t ∈ s088Forced RF S, s088K1 p Mp n i ≤ (P t).card),
          s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
  set MV := Fintype.card V with hMVdef
  set M := Mp with hMdef
  have hM : 1 ≤ M := le_trans hMV hMp
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s090_L_ge hq0 hq1 (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)),
    eventually_ge_atTop 1] with n hLn hLc hn1
  intro j hj B'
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
  -- the facts for `card V`
  have hMVM : (MV : ℝ) ≤ M := by exact_mod_cast hMp
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hMbrV : (MV : ℝ) * b ≤ n / 2 := le_trans (mul_le_mul_of_nonneg_right hMVM hb0) hMbr
  have hMbV : MV * b ≤ n := by
    have : ((MV * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
  have hbMV : 2 ≤ MV * b := by
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ MV * b := Nat.mul_le_mul_right _ hMV
  have hpM : p ^ (2 * M) ≤ p ^ (2 * MV) :=
    pow_le_pow_of_le_one hp0.le hp1.le (by omega)
  have hT1V : (((n : ℝ) + 1) ^ b) ^ MV *
      Real.exp (-(p ^ (2 * MV) * τ * (((n : ℝ) - MV * b) / n))) ≤ 1 / n := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      (s088_count_tiny hn hbMV hωL)
    have h1 : (1 : ℝ) / 2 ≤ ((n : ℝ) - MV * b) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    have h2 : 4 * (MV : ℝ) * b * ω * L ≤ p ^ (2 * MV) * τ := by
      have : p ^ (2 * M) * τ ≤ p ^ (2 * MV) * τ := mul_le_mul_of_nonneg_right hpM hτ0
      have h3 : 4 * (MV : ℝ) * b * ω * L ≤ 4 * M * b * ω * L := by
        have : 0 ≤ b * ω * L := by positivity
        nlinarith
      linarith
    have h0 : 0 ≤ p ^ (2 * MV) * τ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  refine ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMbr, ?_⟩
  set cfg := s088Configs n b S with hcfg
  set good := cfg.filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hgood
  set bad := cfg.filter (fun P => ¬ ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hbad
  have hbadp : prob p (fun E : Config n => ∃ P ∈ bad, s088Ev RF S P B' E) ≤ 1 / n := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ hT1V
    calc ∑ P ∈ bad, prob p (s088Ev RF S P B') ≤ ∑ _P ∈ cfg,
          Real.exp (-(p ^ (2 * MV) * τ * (((n : ℝ) - MV * b) / n))) := by
          refine le_trans (Finset.sum_le_sum fun P hP => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le)
          obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
          push Not at hPb
          obtain ⟨t, ht, hkt⟩ := hPb
          exact s088_bad RF hp0 hp1 hτ0 hτlow hMbV hPc ht hkt
      _ = cfg.card * Real.exp (-(p ^ (2 * MV) * τ * (((n : ℝ) - MV * b) / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
  calc prob p (s091AEv RF p M S n j B')
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ?_
        by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
        · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv, hN4⟩
        · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
    _ ≤ _ := (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp le_rfl)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **`s091_reduce` for a threshold constant `Mp ≥ |V|`**: for a set `S` that is not excluded,
for all large `n`, `i ≤ Mp` and every `B'`, the facts of `s091A_reduce_good` hold and the event
has probability at most `1/n + ∑_{sizes} ∏_t C(n, k_t) · 2 W(k)`. -/
theorem s091A_reduce {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V)
    {Mp : ℕ} (hMp : Fintype.card V ≤ Mp)
    {S : Finset V} (hS : ¬ s088Excluded RF S) (R : Finset V) (D Pins : Finset (V × V))
    (hR : R ⊆ s088Forced RF S) (hD : ∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2)
    (hPins : ∀ tu ∈ Pins, tu.1 ∈ S ∧ tu.2 ∈ S ∧ RF tu.1 tu.2) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ Mp, ∀ B' : ℕ,
      1 ≤ n ∧ 4 ≤ s087L (1 - p) n ∧
      (n : ℝ) * (1 - p) ^ s088K1 p Mp n i ≤ s088τ p Mp n i ∧
      1 ≤ s088τ p Mp n i ∧
      s088τ p Mp n i ≤ s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3) ∧
      3 * s087L (1 - p) n ≤ s088B p Mp n i ∧
      (s088B p Mp n i : ℝ) ≤ s088bmax p Mp (s087L (1 - p) n) ∧
      s087L (1 - p) n / 2 ≤ s088K1 p Mp n i ∧
      s088K1 p Mp n i ≤ s087K (1 - p) n ∧
      s087L (1 - p) n - Real.log (s088τ p Mp n i) / s088ω p ≤ s088K1 p Mp n i ∧
      (Mp : ℝ) * s088B p Mp n i ≤ n / 2 ∧
      prob p (s091AEv RF p Mp S n i B') ≤ 1 / n +
        ∑ k ∈ Fintype.piFinset (s088gBx S (s088Forced RF S) (s088K1 p Mp n i)
          (s088B p Mp n i)),
          (∏ t, (n.choose (k t) : ℝ)) * (2 * s091W p n R D Pins k) := by
  set MV := Fintype.card V with hMVdef
  set M := Mp with hMdef
  have hM : 1 ≤ M := le_trans hMV hMp
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  filter_upwards [s091A_reduce_good (RF := RF) hp0 hp1 hMV hMp S,
    hLt.eventually (s088_large_L hp0 hp1 hM)] with n hred hLn
  intro j hj B'
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMbr, hprob⟩ :=
    hred j hj B'
  refine ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMbr, ?_⟩
  obtain ⟨-, -, -, -, -, -, hfac', -, -, -, -⟩ := hLn
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (s088ω p * L) := s088_n_eq hp0 hp1 hn1
  rw [← hn] at hfac'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set b := s088B p M n j with hb
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  have hτ0 : 0 ≤ τ := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfac : (M : ℝ) * (M * b) * (τ / n) ≤ Real.log 2 := by
    rw [show (M : ℝ) * (M * b) * (τ / n) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hτmax hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hMVM : (MV : ℝ) ≤ M := by exact_mod_cast hMp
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
  refine hprob.trans (add_le_add le_rfl ?_)
  refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
  refine le_trans ?_ (s088_good_sum (n := n) (b := b) (K1 := K1) S (s088Forced RF S) _ hW0)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun P hP => ?_
  by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
  · have hng : ¬ ∃ t ∈ s088Forced RF S, (P t).card < K1 := by
      push Not; exact hg
    rw [if_pos hg, if_neg hng]
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hP).2
    have hU : (S.biUnion P).card ≤ M * b :=
      le_trans (s088_card_U hP) (Nat.mul_le_mul_right _ hMp)
    have hRc : (R.card : ℝ) ≤ M := le_trans (by exact_mod_cast Finset.card_le_univ _) hMVM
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

end reduceA

/-! ## The top level with the refined criterion for the other sets -/

section absentA

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- A set satisfying one disjunct of the refined criterion (`s108Criterion`): excluded, crudely
bounded, sharply bounded with leaves (90), with pinning families (144), or with joint forcing,
joint pairs or pinned leaves (108–110). -/
def s091AOk (RF : V → V → Prop) [DecidableRel RF] (p : ℝ) (S : Finset V) : Prop :=
  s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S ∨ s144Sharp RF p S ∨
    s108Sharp RF p S

open Classical in
/-- **Absence from a single failing set, refined criterion for the others.** If every
`S ⊊ V` other than `S₀` satisfies `s091AOk`, and the events of `S₀` with the thresholds
`s088B p M' n i` (`M' = s108Mp |V|`, any `i ≤ M'`, any `B'`) have probability at most `f n` for
large `n`, then for some `η > 0` and all large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ (|V| + 1) f n + n^{-η}`. -/
theorem s091A_bound_of_S0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S0 : Finset V)
    (hcrit : ∀ S : Finset V, S ≠ univ → S ≠ S0 → s091AOk RF p S)
    (f : ℕ → ℝ) (hf0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n)
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i ≤ s108Mp (Fintype.card V), ∀ B' : ℕ,
      prob p (s091AEv RF p (s108Mp (Fintype.card V)) S0 n i B') ≤ f n) :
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
  set Mp := s108Mp M with hMpdef
  have hMp : M ≤ Mp := s108_le_Mp M
  have hMp1 : 1 ≤ Mp := s108T_one_le_Mp M
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set Ev : Finset V → (n : ℕ) → ℕ → Config n → Prop := fun S n j E =>
    ∃ P ∈ s088Configs n (s108B p M n j) S, s088Ev RF S P (s108B p M n (j + 1)) E ∧
      s090N4 RF S P E with hEv
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  set Ss' := Ss.erase S0 with hSs'
  have hSev : ∀ S ∈ Ss', ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      prob p (Ev S n j) ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨hS0, hS⟩ := Finset.mem_erase.1 hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hcrit S hSne hS0 with h | h | h | h | h
    · exact ⟨1 / 2, by norm_num, s108T_crude_ev hp0 hp1 hM (Or.inl h) hE1⟩
    · exact ⟨1 / 2, by norm_num, s108T_crude_ev hp0 hp1 hM (Or.inr h) hE1⟩
    · exact s108_ev_of_s144 hp0 hp1 hM (s144_of_s090 RF hp0 hp1 h)
    · exact s108_ev_of_s144 hp0 hp1 hM h
    · exact s108_ev_of_s108 hp0 hp1 hM h
  obtain ⟨η0, hη0, hev⟩ := s090_uniform Ss' M (fun S n j => prob p (Ev S n j)) hSev
  set η := min η0 (1 / 2) with hη
  have hη : 0 < η := lt_min hη0 (by norm_num)
  refine ⟨η / 2, by positivity, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hev, hLt.eventually (s088_large_L hp0 hp1 hMp1),
    s090_rpow_large (2 * (1 + ((M : ℝ) + 1) * 2 ^ M)) (show 0 < η / 2 by positivity),
    eventually_ge_atTop 1, hf, hf0] with n hn hLn hbig hn1 hfn hf0n
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  have hnexp : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  rw [← hnexp] at hMb'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := s087L (1 - p) n with hL
  set B := s108B p M n with hB
  have hBmono : Monotone B := s108T_B_mono hp0 hp1 (by linarith)
  obtain ⟨hBM3, hBMmax, -⟩ := s088_param_facts hp0 hp1 hMp1 (s108ix_le (j := M) (by omega))
    hL4 hcτL hε2 hτ1'
  have hmaster : M * B M < n := by
    have hMMp : (M : ℝ) ≤ Mp := by exact_mod_cast hMp
    have h0 : (0 : ℝ) ≤ s088bmax p Mp L := le_trans (Nat.cast_nonneg _) hBMmax
    have h1 : (M : ℝ) * B M ≤ Mp * s088bmax p Mp L :=
      mul_le_mul hMMp hBMmax (Nat.cast_nonneg _) (by positivity)
    have h2 : ((M * B M : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast h2
  have hB0 : B 0 = s088B p Mp n 0 := by
    simp [hB, s108B, s108ix, hMpdef]
  have hA : prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ 1 / n := by
    refine (s088_prob_A hp0.le hp1.le (B 0)).trans ?_
    rw [s088_q_eq hp1]
    exact s088_A_tiny hω hnexp (by linarith)
      (by rw [hB0]; simpa [s088B] using Nat.le_ceil (3 * L))
  have hSs : (Ss'.card : ℝ) ≤ 2 ^ M := by
    have : Ss'.card ≤ 2 ^ M := by
      calc Ss'.card ≤ Ss.card := Finset.card_erase_le
        _ ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  have hnη : (n : ℝ) ^ (-η0) ≤ (n : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by have := min_le_left η0 (1 / 2); linarith)
  have hsplit : (n : ℝ) ^ (-η) = (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (-(η / 2)) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have hnη2 : (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (η / 2) = 1 := by
    rw [← Real.rpow_add hnpos]; simp
  have hS0j : ∀ j ≤ M, prob p (Ev S0 n j) ≤ f n := fun j hj =>
    hfn (s108ix j) (s108ix_le (by omega)) (s108B p M n (j + 1))
  have hS0part : ∀ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (Ev S n j) ≤
      f n + ∑ S ∈ Ss', prob p (Ev S n j) := by
    intro j hj
    have hjM : j ≤ M := by have := Finset.mem_range.1 hj; omega
    by_cases h0 : S0 ∈ Ss
    · rw [← Finset.add_sum_erase Ss _ h0]
      exact add_le_add (hS0j j hjM) le_rfl
    · rw [hSs', Finset.erase_eq_of_notMem h0]; linarith
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss, Ev S n j E) :=
        prob_mono hp0.le hp1.le fun E h => s090_master RF B hBmono hmaster E h
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (Ev S n j) := by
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
        have hn1η : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-η) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hn1'
            (by have := min_le_right η0 (1 / 2); linarith)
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

/-- **Absence from a single failing set, refined criterion for the others**: with
`f n → 0`, the frame is absent. -/
theorem s091A_absent_of_S0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S0 : Finset V)
    (hcrit : ∀ S : Finset V, S ≠ univ → S ≠ S0 → s091AOk RF p S)
    (f : ℕ → ℝ) (hf0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) (hflim : Tendsto f atTop (𝓝 0))
    (hf : ∀ᶠ n : ℕ in atTop, ∀ i ≤ s108Mp (Fintype.card V), ∀ B' : ℕ,
      prob p (s091AEv RF p (s108Mp (Fintype.card V)) S0 n i B') ≤ f n) :
    Absent p RF := by
  obtain ⟨η, hη, hb⟩ := s091A_bound_of_S0 hp0 hp1 S0 hcrit f hf0 hf
  have hlim : Tendsto (fun n : ℕ => ((Fintype.card V : ℝ) + 1) * f n + (n : ℝ) ^ (-η))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-η)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
    simpa using (hflim.const_mul ((Fintype.card V : ℝ) + 1)).add h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) hb

end absentA

end Modal.Random
