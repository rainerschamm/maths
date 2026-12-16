import Maths.Random.S108Base

/-!
# S108: the thresholds of the refined criterion, the crudely bounded sets, and the top level

With the thresholds `s108B p M n j = s088B p M' n (ix j)` (`M' = s108Mp M`, `ix j = 10·5^j-10`,
`Maths/Random/S108Base.lean`):
* `s108T_j_bound`: Theorem 88's `s088_j_bound` for a threshold constant `M' ≥ |V|` and any index
  `i ≤ M'`;
* `s108T_crude_ev`: an excluded or crudely bounded set contributes at most `n^{-1/2}` at every
  gap of the new sequence (each gap contains one of Theorem 88's gaps for `M'`);
* `s108T_main`, `s108T_absent`, `s108T_chi`: the top level, from a bound `n^{-η}` for every
  other set;
* `s108T_gap`: the new gaps are wide: `c (L b)^4 ≤ B'` for large `n`.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-! ## Monotonicity of the events in `B'` -/

section mono

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- The events (N1)–(N3) are monotone in `B'`. -/
lemma s108T_ev_mono {n : ℕ} {S : Finset V} {P : V → Finset (Fin n)} {B' B'' : ℕ}
    (hB : B' ≤ B'') {E : Config n} (h : s088Ev RF S P B'' E) : s088Ev RF S P B' E := by
  refine ⟨h.1, h.2.1, fun a ha t ht => ⟨fun hat => ?_, fun hta => ?_⟩⟩
  · obtain ⟨Z, hZ, hZ'⟩ := (h.2.2 a ha t ht).1 hat
    obtain ⟨Z', hZ'Z, hc⟩ := Finset.exists_subset_card_eq (s := Z) (n := B' + 1) (by omega)
    exact ⟨Z', hc, fun z hz => hZ' z (hZ'Z hz)⟩
  · obtain ⟨Z, hZ, hZ'⟩ := (h.2.2 a ha t ht).2 hta
    obtain ⟨Z', hZ'Z, hc⟩ := Finset.exists_subset_card_eq (s := Z) (n := B' + 1) (by omega)
    exact ⟨Z', hc, fun z hz => hZ' z (hZ'Z hz)⟩

end mono

/-! ## One index: Theorem 88's bound for the threshold constant `M' ≥ |V|` -/

section onej

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **One index `i ≤ M'`** with Theorem 88's thresholds for the constant `M' ≥ |V|`: the sum
over the configurations of an excluded, crudely bounded or sharply bounded set is at most
`(4 + 4 C₈₇^M τ_max^{M²}) / n`. -/
theorem s108T_j_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {Mp : ℕ} (hMp : Fintype.card V ≤ Mp)
    {n i : ℕ} (hi : i ≤ Mp) (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p Mp ≤ s087L (1 - p) n)
    (hε1 : (((Mp : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p + 1) /
      s087L (1 - p) n ≤ 1 / (10 * ((Mp : ℝ) + 1) ^ 2))
    (hε2 : ((Mp : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤ s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Mp * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Mp))
    (hfac' : (Mp : ℝ) ^ 2 * s088bmax p Mp (s087L (1 - p) n) *
      (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ^ (Mp ^ 2) ≤ n)
    (hMb' : Mp * s088bmax p Mp (s087L (1 - p) n) ≤ n / 2)
    (hT2 : s088bmax p Mp (s087L (1 - p) n) * Mp *
      (Real.log 2 + s088ω p * s087L (1 - p) n) + s088ω p * s087L (1 - p) n ≤
        p ^ (2 * Mp) * n / 2)
    (hT4 : 2 * s088bmax p Mp (s087L (1 - p) n) ^ Mp ≤ n)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    (hbig : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Mp : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * ((0 : ℕ) + 1))) (s088ω p / 2) * s087K (1 - p) n)
    {S : Finset V} (hS : s088Excluded RF S ∨ s088Crude RF S ∨ s088Sharp RF S)
    (hE1 : ¬ s088E1 RF S) :
    ∑ P ∈ s088Configs n (s088B p Mp n i) S,
        prob p (s088Ev RF S P (s088B p Mp n (i + 1))) ≤
      (4 + 4 * s088C87 p Mp (s087L (1 - p) n) ^ Fintype.card V *
        (s088cτ p Mp * s087L (1 - p) n ^ (Mp + 3)) ^ (Fintype.card V ^ 2)) / n := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMMp : (M : ℝ) ≤ Mp := by exact_mod_cast hMp
  have hMp1 : 1 ≤ Mp := le_trans hM hMp
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hMp1 hi hL4 hcτ hε2 hτ1'
  set b := s088B p Mp n i with hb
  set B' := s088B p Mp n (i + 1) with hB'
  set τ := s088τ p Mp n i with hτ
  set K1 := s088K1 p Mp n i with hK1
  set K := s087K (1 - p) n with hKdef
  set A := K - K1 with hA
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set bm := s088bmax p Mp L with hbm
  set τm := s088cτ p Mp * L ^ (Mp + 3) with hτm
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  set ε := (Real.log τ / ω + 1) / L with hε
  have hLpos : 0 < L := by linarith
  have hε' : ε ≤ 1 / (10 * ((M : ℝ) + 1) ^ 2) := by
    refine le_trans ?_ (hε1.trans ?_)
    · refine div_le_div_of_nonneg_right ?_ (by linarith)
      have := div_le_div_of_nonneg_right hlogτ hω.le
      linarith
    · apply one_div_le_one_div_of_le (by positivity)
      have : ((M : ℝ) + 1) ^ 2 ≤ ((Mp : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
  have hK1L : |(K1 : ℝ) / L - 1| ≤ ε := by
    have hq0 : 0 ≤ Real.log τ / ω := div_nonneg hlogτ0 hω.le
    rw [div_sub_one hLpos.ne', abs_le, hε]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hLpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  have hL1 : 1 / L ≤ ε := by
    rw [hε]; exact div_le_div_of_nonneg_right (by
      have := div_nonneg hlogτ0 hω.le; linarith) hLpos.le
  have hb3' : 3 ≤ (b : ℝ) / L := by rw [le_div_iff₀ hLpos]; linarith
  have hbm0 : 0 ≤ bm := le_trans (Nat.cast_nonneg _) hbmax
  have hbbm : (M : ℝ) * b ≤ Mp * bm :=
    mul_le_mul hMMp hbmax (Nat.cast_nonneg _) (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hτ0 : 0 ≤ τ := by linarith
  have hττm : τ ≤ τm := hτmax
  have hfac : (M : ℝ) * b * (M * (τ / n)) ≤ Real.log 2 := by
    rw [show (M : ℝ) * b * (M * (τ / n)) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (Mp : ℝ) ^ 2 * bm :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hMMp 2) hbmax (Nat.cast_nonneg _)
        (by positivity)
    exact mul_le_mul h1 hττm hτ0 (mul_nonneg (by positivity) hbm0)
  have hLn : Real.log n = Real.log (1 / (1 - p)) * L := by
    rw [hn, Real.log_exp]; rfl
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKle : (K : ℝ) ≤ L - Real.log L / ω := by
    have harg : 0 ≤ L - Real.log L / ω := by linarith
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by
      rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.floor_le harg
  have hKA : K - A ≤ K1 := by omega
  have hAL : ω * (A : ℝ) ≤ ((Mp : ℝ) + 4) * Real.log L := by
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
  have hKbig : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * ((0 : ℕ) + 1))) (ω / 2) * K := by
    have : 2 * ω * (A : ℝ) ≤ 2 * ((Mp : ℝ) + 4) * Real.log L := by linarith only [hAL]
    linarith only [this, hbig]
  have hcore := s087_single_sum (K := K) (A := A) (ρ := 1) (μ := μ) (c0 := (Mp : ℝ) + 4)
    (L := L) 0 hω hK hμ1 hμ2 (by simp) le_rfl (by linarith) (by positivity) hAL hKbig b
  have hC87 : 1 ≤ s088C87 p Mp L := s088_C87_ge_one (by linarith)
  have hτn : 2 * τ ^ (M ^ 2) ≤ n := by
    have h1 : τ ^ (M ^ 2) ≤ τ ^ (Mp ^ 2) :=
      pow_le_pow_right₀ hτ1 (Nat.pow_le_pow_left hMp 2)
    have h2 : τ ^ (Mp ^ 2) ≤ τm ^ (Mp ^ 2) := pow_le_pow_left₀ hτ0 hττm _
    linarith
  have hcore' : ∑ k ∈ Icc (K - A) b, s087g K (Real.log (1 / (1 - p))) A μ 1 ((k : ℝ) - K) ≤
      s088C87 p Mp L := hcore
  have hpb := s088_pair_bound RF hp0 hp1 hS hE1 (B' := B') hn1 hMb hK11 hτlow hτK1 hτ1 hfac
    hLpos hLn hε' hK1L hL1 hb3' hK hKA hμ hμ1 hcore' hC87 hτn
  simp only [← hMdef] at hpb
  refine hpb.trans ?_
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hx : 0 ≤ p ^ (2 * M) := by positivity
  have hx1 : p ^ (2 * M) ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hpMp : p ^ (2 * Mp) ≤ p ^ (2 * M) := pow_le_pow_of_le_one hp0.le hp1.le (by omega)
  have hωL0 : 0 ≤ ω * L := mul_nonneg hω.le hLpos.le
  -- the bad configurations: compare with `τ₀ = 4 M b ω L / p^{2M} ≤ τ`
  set τ0 := 4 * (M : ℝ) * b * ω * L / p ^ (2 * M) with hτ0def
  have hpM0 : 0 < p ^ (2 * M) := by positivity
  have hτ0eq : p ^ (2 * M) * τ0 / 2 = 2 * M * b * ω * L := by
    rw [hτ0def]; field_simp; ring
  have hτ0le : p ^ (2 * M) * τ0 ≤ p ^ (2 * M) * τ := by
    have h1 : p ^ (2 * M) * τ0 = 4 * M * b * ω * L := by rw [hτ0def]; field_simp
    have h2 : 4 * (M : ℝ) * b * ω * L ≤ 4 * Mp * b * ω * L := by
      have : 0 ≤ (b : ℝ) * ω * L := by positivity
      nlinarith
    have h3 : 4 * (Mp : ℝ) * b * ω * L = p ^ (2 * Mp) * τ := by linarith only [hτeq]
    have h4 : p ^ (2 * Mp) * τ ≤ p ^ (2 * M) * τ := mul_le_mul_of_nonneg_right hpMp hτ0
    linarith
  have hτ00 : 0 ≤ τ0 := by positivity
  have h1' := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr hx hτ00 hτ0eq
  have hr0 : 0 ≤ ((n : ℝ) - M * b) / n := div_nonneg (by linarith) hnpos.le
  have h1 : (((n : ℝ) + 1) ^ b) ^ M *
      Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) ≤ 1 / n := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) h1'
    have := mul_le_mul_of_nonneg_right hτ0le hr0
    linarith
  have hT2' : bm * M * (Real.log 2 + ω * L) + ω * L ≤ p ^ (2 * M) * n / 2 := by
    have h1 : bm * M * (Real.log 2 + ω * L) ≤ bm * Mp * (Real.log 2 + ω * L) := by
      have : 0 ≤ Real.log 2 + ω * L := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMMp hbm0) this
    have h2 : p ^ (2 * Mp) * n / 2 ≤ p ^ (2 * M) * n / 2 := by
      have := mul_le_mul_of_nonneg_right hpMp hnpos.le; linarith only [this]
    linarith only [h1, h2, hT2]
  have h2 := s088_T2 (b := b) (M := M) hn hn1 hx hx1 hbmax hωL0 hMbr hT2'
  have hτ4 : 4 * M * b * ω * L ≤ τ := by
    have h' : p ^ (2 * M) * τ ≤ τ := mul_le_of_le_one_left hτ0 hx1
    have h1 : p ^ (2 * M) * τ0 = 4 * M * b * ω * L := by rw [hτ0def]; field_simp
    linarith only [h', h1, hτ0le]
  have hB1 : Real.exp 2 * τ ≤ B' := by rw [hτc1]; exact hBnext
  have hB2 : 2 * M * b * ω * L ≤ B' := by
    have h' : τ ≤ Real.exp 2 * τ :=
      le_mul_of_one_le_left hτ0 (Real.one_le_exp (by norm_num))
    have h'' : 0 ≤ (M : ℝ) * b * ω * L := by positivity
    linarith only [h', h'', hτ4, hB1]
  have h3 := s088_T3 (B' := B') hn hn1 hbM hωL hτ0 hB1 hB2
  have hbm1 : 1 ≤ bm := by
    have : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    linarith
  have hT4' : 2 * bm ^ M ≤ n := by
    have : bm ^ M ≤ bm ^ Mp := pow_le_pow_right₀ hbm1 hMp
    linarith
  have h4 : 2 * ((b : ℝ) ^ M * Real.exp (-(Real.log (1 / (1 - p)) * L ^ 2 / 2))) ≤ 1 / n :=
    s088_T4 (ω := ω) hn hω hL4 hbmax hT4'
  have h5 : 2 * (s088C87 p Mp L ^ M * (2 * τ ^ (M ^ 2) / n)) ≤
      4 * s088C87 p Mp L ^ M * τm ^ (M ^ 2) / n := by
    have hτp : τ ^ (M ^ 2) ≤ τm ^ (M ^ 2) := pow_le_pow_left₀ hτ0 hττm _
    have hC : 0 ≤ s088C87 p Mp L ^ M := pow_nonneg (le_trans zero_le_one hC87) _
    rw [show 2 * (s088C87 p Mp L ^ M * (2 * τ ^ (M ^ 2) / n)) =
      4 * s088C87 p Mp L ^ M * τ ^ (M ^ 2) / n by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτp
      (mul_nonneg (by norm_num) hC)) hnpos.le
  have hsum : (4 + 4 * s088C87 p Mp L ^ M * τm ^ (M ^ 2)) / n =
      1 / n + 1 / n + 1 / n + 1 / n + 4 * s088C87 p Mp L ^ M * τm ^ (M ^ 2) / n := by ring
  rw [hsum]
  linarith only [h1, h2, h3, h4, h5]

end onej

/-! ## The new thresholds -/

section thr

lemma s108T_ix_succ_ge (j : ℕ) : s108ix j + 1 ≤ s108ix (j + 1) := by
  rw [s108ix_succ]; omega

lemma s108T_one_le_Mp (M : ℕ) : 1 ≤ s108Mp M := by
  unfold s108Mp s108ix
  have : 5 ≤ 5 ^ (M + 1) := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma s108T_B_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M n : ℕ}
    (hL : 0 < s087L (1 - p) n) : Monotone (s108B p M n) := by
  have h1 : 1 ≤ s108Mp M := s108T_one_le_Mp M
  intro a b hab
  exact s088B_mono hp0 hp1 h1 hL (s108ix_mono hab)

end thr

/-! ## Excluded and crudely bounded sets -/

section crudeev

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

open Classical in
/-- **An excluded or crudely bounded set** (not excluded by (E1)), with the new thresholds:
at most `n^{-1/2}` for large `n`, at every gap `j ≤ M`. -/
theorem s108T_crude_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {S : Finset V} (hS : s088Excluded RF S ∨ s088Crude RF S) (hE1 : ¬ s088E1 RF S) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
        s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set M := Fintype.card V with hMdef
  set Mp := s108Mp M with hMpdef
  have hMp : M ≤ Mp := s108_le_Mp M
  have hMp1 : 1 ≤ Mp := s108T_one_le_Mp M
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set a1 : ℕ := ⌈2 + 4 / ω⌉₊ + 0 with ha1
  set d1 : ℕ := 2 * (Mp + 4) * a1 with hd1
  set cA : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hcA
  set cτ := s088cτ p Mp with hcτ
  set dd : ℕ := d1 * M + (Mp + 3) * M ^ 2 with hdd
  set Ctot : ℝ := 4 + 4 * cA ^ M * cτ ^ (M ^ 2) with hCtot
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hMp1),
    s087_eventually (q := 1 - p) (by linarith) (by linarith) (c0 := (Mp : ℝ) + 4)
      (by positivity) 0,
    hLt.eventually (s088_poly_le_exp Ctot dd (show 0 < ω / 2 by positivity)),
    eventually_ge_atTop 1]
    with n hLn hK hpoly hn1
  intro j hj
  have hn : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, hbig, -⟩ := hK
  have hi : s108ix j ≤ Mp := s108ix_le (by omega)
  have hjb := s108T_j_bound RF hp0 hp1 hM hMp hi hn1 hL4 hωL hcτL hε1 hε2 hτ1' hfac' hτn'
    hMb' hT2 hT4 hK1 hμ1 hμ2 hbig (Or.elim hS Or.inl (fun h => Or.inr (Or.inl h))) hE1
  set L := s087L (1 - p) n with hL
  have hL1 : 1 ≤ L := by linarith
  have hBle : s088B p Mp n (s108ix j + 1) ≤ s108B p M n (j + 1) :=
    s088B_mono hp0 hp1 hMp1 (by linarith) (s108T_ix_succ_ge j)
  have hcτ0 : 0 ≤ cτ := by
    have := s088c1_nonneg (M := Mp) hp0 hp1
    rw [hcτ, s088cτ]; positivity
  have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
  have hprod : s088C87 p Mp L ^ M * (cτ * L ^ (Mp + 3)) ^ (M ^ 2) =
      cA ^ M * cτ ^ (M ^ 2) * L ^ dd := by
    rw [s088C87_eq, hdd, hd1]
    simp only [mul_pow, ← pow_mul]
    rw [pow_add]
    ring
  calc _ ≤ ∑ P ∈ s088Configs n (s108B p M n j) S,
        prob p (fun E : Config n => s088Ev RF S P (s108B p M n (j + 1)) E ∧
          s090N4 RF S P E) := prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ P ∈ s088Configs n (s088B p Mp n (s108ix j)) S,
        prob p (s088Ev RF S P (s088B p Mp n (s108ix j + 1))) :=
        Finset.sum_le_sum fun P _ => prob_mono hp0.le hp1.le fun E h =>
          s108T_ev_mono hBle h.1
    _ ≤ _ := hjb
    _ = (4 + 4 * (cA ^ M * cτ ^ (M ^ 2) * L ^ dd)) / n := by rw [← hprod]; ring
    _ ≤ (Ctot * L ^ dd) / n := by
        refine div_le_div_of_nonneg_right ?_ hnpos.le
        have : (1 : ℝ) ≤ L ^ dd := one_le_pow₀ hL1
        have h0 : 0 ≤ cA ^ M * cτ ^ (M ^ 2) := by positivity
        rw [hCtot]; nlinarith
    _ ≤ Real.exp (ω / 2 * L) / n := div_le_div_of_nonneg_right hpoly hnpos.le
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hn, ← Real.exp_sub, ← Real.exp_mul]; ring_nf

end crudeev

/-! ## The top level -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

open Classical in
/-- **The top level** with the new thresholds: if every `S ⊊ V` not excluded by (E1) is excluded,
crudely bounded, or contributes at most `n^{-η}` at every gap, then
`Pr(𝒢_n ↠ ℱ) ≤ n^{-ε} (log n)^C` for large `n` (here `C = 0`). -/
theorem s108T_main {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hset : ∀ S : Finset V, S ≠ univ → ¬ s088E1 RF S → (s088Excluded RF S ∨ s088Crude RF S) ∨
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
        prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
          s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
          (n : ℝ) ^ (-η)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ (n : ℝ) ^ (-ε) * Real.log n ^ C := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · refine ⟨1, one_pos, 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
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
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  have hSev : ∀ S ∈ Ss, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p M n j) S,
        s088Ev RF S P (s108B p M n (j + 1)) E ∧ s090N4 RF S P E) ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hset S hSne hE1 with h | h
    · exact ⟨1 / 2, by norm_num, s108T_crude_ev hp0 hp1 hM h hE1⟩
    · exact h
  obtain ⟨η0, hη0, hev⟩ := s090_uniform Ss M (fun S n j => prob p (fun E : Config n =>
    ∃ P ∈ s088Configs n (s108B p M n j) S, s088Ev RF S P (s108B p M n (j + 1)) E ∧
      s090N4 RF S P E)) hSev
  set η := min η0 (1 / 2) with hη
  have hη : 0 < η := lt_min hη0 (by norm_num)
  refine ⟨η / 2, by positivity, 0, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hev, hLt.eventually (s088_large_L hp0 hp1 hMp1),
    s090_rpow_large (2 * (1 + ((M : ℝ) + 1) * 2 ^ M)) (show 0 < η / 2 by positivity),
    eventually_ge_atTop 1] with n hn hLn hbig hn1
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
  have hSs : (Ss.card : ℝ) ≤ 2 ^ M := by
    have : Ss.card ≤ 2 ^ M := by
      calc Ss.card ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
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
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss,
            ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) :=
        prob_mono hp0.le hp1.le fun E h => s090_master RF B hBmono hmaster E h
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (fun E : Config n =>
          ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
        refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact prob_exists_le hp0.le hp1.le _ _
    _ ≤ 1 / n + ∑ _j ∈ range (M + 1), ∑ _S ∈ Ss, (n : ℝ) ^ (-η) := by
        gcongr with j hj S hS
        exact (hn S hS j (by have := Finset.mem_range.1 hj; omega)).trans hnη
    _ = 1 / n + (M + 1) * (Ss.card * (n : ℝ) ^ (-η)) := by simp
    _ ≤ (1 + (M + 1) * 2 ^ M) * (n : ℝ) ^ (-η) := by
        have h0 : 0 ≤ (n : ℝ) ^ (-η) := by positivity
        have : (Ss.card : ℝ) * (n : ℝ) ^ (-η) ≤ 2 ^ M * (n : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_right hSs h0
        have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hM1]
    _ ≤ (n : ℝ) ^ (-(η / 2)) * Real.log n ^ 0 := by
        rw [pow_zero, mul_one, hsplit]
        have h0 : 0 ≤ (n : ℝ) ^ (-(η / 2)) := by positivity
        have : (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2)) ≤ 1 := by
          calc (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2))
              ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (-(η / 2)) :=
                mul_le_mul_of_nonneg_right (by
                  have : 0 ≤ ((M : ℝ) + 1) * 2 ^ M := by positivity
                  linarith) h0
            _ = 1 := by rw [mul_comm]; exact hnη2
        nlinarith

/-- The frame is absent for this `p`, under the hypothesis of `s108T_main`. -/
theorem s108T_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hset : ∀ S : Finset V, S ≠ univ → ¬ s088E1 RF S → (s088Excluded RF S ∨ s088Crude RF S) ∨
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
        prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
          s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
          (n : ℝ) ^ (-η)) :
    Absent p RF := by
  obtain ⟨ε, hε, C, hC⟩ := s108T_main hp0 hp1 hset
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) * Real.log n ^ C) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (C : ℝ) hε).tendsto_div_nhds_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [Real.rpow_neg hn0.le]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) hC

/-- `χ_ℱ ∈ ML^as` for this `p`, under the hypothesis of `s108T_main`. -/
theorem s108T_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hset : ∀ S : Finset V, S ≠ univ → ¬ s088E1 RF S → (s088Excluded RF S ∨ s088Crude RF S) ∨
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
        prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
          s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
          (n : ℝ) ^ (-η)) :
    Modal.chi RF ∈ MLas p V :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (s108T_absent hp0 hp1 hset)

end main

/-! ## The new gaps are wide -/

/-- `c (L b)^4 ≤ B'` for large `n`, for every gap `j ≤ M` of the new thresholds. -/
lemma s108T_gap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M : ℕ} (_hM : 1 ≤ M) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      c * (s087L (1 - p) n * s108B p M n j) ^ 4 ≤ s108B p M n (j + 1) := by
  set Mp := s108Mp M
  set c1 := s088c1 p Mp with hc1
  have hc10 : 0 < c1 := by
    have := s088ω_pos hp0 hp1
    have : (1 : ℝ) ≤ Mp := by exact_mod_cast s108T_one_le_Mp M
    rw [hc1, s088c1]; positivity
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hLt.eventually (eventually_ge_atTop (max 1 (64 * |c| / c1 ^ 40 + 1)))]
    with n hLn j hj
  set L := s087L (1 - p) n with hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLn
  have hLc : 64 * |c| / c1 ^ 40 ≤ L := by
    have := le_trans (le_max_right _ _) hLn; linarith
  set D := ⌈c1 * L⌉₊ with hD
  set m3 := ⌈3 * L⌉₊ with hm3
  have hDge : c1 * L ≤ D := Nat.le_ceil _
  have hD1 : (1 : ℝ) ≤ D := by
    have : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hDge
    have : 1 ≤ D := by exact_mod_cast this
    exact_mod_cast this
  have hm3ge : 3 * L ≤ m3 := Nat.le_ceil _
  have hm3le : (m3 : ℝ) ≤ 4 * L := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)).le
    linarith
  set i := s108ix j
  have hBi : ∀ k, (s088B p Mp n k : ℝ) = m3 * (D : ℝ) ^ k := fun k => by
    simp only [s088B, hm3, hD, hL, hc1]; push_cast; ring
  have hb : (s108B p M n j : ℝ) = m3 * (D : ℝ) ^ i := hBi i
  have hb' : (s108B p M n (j + 1) : ℝ) = m3 * (D : ℝ) ^ (5 * i + 40) := by
    rw [show s108B p M n (j + 1) = s088B p Mp n (s108ix (j + 1)) from rfl, s108ix_succ]
    exact hBi _
  rw [hb, hb']
  have hm30 : (0 : ℝ) ≤ m3 := le_trans (by positivity) hm3ge
  have hDi : (1 : ℝ) ≤ (D : ℝ) ^ i := one_le_pow₀ hD1
  -- `c (L m3 D^i)^4 ≤ |c| 256 L^8 D^{4i} ≤ 3 L D^{40} D^{4i} ≤ m3 D^{5i+40}`
  have hD40 : 64 * |c| * L ^ 7 ≤ (D : ℝ) ^ 40 := by
    have h1 : (c1 * L) ^ 40 ≤ (D : ℝ) ^ 40 := pow_le_pow_left₀ (by positivity) hDge 40
    have h2 : 64 * |c| ≤ c1 ^ 40 * L := by
      rw [div_le_iff₀ (by positivity)] at hLc; linarith
    have h3 : L ^ 8 ≤ L ^ 40 := pow_le_pow_right₀ hL1 (by norm_num)
    have h4 : 64 * |c| * L ^ 7 ≤ c1 ^ 40 * L ^ 8 := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ L ^ 7)
      calc 64 * |c| * L ^ 7 ≤ c1 ^ 40 * L * L ^ 7 := this
        _ = c1 ^ 40 * L ^ 8 := by ring
    calc 64 * |c| * L ^ 7 ≤ c1 ^ 40 * L ^ 8 := h4
      _ ≤ c1 ^ 40 * L ^ 40 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (c1 * L) ^ 40 := by ring
      _ ≤ _ := h1
  have hm33 : (m3 : ℝ) ^ 3 ≤ 64 * L ^ 3 := by
    calc (m3 : ℝ) ^ 3 ≤ (4 * L) ^ 3 := pow_le_pow_left₀ hm30 hm3le 3
      _ = 64 * L ^ 3 := by ring
  calc c * (L * (m3 * (D : ℝ) ^ i)) ^ 4 ≤ |c| * (L * (m3 * (D : ℝ) ^ i)) ^ 4 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ = m3 * ((D : ℝ) ^ i) ^ 4 * (|c| * L ^ 4 * (m3 : ℝ) ^ 3) := by ring
    _ ≤ m3 * ((D : ℝ) ^ i) ^ 4 * (|c| * L ^ 4 * (64 * L ^ 3)) := by
        gcongr
    _ = m3 * ((D : ℝ) ^ i) ^ 4 * (64 * |c| * L ^ 7) := by ring
    _ ≤ m3 * ((D : ℝ) ^ i) ^ 4 * (D : ℝ) ^ 40 := by gcongr
    _ ≤ m3 * ((D : ℝ) ^ i) ^ 5 * (D : ℝ) ^ 40 := by
        gcongr
        · norm_num
    _ = m3 * (D : ℝ) ^ (5 * i + 40) := by rw [← pow_mul, pow_add]; ring

end Modal.Random
