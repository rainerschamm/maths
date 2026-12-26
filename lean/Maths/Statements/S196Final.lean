import Maths.Statements.S196AsmAtK
import Maths.Statements.S196PoolAsym

/-!
# S196: Theorem 196 (monograph Theorem 10.25, `thm:axiom-share-upper`)

Labelled frames with `k` non-central points are the maps `e : Fin k × Fin k → Bool` (loops
included); `s172SC e`: the frame `s198Frame e` has a proper congruence whose quotient has no
sink; `s172Loops ℓ e`: the loop vector of `e` is `ℓ`; `s168Axiom p F`: `F` is an axiom frame at
`p`; classes as in `S172Class.lean`, `ε_k = s172Eps k`.

* `s196_main` (discharges the plan's `s196Main`): for every `0 < δ ≤ 1` there is `k₁` such
  that for `k ≥ k₁` and every loop vector `ℓ`, the number of labelled frames with loops `ℓ` and
  without a proper congruence whose quotient has no sink is at most
  `exp(-k^{1-δ}) 2^{k(k-1)}`.
* **`S196a`** (Theorem 196(a)): the same, and with random loops: the number of all labelled
  frames without such a congruence is at most `exp(-k^{1-δ}) 2^{k²}`.
* **`S196b`** (Theorem 196(b)): for every `0 < p < 1` and `0 < δ ≤ 1` there is `k₁` such that
  for `k ≥ k₁` the share of the axiom frames is at most `exp(-k^{1-δ})` among the labelled frames
  with any given loops and among all labelled frames, and at most `exp(-k^{1-δ}) + ε_k` among
  the classes of all frames and among the classes of the frames with all loops present
  (`S196b_of_a` with (a)).

**Proof of `s196_main`.** With `ε = δ/4`, `r = ⌈8/δ⌉ + 1`, `θ = 1/128`: take `N₁` from
`s196_tSpec` and `N₂` from Lemma S (`s196_lemmaS`); along `k → ∞`, `k' = k - ⌈k^{1-δ/4}⌉ → ∞`,
so eventually `k' ≥ N₁, N₂`, `log₂ k' ≥ 10⁸ (r+1)/ε²`, `4 (log₂ k')² ≤ k'^{ε/1200}` and
`ε (log₂ k')² ≤ k'^{1-ε/600}`; and eventually `10⁴ (log₂ k)⁴ ≤ k^{δ/20}` and
`384 · 2^{r²} ≤ k^{δ/20}`. For such `k`, `t = s196t ε k'` is in the window, Lemma S gives `d`,
and `s196_at_k` gives the bound.

**Deviations from the book** (all in the constants of the proof, not in the statement):
`j = ⌊εh/600⌋` instead of `⌊ω/(10g)⌋`, `g = 2⌈6h⌉ ≥ 12h` instead of `⌈10h⌉` (stage 5's 1/4 in
place of 1/3), `m₀ = ⌈(⌊m/2⌋+1)/4⌉` instead of `m'/6`, `n = b⁺ = ⌊b/3⌋ + 1` with
`Pr(¬S_i) ≤ 1/64` (`θ = 1/128`, `η ≤ 1/1024`) instead of Hoeffding with `Pr(S_i) ≥ 1/2`; the
final bound is `130 · 2^{-m₀}` with `b ≤ 48 m₀ + 5`, so `Pr(𝓝) ≤ exp(-k^{1-δ})` holds with
`b ≥ k^{1-0.7δ}` (the book: `e^{-b/20}`). The threshold `k₁(δ)` is not made explicit
("eventually").

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Filter Modal.Random

/-- `k - ⌈k^{1-δ/4}⌉ → ∞`. -/
lemma s196_kprime_tendsto {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun k : ℕ => k - ⌈(k : ℝ) ^ (1 - δ / 4)⌉₊) atTop atTop := by
  have h1 := s196_ev_polylog_nat 0 4 (a := δ / 4) (by positivity)
  have hK : ∀ᶠ k : ℕ in atTop, 2 * ⌈(k : ℝ) ^ (1 - δ / 4)⌉₊ ≤ k := by
    filter_upwards [h1, eventually_ge_atTop 4] with k hk hk4
    rw [pow_zero, mul_one] at hk
    have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hkr0 : (0 : ℝ) < k := by linarith
    have hp : (0 : ℝ) < (k : ℝ) ^ (δ / 4) := rpow_pos_of_pos hkr0 _
    have e : (k : ℝ) ^ (1 - δ / 4) ≤ k / 4 := by
      rw [s196_one_sub hkr0]
      exact div_le_div_of_nonneg_left hkr0.le (by norm_num) hk
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (1 - δ / 4) by positivity)
    have : ((2 * ⌈(k : ℝ) ^ (1 - δ / 4)⌉₊ : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hK, eventually_ge_atTop (2 * M)] with k hk hkM
  omega

/-- **Theorem 196(a)** in the form of the hypothesis of `S196b_of_a` (the plan's `s196Main`). -/
theorem s196_main : s196Main := by
  intro δ hδ0 hδ1
  set ε := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hε12 : ε ≤ 1 / 2 := by rw [hε]; linarith
  set r := ⌈8 / δ⌉₊ + 1 with hr
  obtain ⟨N₁, hN₁⟩ := s196_tSpec ε hε0 hε12
  obtain ⟨N₂, hN₂⟩ := s196_lemmaS ε hε0 hε12 (1 / 128) (by norm_num)
  -- conditions on `k'`
  have hlog : Tendsto (fun N : ℕ => logb 2 (N : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have EN : ∀ᶠ N : ℕ in atTop, N₁ ≤ N ∧ N₂ ≤ N ∧
      10 ^ 8 * ((r : ℝ) + 1) / ε ^ 2 ≤ logb 2 (N : ℝ) ∧
      4 * logb 2 (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (ε / 1200) ∧
      ε * logb 2 (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - ε / 600) :=
    (eventually_ge_atTop N₁).and ((eventually_ge_atTop N₂).and
      ((hlog.eventually (eventually_ge_atTop _)).and
        ((s196_ev_polylog_nat 2 4 (by positivity)).and
          (s196_ev_polylog_nat 2 ε (by rw [hε]; linarith)))))
  have EN' := (s196_kprime_tendsto hδ0).eventually EN
  -- conditions on `k`
  have EK : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧
      10 ^ 4 * logb 2 (k : ℝ) ^ 4 ≤ (k : ℝ) ^ (δ / 20) ∧
      384 * (2 : ℝ) ^ (r * r) * logb 2 (k : ℝ) ^ 0 ≤ (k : ℝ) ^ (δ / 20) :=
    (eventually_ge_atTop 2).and ((s196_ev_polylog_nat 4 _ (by positivity)).and
      (s196_ev_polylog_nat 0 _ (by positivity)))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (EK.and EN')
  refine ⟨k₁, fun k hk ℓ => ?_⟩
  obtain ⟨⟨hk2, F1, F2⟩, hN1, hN2, Hh, Hz, Hj⟩ := hk₁ k hk
  rw [pow_zero, mul_one] at F2
  set K := ⌈(k : ℝ) ^ (1 - δ / 4)⌉₊ with hK
  set k' := k - K with hk'
  set h := logb 2 (k' : ℝ) with hh
  set t := s196t ε k' with ht
  obtain ⟨hwl, hwu⟩ := hN₁ k' hN1
  obtain ⟨d, hdt, hd, -, hμ, hR⟩ := hN₂ k' hN2 t hwl hwu
  exact s196_at_k (k := k) (K := K) (k' := k') (b := ⌈(k : ℝ) ^ (1 - 7 * δ / 10)⌉₊) (t := t)
    (g := 2 * ⌈6 * h⌉₊) (j := ⌊ε * h / 600⌋₊) (r := r) (d := d) (h := h) hδ0 hδ1 hε rfl rfl rfl
    rfl rfl rfl rfl hk2 F1 F2 Hh Hz Hj hwl hwu hdt hd hμ hR ℓ

open Classical in
/-- **Theorem 196(a).** For every `0 < δ ≤ 1` there is `k₁` such that for `k ≥ k₁`: for every
loop vector `ℓ`, at most `exp(-k^{1-δ}) 2^{k(k-1)}` labelled frames with loops `ℓ` have no
proper congruence whose quotient has no sink; and at most `exp(-k^{1-δ}) 2^{k²}` labelled frames
in all (random loops). -/
theorem S196a {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : ∃ k₁ : ℕ, ∀ k ≥ k₁,
    (∀ ℓ : Fin k → Bool,
      ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) ≤
        exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * (k - 1))) ∧
    ((univ.filter fun e : Fin k × Fin k → Bool => ¬ s172SC e).card : ℝ) ≤
      exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * k) := by
  obtain ⟨k₁, hk₁⟩ := s196_main δ hδ0 hδ1
  refine ⟨k₁, fun k hk => ⟨hk₁ k hk, ?_⟩⟩
  rw [s196_card_sum_loops]
  calc ∑ ℓ : Fin k → Bool, ((univ.filter fun e : Fin k × Fin k → Bool =>
        s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ)
      ≤ ∑ _ℓ : Fin k → Bool, exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * (k - 1)) :=
        sum_le_sum fun ℓ _ => hk₁ k hk ℓ
    _ = exp (-(k : ℝ) ^ (1 - δ)) * ((2 : ℝ) ^ (k * k) * (1 / 2) ^ k * 2 ^ k) := by
        rw [s172_two_pow_split, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
    _ = exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * k) := by
        rw [mul_assoc _ ((1 / 2 : ℝ) ^ k), ← mul_pow]; norm_num

open Classical in
/-- **Theorem 196(b).** For every `0 < p < 1` and `0 < δ ≤ 1` there is `k₁` such that for
`k ≥ k₁` the share of the axiom frames is at most `exp(-k^{1-δ})` among the labelled frames with
any given loops and among all labelled frames, and at most `exp(-k^{1-δ}) + ε_k` among the
classes of all frames and among the classes of the frames with all loops present. -/
theorem S196b {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁,
    (∀ ℓ : Fin k → Bool,
      ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧
        s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * (k - 1)) ≤ exp (-(k : ℝ) ^ (1 - δ))) ∧
    ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ) /
      2 ^ (k * k) ≤ exp (-(k : ℝ) ^ (1 - δ)) ∧
    (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
      ℝ) / Nat.card (Quotient (s172Cls fun _ : Fin k × Fin k → Bool => True)) ≤
      exp (-(k : ℝ) ^ (1 - δ)) + s172Eps k ∧
    (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
      s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) /
      Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s172AllLoops e)) ≤
      exp (-(k : ℝ) ^ (1 - δ)) + s172Eps k := by
  obtain ⟨k₁, hk₁⟩ := s196_main δ hδ0 hδ1
  exact ⟨k₁, fun k hk => S196b_of_a hp0 hp1 (hk₁ k hk)⟩

end Modal
