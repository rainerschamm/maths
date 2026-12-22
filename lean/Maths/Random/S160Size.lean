import Maths.Random.S093First

/-!
# S160, part 1: the sizes of Corollary 160 and the facts "for large `q`"

Corollary 160 (monograph Corollary 8.12) uses the configurations of Theorem 93 with a window of
`A √q` sizes for `T`. Here (for a natural number `A`):

* `s160t0 q = q + 2 ⌈log₂ q⌉` (the book: `q + ⌈log₂ q⌉ + ⌈log₂ log₂ q⌉`; any `t₀` with
  `t₀ - q = o(√q)` and `n 2^{-t₀} → 0` will do),
* `s160M A q = t₀ + A ⌊√q⌋` and `I_A = s160I A q = {t₀, …, M}` (the book: `⌊A √q⌋`),
* `S160Facts A δ q`: the finitely many inequalities "for large `q`" that the second moment needs;
  `s160_facts_ev`: they hold for all large `q`.

Everything is pure arithmetic; nothing here is about frames.
-/

namespace Modal.Random

open Real Filter Topology

/-- `M - q`. -/
def s160D (A q : ℕ) : ℕ := 2 * Nat.clog 2 q + A * Nat.sqrt q

/-- The smallest size of `T`. -/
def s160t0 (q : ℕ) : ℕ := q + 2 * Nat.clog 2 q

/-- The largest size of `T`. -/
def s160M (A q : ℕ) : ℕ := q + s160D A q

/-- The window `I_A` of sizes of `T`. -/
def s160I (A q : ℕ) : Finset ℕ := Finset.Icc (s160t0 q) (s160M A q)

/-- The bound for `m = |R \ R'|` in the near and swapped pairs. -/
def s160m1 (A q : ℕ) : ℕ := q + 1 - (3 * s160M A q + 1) / 4

/-! ## Polynomials against exponentials -/

/-- `q^d 2^{-⌊q/c⌋} → 0`. -/
lemma s160_pe (c d : ℕ) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d * (1 / 2 : ℝ) ^ (q / c) ≤ δ := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := (1 / 2 : ℝ))
    (by rw [abs_of_pos] <;> norm_num)
  have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun q : ℕ => q / c) atTop atTop := Nat.tendsto_div_const_atTop hc.ne'
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h2 := (h1.comp hdiv).eventually
    (ge_mem_nhds (show (0 : ℝ) < δ / (2 * (c : ℝ) ^ d) by positivity))
  filter_upwards [h2] with q hq
  simp only [Function.comp] at hq
  set k := q / c
  have hqk : (q : ℝ) ≤ c * ((k + 1 : ℕ) : ℝ) := by
    have : q < c * (k + 1) := Nat.lt_mul_div_succ q hc
    exact_mod_cast this.le
  calc (q : ℝ) ^ d * (1 / 2 : ℝ) ^ k ≤ (c * ((k + 1 : ℕ) : ℝ)) ^ d * (1 / 2 : ℝ) ^ k := by gcongr
    _ = 2 * (c : ℝ) ^ d * (((k + 1 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + 1)) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ 2 * (c : ℝ) ^ d * (δ / (2 * (c : ℝ) ^ d)) := by gcongr
    _ = δ := by field_simp

/-- `M - q = o(q)`. -/
lemma s160_D_small (A c : ℕ) : ∀ᶠ q : ℕ in atTop, c * (s160D A q + c) ≤ q := by
  have hL : ∀ᶠ q : ℕ in atTop, 6 * c * Nat.clog 2 q ≤ q := by
    filter_upwards [eventually_ge_atTop (6 * c * (6 * c + 7)), eventually_ge_atTop 2] with q hq hq2
    set L := Nat.clog 2 q
    by_cases hL : L < 6 * c + 7
    · exact (Nat.mul_le_mul_left _ hL.le).trans hq
    · push Not at hL
      have h1 : 2 ^ (L - 1) < q := by
        have := Nat.pow_pred_clog_lt_self (b := 2) (x := q) (by omega)
        simpa [Nat.pred_eq_sub_one] using this
      have h2 : (L - 1 + 1) ^ 2 ≤ 2 ^ (L - 1) := s093_sq_le_two_pow (by omega)
      have h3 : L - 1 + 1 = L := by omega
      rw [h3] at h2
      have h4 : 6 * c * L ≤ L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      omega
  have hS : ∀ᶠ q : ℕ in atTop, 3 * c * A * Nat.sqrt q ≤ q := by
    filter_upwards [eventually_ge_atTop ((3 * c * A) ^ 2)] with q hq
    have h1 : 3 * c * A ≤ Nat.sqrt q := Nat.le_sqrt'.2 hq
    exact (Nat.mul_le_mul_right _ h1).trans (Nat.sqrt_le q)
  filter_upwards [hL, hS, eventually_ge_atTop (3 * c * c)] with q h1 h2 h3
  unfold s160D
  have e : 3 * (c * (2 * Nat.clog 2 q + A * Nat.sqrt q + c)) =
      6 * c * Nat.clog 2 q + 3 * c * A * Nat.sqrt q + 3 * c * c := by ring
  omega

/-! ## The facts for large `q` -/

/-- The inequalities "for large `q`" used by the second moment. -/
structure S160Facts (A : ℕ) (δ : ℝ) (q : ℕ) : Prop where
  d : 250 * (s160D A q + 250) ≤ q
  u1 : (q : ℝ) ^ 4 * (1 / 2 : ℝ) ^ q ≤ δ / 5000
  u8 : (q : ℝ) * (1 / 2 : ℝ) ^ (q / 8) ≤ δ / (200 * 2 ^ 200)
  u2 : (q : ℝ) * (1 / 2 : ℝ) ^ (q / 2) ≤ δ / 200
  fl : ∀ k : ℕ, q ≤ k → (2 * (k : ℝ) + 1) * (3 / 4 : ℝ) ^ k ≤ δ / 2

set_option maxRecDepth 10000 in
/-- The facts hold for all large `q`. -/
lemma s160_facts_ev (A : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ q : ℕ in atTop, S160Facts A δ q := by
  have h1 := s160_pe 1 4 one_pos (show (0 : ℝ) < δ / 5000 by positivity)
  have hz : (0 : ℝ) < δ / (200 * 2 ^ 200) := by positivity
  have h8 := s160_pe 8 1 (by norm_num) hz
  have h2 := s160_pe 2 1 (by norm_num) (show (0 : ℝ) < δ / 200 by positivity)
  have hfl : ∀ᶠ q : ℕ in atTop, ∀ k : ℕ, q ≤ k → (2 * (k : ℝ) + 1) * (3 / 4 : ℝ) ^ k ≤ δ / 2 := by
    have ha := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (3 / 4 : ℝ))
      (by rw [abs_of_pos] <;> norm_num)
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)
    have hc : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      have := (ha.const_mul 2).add hb
      simp only [mul_zero, add_zero, pow_one] at this
      refine this.congr fun k => ?_
      ring
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hc.eventually (ge_mem_nhds
      (show (0 : ℝ) < δ / 2 by positivity)))
    filter_upwards [eventually_ge_atTop K] with q hq k hk
    exact hK k (hq.trans hk)
  filter_upwards [s160_D_small A 250, h1, h8, h2, hfl] with q a b c d e
  rw [pow_one] at c d
  rw [Nat.div_one] at b
  exact ⟨a, b, c, d, e⟩

end Modal.Random
