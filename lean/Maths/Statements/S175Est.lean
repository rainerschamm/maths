import Maths.Statements.S175Count
import Maths.Statements.S195c
import Maths.Statements.S194
import Maths.Statements.S172Class

/-!
# S175(d), the asymptotic form and the comparison with Theorem 172 (monograph Theorem 10.12)

**Theorem 175(d), last formula.** `N_k ≥ 2^{k(k+1)/2-9}/k! = 2^{k²/2 - k log₂ k + O(k)}`; and, in
the remark after the theorem, with Theorem 172, `log₂ N_k` lies between `k²/2 - k log₂ k + O(k)`
and `k² - log₂ k!`. `N_k` is the number of axiom classes with `k` non-central points (for a fixed
`0 < p < 1`).

* `S175e_form`: for `k ≥ 1`, the number `B_k = k(k+1)/2 - 9 - log₂ k!` (the exponent of
  `2^{k(k+1)/2-9}/k!`) satisfies
  `k²/2 - k log₂ k + k/2 - 9 ≤ B_k ≤ k²/2 - k log₂ k + 1.95k - 9`, so
  `|B_k - (k²/2 - k log₂ k)| ≤ 2k + 9`: the `O(k)` of the book, with explicit constants.
* `S175e_Nk`: for `0 < p < 1` and `k ≥ 3`, with `N_k` read as the relabelling classes
  (`Quotient (s172Cls Ax)`, `Ax` = axiom frame for `p`) and as the isomorphism classes
  (`s195cIsoN Ax`): `log₂ N_k ≥ B_k ≥ k²/2 - k log₂ k + k/2 - 9`.
* `S175e_upper`: the comparison with Theorem 172: for `k` with `32 ≤ log₂ log₂ k` (integer
  logarithms, the threshold of `S172b_classes`), `N_k · k! ≤ 2^{k²}`, so
  `log₂ N_k ≤ k² - log₂ k!`; and for every `k ≥ 63`, `log₂ N_k ≤ k² - k log₂ k + 3k`
  (`S194c_upper`).

**Proof.** The lower bound from `S175d_classes` (a set of pairwise non-isomorphic frames of
`T_k`, with `2^{k(k+1)/2} ≤ 2^9 k! |S|`); `log₂ k! ≤ k log₂ k` (`Nat.factorial_le_pow`) and
`log₂ k! ≥ k log₂ k - 1.45k` (`s194_log_factorial_ge`). The book says "Stirling's formula"; the
two elementary bounds suffice for an `O(k)`. The upper bound from `S172b_classes`
(`N_k k! ≤ 22 z_k 2^{k²}` with `z_k = 2^{-⌊log₂ ⌊log₂ k⌋⌋} ≤ 2^{-32}`).

**Deviations.** The book's "between … and `k² - log₂ k!`" is proved for `k ≥ 2^{2^32}` (the
threshold of the Lean Theorem 172), not for every `k`; for `k ≥ 63` the bound
`k² - k log₂ k + 3k` holds.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

/-- `log₂ k! ≤ k log₂ k`. -/
lemma s175e_log_fact_le (k : ℕ) : logb 2 (k.factorial : ℝ) ≤ k * logb 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have := logb_le_logb_of_le (b := 2) (by norm_num) hf h
  rwa [logb_pow] at this

/-- **The asymptotic form**: `B_k = k(k+1)/2 - 9 - log₂ k!` lies between
`k²/2 - k log₂ k + k/2 - 9` and `k²/2 - k log₂ k + 1.95k - 9`, for `k ≥ 1`. -/
theorem S175e_form {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / 2 - k * logb 2 k + k / 2 - 9 ≤
        (k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ) ∧
      (k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ) ≤
        (k : ℝ) ^ 2 / 2 - k * logb 2 k + 1.95 * k - 9 ∧
      |((k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ)) -
        ((k : ℝ) ^ 2 / 2 - k * logb 2 k)| ≤ 2 * (k : ℝ) + 9 := by
  have h1 := s175e_log_fact_le k
  have h2 := s194_log_factorial_ge hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The arithmetic: `2^{k(k+1)/2} ≤ 2^9 k! N` gives `log₂ N ≥ k(k+1)/2 - 9 - log₂ k!`. -/
lemma s175e_log_of {k N : ℕ} (h : 2 ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * k.factorial * N) :
    (k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ) ≤ logb 2 (N : ℝ) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hr : (2 : ℝ) ^ (k * (k + 1) / 2) ≤ 2 ^ 9 * k.factorial * N := by exact_mod_cast h
  have hN : (0 : ℝ) < N := by
    by_contra h0
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hr
    exact absurd hr (not_le.2 (by positivity))
  have hl := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
  rw [logb_pow, logb_mul (by positivity) hN.ne', logb_mul (by positivity) hf.ne', logb_pow,
    logb_self_eq_one (by norm_num)] at hl
  have heven : ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * (k + 1) / 2 := by
    have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    rw [Nat.cast_div h2 (by norm_num)]
    push_cast; ring
  rw [heven] at hl
  push_cast at hl
  linarith

/-- **Theorem 175(d), the classes in asymptotic form**: for `0 < p < 1` and `k ≥ 3` the numbers
of relabelling classes and of isomorphism classes of the axiom frames for `p` with `k`
non-central points are at least `2^{k(k+1)/2-9}/k!`, and so at least
`2^{k²/2 - k log₂ k + k/2 - 9}`. -/
theorem S175e_Nk {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ) ≤
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ)
      ∧ (k : ℝ) * (k + 1) / 2 - 9 - logb 2 (k.factorial : ℝ) ≤
        logb 2 (s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) : ℝ)) ∧
    ((k : ℝ) ^ 2 / 2 - k * logb 2 k + k / 2 - 9 ≤
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ)
      ∧ (k : ℝ) ^ 2 / 2 - k * logb 2 k + k / 2 - 9 ≤
        logb 2 (s195cIsoN fun e : s175L k => s168Axiom p (s198Frame e) : ℝ)) := by
  obtain ⟨S, hST, hiso, hc⟩ := S175d_classes hk
  have hP : ∀ e ∈ S, s168Axiom p (s198Frame e) := fun e he => S175d_axiom hp0 hp1 (hST he)
  have h1 := s195c_card_le_cls _ S hP hiso
  have h2 := s195c_card_le_iso _ S hP hiso
  have a1 := s175e_log_of (hc.trans (Nat.mul_le_mul_left _ h1))
  have a2 := s175e_log_of (hc.trans (Nat.mul_le_mul_left _ h2))
  have hf := (S175e_form (k := k) (by omega)).1
  exact ⟨⟨a1, a2⟩, ⟨hf.trans a1, hf.trans a2⟩⟩

open Classical in
/-- **The comparison with Theorem 172**: for `0 < p < 1` and every `k` with
`32 ≤ ⌊log₂ ⌊log₂ k⌋⌋`, the number `N_k` of relabelling classes of the axiom frames for `p`
satisfies `N_k · k! ≤ 2^{k²}` and `log₂ N_k ≤ k² - log₂ k!`; for every `k ≥ 63`,
`log₂ N_k ≤ k² - k log₂ k + 3k`. -/
theorem S175e_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ k, 32 ≤ Nat.log 2 (Nat.log 2 k) →
      (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ) *
          k.factorial ≤ 2 ^ (k * k) ∧
        logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ)
          ≤ (k : ℝ) ^ 2 - logb 2 (k.factorial : ℝ)) ∧
    ∀ k, 63 ≤ k →
      logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e))) : ℝ)
        ≤ (k : ℝ) ^ 2 - k * logb 2 k + 3 * k := by
  refine ⟨fun k hk => ?_, fun k hk => S194c_upper hk _⟩
  set N := Nat.card (Quotient (s172Cls fun e : s175L k => s168Axiom p (s198Frame e)))
  have hb := ((S172b_classes hp0 hp1).1 k hk).1
  have hz : 22 * s172z k ≤ 1 := by
    unfold s172z
    have : (1 / 2 : ℝ) ^ Nat.log 2 (Nat.log 2 k) ≤ (1 / 2) ^ 32 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at this ⊢
    linarith
  have hpow : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
  have h1 : (N : ℝ) * k.factorial ≤ 2 ^ (k * k) := by
    have := mul_le_mul_of_nonneg_right hz hpow
    linarith
  refine ⟨h1, ?_⟩
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero, logb_zero]
    have := s175e_log_fact_le k
    have hlk : logb 2 (k : ℝ) ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      have h2 : (k : ℝ) ≤ 2 ^ (k : ℝ) := by
        rw [rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      have := logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hk0) h2
      rwa [logb_rpow (by norm_num) (by norm_num)] at this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    have hl := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rw [logb_mul hNr.ne' hf.ne', logb_pow, logb_self_eq_one (by norm_num), hkk] at hl
    linarith

end Modal
