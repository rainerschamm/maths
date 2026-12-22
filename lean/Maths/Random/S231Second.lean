import Maths.Random.S231Lim
import Maths.Random.S231First
import Maths.Statements.S235

/-!
# S231, part 2: Theorem 229 for the siblings `τ₂'`, `τ₂''` (Theorem 231(a) with a constant)

Source: `thesis/statements/231-the-siblings-of-the-bounded-type.md`, part (a); monograph
chapter 14 (`\stno{231}`). `p = 1/2`. Types as in `Maths/Random/S228Prob.lean`:
`τ₂' = (0,{A,(1,{g₀})})` (`tau2'`), `τ₂'' = (1,{A,(0,{g₀})})` (`tau2''`).

## Statements

* `S231_229'`, `S231_229''` (**(a) with the constant `e^{-28}/448`**, about `1.5 · 10^{-15}`;
  the book: `0.0725`): for all large `k`, at `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}` (`s229b_nstar`),
  `p_n(τ) ≥ e^{-28}/448`.
* `S231_Pn_nstar'`, `S231_Pn_nstar''`: `P_n(¬τ̂) ≤ 1 - e^{-28}/448` along `n*_k`;
  `S231_no_limit'`, `S231_no_limit''`: `P_n(¬τ̂)` has no limit; `S231_notMem'`,
  `S231_notMem''`: `¬τ̂ ∉ ML^as`. (With `S231_MLd'`, `S231_MLd''` of part (1):
  `¬τ̂ ∈ ML^d \ ML^as`.)
* For part (b): `S231_window` (`E[Y] ≥ e^{-4}/8` and `E[Y²] ≤ 27 E[Y] + 24 E[Y]²` at the sizes
  used) and `s231_pz` (Paley–Zygmund for any count of configurations whose events imply `F_ω`).

## The proof, and how it differs from the book's

The book proves Lemma 3 of Theorem 229 (ratio `1 + o(1)`) for the triples `(D, r, y)` with
(C1)–(C4) and `|E|` in a window, by listing the changes. Here, as for Theorems 229 and 235 in
Lean:

* configurations `(D₀, E₀, {p}, {q})` of Theorem 235 with `|D| = k` and
  `|E₀| + 1 = m = k + ⌊log₂ k⌋ + 1` exactly; the event `F_ω` (`s231_spec`) is that of Theorem
  235 with one arrow present instead of absent (`r → y`), so `r` sees no other point of `E`
  (`τ₂''`), resp. of `D` (`τ₂'`), and for `τ₂'` also `y ↛ r` (the book's free arrow is fixed);
* the second moment at a fixed size (`s231_second`): far pairs by `gsm_pr_pair_ratio`; pairs
  with the same `D` by a new row (`τ₂''`), resp. by the `k + m - 2` absent arrows of the new
  point `r'` outside `U` (`τ₂'`); pairs with `i₀ < |D ∩ D'| < k` by "`D'` is independent and
  `q'` has no arrow into `D' \ {p'}`", one configuration for each `(D', p', q')`. This last
  step is where `τ₂'` differs: `r'` is any of the `n` points, and its absent arrows into `D'`
  pay for that (the book's (ii) for `τ₂'` uses the arrows into `E' \ (D ∪ E)` instead);
* `Z ≤ Y` counts the configurations in which moreover every point outside `U` has an arrow
  into `E₀` (implies (C5)); `E[Z] ≥ e^{-12} E[Y]`;
* (G) is replaced by the event `H` of Theorem 228(a); Paley–Zygmund gives
  `P(Z ≠ 0) ≥ e^{-28}/224`.

**Not verified**: the constant `0.0725`, the limits `S₁`, `S₀` of the first moments, the ratio
`1 + o(1)` of Lemma 3 (so the book's cases (i)–(iii) for the siblings are not checked as
written; a constant-factor second moment for a smaller family of configurations is proved
instead).
-/

namespace Modal.S231

open Modal.S228 Modal.S229 Modal.S229B Modal.S232 Modal.S235 Modal.Random Modal.S236
  Modal.GenSM Modal.S045
open Filter Topology Real

/-- **For the count `Z`**: `P(Z ≠ 0) ≥ e^{-28}/224` in the window, for both types. -/
theorem S231_Z_pos (f : Bool) : ∀ᶠ k : ℕ in atTop,
    exp (-28) / 224 ≤
      pr (1 / 2) (fun x => s231_Z f (s229b_nstar k) k (k + Nat.log 2 k + 1) x ≠ 0) := by
  filter_upwards [eventually_ge_atTop 64, s229b_eventually_big] with k hk hbig
  have h6 : 6 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ h6).trans h1
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  exact s231_Z_pos f hk hbig h1 h2 h3 rfl

/-- **The moments of `Y` in the window**: for all large `k`, at `n = k 2^{k+1}` and
`m = k + ⌊log₂ k⌋ + 1`, `E[Y] = N π ≥ e^{-4}/8` and `E[Y²] ≤ 27 E[Y] + 24 E[Y]²`. -/
theorem S231_window (f : Bool) : ∀ᶠ k : ℕ in atTop,
    exp (-4) / 8 ≤ ((s062Cfg (s229b_nstar k) (s235_sz k (k + Nat.log 2 k + 1))).card : ℝ) *
        s235_pi (s229b_nstar k) k (k + Nat.log 2 k + 1) ∧
      ex (1 / 2) (fun x => s231_Y f (s229b_nstar k) k (k + Nat.log 2 k + 1) x ^ 2) ≤
        27 * (((s062Cfg (s229b_nstar k) (s235_sz k (k + Nat.log 2 k + 1))).card : ℝ) *
          s235_pi (s229b_nstar k) k (k + Nat.log 2 k + 1)) +
        24 * (((s062Cfg (s229b_nstar k) (s235_sz k (k + Nat.log 2 k + 1))).card : ℝ) *
          s235_pi (s229b_nstar k) k (k + Nat.log 2 k + 1)) ^ 2 := by
  filter_upwards [eventually_ge_atTop 64, s229b_eventually_big] with k hk hbig
  have h6 : 6 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ h6).trans h1
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  exact s231_window f hk hbig h1 h2 h3 rfl

/-- **Theorem 231(a) with the constant `e^{-28}/448`**, for the type of the flag. -/
theorem S231_real (f : Bool) : ∀ᶠ k : ℕ in atTop,
    exp (-28) / 448 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises (s231_type f) E) := by
  have hH : ∀ᶠ k : ℕ in atTop, ((s229b_nstar k : ℕ) : ℝ) ^ 2 *
      (3 / 4 : ℝ) ^ (s229b_nstar k - 2) < exp (-28) / 448 :=
    (s228_H_tendsto.comp s229b_nstar_tendsto).eventually (gt_mem_nhds (by positivity))
  filter_upwards [S231_Z_pos f, hH] with k hZ hHk
  have h1 := s231_prob_ge (n := s229b_nstar k) f k (k + Nat.log 2 k + 1)
  have h2 := s228_prob_notH (s229b_nstar k)
  linarith

/-- **Theorem 231(a) for `τ₂'`, with a constant**: for all large `k`, `𝒢_n` with
`n = ⌈2 k 2^k⌉` has a valuation and a point of type `τ₂'` with probability at least
`e^{-28}/448`. (The book: `0.0725`.) -/
theorem S231_229' : ∀ᶠ k : ℕ in atTop, exp (-28) / 448 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises tau2' E) :=
  S231_real false

/-- **Theorem 231(a) for `τ₂''`, with a constant** (the book: `0.0725`). -/
theorem S231_229'' : ∀ᶠ k : ℕ in atTop, exp (-28) / 448 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises tau2'' E) :=
  S231_real true

/-- **Corollary**: `P_n(¬τ̂₂') ≤ 1 - e^{-28}/448` along `n*_k`. -/
theorem S231_Pn_nstar' : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiTau2' ≤ 1 - exp (-28) / 448 := by
  filter_upwards [S231_229'] with k hk
  rw [S231_Pn']; linarith

/-- **Corollary**: `P_n(¬τ̂₂'') ≤ 1 - e^{-28}/448` along `n*_k`. -/
theorem S231_Pn_nstar'' : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiTau2'' ≤ 1 - exp (-28) / 448 := by
  filter_upwards [S231_229''] with k hk
  rw [S231_Pn'']; linarith

/-- **Corollary**: `P_n(¬τ̂₂')` has no limit. -/
theorem S231_no_limit' : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiTau2') atTop (𝓝 L) :=
  s235_no_limit (by positivity) S231_228c'.2.2 S231_229'

/-- **Corollary**: `P_n(¬τ̂₂'')` has no limit. -/
theorem S231_no_limit'' : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiTau2'') atTop (𝓝 L) :=
  s235_no_limit (by positivity) S231_228c''.2.2 S231_229''

/-- **Corollary**: `¬τ̂₂' ∉ ML^as`. -/
theorem S231_notMem' : phiTau2' ∉ MLas (1 / 2) ℕ := fun h => S231_no_limit' ⟨1, h⟩

/-- **Corollary**: `¬τ̂₂'' ∉ ML^as`. -/
theorem S231_notMem'' : phiTau2'' ∉ MLas (1 / 2) ℕ := fun h => S231_no_limit'' ⟨1, h⟩

end Modal.S231
