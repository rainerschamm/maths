import Maths.Random.S229BLim

/-!
# S229 (monograph chapter 14, `\stno{229}`), continued: inside the window `τ₂` is realised with
probability bounded away from `0`; `¬τ̂₂ ∈ ML^d \ ML^as` and has no limiting probability

Source: `thesis/statements/229-the-bounded-type-is-realised-with-positive-probability.md` and
the monograph, chapter 14. `p = 1/2`. `τ₂ = (0, {(0,{g₀,d₁,e₀}), (0,{g₀})})` (`tau2`) and
`¬τ̂₂` (`phiTau2`) are those of `Maths/Statements/S228.lean`; Lemma 1 is `S229_lemma1`
(`Maths/Statements/S229.lean`).

## Statements

* **(a)** `S229a`: for all large `k`, at `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}` (`s229b_nstar`,
  `s229b_nstar_eq_ceil`), `p_n(τ₂) ≥ e^{-12}/32` (about `1.9 · 10^{-7}`). **The book's constant
  `0.0725` is not verified**: only this explicit positive constant.
* **Corollary** `S229_Pn_nstar` (`P_n(¬τ̂₂) ≤ 1 - e^{-12}/32` along `n*_k`), `S229_no_limit`
  (`P_n(¬τ̂₂)` has no limit: it tends to `1` outside the density-zero set `s228Exc` of
  Theorem 228), `S229_notMem_MLas`, `S229_MLd`: `¬τ̂₂ ∈ ML^d \ ML^as`.
* **Lemma 2**, as a lower bound, `S229_first`: `E[Y] ≥ e^{-4}/4` (the book: `E[Y₀] → S₀(a₀)`,
  `E[Z] → S₁(a₀)`; the limits are **not** verified).
* **Lemma 3** at a fixed size, `S229_second` (`s229b_second`); in the window its terms give
  `E[Y²] ≤ 3 E[Y] + 24 E[Y]²` (inside `s229b_Z_pos`, with `s229b_SA_le`, `s229b_KF_le`; the
  book: `E[Y₀²] ≤ E[Y₀] + (1+o(1)) E[Y₀]² + o(1)`; the factor `1 + o(1)` is **not** verified,
  only a constant).

## The proof, and how it differs from the book's

The method is the book's (a second moment without the condition (C5) that makes `E` small, that
condition restored afterwards), with a simpler count:

* **Configurations** `(D, E, r, y)` with `|D| = k` and `|E| = m = k + ⌊log₂ k⌋ + 1` *exactly*
  (the book's `m₀ = ⌊log n⌋`, the smallest size in its window (W); the book sums over
  `m₀ ≤ |E| ≤ 3k`). `E` is prescribed as a set and the event says that it is the book's `E_D`
  (no arrow from `E` into `D`, every other point outside `D` has one).
* **`y` is the only successor of `r` in `E`** (the book's (C3), (C4) allow other successors
  that miss `E`). This costs only a constant factor in the first moment and makes `(r, y)`
  nearly determined by `D`: the book's case (i) becomes "the row of another `r'` on `E` is new"
  (`s229b_closeB_pair`).
* **(C5)** is replaced by the stronger "every point outside `D ∪ E` has an arrow into `E`"
  (probability `(1 - 2^{-m})^{n-k-m} ≥ e^{-4}`), and **(G)** by the event `H` of Theorem 228(a)
  (every `r, c` have `r → v → c`), which with (C1) gives (G); `P(¬H) → 0` is `S228a_H`.
* **Pairs.** `|D ∩ D'| ≤ i₀ = k - ⌊log₂ k⌋ - 8`: the general pair bound of the second-moment
  framework (`gsm_pr_pair_ratio`) with at most `(i + 4)|U ∩ U'|` shared prescribed arrows,
  summed by the elementary-symmetric bound; this replaces the book's conditioning on the
  patterns and gives a constant `24` instead of `1 + o(1)`. `i₀ < |D ∩ D'| < k`: `F_ω` and
  "`D'` independent", with at most `m²` configurations for one `D'` (the book's case (ii),
  without its modified event `E^B`). `D' = D`: above.
* **The first moment** only from below, with Stirling as `s! ≤ e √s (s/e)^s`.
* The conclusion is Paley–Zygmund for `Z` with `E[Z²] ≤ E[Y²]`:
  `P(Z ≠ 0) ≥ E[Z]²/E[Y²] ≥ e^{-12}/16`.

## Not formalised

The constant `0.0725 = min S₁²/(S₀ + S₀²)`; the limits of Lemma 2 and part (b)
(`S^{τ₂}(n*_k) → 1/(2π ln 2)` in the mean); the corollary's bound `1 - 0.2297 - o(1)` from below
along `n*_k` and the sizes `n_k = ⌈2√2 k 2^k⌉` (Theorem 228's bound along them is not in Lean;
"tends to 1" is verified outside a set of density `0`); corollary (b) (the finite frame
property; Proposition 218(c) and Theorem 230); the siblings `τ₂'`, `τ₂''`.
-/

namespace Modal.S229

open Modal.S228 Modal.S229B Modal.Random Modal.S045 Modal.GenSM Filter Topology Real

/-- **The sizes** `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}`. -/
def s229b_nstar (k : ℕ) : ℕ := k * 2 ^ (k + 1)

/-- `n*_k = 2 k 2^k`. -/
lemma s229b_nstar_cast (k : ℕ) : (s229b_nstar k : ℝ) = 2 * k * 2 ^ k := by
  unfold s229b_nstar; push_cast; ring

/-- `n*_k = ⌈2 k 2^k⌉`. -/
lemma s229b_nstar_eq_ceil (k : ℕ) : s229b_nstar k = ⌈(2 : ℝ) * k * 2 ^ k⌉₊ := by
  rw [← s229b_nstar_cast, Nat.ceil_natCast]

lemma s229b_nstar_tendsto : Tendsto s229b_nstar atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  exact Nat.le_mul_of_pos_right k (by positivity)

/-- Eventually `6144 k⁶ ≤ 2^k`. -/
lemma s229b_eventually_big : ∀ᶠ k : ℕ in atTop, 6144 * k ^ 6 ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 6 / 2 ^ k < 1 / 6144 :=
    h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h2] with k hk
  rw [div_lt_iff₀ (by positivity)] at hk
  have : (6144 : ℝ) * (k : ℝ) ^ 6 ≤ 2 ^ k := by linarith
  exact_mod_cast this

/-- **Lemma 2 (as a lower bound)**: in the window the first moment of `Y` is at least
`e^{-4}/4`. -/
theorem S229_first : ∀ᶠ k : ℕ in atTop,
    exp (-4) / 4 ≤ ex (1 / 2) (s229b_Y (s229b_nstar k) k (k + Nat.log 2 k + 1)) := by
  filter_upwards [eventually_ge_atTop 64, s229b_eventually_big] with k hk hbig
  have h6 : 6 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h3 := (s229b_sq_le_two_pow _ h6).trans h1
  obtain ⟨j, hj⟩ : ∃ j, k + Nat.log 2 k + 1 = j + 2 := ⟨k + Nat.log 2 k - 1, by omega⟩
  rw [hj, s229b_ex_Y (by omega)]
  exact s229b_first hk hbig h1 h3 (by omega) rfl

/-- **Lemma 3 at a fixed size**: the second moment of `Y`, split into the diagonal, the pairs
with the same `D`, the pairs with `i₀ < |D ∩ D'| < k`, and the pairs with `|D ∩ D'| ≤ i₀`. -/
theorem S229_second {n k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 2 * k + m ≤ n) (i0 : ℕ) :
    ex (1 / 2) (fun x => s229b_Y n k m x ^ 2) ≤
      ((s062Cfg n (s229b_sz k m)).card : ℝ) *
        (s229b_pi n k m * (1 + ((m * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m - 1) +
            ((m * m : ℕ) : ℝ) * s229b_SA n k m i0) +
          s229b_pi n k m ^ 2 * s229b_KF n k m i0) :=
  s229b_second hk hm hn i0

/-- **(a), for the count `Z`**: `P(Z ≠ 0) ≥ e^{-12}/16` in the window. -/
theorem S229_Z_pos : ∀ᶠ k : ℕ in atTop, exp (-12) / 16 ≤
    pr (1 / 2) (fun x => s229b_Z (s229b_nstar k) k (k + Nat.log 2 k + 1) x ≠ 0) := by
  filter_upwards [eventually_ge_atTop 64, s229b_eventually_big] with k hk hbig
  have h6 : 6 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  exact s229b_Z_pos hk hbig h1 h2 ((s229b_sq_le_two_pow _ h6).trans h1) rfl

/-- **Theorem 229(a)**, with the constant `e^{-12}/32`: for all large `k`, `𝒢_n` with
`n = ⌈2 k 2^k⌉` has a valuation and a point of type `τ₂` with probability at least
`e^{-12}/32`. -/
theorem S229a : ∀ᶠ k : ℕ in atTop, exp (-12) / 32 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises tau2 E) := by
  have hH : ∀ᶠ k : ℕ in atTop, ((s229b_nstar k : ℕ) : ℝ) ^ 2 *
      (3 / 4 : ℝ) ^ (s229b_nstar k - 2) < exp (-12) / 32 :=
    (s228_H_tendsto.comp s229b_nstar_tendsto).eventually (gt_mem_nhds (by positivity))
  filter_upwards [S229_Z_pos, hH, eventually_ge_atTop 1] with k hZ hHk hk
  have h1 := s229b_prob_ge (n := s229b_nstar k) (m := k + Nat.log 2 k + 1) hk
  have h2 := s228_prob_notH (s229b_nstar k)
  linarith

/-- **Corollary (a)**: `P_n(¬τ̂₂) ≤ 1 - e^{-12}/32` along `n*_k`. -/
theorem S229_Pn_nstar : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiTau2 ≤ 1 - exp (-12) / 32 := by
  filter_upwards [S229a] with k hk
  rw [Pn_phiTau2]; linarith

/-- **Corollary (a)**: `P_n(¬τ̂₂)` has no limit (it tends to `1` outside a set of sizes of
density `0`, Theorem 228, and stays below `1 - e^{-12}/32` along `n*_k`). -/
theorem S229_no_limit : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiTau2) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have := s228_neBot s228_Exc_density
  have h1 := hL.mono_left (inf_le_left : atTop ⊓ 𝓟 s228Excᶜ ≤ atTop)
  have hL1 : L = 1 := tendsto_nhds_unique h1 tendsto_Pn_phiTau2
  have h0 := hL.comp s229b_nstar_tendsto
  have hle : L ≤ 1 - exp (-12) / 32 := le_of_tendsto h0 S229_Pn_nstar
  have : 0 < exp (-12) / 32 := by positivity
  rw [hL1] at hle
  linarith

/-- **Corollary (a)**: `¬τ̂₂ ∉ ML^as`. -/
theorem S229_notMem_MLas : phiTau2 ∉ MLas (1 / 2) ℕ := fun h => S229_no_limit ⟨1, h⟩

/-- **Corollary (a)**: `¬τ̂₂ ∈ ML^d` (Theorem 228(d)). -/
theorem S229_MLd : phiTau2 ∈ MLd (1 / 2) ℕ := S228d_MLd

end Modal.S229
