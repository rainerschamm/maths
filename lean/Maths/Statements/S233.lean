import Maths.Random.S233Lim
import Maths.Statements.S211

/-!
# S233 (monograph chapter 14, `\stno{233}`, Theorem 14.45): two more types without `g₁` are
realised by random frames at all sizes

Source: `thesis/statements/233-two-types-without-g1-realised-at-all-sizes.md` and the monograph,
chapter 14. `p = 1/2`. Types as in `Maths/Random/S228Prob.lean`, `Maths/Random/S232Prob.lean`:
`g₀ = (0,{0,1})`, `d₁ = (1,{0})`, `e₀ = (0,{0})`, `A = (0,{g₀,d₁,e₀})`, and

  `ψ₁ = (0,{A,(0,{g₀}),(1,{g₀,e₀})})` (`psi1`), `ψ₂ = (0,{A,(1,{g₀,e₀}),(1,{g₀})})` (`psi2`)

(`Maths/Random/S233Lemma1.lean`). `¬ψ̂₁`, `¬ψ̂₂` are `phiPsi1`, `phiPsi2`.

## Statements

* **Theorem 233** `S233₁`, `S233₂`: `p_n(ψ₁) → 1` and `p_n(ψ₂) → 1` as `n → ∞` (all sizes).
* **Corollary** `S233_Pn₁`, `S233_Pn₂`: `P_n(¬ψ̂_i) → 0`; `S233_notMem₁`, `S233_notMem₂`: `¬ψ̂_i`
  is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite).
* **Lemma 1** `S233_lemma1₁`, `S233_lemma1₂` (`Maths/Random/S233Lemma1.lean`), on any frame.
* **Lemma 2(a)**, as a lower bound, `S233_first`: the first moment is at least
  `(6/5)^k/(1296 k⁶)` in the window (the book: `e^{k(2g(θ)+ln 2) - O(log k)}` with
  `2g(θ) + ln 2 ≥ 0.47`; here the cruder rate `ln(6/5) ≈ 0.18`, and one size of `E`).
* **Lemma 3** at a fixed size, `S233_second`; in the window its terms give
  `E[Y²] ≤ (1 + 102/k + 114 k⁷) E + e^{2112/k}(1 - 1/k)^{-6} E²` with `E = N π ≥ E[Y]`
  (`s233_a_le`, `s233_b_le`, `s233_KF_le`; the book: `E[Y₀²] ≤ C k⁶ E[Y₀] + (1 + o(1)) E[Y₀]²`).
* `S233_window`: for all large `k` and all `n` with `k 2^k ≤ n < (k+1) 2^{k+1}`,
  `p_n(ψ_i) ≥ g(k) - n²(3/4)^{n-2}` with an explicit `g(k) → 1` (`s233_g`, `s233_g_tendsto`).

## The proof, and how it differs from the book's

The method is the book's (a second moment for a count `Y` without the conditions (C5), (C6), (G)
that certain points see a set, those conditions restored afterwards for `Z ≤ Y`), with a simpler
count, as in the Lean proof of Theorem 229 (`Maths/Statements/S229B.lean`); both types are
treated at once with a flag (`Maths/Random/S233Defs.lean`).

* **Configurations** `(D, E, r, y)` with `|D| = k` and `|E| = m = k + 3⌊log₂ k⌋` *exactly* (one
  size inside the book's window (W), `m₁ ≤ |E| ≤ 3k`, chosen so that `n k 2^{-m} → 0`); `E` is
  prescribed as a set and the event says that it is the book's `E_D`.
* **`ψ₁`: `y` is the only successor of `r` in `E`, and `r ↛ r`** (the book's (C3), (C4) allow other
  successors that miss `E`, and a loop). This costs a constant factor in the first moment.
* **(C5)** is asked of every point outside `D ∪ E ∪ {r}`, **(C6)** of every point of `D \ {y}`
  (with "`r` has an arrow into `D \ {y}`" for `ψ₂`), and **(G)** is replaced by the event `H` of
  Theorem 228(a) (every `r, c` have `r → v → c`), which with (C1) gives (G).
* **The sizes.** `k` is the largest number with `k 2^k ≤ n`, so `θ = n 2^{-k}/k ∈ [1, 2 + 2/k)`
  (the book: `θ ∈ [1.2, 2.5)`).
* **Pairs.** `|D ∩ D'| ≤ i₀ = k - 2⌊log₂ k⌋`: the general pair bound of the second-moment
  framework (`gsm_pr_pair_ratio`) with at most `(i + 5)|U ∩ U'|` shared prescribed arrows, summed
  by the elementary-symmetric bound; this replaces the book's conditioning on the patterns (its
  case (iii) with the sets `H₁`, `H₂` and the coincidences) and gives the factor
  `e^{2112/k}(1 - 1/k)^{-6} = 1 + O(1/k)`. `i₀ < |D ∩ D'| < k`: `F_ω` and "`D'` independent",
  with at most `n (k + m)` configurations for one `D'` (the book's case (ii), without its
  modified event `E^B`). `D' = D`: the row of `r'` or of `y'` on `E` is new, or the two events
  contradict (the book's case (i)).
* **The first moment** only from below, with Stirling as `s! ≤ e √s (s/e)^s`.
* The conclusion is Paley–Zygmund for `Z` with `E[Z²] ≤ E[Y²]`.

## Not formalised

The book's constants (`0.47`, `C k⁶`, the ratios of Lemma 2(b)); the first moment as an
asymptotic equality; the remarks (`ψ₃`; the frames of Theorem 234, so nothing about the finite
frame property); `¬ψ̂_i ∉ ML^r ⊕ κ`.
-/

namespace Modal.S233

open Modal.S236 Modal.S228 Modal.S232 Modal.Random Modal.S045 Modal.GenSM Filter Topology Real

/-- `¬ψ̂₁`. -/
noncomputable def phiPsi1 : Formula ℕ := Formula.neg (hat3 psi1)
/-- `¬ψ̂₂`. -/
noncomputable def phiPsi2 : Formula ℕ := Formula.neg (hat3 psi2)

/-- **Lemma 2(a), as a lower bound**: in the window the first moment `N π` (which is at least
`E[Y]`, and `E[Z] ≥ (1 - 3/k) N π`) is at least `(6/5)^k/(1296 k⁶)`. -/
theorem S233_first {k l m i0 n : ℕ} (P : s233_Par k l m i0 n) (t : Bool) :
    (6 / 5 : ℝ) ^ k / (1296 * (k : ℝ) ^ 6) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) * s233_pi t n k m :=
  s233_first P t

/-- **Lemma 3 at a fixed size**: the second moment of `Y`, split into the diagonal, the pairs
with the same `D`, the pairs with `i₀ < |D ∩ D'| < k`, and the pairs with `|D ∩ D'| ≤ i₀`. -/
theorem S233_second {t : Bool} {n k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n)
    (i0 : ℕ) :
    ex (1 / 2) (fun x => s233_Y t n k m x ^ 2) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) *
        (s233_pi t n k m * (1 + ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m /
            (1 - (1 / 2 : ℝ) ^ k)) +
            ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0) +
          s233_pi t n k m ^ 2 * s233_KF t n k m i0) :=
  s233_second hk hm hn i0

/-- Eventually `16 k⁴ ≤ 2^k`. -/
lemma s233_eventually_big : ∀ᶠ k : ℕ in atTop, 16 * k ^ 4 ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 4 / 2 ^ k < 1 / 16 :=
    h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h2] with k hk
  rw [div_lt_iff₀ (by positivity)] at hk
  have : (16 : ℝ) * (k : ℝ) ^ 4 ≤ 2 ^ k := by linarith
  exact_mod_cast this

/-- **The window**: for all large `k` and all `n` with `k 2^k ≤ n < (k+1) 2^{k+1}`,
`p_n(ψ) ≥ g(k) - n²(3/4)^{n-2}`. -/
theorem S233_window (t : Bool) : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k * 2 ^ k ≤ n →
    n < (k + 1) * 2 ^ (k + 1) →
      s233_g k - (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) ≤
        prob (1 / 2) (fun E : Config n => Realises (s233_psi t) E) := by
  filter_upwards [eventually_ge_atTop 1024, s233_eventually_big] with k hk hbig n hlo hhi
  have hl10 : 10 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h9 := s233_nine_sq _ hl10
  have h2l : 2 * Nat.log 2 k ≤ k := by nlinarith
  have P : s233_Par k (Nat.log 2 k) (k + 3 * Nat.log 2 k) (k - 2 * Nat.log 2 k) n :=
    ⟨hk, hbig, h1, h2, rfl, by omega, hlo, hhi⟩
  have hZ := s233_Z_ge P t
  have hge := s233_prob_ge (n := n) (t := t) (k := k) (m := k + 3 * Nat.log 2 k) (by omega)
    (by omega)
  have hH := s228_prob_notH n
  linarith

/-- The probability that `𝒢_n` realises `ψ₁` (`t = false`) resp. `ψ₂` (`t = true`) tends to
`1`. -/
theorem s233_tendsto (t : Bool) :
    Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n => Realises (s233_psi t) E)) atTop
      (𝓝 1) := by
  classical
  -- `k(n)`: the largest `k ≤ n` with `k 2^k ≤ n`
  let kn : ℕ → ℕ := fun n => Nat.findGreatest (fun k => k * 2 ^ k ≤ n) n
  have kn_spec : ∀ n, kn n * 2 ^ kn n ≤ n := fun n =>
    Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (Nat.zero_le n) (by simp)
  have kn_ge : ∀ {K n : ℕ}, K ≤ n → K * 2 ^ K ≤ n → K ≤ kn n := fun h1 h2 =>
    Nat.le_findGreatest h1 h2
  have kn_tendsto : Tendsto kn atTop atTop := by
    refine tendsto_atTop_atTop.2 fun K => ⟨K * 2 ^ K, fun n hn => kn_ge ?_ hn⟩
    exact le_trans (Nat.le_mul_of_pos_right K (by positivity)) hn
  have kn_hi : ∀ n, n < (kn n + 1) * 2 ^ (kn n + 1) := by
    intro n
    by_contra hc
    push Not at hc
    by_cases hkn : kn n + 1 ≤ n
    · have := kn_ge hkn hc
      omega
    · have hk : kn n = n := le_antisymm (Nat.findGreatest_le n) (by omega)
      rw [hk] at hc
      have : n + 1 ≤ (n + 1) * 2 ^ (n + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      omega
  have hev : ∀ᶠ n : ℕ in atTop, s233_g (kn n) - (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) ≤
      prob (1 / 2) (fun E : Config n => Realises (s233_psi t) E) := by
    filter_upwards [kn_tendsto.eventually (S233_window t)] with n hn
    exact hn n (kn_spec n) (kn_hi n)
  have hlim : Tendsto (fun n : ℕ => s233_g (kn n) - (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2)) atTop
      (𝓝 1) := by
    have := (s233_g_tendsto.comp kn_tendsto).sub s228_H_tendsto
    rw [sub_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hev
    (Eventually.of_forall fun n => prob_le_one (by norm_num) (by norm_num) _)

/-- **Theorem 233** for `ψ₁`: `p_n(ψ₁) → 1`. -/
theorem S233₁ :
    Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n => Realises psi1 E)) atTop (𝓝 1) :=
  s233_tendsto false

/-- **Theorem 233** for `ψ₂`: `p_n(ψ₂) → 1`. -/
theorem S233₂ :
    Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n => Realises psi2 E)) atTop (𝓝 1) :=
  s233_tendsto true

lemma s233_Pn_tendsto {τ : T3}
    (h : Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n => Realises τ E)) atTop (𝓝 1)) :
    Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 τ))) atTop (𝓝 0) := by
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at h'
  exact h'.congr fun n => (s232_Pn τ n).symm

/-- **Corollary**: `P_n(¬ψ̂₁) → 0`. -/
theorem S233_Pn₁ : Tendsto (fun n => Pn (1 / 2) n phiPsi1) atTop (𝓝 0) :=
  s233_Pn_tendsto S233₁

/-- **Corollary**: `P_n(¬ψ̂₂) → 0`. -/
theorem S233_Pn₂ : Tendsto (fun n => Pn (1 / 2) n phiPsi2) atTop (𝓝 0) :=
  s233_Pn_tendsto S233₂

/-- **Corollary**: `¬ψ̂₁` is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite). -/
theorem S233_notMem₁ : phiPsi1 ∉ MLas (1 / 2) ℕ ∧ phiPsi1 ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → phiPsi1 ∉ MLasA (1 / 2) A ℕ :=
  ⟨Modal.S211.notMem_MLas_of S233_Pn₁, Modal.S211.notMem_MLd_of S233_Pn₁,
    fun _ hA => Modal.S211.notMem_MLasA_of S233_Pn₁ hA⟩

/-- **Corollary**: `¬ψ̂₂` is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite). -/
theorem S233_notMem₂ : phiPsi2 ∉ MLas (1 / 2) ℕ ∧ phiPsi2 ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → phiPsi2 ∉ MLasA (1 / 2) A ℕ :=
  ⟨Modal.S211.notMem_MLas_of S233_Pn₂, Modal.S211.notMem_MLd_of S233_Pn₂,
    fun _ hA => Modal.S211.notMem_MLasA_of S233_Pn₂ hA⟩

end Modal.S233
