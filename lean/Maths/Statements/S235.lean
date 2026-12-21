import Maths.Random.S235Lim
import Maths.Random.S235Sum
import Maths.Statements.S229B

/-!
# S235 (monograph chapter 14, `\stno{235}`, Theorem 14.55): the last three types without `g₁`
are realised along a sequence of sizes; their formulae are in `ML^d` but not in `ML^as`

Source: `thesis/statements/235-the-last-three-types-without-g1-are-realised.md` and the
monograph, chapter 14. `p = 1/2`. Types as in `Maths/Random/S228Prob.lean`,
`Maths/Random/S232Prob.lean`: `A = (0,{g₀,d₁,e₀})`,

  `υ₂ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀})})` (`ups2`),
  `υ₃ = (0,{A,(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})` (`ups3`),
  `ψ₃ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})` (`psi3`, defined here from the
  source, in `Maths/Random/S235Lemma4.lean`).

## Statements

* **Lemma 4** `S235_lemma4` (`s235_lemma4`): a core `(D, y_C, y_B)` with (C1)–(C3), `D₀ = {y_C}`,
  `E₀ = {y_B}`, `T₀ = ∅`, (G), and a candidate `r` give `r` the type, by the two flags.
  (**Lemma 1** is `S232a₂`, `S232a₃` for `υ₂`, `υ₃` and `s232_structure` for `ψ₃`; it is used in
  `s235_union`.)
* **(b), (c), with a constant** `S235_ups2`, `S235_ups3`, `S235_psi3`: for all large `k`, at
  `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}` (`s229b_nstar`), `p_n(τ) ≥ e^{-12}/16384` (about `3.7 · 10^{-10}`)
  for each of the three types. **The book's `p_{n*_k}(υ₂) → 1`, `p_{n*_k}(ψ₃) → 1` and the
  constant `0.0143` for `υ₃` are not verified**: only this positive constant.
* **(a)** `S235a_union`: `p_n(ψ₃) ≤ n² (3/4)^{n-2} + T*(n)` (`s235T`); `S235a`: `s228Exc` has
  density `0`, and `T*(n) → 0` and `p_n(ψ₃) → 0` along the sizes outside it.
* **Corollary** `S235_MLd₂`, `S235_MLd₃`, `S235_MLd_psi3`: `¬τ̂ ∈ ML^d`;
  `S235_notMem₂`, `S235_notMem₃`, `S235_notMem_psi3`: `¬τ̂ ∉ ML^as`;
  `S235_no_limit₂`, `S235_no_limit₃`, `S235_no_limit_psi3`: `P_n(¬τ̂)` has no limit (it tends to
  `1` outside `s228Exc` and is at most `1 - e^{-12}/16384` along `n*_k`);
  `S235_cor_psi3`: a frame on which some point has the type `ψ₃` is not present.

## The proof, and how it differs from the book's

**(b), (c).** The book takes the second moment of the number of cores `(D, y_C, y_B)` with
`|E|` in a window, with ratio `1 + o(1)`, and restores `r` afterwards (`≈ u/2`, `a/2`, `n/4`
candidates). Here, as for Theorem 229 (`Maths/Statements/S229B.lean`):

* cores `(D, E, y_C, y_B)` with `|D| = k` and `|E| = m = k + ⌊log₂ k⌋ + 1` *exactly* (one size
  instead of a window), `E` prescribed as a set; `Y` counts the cores with (C1)–(C3) and
  `E = E_D` (`s235_spec`);
* the second moment of `Y` at a fixed size (`s235_second`) by the general pair bound
  (`gsm_pr_pair_ratio`) for `|D ∩ D'| ≤ k - ⌊log₂ k⌋ - 8`, by "`D'` independent" with at most
  `k m` cores for one `D'` in the middle range, and by a new row without an arrow into `E` for
  `D' = D`; in the window `E[Y²] ≤ 3 E[Y] + 24 E[Y]²` (a constant, not `1 + o(1)`);
  `E[Y] ≥ e^{-4}/8`;
* `Z ≤ Y` counts the cores with moreover `D₀ = {y_C}`, `E₀ = {y_B}`, `T₀ = ∅` and a candidate
  `r` outside `D ∪ E`. The rows of the points are independent, so (`s235_pr_good`)
  `P(Z-event) ≥ 2^{-|Neg|} (P^t (1 - (k+m) 2^{-m}) - (P - q)^t)`, `P = (1-2^{-k})(1-2^{-m})`,
  `t = n - k - m`, `q` the probability that a point is a candidate; `q ≥ 2^{-m-2}` for all three
  types, so the factor is at least `e^{-4}/16` (`s235_cand_frac`). This is the book's
  "restoring `r`", with one bound for the three types (so no `→ 1`);
* (G) is replaced by the event `H` of Theorem 228(a), and Paley–Zygmund gives
  `P(Z ≠ 0) ≥ e^{-12}/8192`.

**(a).** The book bounds `p_n(ψ₃) ≤ P(¬H) + ∑ e^κ_{k,m} min(1, (n/4) β_m^{n-k-m-1})` and
transfers the steps 1–4 of Theorem 228. Here the union bound takes the quadruples
`(D, y_C, r, y_B)` or the cores `(D, y_C, y_B)` according to `(k, m)` (`s235_uc`: the cores in
the main range when `n 2^{-j} < 32 ln n`), and the sums are bounded directly as in
`Maths/Random/S232Sum.lean`; the exceptional set is the `s228Exc` of the Lean S228 (the window
`(θ_k/2 - 1)² < 45 ln k/k`, wider than the book's `W`; density `0`).

## Not verified

* `p_{n*_k}(υ₂) → 1`, `p_{n*_k}(ψ₃) → 1`, and `lim inf p_{n*_k}(υ₃) ≥ 0.0143`: replaced by
  `≥ e^{-12}/16384` for all three. So for `υ₂`, `ψ₃` "the probability of validity tends to `0`
  along `n*_k`" is not verified (only `≤ 1 - e^{-12}/16384`).
* Lemma 2 (the asymptotics `e^κ_{k,m} = (1+o(1)) a/4π`) and Lemma 3 with `1 + o(1)`.
* In (a): the bound `O(log n)` inside the window, and the book's set `W` (`5√(ln k/k)`).
-/

namespace Modal.S235

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S229B Modal.Random Modal.S045
  Modal.GenSM Filter Topology Real

/-- `¬ψ̂₃`. -/
noncomputable def phiPsi3 : Formula ℕ := Formula.neg (hat3 psi3)

/-! ## Lemma 4 -/

section lemma4

variable {W : Type*} {R : W → W → Prop}

/-- **S235, Lemma 4**: a core with a candidate `r` gives `r` the type `υ₂` (`fD`, not `fE`),
`υ₃` (`fE`, not `fD`) or `ψ₃` (no flag) under the valuation true exactly on `D`. -/
theorem S235_lemma4 (D : Set W) (r c b : W) (hrD : r ∉ D) (hcD : c ∈ D)
    (hbE : b ∉ D ∧ ∀ d ∈ D, ¬ R b d)
    (C1 : ∀ u ∈ D, ∀ v ∈ D, ¬ R u v)
    (hc : ∀ w, R c w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hb : ∀ w, R b w → ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hDs : ∀ v ∈ D, v ≠ c → ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hEs : ∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → v ≠ b →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hTs : ∀ v, (v ∉ D ∧ ¬ (v ∉ D ∧ ∀ d ∈ D, ¬ R v d)) →
      ∃ w, R v w ∧ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))
    (hrc : R r c) (hrb : R r b)
    (G : ∀ v, ∃ w, R v w ∧ (w ∉ D ∧ ¬ (w ∉ D ∧ ∀ d ∈ D, ¬ R w d))) :
    ((∀ v ∈ D, R r v → v = c) →
      (∃ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) ∧ v ≠ b ∧ R r v) → tp3 R (fun _ => D) r = ups2) ∧
    ((∃ v ∈ D, v ≠ c ∧ R r v) →
      (∀ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) → R r v → v = b) → tp3 R (fun _ => D) r = ups3) ∧
    ((∃ v ∈ D, v ≠ c ∧ R r v) →
      (∃ v, (v ∉ D ∧ ∀ d ∈ D, ¬ R v d) ∧ v ≠ b ∧ R r v) → tp3 R (fun _ => D) r = psi3) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [← s235_type_ups2]
    exact s235_lemma4 D r c b hrD hcD hbE C1 hc hb hDs hEs hTs hrc hrb G true false h1 h2
  · rw [← s235_type_ups3]
    exact s235_lemma4 D r c b hrD hcD hbE C1 hc hb hDs hEs hTs hrc hrb G false true h1 h2
  · rw [← s235_type_psi3]
    exact s235_lemma4 D r c b hrD hcD hbE C1 hc hb hDs hEs hTs hrc hrb G false false h1 h2

end lemma4

/-! ## (b), (c): realisation along `n*_k` -/

/-- **For the count `Z`**: `P(Z ≠ 0) ≥ e^{-12}/8192` in the window, for each of the three
types (not both flags). -/
theorem S235_Z_pos {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) : ∀ᶠ k : ℕ in atTop,
    exp (-12) / 8192 ≤
      pr (1 / 2) (fun x => s235_Z fD fE (s229b_nstar k) k (k + Nat.log 2 k + 1) x ≠ 0) := by
  filter_upwards [eventually_ge_atTop 64, s229b_eventually_big] with k hk hbig
  have h6 : 6 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; exact hk)
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ h6).trans h1
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  exact s235_Z_pos hk hbig h1 h2 h3 rfl hf

/-- **Theorem 235(b), (c) with the constant `e^{-12}/16384`**, for the type of the flags. -/
theorem S235_real {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) : ∀ᶠ k : ℕ in atTop,
    exp (-12) / 16384 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises (s235_type fD fE) E) := by
  have hH : ∀ᶠ k : ℕ in atTop, ((s229b_nstar k : ℕ) : ℝ) ^ 2 *
      (3 / 4 : ℝ) ^ (s229b_nstar k - 2) < exp (-12) / 16384 :=
    (s228_H_tendsto.comp s229b_nstar_tendsto).eventually (gt_mem_nhds (by positivity))
  filter_upwards [S235_Z_pos hf, hH] with k hZ hHk
  have h1 := s235_prob_ge (n := s229b_nstar k) fD fE k (k + Nat.log 2 k + 1)
  have h2 := s228_prob_notH (s229b_nstar k)
  linarith

/-- **Theorem 235(b) for `υ₂`, with a constant**: for all large `k`, `𝒢_n` with
`n = ⌈2 k 2^k⌉` has a valuation and a point of type `υ₂` with probability at least
`e^{-12}/16384`. (The book: probability tending to `1`.) -/
theorem S235_ups2 : ∀ᶠ k : ℕ in atTop, exp (-12) / 16384 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises ups2 E) := by
  have h := S235_real (fD := true) (fE := false) (by decide)
  rwa [s235_type_ups2] at h

/-- **Theorem 235(c) for `υ₃`, with the constant `e^{-12}/16384`** (the book: `0.0143`). -/
theorem S235_ups3 : ∀ᶠ k : ℕ in atTop, exp (-12) / 16384 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises ups3 E) := by
  have h := S235_real (fD := false) (fE := true) (by decide)
  rwa [s235_type_ups3] at h

/-- **Theorem 235(b) for `ψ₃`, with a constant** (the book: probability tending to `1`). -/
theorem S235_psi3 : ∀ᶠ k : ℕ in atTop, exp (-12) / 16384 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises psi3 E) := by
  have h := S235_real (fD := false) (fE := false) (by decide)
  rwa [s235_type_psi3] at h

/-! ## (a): the upper bound for `ψ₃` -/

/-- **Theorem 235(a), the union bound**: `p_n(ψ₃) ≤ n² (3/4)^{n-2} + T*(n)`. -/
theorem S235a_union (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises psi3 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s235T n :=
  s235_union n

/-- **Theorem 235(a)**: outside a set of sizes of density `0` the first-moment sum of `ψ₃` and
`p_n(ψ₃)` tend to `0`. -/
theorem S235a : DensityZero s228Exc ∧
    Tendsto s235T (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises psi3 E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
  ⟨s228_Exc_density, s235_T_tendsto, s232_tendsto_of_bound inf_le_left S235a_union s235_T_tendsto⟩

/-! ## The corollary -/

/-- `¬υ̂₂ ∈ ML^d` (Theorem 232). -/
theorem S235_MLd₂ : phiUps2 ∈ MLd (1 / 2) ℕ := S232d₂_MLd

/-- `¬υ̂₃ ∈ ML^d` (Theorem 232). -/
theorem S235_MLd₃ : phiUps3 ∈ MLd (1 / 2) ℕ := S232d₃_MLd

/-- **Corollary**: `¬ψ̂₃ ∈ ML^d`. -/
theorem S235_MLd_psi3 : phiPsi3 ∈ MLd (1 / 2) ℕ := s232_MLd S235a.2.2

/-- **Corollary**: `¬ψ̂₃ ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S235_MLasA_psi3 : phiPsi3 ∈ MLasA (1 / 2) s228Excᶜ ℕ := s232_tendsto_Pn S235a.2.2

/-- `P_n(¬τ̂)` has no limit when `p_n(τ) → 0` outside `s228Exc` and `p_n(τ) ≥ c > 0` along
`n*_k`. -/
lemma s235_no_limit {τ : T3} {c : ℝ} (hc : 0 < c)
    (h0 : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0))
    (h1 : ∀ᶠ k : ℕ in atTop,
      c ≤ prob (1 / 2) (fun E : Config (s229b_nstar k) => Realises τ E)) :
    ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 τ))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have := s228_neBot s228_Exc_density
  have h2 := hL.mono_left (inf_le_left : atTop ⊓ 𝓟 s228Excᶜ ≤ atTop)
  have hL1 : L = 1 := tendsto_nhds_unique h2 (s232_tendsto_Pn h0)
  have h3 := hL.comp s229b_nstar_tendsto
  have hle : L ≤ 1 - c := by
    refine le_of_tendsto h3 ?_
    filter_upwards [h1] with k hk
    change Pn (1 / 2) (s229b_nstar k) (Formula.neg (hat3 τ)) ≤ 1 - c
    rw [s232_Pn]; linarith
  rw [hL1] at hle
  linarith

/-- **Corollary**: `P_n(¬υ̂₂) ≤ 1 - e^{-12}/16384` along `n*_k`. -/
theorem S235_Pn₂ : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiUps2 ≤ 1 - exp (-12) / 16384 := by
  filter_upwards [S235_ups2] with k hk
  change Pn (1 / 2) (s229b_nstar k) (Formula.neg (hat3 ups2)) ≤ _
  rw [s232_Pn]; linarith

/-- **Corollary**: `P_n(¬υ̂₃) ≤ 1 - e^{-12}/16384` along `n*_k`. -/
theorem S235_Pn₃ : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiUps3 ≤ 1 - exp (-12) / 16384 := by
  filter_upwards [S235_ups3] with k hk
  change Pn (1 / 2) (s229b_nstar k) (Formula.neg (hat3 ups3)) ≤ _
  rw [s232_Pn]; linarith

/-- **Corollary**: `P_n(¬ψ̂₃) ≤ 1 - e^{-12}/16384` along `n*_k`. -/
theorem S235_Pn_psi3 : ∀ᶠ k : ℕ in atTop,
    Pn (1 / 2) (s229b_nstar k) phiPsi3 ≤ 1 - exp (-12) / 16384 := by
  filter_upwards [S235_psi3] with k hk
  change Pn (1 / 2) (s229b_nstar k) (Formula.neg (hat3 psi3)) ≤ _
  rw [s232_Pn]; linarith

/-- **Corollary**: `P_n(¬υ̂₂)` has no limit. -/
theorem S235_no_limit₂ : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiUps2) atTop (𝓝 L) :=
  s235_no_limit (by positivity) S232d₂.2.2 S235_ups2

/-- **Corollary**: `P_n(¬υ̂₃)` has no limit. -/
theorem S235_no_limit₃ : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiUps3) atTop (𝓝 L) :=
  s235_no_limit (by positivity) S232d₃.2.2 S235_ups3

/-- **Corollary**: `P_n(¬ψ̂₃)` has no limit. -/
theorem S235_no_limit_psi3 : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiPsi3) atTop (𝓝 L) :=
  s235_no_limit (by positivity) S235a.2.2 S235_psi3

/-- **Corollary**: `¬υ̂₂ ∉ ML^as`. -/
theorem S235_notMem₂ : phiUps2 ∉ MLas (1 / 2) ℕ := fun h => S235_no_limit₂ ⟨1, h⟩

/-- **Corollary**: `¬υ̂₃ ∉ ML^as`. -/
theorem S235_notMem₃ : phiUps3 ∉ MLas (1 / 2) ℕ := fun h => S235_no_limit₃ ⟨1, h⟩

/-- **Corollary**: `¬ψ̂₃ ∉ ML^as`. -/
theorem S235_notMem_psi3 : phiPsi3 ∉ MLas (1 / 2) ℕ := fun h => S235_no_limit_psi3 ⟨1, h⟩

/-- **Corollary** (`ψ₃`): the probability that `𝒢_n` maps onto a frame on which some point has
the type `ψ₃` tends to `0` outside `s228Exc`; such a frame is not present. -/
theorem S235_cor_psi3 {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = psi3) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧ ¬ Present (1 / 2) RF :=
  s232_not_present S235a.2.2 hF

end Modal.S235
