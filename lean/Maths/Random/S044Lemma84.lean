import Maths.Random.PathStages

/-!
# S84 (Lemma 84, covering by a subset of a small set, any constant) and S60 (Lemma 60)

Source: `thesis/statements/084-covering-general-constant.md`, `060-covering-by-subset.md`;
monograph chapter 7, `lem:thin-covering` (S84) and `lem:covering-by-subset` (S60).

**Lemma 84.** Let `c₁ > 0` and `K > e^{(c₁+1)/q}`. Let `D` be a set of `d` points,
`K L ≤ d ≤ L²`, and `M` a set of at most `n` points (which may contain `D`), the arrows from `M`
into `D` present independently with probability `p`. Let `ρ` be the integer with
`c₁ L < n q^ρ ≤ c₁ L / q`, and `X` the number of `ρ`-subsets `R ⊆ D` such that every point of `M`
sends an arrow into `R`. Then `P(X = 0) ≤ ε_n → 0`, uniformly in `d` and `M`.
**Lemma 60** is the case `c₁ = 16`.

## What is verified

* The abstract form (arrows from `M` into `D` as independent coordinates `Fin |M| × Fin d`) is
  exactly `Modal.Random.cover` (`Maths/Random/Cover.lean`, verified 14 Dec 2026 for the note's
  Lemma `cover`, with `γ = c₁`, `κ = K`); `s084_abstract` restates it.
* `s084`: the same in the random frame `𝒢_n` for any two sets `M, D ⊆ Fin n` (they may
  overlap): `prob p (no ρ-subset R ⊆ D is hit by every point of M) ≤ ε` for all `n ≥ N(ε)`,
  uniformly in `M`, `D`, `ρ`. The transfer uses that the arrows `(u, v)`, `u ∈ M`, `v ∈ D`, are
  distinct coordinates (`pr_noCover_transfer` with `a = Mᶜ`).
* `s060`: Lemma 60 (`c₁ = 16`, `K > e^{17/q}`).

The proof of `cover` is the book's second moment with the cut-off `H = ⌈2 log_{1/q} L⌉` in place
of `3 log_{1/q} L` (both work); no rate beyond "uniformly `→ 0`".
-/

namespace Modal.Random

open Finset Filter Topology

variable {p : ℝ}

/-- **Lemma 84, abstract form** (`= cover`): the arrows from the `sS ≤ n` points of `M` into the
`ℓ` points of `D` are independent coordinates. -/
theorem s084_abstract (hp0 : 0 < p) (hp1 : p < 1) (c₁ K : ℝ) (hc₁ : 0 < c₁)
    (hK : Real.exp ((c₁ + 1) / (1 - p)) < K) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (sS ℓ ρ : ℕ), sS ≤ n → K * coverL p n ≤ ℓ →
      (ℓ : ℝ) ≤ coverL p n ^ 2 → c₁ * coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ c₁ * coverL p n / (1 - p) →
      pr p (fun x : Fin sS × Fin ℓ → Bool =>
        ¬ ∃ Q : Finset (Fin ℓ), Q.card = ρ ∧ ∀ s, ∃ d ∈ Q, x (s, d) = true) ≤ ε :=
  cover hp0 hp1 c₁ K hc₁ hK

/-- **Lemma 84 in the random frame.** For `M, D ⊆ Fin n` (possibly overlapping) with
`K L ≤ |D| ≤ L²` and `c₁ L < n q^ρ ≤ c₁ L / q`, the probability that no `ρ`-subset of `D` receives
an arrow from every point of `M` is at most `ε` for all `n ≥ N(ε)`, uniformly in `M`, `D`, `ρ`. -/
theorem s084 (hp0 : 0 < p) (hp1 : p < 1) (c₁ K : ℝ) (hc₁ : 0 < c₁)
    (hK : Real.exp ((c₁ + 1) / (1 - p)) < K) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (M D : Finset (Fin n)) (ρ : ℕ),
      K * coverL p n ≤ D.card → (D.card : ℝ) ≤ coverL p n ^ 2 →
      c₁ * coverL p n < n * (1 - p) ^ ρ → (n : ℝ) * (1 - p) ^ ρ ≤ c₁ * coverL p n / (1 - p) →
      prob p (fun E : Config n =>
        ¬ ∃ R ⊆ D, R.card = ρ ∧ ∀ u ∈ M, ∃ v ∈ R, E u v = true) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := cover hp0 hp1 c₁ K hc₁ hK ε hε
  refine ⟨N, fun n hn M D ρ hD1 hD2 hr1 hr2 => ?_⟩
  rw [prob_eq_pr]
  have h := pr_noCover_transfer (p := p) Mᶜ D ρ
  have e : pr p (fun x : Fin n × Fin n → Bool =>
      ¬ ∃ R ⊆ D, R.card = ρ ∧ ∀ u ∈ M, ∃ v ∈ R, x (u, v) = true) =
      pr p (fun x : Fin n × Fin n → Bool => ¬ ∃ Q, Q ⊆ D ∧ Q.card = ρ ∧
        ∀ s ∉ Mᶜ, ∃ v ∈ Q, x (s, v) = true) :=
    pr_congr fun x => by simp only [Finset.mem_compl, not_not]
  rw [e, h]
  exact hN n hn _ _ ρ (card_compl_le _) hD1 hD2 hr1 hr2

/-- **Lemma 60**: the case `c₁ = 16`, `K > e^{17/q}`. -/
theorem s060 (hp0 : 0 < p) (hp1 : p < 1) (K : ℝ) (hK : Real.exp (17 / (1 - p)) < K) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (M D : Finset (Fin n)) (ρ : ℕ),
      K * coverL p n ≤ D.card → (D.card : ℝ) ≤ coverL p n ^ 2 →
      16 * coverL p n < n * (1 - p) ^ ρ → (n : ℝ) * (1 - p) ^ ρ ≤ 16 * coverL p n / (1 - p) →
      prob p (fun E : Config n =>
        ¬ ∃ R ⊆ D, R.card = ρ ∧ ∀ u ∈ M, ∃ v ∈ R, E u v = true) ≤ ε :=
  s084 hp0 hp1 16 K (by norm_num) (by norm_num; exact hK)

end Modal.Random
