import Maths.Statements.S237.Bound
import Maths.Random.ThreeBlocks

/-!
# S237(a), (b) for the witness: `φ‡ ∈ ML^as_p` for every `0 < p < 1`

`p_n(τ‡) ≤ Pr(B1) + Pr(B2)` with `k₀ = ⌊(7/8) log_{1/q} n⌋` (`realise_imp`, `prob_B1_le`,
`prob_B2_le`), and both bounds tend to `0` (`small_block_tendsto`, `first_moment_tendsto`). Only the
limit is verified, not the rate `exp(-(7/16)(ln n)²/ln(1/q))`.
-/

namespace Modal.S237

open Modal.Random Filter Topology

/-- **S237**: for every `0 < p < 1`, `φ‡ ∈ ML^as_p`. -/
theorem phi_mem_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : phi ∈ MLas p ℕ := by
  have hlim := (small_block_tendsto hp0 hp1).add (first_moment_tendsto hp0 hp1)
  simp only [add_zero] at hlim
  refine mem_MLas_of_lower hp0.le hp1.le (fun n => 1 - ((n : ℝ) *
    (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
      (1 - p * (1 - p) ^ k0 p n) ^ (n - k0 p n - 1) +
    (n.choose (k0 p n + 1) : ℝ) ^ 3 * (1 - p) ^ (4 * (k0 p n + 1) ^ 2))) ?_ fun n => ?_
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  · have hsplit := prob_add_not (p := p)
      (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w)
    have hreal : prob p (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) ≤
        prob p (B1 (n := n) (k0 p n)) + prob p (B2 (n := n) (k0 p n + 1)) :=
      (prob_mono hp0.le hp1.le fun E h => realise_imp (k0 p n) E h).trans
        (prob_or_le hp0.le hp1.le _ _)
    have h1 := prob_B1_le (n := n) hp0 hp1 (k0 p n)
    have h2 := prob_B2_le (n := n) hp0 hp1 (k0 p n + 1)
    have heq : Pn p n phi = prob p (fun E : Config n =>
        ¬ ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) := by
      unfold Pn
      congr 1
      funext E
      simp [ValidOn, phi]
    rw [heq]
    linarith

end Modal.S237
