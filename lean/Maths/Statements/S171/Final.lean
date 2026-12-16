import Maths.Statements.S171.Main
import Maths.Statements.S171.Absent
import Maths.Statements.S171.Paths

/-!
# S171 (monograph Theorem 11.3): Goranko's Conjecture 4.8 holds

For every fixed `0 < p < 1`, `ML^as` is not finitely axiomatisable over `ML^r`: there is no finite
set
`Ψ` of formulae (over the variables `ℕ`) such that `ML^as` is the least normal modal logic
containing
`ML^r ∪ Ψ`. Assembled from `S171_of` (the logic), `Pk_present` (the note's Theorem "paths") and
`S173`
(the frames `Z_k` are absent).
-/

namespace Modal

/-- **S171: Conjecture 4.8 of Goranko (2020).** -/
theorem conjecture_4_8 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ Ψ : Finset (Formula ℕ), ∀ φ, φ ∈ Random.MLas p ℕ ↔ Derives (MLr ℕ ∪ ↑Ψ) φ :=
  S171_of hp0 hp1.le (fun k hk => Pk_present hp0 hp1 k (by omega))
    (fun k hk => S173 hp0 hp1 (by omega))

/-- **S171**, first part: if `φ ∈ ML^as` has `r` variables and depth at most `d ≥ 1`, then `Z_k ⊨ φ`
for every `k > d·2^r`. -/
theorem S171 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r d k : ℕ} (φ : Formula (Fin r))
    (hφ : φ ∈ Random.MLas p (Fin r)) (hd : 1 ≤ d) (hdep : φ.depth ≤ d) (hk : d * 2 ^ r < k) :
    ValidOn (Zk k) φ :=
  S171_valid hp0.le hp1.le (fun k hk => Pk_present hp0 hp1 k (by omega)) φ hφ hd hdep hk

end Modal
