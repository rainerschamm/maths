import Maths.Random.S129Lim
import Maths.Random.GenSM
import Maths.Random.S138First

/-!
# S158, part 1: sizes, cores and completions (definitions)

Class 16121695 (Theorem 158 of appendix A1, book Theorem A.35): absent arrows `y₂ → y₁`,
`y₂ → y₃`, `y₄ → y₃`, `y₄ → y₅`, `y₅ → y₅`. Clusters `V, B, T, C, S` of `y₁, …, y₅`.

**Sizes** (the book's, except `s`): `L = log₂ n`; `y` with `√2L/2 < n 2^{-y} ≤ √2 L`
(`s062c30639`), `k = y - 1`, `a = y + 1`, `c` with `L/2 < n 2^{-c} ≤ L` (`s059cw n L`),
`m = ⌈L⌉`, and `s = ⌈8L/5⌉` (the book: `⌈3L/2⌉`; `8/5` leaves room for the cruder bound
`C(s, y) ≥ e^{r(1 + ln((y+1)/r)) - 1 - ln √r}`, `r = s - y`).

**Cores** `(S, C, R)`: disjoint sets of sizes `k, c, s`; `O` the rest (`s158O`).

**Completions** of a core: `τ = (T, B, V)` with `T ⊆ R`, `|T| = y`, `B, V ⊆ O` disjoint,
`|B| = a`, `|V| = m` (`s158Comp`). The event `H⁻_τ` of Lemma 157 is `(s158σ C O T B V).Holds`,
a specification of the general framework (`Modal.GenSM.Spec`): support `T ∪ B ∪ V`, absent
arrows `B × T ∪ B × V`, and the requirements
* (h1) every point outside `C ∪ B` sends an arrow into `T`;
* (h2) every point outside `C` sends an arrow into `B`;
* (h3) every point of `O \ (B ∪ V)` receives an arrow from `B`;
* (h4) every point outside `B ∪ C` sends an arrow into `V`.
`K_τ` (`s158K`): every point of `C` sends an arrow into `B` and one into `V`.
`s158Q`: some completion has `H⁻_τ ∧ K_τ`.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

/-! ## Sizes -/

noncomputable def s158y (n : ℕ) : ℕ := s062c30639 n
noncomputable def s158k (n : ℕ) : ℕ := s158y n - 1
noncomputable def s158a (n : ℕ) : ℕ := s158y n + 1
noncomputable def s158c (n : ℕ) : ℕ := s059cw n (s059L n)
noncomputable def s158m (n : ℕ) : ℕ := s062j30639 n
noncomputable def s158s (n : ℕ) : ℕ := ⌈8 / 5 * s059L n⌉₊

variable {n : ℕ}

/-! ## Completions -/

/-- The outside of a core. -/
def s158O (S C R : Finset (Fin n)) : Finset (Fin n) := univ \ (S ∪ C ∪ R)

/-- The requirements of a completion. -/
def s158req (C O T B V : Finset (Fin n)) : Fin 4 → Req n :=
  ![⟨true, T, C ∪ B⟩, ⟨true, B, C⟩, ⟨false, B, univ \ (O \ (B ∪ V))⟩, ⟨true, V, B ∪ C⟩]

/-- The specification of the completion `(T, B, V)` of a core with class `C` and outside `O`. -/
def s158σ (C O T B V : Finset (Fin n)) : Spec n where
  U := T ∪ B ∪ V
  Pos := ∅
  Neg := B ×ˢ T ∪ B ×ˢ V
  R := 4
  req := s158req C O T B V

/-- `K_τ`: every point of `C` sends an arrow into `B` and one into `V`. -/
def s158K (C B V : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ C, s055Sees x u B ∧ s055Sees x u V

/-- The completions of the core `(S, C, R)` with sizes `y, a, m`. -/
def s158Comp (R O : Finset (Fin n)) (y a m : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  ((R.powersetCard y) ×ˢ (O.powersetCard a) ×ˢ (O.powersetCard m)).filter
    fun τ => Disjoint τ.2.1 τ.2.2

/-- `Q`: some completion `τ` has `H⁻_τ ∧ K_τ`. -/
def s158Q (S C R : Finset (Fin n)) (y a m : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ τ ∈ s158Comp R (s158O S C R) y a m,
    (s158σ C (s158O S C R) τ.1 τ.2.1 τ.2.2).Holds x ∧ s158K C τ.2.1 τ.2.2 x

end Modal.Random
