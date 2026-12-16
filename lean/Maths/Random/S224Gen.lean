import Maths.Random.S224Thm

/-!
# S224: a decidable sufficient condition for genericity

`ω'(M) = m/4^s` with `m ≤ 4^s` a natural number (`wM_eq`), so for `θ = a/b` the equation
`δ(K, M) = 1`, i.e. `θ ω'(M) = |K|/q`, gives `a m q = |K| b 4^s` in `ℕ` (`generic_of_nat`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

variable (d) in
/-- The number of patterns `(π, i)` with `π ∈ M` that are not forbidden. -/
def nM (M : Finset (ι → Bool)) : ℕ :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter fun π => π.1 ∈ M ∧ d.forb π.1 π.2 = false).card

lemma wM_eq (M : Finset (ι → Bool)) : wM d M = nM d M / 4 ^ Fintype.card ι := by
  classical
  unfold wM w shareP nM
  rw [← Finset.sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := M) (fun π hπ => (mem_filter.1 hπ).2.1)]
  push_cast
  refine Finset.sum_congr rfl fun π hπ => ?_
  congr 1
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e, h⟩; exact ⟨⟨by rw [e]; exact hπ, h⟩, e⟩
  · rintro ⟨⟨-, h⟩, e⟩; exact ⟨e, h⟩

lemma nM_le (M : Finset (ι → Bool)) : nM d M ≤ 4 ^ Fintype.card ι := by
  unfold nM
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← mul_pow]
  norm_num

/-- **A decidable sufficient condition for genericity**, for `θ = a/b`. -/
theorem generic_of_nat {a b : ℕ} (hb : 0 < b)
    (h : ∀ j, j < (parts d).card + 1 → ∀ m, m < 4 ^ Fintype.card ι + 1 → 1 ≤ j →
      a * m * (parts d).card ≠ j * b * 4 ^ Fintype.card ι) :
    Generic d ((a : ℝ) / b) := by
  intro K M hK hKp _ heq
  have hq := parts_card_pos d
  have hj : 1 ≤ K.card := Finset.card_pos.2 hK
  have hjq : K.card ≤ (parts d).card := card_le_card hKp
  refine h K.card (by omega) (nM d M) (by have := nM_le (d := d) M; omega) hj ?_
  unfold del at heq
  rw [wM_eq] at heq
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h4 : (0 : ℝ) < 4 ^ Fintype.card ι := by positivity
  have e : (a : ℝ) / b * (nM d M / 4 ^ Fintype.card ι) = K.card / (parts d).card := by linarith
  field_simp at e
  have e2 : ((a * nM d M * (parts d).card : ℕ) : ℝ) = ((K.card * b * 4 ^ Fintype.card ι : ℕ) :
      ℝ) := by
    push_cast; linarith
  exact_mod_cast e2

end Modal.S224
