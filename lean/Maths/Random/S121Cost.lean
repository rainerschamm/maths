import Maths.Random.S121Cells
import Maths.Statements.S120

/-!
# S121, part 4: the cost of the close pairs of Theorem 121

Theorem 121 (book: Theorem A.66, appendix A1): configurations `(R, Q, S, T)` with the forbidden
pairs `Q → R`, `S → Q`, `R → S`, `T → S` (`s120P`), sizes `r, r, r - 1, t`. A second configuration
`ω'` is *close with rotation `k`* if `|C_k ∩ R'| ≥ ¾M` (`C_0, C_1, C_2 = R, Q, S`); its core set
`i` is then compared with `C_{i+k}` (`s121σ k`).

* `s121_ineq0`, `s121_ineq1`, `s121_ineq2`: for the rotations `k = 0, 1, 2`, the exact number of
  cost arrows, as a polynomial in the 15 cells `y a i = |ω̂ a ∩ C'_i|` (`a` one of `R, Q, S, T`
  or the outside), is at least `α_a A + α_u B` with `α_a = 2(r - 1) - ¾M`, `α_u = r - 2 - ¾M`,
  `A` the number of new points outside `ω` and `B` those in `ω`. This is the book's inequality
  `κ ≥ 2(r-1)ν - X - Y - E(r - ν_{2-k})` together with its (2), per new point: a point of kind a
  costs `2(r-1) - ¾M`, kinds b and e at least `r - 2 - ¾M`. Proved by `linarith` with the
  products of the book's argument (`ν₀ < M/4`, `ν_iν_j ≤ ½M(ν_i + ν_j)`, the same for the points
  of kind b, and `r ≥ ¾M`).
* `s121_cost`: hence `2^{-|K(ω') \ A(ω)|} ≤ ∏_{new z} (2^{-α_u} or 2^{-α_a})`, the hypothesis
  `hcost` of `s121_close_sum`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The forbidden core pairs `C'_{i+1} → C'_i` of the cycle. -/
def s121Pc : Fin 3 → Fin 3 × Fin 3 := ![(1, 0), (2, 1), (0, 2)]

/-- The allowed pairs `(a, b)` of cells: not a forbidden pair of `ω`. -/
def s121tab : Fin 5 → Fin 5 → Bool := fun a b =>
  !((a == 1 && b == 0) || (a == 2 && b == 1) || (a == 0 && b == 2) || (a == 3 && b == 2))

/-- The rotation `i ↦ i + k`. -/
def s121σ (k : Fin 3) : Fin 3 → Fin 4 := fun i => ⟨(i.val + k.val) % 3, by omega⟩

lemma s121_tab_iff : ∀ a b, s121tab a b = true ↔
    ¬ ∃ e, (s120P e).1.castSucc = a ∧ (s120P e).2.castSucc = b := by decide

lemma s121_Pc_inj : Function.Injective s121Pc := by decide

set_option maxHeartbeats 4000000 in
/-- The cost inequality for the rotation `k = 0`. -/
theorem s121_ineq0 (y : Fin 5 → Fin 3 → ℝ) (r M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (hc0 : ∑ a, y a 0 = r) (hc1 : ∑ a, y a 1 = r) (hc2 : ∑ a, y a 2 = r - 1)
    (hcl : 3 * M ≤ 4 * y 0 0) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r) :
    (2 * (r - 1) - 3 / 4 * M) * ∑ i, y 4 i +
      (r - 2 - 3 / 4 * M) * ∑ i, ∑ a : Fin 4, (if a = s121σ 0 i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s121tab a b then y a (s121Pc e).1 * y b (s121Pc e).2 else 0) := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four] at hc0 hc1 hc2 ⊢
  simp (config := {decide := true}) only [s121Pc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true,
    ite_false, Fin.isValue]
  simp only [show (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 from rfl,
    show (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 from rfl]
  have g := h0
  have g00 := g 0 0
  have g01 := g 0 1
  have g02 := g 0 2
  have g10 := g 1 0
  have g11 := g 1 1
  have g12 := g 1 2
  have g20 := g 2 0
  have g21 := g 2 1
  have g22 := g 2 2
  have g30 := g 3 0
  have g31 := g 3 1
  have g32 := g 3 2
  have g40 := g 4 0
  have g41 := g 4 1
  have g42 := g 4 2
  have ho0 : 0 ≤ (r - (y 1 0 + y 2 0 + y 3 0 + y 4 0)) := by linarith [h0 0 0]
  have ho1 : 0 ≤ (r - (y 0 1 + y 2 1 + y 3 1 + y 4 1)) := by linarith [h0 1 1]
  have ho2 : 0 ≤ (r - 1 - (y 0 2 + y 1 2 + y 3 2 + y 4 2)) := by linarith [h0 2 2]
  have hn0 : 0 ≤ (y 1 0 + y 2 0 + y 3 0 + y 4 0) := by linarith
  have hn1 : 0 ≤ (y 0 1 + y 2 1 + y 3 1 + y 4 1) := by linarith
  have hn2 : 0 ≤ (y 0 2 + y 1 2 + y 3 2 + y 4 2) := by linarith
  have q0 : 4 * (y 1 0 + y 2 0 + y 3 0 + y 4 0) ≤ M := by linarith
  have q1 : (y 0 1 + y 2 1 + y 3 1 + y 4 1) ≤ M := by linarith
  have q2 : (y 0 2 + y 1 2 + y 3 2 + y 4 2) ≤ M := by linarith
  rw [show y 0 0 = (r - (y 1 0 + y 2 0 + y 3 0 + y 4 0)) by linarith, show y 1 1 = (r - (y 0 1
      + y 2 1 + y 3 1 + y 4 1)) by linarith,
    show y 2 2 = (r - 1 - (y 0 2 + y 1 2 + y 3 2 + y 4 2)) by linarith]
  clear hc0 hc1 hc2 hcl g
  have p1 := mul_nonneg (show 0 ≤ M / 4 - (y 1 0 + y 2 0 + y 3 0 + y 4 0) by linarith) hn1
  have p2 := mul_nonneg (show 0 ≤ M / 4 - (y 1 0 + y 2 0 + y 3 0 + y 4 0) by linarith) hn2
  have p3 := mul_nonneg (show 0 ≤ M - (y 0 1 + y 2 1 + y 3 1 + y 4 1) by linarith) hn2
  have p4 := mul_nonneg (show 0 ≤ M - (y 0 2 + y 1 2 + y 3 2 + y 4 2) by linarith) hn1
  have p5 := mul_nonneg (show 0 ≤ r - 3 / 4 * M by linarith)
    (show 0 ≤ y 1 0 + y 2 0 + y 3 0 + y 0 1 + y 2 1 + y 3 1 + y 0 2 + y 1 2 + y 3 2 by linarith)
  have b1 := mul_nonneg (show 0 ≤ M / 4 - (y 1 0 + y 2 0) by linarith) (show 0 ≤ (y 0 1 + y 2 1
      + y 3 1) by linarith)
  have b2 := mul_nonneg (show 0 ≤ M / 4 - (y 1 0 + y 2 0) by linarith) (show 0 ≤ (y 0 2 + y 1 2
      + y 3 2) by linarith)
  have b3 := mul_nonneg (show 0 ≤ M - (y 0 1 + y 2 1 + y 3 1) by linarith) (show 0 ≤ (y 0 2
      + y 1 2 + y 3 2) by linarith)
  have b4 := mul_nonneg (show 0 ≤ M - (y 0 2 + y 1 2 + y 3 2) by linarith) (show 0 ≤ (y 0 1
      + y 2 1 + y 3 1) by linarith)
  have hM0 : 0 ≤ M := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr34 : 0 ≤ r - 3 / 4 * M := by linarith
  have hMr : 0 ≤ M - r := by linarith
  linarith [mul_nonneg g01 g10, mul_nonneg g01 g20, mul_nonneg g01 g30, mul_nonneg g21 g10,
      mul_nonneg g21 g20, mul_nonneg g21 g30, mul_nonneg g31 g10, mul_nonneg g31 g20,
      mul_nonneg g31 g30, mul_nonneg g02 g01, mul_nonneg g02 g21, mul_nonneg g02 g31,
      mul_nonneg g12 g01, mul_nonneg g12 g21, mul_nonneg g12 g31, mul_nonneg g32 g01,
      mul_nonneg g32 g21, mul_nonneg g32 g31, mul_nonneg g10 g02, mul_nonneg g10 g12,
      mul_nonneg g10 g32, mul_nonneg g20 g02, mul_nonneg g20 g12, mul_nonneg g20 g32,
      mul_nonneg g30 g02, mul_nonneg g30 g12, mul_nonneg g30 g32, mul_nonneg g30 ho2,
      mul_nonneg g30 hn2, mul_nonneg hM0 g10, mul_nonneg hr0 g10, mul_nonneg hr34 g10,
      mul_nonneg hMr g10, mul_nonneg hM0 g20, mul_nonneg hr0 g20, mul_nonneg hr34 g20,
      mul_nonneg hMr g20, mul_nonneg hM0 g30, mul_nonneg hr0 g30, mul_nonneg hr34 g30,
      mul_nonneg hMr g30, mul_nonneg hM0 g40, mul_nonneg hr0 g40, mul_nonneg hr34 g40,
      mul_nonneg hMr g40, mul_nonneg hM0 g01, mul_nonneg hr0 g01, mul_nonneg hr34 g01,
      mul_nonneg hMr g01, mul_nonneg hM0 g21, mul_nonneg hr0 g21, mul_nonneg hr34 g21,
      mul_nonneg hMr g21, mul_nonneg hM0 g31, mul_nonneg hr0 g31, mul_nonneg hr34 g31,
      mul_nonneg hMr g31, mul_nonneg hM0 g41, mul_nonneg hr0 g41, mul_nonneg hr34 g41,
      mul_nonneg hMr g41, mul_nonneg hM0 g02, mul_nonneg hr0 g02, mul_nonneg hr34 g02,
      mul_nonneg hMr g02, mul_nonneg hM0 g12, mul_nonneg hr0 g12, mul_nonneg hr34 g12,
      mul_nonneg hMr g12, mul_nonneg hM0 g32, mul_nonneg hr0 g32, mul_nonneg hr34 g32,
      mul_nonneg hMr g32, mul_nonneg hM0 g42, mul_nonneg hr0 g42, mul_nonneg hr34 g42,
      mul_nonneg hMr g42]

set_option maxHeartbeats 4000000 in
/-- The cost inequality for the rotation `k = 1`. -/
theorem s121_ineq1 (y : Fin 5 → Fin 3 → ℝ) (r M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (hc0 : ∑ a, y a 0 = r) (hc1 : ∑ a, y a 1 = r) (hc2 : ∑ a, y a 2 = r - 1)
    (hcl : 3 * M ≤ 4 * y 1 0) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r) :
    (2 * (r - 1) - 3 / 4 * M) * ∑ i, y 4 i +
      (r - 2 - 3 / 4 * M) * ∑ i, ∑ a : Fin 4, (if a = s121σ 1 i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s121tab a b then y a (s121Pc e).1 * y b (s121Pc e).2 else 0) := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four] at hc0 hc1 hc2 ⊢
  simp (config := {decide := true}) only [s121Pc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true,
    ite_false, Fin.isValue]
  simp only [show (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 from rfl,
    show (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 from rfl]
  have g := h0
  have g00 := g 0 0
  have g01 := g 0 1
  have g02 := g 0 2
  have g10 := g 1 0
  have g11 := g 1 1
  have g12 := g 1 2
  have g20 := g 2 0
  have g21 := g 2 1
  have g22 := g 2 2
  have g30 := g 3 0
  have g31 := g 3 1
  have g32 := g 3 2
  have g40 := g 4 0
  have g41 := g 4 1
  have g42 := g 4 2
  have ho0 : 0 ≤ (r - (y 0 0 + y 2 0 + y 3 0 + y 4 0)) := by linarith [h0 1 0]
  have ho1 : 0 ≤ (r - (y 0 1 + y 1 1 + y 3 1 + y 4 1)) := by linarith [h0 2 1]
  have ho2 : 0 ≤ (r - 1 - (y 1 2 + y 2 2 + y 3 2 + y 4 2)) := by linarith [h0 0 2]
  have hn0 : 0 ≤ (y 0 0 + y 2 0 + y 3 0 + y 4 0) := by linarith
  have hn1 : 0 ≤ (y 0 1 + y 1 1 + y 3 1 + y 4 1) := by linarith
  have hn2 : 0 ≤ (y 1 2 + y 2 2 + y 3 2 + y 4 2) := by linarith
  have q0 : 4 * (y 0 0 + y 2 0 + y 3 0 + y 4 0) ≤ M := by linarith
  have q1 : (y 0 1 + y 1 1 + y 3 1 + y 4 1) ≤ M := by linarith
  have q2 : (y 1 2 + y 2 2 + y 3 2 + y 4 2) ≤ M := by linarith
  rw [show y 1 0 = (r - (y 0 0 + y 2 0 + y 3 0 + y 4 0)) by linarith, show y 2 1 = (r - (y 0 1
      + y 1 1 + y 3 1 + y 4 1)) by linarith,
    show y 0 2 = (r - 1 - (y 1 2 + y 2 2 + y 3 2 + y 4 2)) by linarith]
  clear hc0 hc1 hc2 hcl g
  have p1 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 2 0 + y 3 0 + y 4 0) by linarith) hn1
  have p2 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 2 0 + y 3 0 + y 4 0) by linarith) hn2
  have p3 := mul_nonneg (show 0 ≤ M - (y 0 1 + y 1 1 + y 3 1 + y 4 1) by linarith) hn2
  have p4 := mul_nonneg (show 0 ≤ M - (y 1 2 + y 2 2 + y 3 2 + y 4 2) by linarith) hn1
  have p5 := mul_nonneg (show 0 ≤ r - 3 / 4 * M by linarith)
    (show 0 ≤ y 0 0 + y 2 0 + y 3 0 + y 0 1 + y 1 1 + y 3 1 + y 1 2 + y 2 2 + y 3 2 by linarith)
  have p6 := mul_nonneg (show 0 ≤ M - (y 0 1 + y 1 1 + y 3 1 + y 4 1) by linarith)
    (show 0 ≤ (y 1 2 + y 2 2 + y 4 2) by linarith)
  have p7 := mul_nonneg (show 0 ≤ M - (y 1 2 + y 2 2 + y 4 2) by linarith) hn1
  have b1 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 2 0 + y 3 0) by linarith) (show 0 ≤ (y 0 1
      + y 1 1 + y 3 1) by linarith)
  have b2 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 2 0 + y 3 0) by linarith) (show 0 ≤ (y 1 2
      + y 2 2) by linarith)
  have b3 := mul_nonneg (show 0 ≤ M - (y 0 1 + y 1 1 + y 3 1) by linarith) (show 0 ≤ (y 1 2
      + y 2 2) by linarith)
  have b4 := mul_nonneg (show 0 ≤ M - (y 1 2 + y 2 2) by linarith) (show 0 ≤ (y 0 1 + y 1 1
      + y 3 1) by linarith)
  have hM0 : 0 ≤ M := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr34 : 0 ≤ r - 3 / 4 * M := by linarith
  have hMr : 0 ≤ M - r := by linarith
  linarith [mul_nonneg g01 g00, mul_nonneg g01 g20, mul_nonneg g01 g30, mul_nonneg g11 g00,
      mul_nonneg g11 g20, mul_nonneg g11 g30, mul_nonneg g31 g00, mul_nonneg g31 g20,
      mul_nonneg g31 g30, mul_nonneg g12 g01, mul_nonneg g12 g11, mul_nonneg g12 g31,
      mul_nonneg g22 g01, mul_nonneg g22 g11, mul_nonneg g22 g31, mul_nonneg g32 g01,
      mul_nonneg g32 g11, mul_nonneg g32 g31, mul_nonneg g00 g12, mul_nonneg g00 g22,
      mul_nonneg g00 g32, mul_nonneg g20 g12, mul_nonneg g20 g22, mul_nonneg g20 g32,
      mul_nonneg g30 g12, mul_nonneg g30 g22, mul_nonneg g30 g32, mul_nonneg g32 ho1,
      mul_nonneg g32 hn1, mul_nonneg hM0 g00, mul_nonneg hr0 g00, mul_nonneg hr34 g00,
      mul_nonneg hMr g00, mul_nonneg hM0 g20, mul_nonneg hr0 g20, mul_nonneg hr34 g20,
      mul_nonneg hMr g20, mul_nonneg hM0 g30, mul_nonneg hr0 g30, mul_nonneg hr34 g30,
      mul_nonneg hMr g30, mul_nonneg hM0 g40, mul_nonneg hr0 g40, mul_nonneg hr34 g40,
      mul_nonneg hMr g40, mul_nonneg hM0 g01, mul_nonneg hr0 g01, mul_nonneg hr34 g01,
      mul_nonneg hMr g01, mul_nonneg hM0 g11, mul_nonneg hr0 g11, mul_nonneg hr34 g11,
      mul_nonneg hMr g11, mul_nonneg hM0 g31, mul_nonneg hr0 g31, mul_nonneg hr34 g31,
      mul_nonneg hMr g31, mul_nonneg hM0 g41, mul_nonneg hr0 g41, mul_nonneg hr34 g41,
      mul_nonneg hMr g41, mul_nonneg hM0 g12, mul_nonneg hr0 g12, mul_nonneg hr34 g12,
      mul_nonneg hMr g12, mul_nonneg hM0 g22, mul_nonneg hr0 g22, mul_nonneg hr34 g22,
      mul_nonneg hMr g22, mul_nonneg hM0 g32, mul_nonneg hr0 g32, mul_nonneg hr34 g32,
      mul_nonneg hMr g32, mul_nonneg hM0 g42, mul_nonneg hr0 g42, mul_nonneg hr34 g42,
      mul_nonneg hMr g42]

set_option maxHeartbeats 4000000 in
/-- The cost inequality for the rotation `k = 2`. -/
theorem s121_ineq2 (y : Fin 5 → Fin 3 → ℝ) (r M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (hc0 : ∑ a, y a 0 = r) (hc1 : ∑ a, y a 1 = r) (hc2 : ∑ a, y a 2 = r - 1)
    (hcl : 3 * M ≤ 4 * y 2 0) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r) :
    (2 * (r - 1) - 3 / 4 * M) * ∑ i, y 4 i +
      (r - 2 - 3 / 4 * M) * ∑ i, ∑ a : Fin 4, (if a = s121σ 2 i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s121tab a b then y a (s121Pc e).1 * y b (s121Pc e).2 else 0) := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_four] at hc0 hc1 hc2 ⊢
  simp (config := {decide := true}) only [s121Pc, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true,
    ite_false, Fin.isValue]
  simp only [show (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 from rfl,
    show (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 from rfl]
  have g := h0
  have g00 := g 0 0
  have g01 := g 0 1
  have g02 := g 0 2
  have g10 := g 1 0
  have g11 := g 1 1
  have g12 := g 1 2
  have g20 := g 2 0
  have g21 := g 2 1
  have g22 := g 2 2
  have g30 := g 3 0
  have g31 := g 3 1
  have g32 := g 3 2
  have g40 := g 4 0
  have g41 := g 4 1
  have g42 := g 4 2
  have ho0 : 0 ≤ (r - (y 0 0 + y 1 0 + y 3 0 + y 4 0)) := by linarith [h0 2 0]
  have ho1 : 0 ≤ (r - (y 1 1 + y 2 1 + y 3 1 + y 4 1)) := by linarith [h0 0 1]
  have ho2 : 0 ≤ (r - 1 - (y 0 2 + y 2 2 + y 3 2 + y 4 2)) := by linarith [h0 1 2]
  have hn0 : 0 ≤ (y 0 0 + y 1 0 + y 3 0 + y 4 0) := by linarith
  have hn1 : 0 ≤ (y 1 1 + y 2 1 + y 3 1 + y 4 1) := by linarith
  have hn2 : 0 ≤ (y 0 2 + y 2 2 + y 3 2 + y 4 2) := by linarith
  have q0 : 4 * (y 0 0 + y 1 0 + y 3 0 + y 4 0) ≤ M := by linarith
  have q1 : (y 1 1 + y 2 1 + y 3 1 + y 4 1) ≤ M := by linarith
  have q2 : (y 0 2 + y 2 2 + y 3 2 + y 4 2) ≤ M := by linarith
  rw [show y 2 0 = (r - (y 0 0 + y 1 0 + y 3 0 + y 4 0)) by linarith, show y 0 1 = (r - (y 1 1
      + y 2 1 + y 3 1 + y 4 1)) by linarith,
    show y 1 2 = (r - 1 - (y 0 2 + y 2 2 + y 3 2 + y 4 2)) by linarith]
  clear hc0 hc1 hc2 hcl g
  have p1 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 1 0 + y 3 0 + y 4 0) by linarith) hn1
  have p2 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 1 0 + y 3 0 + y 4 0) by linarith) hn2
  have p3 := mul_nonneg (show 0 ≤ M - (y 1 1 + y 2 1 + y 3 1 + y 4 1) by linarith) hn2
  have p4 := mul_nonneg (show 0 ≤ M - (y 0 2 + y 2 2 + y 3 2 + y 4 2) by linarith) hn1
  have p5 := mul_nonneg (show 0 ≤ r - 3 / 4 * M by linarith)
    (show 0 ≤ y 0 0 + y 1 0 + y 3 0 + y 1 1 + y 2 1 + y 3 1 + y 0 2 + y 2 2 + y 3 2 by linarith)
  have p6 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 1 0 + y 3 0 + y 4 0) by linarith)
    (show 0 ≤ (y 1 1 + y 2 1 + y 4 1) by linarith)
  have p7 := mul_nonneg (show 0 ≤ M - (y 1 1 + y 2 1 + y 4 1) by linarith) hn2
  have p8 := mul_nonneg (show 0 ≤ M - (y 0 2 + y 2 2 + y 3 2 + y 4 2) by linarith)
    (show 0 ≤ (y 1 1 + y 2 1 + y 4 1) by linarith)
  have b1 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 1 0 + y 3 0) by linarith) (show 0 ≤ (y 1 1
      + y 2 1) by linarith)
  have b2 := mul_nonneg (show 0 ≤ M / 4 - (y 0 0 + y 1 0 + y 3 0) by linarith) (show 0 ≤ (y 0 2
      + y 2 2 + y 3 2) by linarith)
  have b3 := mul_nonneg (show 0 ≤ M - (y 1 1 + y 2 1) by linarith) (show 0 ≤ (y 0 2 + y 2 2
      + y 3 2) by linarith)
  have b4 := mul_nonneg (show 0 ≤ M - (y 0 2 + y 2 2 + y 3 2) by linarith) (show 0 ≤ (y 1 1
      + y 2 1) by linarith)
  have hM0 : 0 ≤ M := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr34 : 0 ≤ r - 3 / 4 * M := by linarith
  have hMr : 0 ≤ M - r := by linarith
  linarith [mul_nonneg g11 g00, mul_nonneg g11 g10, mul_nonneg g11 g30, mul_nonneg g21 g00,
      mul_nonneg g21 g10, mul_nonneg g21 g30, mul_nonneg g31 g00, mul_nonneg g31 g10,
      mul_nonneg g31 g30, mul_nonneg g02 g11, mul_nonneg g02 g21, mul_nonneg g02 g31,
      mul_nonneg g22 g11, mul_nonneg g22 g21, mul_nonneg g22 g31, mul_nonneg g32 g11,
      mul_nonneg g32 g21, mul_nonneg g32 g31, mul_nonneg g00 g02, mul_nonneg g00 g22,
      mul_nonneg g00 g32, mul_nonneg g10 g02, mul_nonneg g10 g22, mul_nonneg g10 g32,
      mul_nonneg g30 g02, mul_nonneg g30 g22, mul_nonneg g30 g32, mul_nonneg g31 ho0,
      mul_nonneg g31 hn0, mul_nonneg hM0 g00, mul_nonneg hr0 g00, mul_nonneg hr34 g00,
      mul_nonneg hMr g00, mul_nonneg hM0 g10, mul_nonneg hr0 g10, mul_nonneg hr34 g10,
      mul_nonneg hMr g10, mul_nonneg hM0 g30, mul_nonneg hr0 g30, mul_nonneg hr34 g30,
      mul_nonneg hMr g30, mul_nonneg hM0 g40, mul_nonneg hr0 g40, mul_nonneg hr34 g40,
      mul_nonneg hMr g40, mul_nonneg hM0 g11, mul_nonneg hr0 g11, mul_nonneg hr34 g11,
      mul_nonneg hMr g11, mul_nonneg hM0 g21, mul_nonneg hr0 g21, mul_nonneg hr34 g21,
      mul_nonneg hMr g21, mul_nonneg hM0 g31, mul_nonneg hr0 g31, mul_nonneg hr34 g31,
      mul_nonneg hMr g31, mul_nonneg hM0 g41, mul_nonneg hr0 g41, mul_nonneg hr34 g41,
      mul_nonneg hMr g41, mul_nonneg hM0 g02, mul_nonneg hr0 g02, mul_nonneg hr34 g02,
      mul_nonneg hMr g02, mul_nonneg hM0 g22, mul_nonneg hr0 g22, mul_nonneg hr34 g22,
      mul_nonneg hMr g22, mul_nonneg hM0 g32, mul_nonneg hr0 g32, mul_nonneg hr34 g32,
      mul_nonneg hMr g32, mul_nonneg hM0 g42, mul_nonneg hr0 g42, mul_nonneg hr34 g42,
      mul_nonneg hMr g42]

/-- The three rotations. -/
lemma s121_ineq (k : Fin 3) (y : Fin 5 → Fin 3 → ℝ) (r M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (hc0 : ∑ a, y a 0 = r) (hc1 : ∑ a, y a 1 = r) (hc2 : ∑ a, y a 2 = r - 1)
    (hcl : 3 * M ≤ 4 * y (s121σ k 0).castSucc 0) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r) :
    (2 * (r - 1) - 3 / 4 * M) * ∑ i, y 4 i +
      (r - 2 - 3 / 4 * M) * ∑ i, ∑ a : Fin 4, (if a = s121σ k i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s121tab a b then y a (s121Pc e).1 * y b (s121Pc e).2 else 0) := by
  fin_cases k
  · exact s121_ineq0 y r M h0 hc0 hc1 hc2 hcl hrM hr
  · exact s121_ineq1 y r M h0 hc0 hc1 hc2 hcl hrM hr
  · exact s121_ineq2 y r M h0 hc0 hc1 hc2 hcl hrM hr

/-- **The cost of a close pair** (rotation `k`): the hypothesis `hcost` of `s121_close_sum`. -/
theorem s121_cost (k : Fin 3) {r t M : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![r, r, r - 1, t]) (hω' : ω' ∈ s062Cfg n ![r, r, r - 1, t])
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r)
    (hcl : 3 * M ≤ 4 * (ω (s121σ k 0) ∩ ω' 0).card) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb s121Pc (s121core ω') \ s120Forb s120P ω).card ≤
      s121Wt ω (s121σ k) (s121core ω') ((1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M))
        ((1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have hc' := (s062_mem_cfg.1 hω').1
  set c := s121core ω' with hcdef
  have hdc : ∀ i j : Fin 3, i ≠ j → Disjoint (c i) (c j) := fun i j h =>
    hd' _ _ (fun h' => h (Fin.castSucc_injective _ h'))
  set y : Fin 5 → Fin 3 → ℝ := fun a i => (s121y ω c a i : ℝ) with hy
  have hcard := s121_card_cost s120P s121Pc s121_Pc_inj hd hdc s121tab s121_tab_iff
  have hcol : ∀ i, ∑ a, y a i = (c i).card := fun i => s121_col_sum hd c i
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hc0 : ∑ a, y a 0 = r := by rw [hcol]; simp [c, s121core, hc' 0]
  have hc1 : ∑ a, y a 1 = r := by rw [hcol]; simp [c, s121core, hc' 1]
  have hc2 : ∑ a, y a 2 = r - 1 := by
    rw [hcol]; simp only [c, s121core]
    rw [show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, hc' 2]
    simp [Nat.cast_sub hr1]
  have hcl' : 3 * (M : ℝ) ≤ 4 * y (s121σ k 0).castSucc 0 := by
    simp only [y, s121y, s121_hat_cs]
    exact_mod_cast hcl
  have hineq := s121_ineq k y r M (fun a i => by positivity) hc0 hc1 hc2 hcl'
    (by exact_mod_cast hrM) (by exact_mod_cast hr)
  -- the number of new points in `ω`
  have hin : ∀ i, ∑ a : Fin 4, (if a = s121σ k i then 0 else y a.castSucc i) =
      (((s121New ω (s121σ k) c i).filter (fun z => z ∈ s062U ω)).card : ℝ) :=
    fun i => (s121_new_in hd (s121σ k) c i).symm
  simp_rw [hin] at hineq
  rw [← hcard] at hineq
  -- exponents
  set aa : ℝ := 2 * ((r : ℝ) - 1) - 3 / 4 * M
  set au : ℝ := (r : ℝ) - 2 - 3 / 4 * M
  set A : Fin 3 → ℕ := fun i => s121y ω c 4 i
  set B : Fin 3 → ℕ := fun i => ((s121New ω (s121σ k) c i).filter (fun z => z ∈ s062U ω)).card
  have hy4 : ∀ i, y 4 i = (A i : ℝ) := fun i => rfl
  simp_rw [hy4] at hineq
  rw [s121_Wt_eq]
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hprod : ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i) =
      (1 / 2 : ℝ) ^ (aa * ∑ i, (A i : ℝ) + au * ∑ i, (B i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.rpow_sum_of_pos h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_add h2, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_mul_natCast h2.le]
    ring
  change (1 - 1 / 2 : ℝ) ^ _ ≤ ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i)
  rw [hprod, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge h2 (by norm_num) hineq

end Modal.Random
