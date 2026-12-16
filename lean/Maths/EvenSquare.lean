import Mathlib.Tactic.Ring
import Mathlib.Tactic.Use

theorem even_square (n : ℤ) (h : ∃ k : ℤ, n = 2 * k) : ∃ m : ℤ, n ^ 2 = 2 * m := by
  rcases h with ⟨k, hk⟩
  use 2 * k ^ 2
  rw [hk]
  ring
