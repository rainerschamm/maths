import Maths.Random.AlmostSure
import Mathlib.Data.Nat.Choose.Sum

/-!
# Kernels of the random frame: the exact first moment

Monograph Theorem 4.2 (S1), the combinatorial half. With `q = 1 - p`, a fixed set of `k` points is
independent with probability `q^{k²}`, and independently of that each of the other `n - k` points
sends an
arrow into it with probability `1 - q^k`. So

  `E Z_n = ∑_{k=1}^{n} C(n,k) q^{k²} (1 - q^k)^{n-k}`,

and `Pr(𝒢_n has a kernel) ≤ E Z_n` (union bound).
-/

namespace Modal.Random

open Finset

variable {p : ℝ}

open Classical in
/-- The probability that a fixed non-empty set `S` is a kernel. -/
lemma prob_isKernel {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    prob p (fun E : Config n => IsKernel (rel E) (S : Set (Fin n))) =
      (1 - p) ^ (S.card ^ 2) * (1 - (1 - p) ^ S.card) ^ (n - S.card) := by
  -- the kernel condition, row by row
  have hrows : (fun E : Config n => IsKernel (rel E) (S : Set (Fin n))) =
      fun E => ∀ u, (fun u (r : Fin n → Bool) =>
        if u ∈ S then (∀ v ∈ S, r v = false) else (∃ v ∈ S, r v = true)) u (E u) := by
    funext E
    apply propext
    simp only [IsKernel, rel, Finset.mem_coe]
    constructor
    · rintro ⟨-, hind, hsee⟩ u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        intro v hv
        simpa using hind u hu v hv
      · simp only [hu, ↓reduceIte]
        exact hsee u hu
    · intro h
      refine ⟨by simpa using hS, fun u hu v hv huv => ?_, fun u hu => ?_⟩
      · have := h u
        simp only [hu, ↓reduceIte] at this
        simp [this v hv] at huv
      · have := h u
        simpa [hu] using this
  rw [hrows]
  refine (prob_rows (p := p) (fun u (r : Fin n → Bool) =>
    if u ∈ S then (∀ v ∈ S, r v = false) else (∃ v ∈ S, r v = true))).trans ?_
  -- one row: no arrow into `S` has probability `q^{|S|}`
  have hnone : rowProb p (fun r : Fin n → Bool => ∀ v ∈ S, r v = false) = (1 - p) ^ S.card := by
    have : (fun r : Fin n → Bool => ∀ v ∈ S, r v = false) =
        fun r => ∀ v, (fun v (b : Bool) => v ∈ S → b = false) v (r v) := rfl
    rw [this]
    refine (rowProb_coords (p := p) (fun v (b : Bool) => v ∈ S → b = false)).trans ?_
    calc _ = ∏ v : Fin n, (if v ∈ S then 1 - p else 1) :=
          Finset.prod_congr rfl fun v _ => by by_cases hv : v ∈ S <;> simp [hv, af]
      _ = (1 - p) ^ S.card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- one row: an arrow into `S` has probability `1 - q^{|S|}`
  have hsome : rowProb p (fun r : Fin n → Bool => ∃ v ∈ S, r v = true) =
      1 - (1 - p) ^ S.card := by
    have hsum : rowProb p (fun r : Fin n → Bool => ∃ v ∈ S, r v = true) +
        rowProb p (fun r : Fin n → Bool => ∀ v ∈ S, r v = false) = 1 := by
      rw [← rowProb_true (p := p) (n := n)]
      unfold rowProb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : ∃ v ∈ S, r v = true
      · have h' : ¬ ∀ v ∈ S, r v = false := fun h'' => by
          obtain ⟨v, hv, hr⟩ := h
          simp [h'' v hv] at hr
        simp [h, h']
      · have h' : ∀ v ∈ S, r v = false := fun v hv => by
          by_contra hc
          exact h ⟨v, hv, by simpa using hc⟩
        split_ifs <;> simp_all
    rw [hnone] at hsum
    linarith
  have hrow : ∀ u, rowProb p (fun r : Fin n → Bool =>
      if u ∈ S then (∀ v ∈ S, r v = false) else (∃ v ∈ S, r v = true)) =
      if u ∈ S then (1 - p) ^ S.card else 1 - (1 - p) ^ S.card := by
    intro u
    by_cases hu : u ∈ S <;> simp [hu, hnone, hsome]
  rw [Finset.prod_congr rfl fun u _ => hrow u, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, ← pow_mul, sq]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ S)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
  omega

end Modal.Random
