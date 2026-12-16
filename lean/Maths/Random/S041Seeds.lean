import Maths.Random.S041ForestLim

/-!
# S42 (Theorem 7.8) with seed points without loops: finding the seeds

The book's argument ("Finding the seeds"), with the parts `W_y` of the seed points without loops
as the blocks `V_i`:
* `pr_IW_le`: in a block `W` of `m` points, the number `I_W` of independent `k`-subsets has
  `Pr(I_W ≤ E I_W / 2) ≤ 4 (1/(1-x) + 1/((1-y) E I_W) - 1)` (the second moment of Lemma 33,
  `s055_pairs_le`, `s055_R_le`, read on `W` through an injection `Fin m → Fin n`);
* `s041_markov`: Markov's inequality for a count of events;
* the tuples `T` of seeds (`tuples`), one `k`-subset of `W_y` for each seed point `y` without a
  loop: `E #{T : independent} = ∏ E I_y`, and by Lemma 43 the expected number of independent
  tuples for which there is no partition is at most `δ ∏ E I_y`.
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {n : ℕ} {p : ℝ}

/-! ## Independent sets in a block -/

/-- The number of independent `k`-subsets of `W`. -/
noncomputable def IW (W : Finset (Fin n)) (k : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ S ∈ W.powersetCard k, if s055Ind S x then (1 : ℝ) else 0

/-- `I_W` read on `Fin |W|`. -/
lemma IW_eq (W : Finset (Fin n)) (k : ℕ) (x : Fin n × Fin n → Bool) :
    IW W k x = s055I (n := W.card) k (fun ij => x ((W.equivFin.symm ij.1).1,
      (W.equivFin.symm ij.2).1)) := by
  set m := W.card
  let ι : Fin m → Fin n := fun i => (W.equivFin.symm i).1
  have hinj : Function.Injective ι := fun i j h => W.equivFin.symm.injective (Subtype.ext h)
  have hW : W = (univ : Finset (Fin m)).map ⟨ι, hinj⟩ := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      exact ⟨W.equivFin ⟨v, hv⟩, by simp [ι]⟩
    · rintro ⟨i, rfl⟩
      exact (W.equivFin.symm i).2
  unfold IW s055I
  conv_lhs => rw [hW, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  simp only [s055Ind, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.forall_mem_map, Function.Embedding.coeFn_mk]
  rfl

theorem pr_IW_le (hp0 : 0 < p) (hp1 : p < 1) (W : Finset (Fin n)) (k : ℕ)
    (h2k : 2 * k < W.card) {L r : ℝ} (hkL : (k : ℝ) ≤ L)
    (hr : ∀ j : ℕ, 2 * (j : ℝ) ≤ L → ((1 - p) ^ j)⁻¹ ≤ r)
    (hx : (k : ℝ) ^ 2 * r / (W.card - 2 * k : ℕ) < 1)
    (hy : (k : ℝ) * W.card * (1 - p) ^ (2 * k) * r < 1) :
    pr p (fun x => IW W k x ≤ (W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2) ≤
      4 * (1 / (1 - (k : ℝ) ^ 2 * r / (W.card - 2 * k : ℕ)) +
        1 / ((1 - (k : ℝ) * W.card * (1 - p) ^ (2 * k) * r) *
          ((W.card.choose k : ℝ) * (1 - p) ^ (k ^ 2))) - 1) := by
  set m := W.card
  let E : Fin m × Fin m → Fin n × Fin n := fun ij =>
    ((W.equivFin.symm ij.1).1, (W.equivFin.symm ij.2).1)
  have hE : Function.Injective E := by
    intro a b h
    simp only [E, Prod.mk.injEq] at h
    exact Prod.ext (W.equivFin.symm.injective (Subtype.ext h.1))
      (W.equivFin.symm.injective (Subtype.ext h.2))
  have e1 : pr p (fun x => IW W k x ≤ (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2) =
      pr p (fun y : Fin m × Fin m → Bool => s055I k y ≤ (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2)
      := by
    rw [← pr_comp (p := p) hE (fun y : Fin m × Fin m → Bool =>
      s055I k y ≤ (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) / 2)]
    exact pr_congr fun x => by rw [IW_eq]
  rw [e1]
  have hkm : k ≤ m := by omega
  have hEI : ex p (s055I (n := m) k) = (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) := s055_ex_I k
  have hq0 : 0 < 1 - p := by linarith
  have hpos : 0 < (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
    have : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hkm
    positivity
  have hc := s055_pr_le_half hp0.le hp1.le (s055I (n := m) k) (by rw [hEI]; exact hpos)
  rw [hEI] at hc
  refine hc.trans ?_
  have hR := s055_R_le (q := 1 - p) hq0 (by linarith) m k h2k hkL hr hx hy
  rw [sub_sub_cancel] at hR
  have hpairs := s055_pairs_le (p := p) hp1 k hkm
  rw [← s055_ex_I2] at hpairs
  have h1 : ex p (fun x => s055I (n := m) k x ^ 2) /
      ((m.choose k : ℝ) * (1 - p) ^ (k ^ 2)) ^ 2 ≤ s055R p m k := by
    rw [div_le_iff₀ (by positivity)]
    calc ex p (fun x => s055I (n := m) k x ^ 2) ≤ (m.choose k : ℝ) * ((1 - p) ^ (k ^ 2)) ^ 2 *
          s055R p m k * m.choose k := hpairs
      _ = _ := by ring
  have : 4 * (ex p (fun x => s055I (n := m) k x ^ 2) /
      ((m.choose k : ℝ) * (1 - p) ^ (k ^ 2)) ^ 2 - 1) ≤ 4 * (s055R p m k - 1) := by linarith
  refine this.trans ?_
  linarith

/-! ## Markov's inequality for a count -/

theorem s041_markov {ι κ : Type*} [Fintype ι] [DecidableEq ι] (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset κ) (B : κ → (ι → Bool) → Prop) (A : (ι → Bool) → Prop) {c : ℝ} (hc : 0 < c) :
    pr p (fun x => A x ∧ c ≤ ((s.filter fun T => B T x).card : ℝ)) ≤
      (∑ T ∈ s, pr p (fun x => A x ∧ B T x)) / c := by
  rw [le_div_iff₀ hc]
  have hsum : ∑ T ∈ s, pr p (fun x => A x ∧ B T x) =
      ∑ x, wt p x * ((if A x then (1 : ℝ) else 0) * ((s.filter fun T => B T x).card : ℝ)) := by
    simp only [pr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hA : A x <;> by_cases hB : B T x <;> simp [hA, hB]
  rw [hsum, pr, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw := wt_nonneg hp hp1 x
  split_ifs with h1 h2
  · rw [one_mul]; exact mul_le_mul_of_nonneg_left h1.2 hw
  · exact absurd h1.1 h2
  all_goals (rw [zero_mul]; positivity)

end Modal.S041
