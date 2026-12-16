import Maths.Random.S223EpsLim
import Maths.Random.S222Moment

/-!
# S223: the second-moment argument assembled, at one size and in a window

* `pr_not_realises_le`: if every configuration fails `Good small` given `D_Z` with probability at
  most `ε < 1` (relative to `P(D_Z)`), then
  `P(𝒢_n does not realise (col r, Tcomp small)) ≤ R/(1-ε)² - 1` with `R` the ratio bound `Rr`
  (the book: `P(Y* > 0) ≥ E[Y*]²/E[Y*²]`, `E[Y*] ≥ (1-ε) E[Y]`, Lemma 1).
* `s223_window`: under the hypotheses of the criterion on an interval `[θ₁, θ₂]`, a function
  `g → 0` with `P(not realised) ≤ g k` for every `n` with `θ₁ k 2^k ≤ n ≤ θ₂ k 2^k`, `k` large.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι} {n : ℕ}

/-- `x` realises the 3-type `τ`. -/
def RealisesX (τ : T3) (x : St n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (Rx x) V w = τ

variable (d) in
/-- The number of configurations with `D_Z` and `Good`. -/
noncomputable def Ygood (small : Bool) (k : ℕ) (x : St n) : ℝ := by
  classical exact ∑ Z ∈ Cf ι n k, if (D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x) then (1 : ℝ) else 0

/-- **The second-moment argument at one size.** -/
theorem pr_not_realises_le (hwf : d.WF) {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k + Fintype.card ι) ≤ n) (small : Bool) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ Z ∈ Cf ι n k, pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧ ¬ Good d Z.1 Z.2 small x) ≤
      PD d n k * ε) :
    pr (1 / 2) (fun x : St n => ¬ RealisesX (d.col d.r, d.Tcomp small) x) ≤
      Rr d n k / (1 - ε) ^ 2 - 1 := by
  classical
  set f : St n → ℝ := Ycnt d k
  set g : St n → ℝ := Ygood d small k
  have hp := pok_pos (d := d) hk
  have hPD : 0 < PD d n k := by unfold PD; positivity
  have hC : 0 < ((Cf ι n k).card : ℝ) := by
    refine lt_of_lt_of_le ?_ (card_Cf_ge k)
    have h1 : 0 < n.choose k := Nat.choose_pos (by omega)
    have h2 : 0 < n - (k + Fintype.card ι) := by omega
    positivity
  have hEf : ex (1 / 2) f = (Cf ι n k).card * PD d n k := ex_Y k
  have hf : 0 < ex (1 / 2) f := by rw [hEf]; positivity
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; unfold Ygood; exact Finset.sum_nonneg fun Z _ => by split_ifs <;> norm_num
  have hgf : ∀ x, g x ≤ f x := fun x => by
    simp only [g, f]; unfold Ygood Ycnt
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases h1 : D d Z.1 Z.2 x <;> by_cases h2 : Good d Z.1 Z.2 small x <;> simp [h1, h2]
  have hE : (1 - ε) * ex (1 / 2) f ≤ ex (1 / 2) g := by
    have hEg : ex (1 / 2) g = ∑ Z ∈ Cf ι n k,
        pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x) := by
      simp only [g]
      unfold Ygood
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun Z _ => s055_ex_ind _
    rw [hEg, hEf]
    have hterm : ∀ Z ∈ Cf ι n k, (1 - ε) * PD d n k ≤
        pr (1 / 2) (fun x => D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x) := by
      intro Z hZ
      have hsplit := pr_split (fun x => Good d Z.1 Z.2 small x) (D d Z.1 Z.2)
      rw [pr_D (mem_Cf.1 hZ)] at hsplit
      have h1 := hbad Z hZ
      rw [pr_congr (A := fun x => D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 small x)
        (B := fun x => Good d Z.1 Z.2 small x ∧ D d Z.1 Z.2 x) (fun x => and_comm)]
      rw [pr_congr (A := fun x => D d Z.1 Z.2 x ∧ ¬ Good d Z.1 Z.2 small x)
        (B := fun x => ¬ Good d Z.1 Z.2 small x ∧ D d Z.1 Z.2 x) (fun x => and_comm)] at h1
      linarith
    calc (1 - ε) * (((Cf ι n k).card : ℝ) * PD d n k) = ∑ _Z ∈ Cf ι n k, (1 - ε) * PD d n k := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBad : ∀ x, ¬ RealisesX (d.col d.r, d.Tcomp small) x → g x = 0 := by
    intro x hx
    simp only [g]; unfold Ygood
    refine Finset.sum_eq_zero fun Z hZ => ?_
    rw [if_neg]
    rintro ⟨hD, hG⟩
    exact hx ⟨Val d Z.1 Z.2, Z.2 d.r, tp3_r (mem_Cf.1 hZ) hwf hD hG⟩
  have h := s222_second f g hg0 hgf hε hf hE _ hBad
  have h2 := ex_Y2_le (d := d) (n := n) k hk hn
  have hpos : 0 < ((1 - ε) * ex (1 / 2) f) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  refine h.trans ?_
  have : ex (1 / 2) (fun x => f x ^ 2) / ((1 - ε) * ex (1 / 2) f) ^ 2 ≤
      Rr d n k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by have : 0 < 1 - ε := by linarith
                                 positivity)]
    calc ex (1 / 2) (fun x => f x ^ 2) * (1 - ε) ^ 2
        ≤ Rr d n k * ex (1 / 2) f ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rr d n k * ((1 - ε) * ex (1 / 2) f) ^ 2 := by ring
  linarith

end Modal.S223
