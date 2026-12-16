import Maths.Random.S073Rows

/-!
# S73, part 2: the second moment

`Y` is the number of configurations `ω = (S, D, v)` (`|S| = k`, `D ⊆ Sᶜ`, `|D| ∈ W`, `v ∈ D`)
with `Q_ω` (`s073Sum` is the sum over them). The second-moment reduction (`s073_reduction`):
if `Q_ω` and "not `Fail_ω`" give a partition, and `Pr(Q_ω ∧ Fail_ω) ≤ ε Pr(Q_ω)`, then
`Pr(no partition) ≤ E[Y²]/((1-ε)² E[Y]²) - 1`.

The bound for `E[Y²]` (`s073_second_moment`): for each `ω`,
`∑_{ω'} Pr(Q_ω ∧ Q_ω') ≤ Pr(Q_ω) (A E[Y] + B)`, by splitting the `ω'` by `i = |S ∩ S'|`:
* `i ≤ i₀` (range I): the pair bound `s073_pr_QQ_le`, summed with `ρ = 2^{i₀+2}`;
* `i > i₀` (ranges II and III): at most one class `D'` for each `S'` (`D' = Z(S') \ S'`), so the
  sum over `(D', v')` is at most the sum over `v' ∉ S'` of `Pr(Q_ω ∧ P(S', v') ∧ G(S', v'))`;
  regrouped by `T' = S' ∪ {v'}` and by `μ = |T' \ J|`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## The sum over configurations -/

/-- The sum over the configurations `(S, D, v)` with `|S| = k`, `D ⊆ Sᶜ`, `|D| ∈ W`, `v ∈ D`. -/
def s073Sum (W : Finset ℕ) (k : ℕ) (g : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) : ℝ :=
  ∑ d ∈ W, ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ D ∈ Sᶜ.powersetCard d, ∑ v ∈ D,
    g S D v

/-- A valid configuration. -/
def s073Valid (W : Finset ℕ) (k : ℕ) (S D : Finset (Fin n)) (v : Fin n) : Prop :=
  S.card = k ∧ Disjoint D S ∧ v ∈ D ∧ D.card ∈ W

section SumLemmas

variable {W : Finset ℕ} {k : ℕ}

lemma s073_valid_of {d : ℕ} {S D : Finset (Fin n)} {v : Fin n} (hd : d ∈ W)
    (hS : S ∈ (univ : Finset (Fin n)).powersetCard k) (hD : D ∈ Sᶜ.powersetCard d) (hv : v ∈ D) :
    s073Valid W k S D v := by
  rw [mem_powersetCard] at hS hD
  refine ⟨hS.2, ?_, hv, hD.2 ▸ hd⟩
  exact Finset.disjoint_left.2 fun u hu huS => (Finset.mem_compl.1 (hD.1 hu)) huS

lemma s073Sum_le {g h : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ}
    (hgh : ∀ S D v, s073Valid W k S D v → g S D v ≤ h S D v) :
    s073Sum W k g ≤ s073Sum W k h :=
  Finset.sum_le_sum fun _ hd => Finset.sum_le_sum fun _ hS => Finset.sum_le_sum fun _ hD =>
    Finset.sum_le_sum fun _ hv => hgh _ _ _ (s073_valid_of hd hS hD hv)

lemma s073Sum_nonneg {g : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ}
    (hg : ∀ S D v, s073Valid W k S D v → 0 ≤ g S D v) : 0 ≤ s073Sum W k g :=
  Finset.sum_nonneg fun _ hd => Finset.sum_nonneg fun _ hS => Finset.sum_nonneg fun _ hD =>
    Finset.sum_nonneg fun _ hv => hg _ _ _ (s073_valid_of hd hS hD hv)

lemma s073Sum_mul_left (c : ℝ) (g : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) :
    c * s073Sum W k g = s073Sum W k (fun S D v => c * g S D v) := by
  simp only [s073Sum, Finset.mul_sum]

lemma s073Sum_mul_right (c : ℝ) (g : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) :
    s073Sum W k g * c = s073Sum W k (fun S D v => g S D v * c) := by
  simp only [s073Sum, Finset.sum_mul]

lemma s073_ex_sum (f : Finset (Fin n) → Finset (Fin n) → Fin n → (Fin n × Fin n → Bool) → ℝ) :
    ex (1 / 2 : ℝ) (fun x => s073Sum W k (fun S D v => f S D v x)) =
      s073Sum W k (fun S D v => ex (1 / 2 : ℝ) (f S D v)) := by
  simp only [s073Sum]
  rw [s055_ex_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [s055_ex_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [s055_ex_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [s055_ex_sum]

/-- A sum of a function of `|D|` alone. -/
lemma s073Sum_card (h : ℕ → ℝ) (g : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ)
    (hg : ∀ S D v, s073Valid W k S D v → g S D v = h D.card) :
    s073Sum W k g = ∑ d ∈ W, (n.choose k : ℝ) * (((n - k).choose d : ℝ) * (d * h d)) := by
  unfold s073Sum
  refine Finset.sum_congr rfl fun d hd => ?_
  have e1 : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ D ∈ Sᶜ.powersetCard d, ∑ v ∈ D,
      g S D v = ((n - k).choose d : ℝ) * (d * h d) := by
    intro S hS
    have e2 : ∀ D ∈ Sᶜ.powersetCard d, ∑ v ∈ D, g S D v = d * h d := by
      intro D hD
      rw [Finset.sum_congr rfl fun v hv => hg S D v (s073_valid_of hd hS hD hv),
        Finset.sum_const, (mem_powersetCard.1 hD).2, nsmul_eq_mul]
    rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_powersetCard, Finset.card_compl,
      Fintype.card_fin, (mem_powersetCard.1 hS).2, nsmul_eq_mul]
  rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end SumLemmas

/-! ## The second-moment reduction -/

section Reduction

variable {W : Finset ℕ} {k : ℕ} {b ℓ : Bool}

open Classical in
/-- `E[Y]`. -/
noncomputable def s073EY (b ℓ : Bool) (W : Finset ℕ) (n k : ℕ) : ℝ :=
  s073Sum (n := n) W k (fun S D v => pr (1 / 2 : ℝ) (s073Q b ℓ S D v))

/-- `E[Y²]` as a double sum. -/
noncomputable def s073EY2 (b ℓ : Bool) (W : Finset ℕ) (n k : ℕ) : ℝ :=
  s073Sum (n := n) W k (fun S D v => s073Sum (n := n) W k (fun S' D' v' =>
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x)))

lemma s073_EY_eq (b ℓ : Bool) (W : Finset ℕ) (n k : ℕ) :
    s073EY b ℓ W n k = ∑ d ∈ W, (n.choose k : ℝ) * (((n - k).choose d : ℝ) *
      (d * s073pi n k (k + d))) := by
  unfold s073EY
  refine s073Sum_card _ _ fun S D v hv => ?_
  rw [s073_pr_Q hv.1 hv.2.1 hv.2.2.1, s073_card_R hv.1 hv.2.1]

open Classical in
/-- **The second-moment reduction.** -/
theorem s073_reduction (M : (Fin n × Fin n → Bool) → Prop)
    (hM : ∀ x S D v, s073Valid W k S D v → s073Q b ℓ S D v x → ¬ s073Fail S D v x → M x)
    {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid W k S D v →
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Fail S D v x) ≤
        ε * pr (1 / 2 : ℝ) (s073Q b ℓ S D v))
    (hpos : 0 < s073EY b ℓ W n k) :
    pr (1 / 2 : ℝ) (fun x => ¬ M x) ≤
      s073EY2 b ℓ W n k / ((1 - ε) ^ 2 * s073EY b ℓ W n k ^ 2) - 1 := by
  set EY := s073EY b ℓ W n k with hEYdef
  let Z : (Fin n × Fin n → Bool) → ℝ := fun x =>
    s073Sum (n := n) W k (fun S D v =>
      if (s073Q b ℓ S D v x ∧ ¬ s073Fail S D v x) then (1 : ℝ) else 0)
  let Y : (Fin n × Fin n → Bool) → ℝ := fun x =>
    s073Sum (n := n) W k (fun S D v => if s073Q b ℓ S D v x then (1 : ℝ) else 0)
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => s073Sum_nonneg fun S D v _ => by
    split_ifs <;> norm_num
  have hZY : ∀ x, Z x ≤ Y x := fun x => s073Sum_le fun S D v _ => by
    by_cases h1 : s073Q b ℓ S D v x <;> by_cases h2 : s073Fail S D v x <;> simp [h1, h2]
  have hEZ : ex (1 / 2 : ℝ) Z = s073Sum (n := n) W k (fun S D v =>
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ ¬ s073Fail S D v x)) := by
    simp only [Z]; rw [s073_ex_sum]
    simp only [s055_ex_ind]
  have hEZ' : (1 - ε) * EY ≤ ex (1 / 2 : ℝ) Z := by
    rw [hEZ, hEYdef, s073EY, s073Sum_mul_left]
    refine s073Sum_le fun S D v hv => ?_
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ))
      (fun x => s073Q b ℓ S D v x ∧ ¬ s073Fail S D v x)
      (fun x => s073Q b ℓ S D v x ∧ s073Fail S D v x)
    have h2 : pr (1 / 2 : ℝ) (fun x => (s073Q b ℓ S D v x ∧ ¬ s073Fail S D v x) ∧
        s073Q b ℓ S D v x ∧ s073Fail S D v x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2 : ℝ) (fun x => (s073Q b ℓ S D v x ∧ ¬ s073Fail S D v x) ∨
        s073Q b ℓ S D v x ∧ s073Fail S D v x) = pr (1 / 2 : ℝ) (s073Q b ℓ S D v) :=
      pr_congr fun x => by by_cases h : s073Fail S D v x <;> simp [h]
    have := hbad S D v hv
    linarith
  have hEY2 : ex (1 / 2 : ℝ) (fun x => Y x ^ 2) = s073EY2 b ℓ W n k := by
    have : ∀ x, Y x ^ 2 = s073Sum (n := n) W k (fun S D v => s073Sum (n := n) W k (fun S' D' v' =>
        if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ) else 0)) := by
      intro x
      simp only [Y, sq]
      rw [s073Sum_mul_right]
      congr 1; funext S D v
      rw [s073Sum_mul_left]
      congr 1; funext S' D' v'
      by_cases h1 : s073Q b ℓ S D v x <;> by_cases h2 : s073Q b ℓ S' D' v' x <;> simp [h1, h2]
    simp only [this]
    rw [s073_ex_sum]
    unfold s073EY2
    congr 1; funext S D v
    rw [s073_ex_sum]
    simp only [s055_ex_ind]
  have hW2 : ex (1 / 2 : ℝ) (fun x => Z x ^ 2) ≤ ex (1 / 2 : ℝ) (fun x => Y x ^ 2) :=
    s055_ex_mono (by norm_num) (by norm_num) fun x => pow_le_pow_left₀ (hZ0 x) (hZY x) 2
  have h1ε : 0 < 1 - ε := by linarith
  have hEZpos : 0 < ex (1 / 2 : ℝ) Z := lt_of_lt_of_le (mul_pos h1ε hpos) hEZ'
  have hmain := pr_eq_zero_le (by norm_num) (by norm_num) Z hEZpos
  have hsub : pr (1 / 2 : ℝ) (fun x => ¬ M x) ≤ pr (1 / 2 : ℝ) (fun x => Z x = 0) := by
    refine pr_mono (by norm_num) (by norm_num) fun x hx => ?_
    refine le_antisymm ?_ (hZ0 x)
    simp only [Z, s073Sum]
    refine le_of_eq (Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun S hS =>
      Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun v hv => ?_)
    split_ifs with h
    · exact absurd (hM x S D v (s073_valid_of hd hS hD hv) h.1 h.2) hx
    · rfl
  refine hsub.trans (hmain.trans ?_)
  rw [← hEY2]
  have hden : ((1 - ε) * EY) ^ 2 ≤ ex (1 / 2 : ℝ) Z ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEZ' 2
  have hnum0 : 0 ≤ ex (1 / 2 : ℝ) (fun x => Z x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have : ex (1 / 2 : ℝ) (fun x => Z x ^ 2) / ex (1 / 2 : ℝ) Z ^ 2 ≤
      ex (1 / 2 : ℝ) (fun x => Y x ^ 2) / ((1 - ε) ^ 2 * EY ^ 2) := by
    rw [← mul_pow]
    exact div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
  linarith

end Reduction

end Modal.Random
