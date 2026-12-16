import Maths.Random.Model
import Maths.Modal.Characteristic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Almost sure validity

Monograph §2.3 and Proposition 3.3(a).

* `Pn p n φ`: the probability that `φ` is valid on `𝒢_n`.
* `MLas p`: the formulae with `Pn p n φ → 1` (almost surely valid).
* `Absent p ℱ`: `Pr(𝒢_n ↠ ℱ) → 0`.

Results:
* `MLas` is a normal modal logic (Proposition 3.3(a)): `Derives (MLas p α) φ → φ ∈ MLas p α`.
* `𝒢_n` is 2-step complete with probability at least `1 - n²(1-p²)^{n-2}`, which tends to `1`.
* (2.2): for a finite frame `ℱ`, `χ_ℱ ∈ ML^as` iff `ℱ` is absent.
-/

namespace Modal.Random

open Filter Topology Finset

variable {α : Type*} (p : ℝ)

/-- The probability that `φ` is valid on the random frame with `n` points. -/
noncomputable def Pn (n : ℕ) (φ : Formula α) : ℝ :=
  prob p (fun E : Config n => ValidOn (rel E) φ)

/-- `ML^as`: the formulae whose probability of validity tends to `1`. -/
def MLas (α : Type*) : Set (Formula α) :=
  {φ | Tendsto (fun n => Pn p n φ) atTop (𝓝 1)}

/-- A frame is absent if the probability that the random frame maps onto it tends to `0`. -/
def Absent {S : Type*} (RF : S → S → Prop) : Prop :=
  Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)) atTop (𝓝 0)

variable {p}

section normal

variable (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

lemma mem_MLas_of_lower {φ : Formula α} (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 1))
    (hle : ∀ n, g n ≤ Pn p n φ) : φ ∈ MLas p α :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds hle
    fun _ => prob_le_one hp hp1 _

lemma mem_MLas_of_valid {φ : Formula α} (h : ∀ (n : ℕ) (E : Config n), ValidOn (rel E) φ) :
    φ ∈ MLas p α :=
  mem_MLas_of_lower hp hp1 (fun _ => 1) tendsto_const_nhds fun n =>
    (prob_true (p := p) (n := n)).symm.le.trans (prob_mono hp hp1 fun E _ => h n E)

/-- **Proposition 3.3(a)** for `ML^as`: it is a normal modal logic. -/
theorem MLas_normal {φ : Formula α} (h : Derives (MLas p α) φ) : φ ∈ MLas p α := by
  have valid_of_empty : ∀ {ψ : Formula α}, Derives (∅ : Set (Formula α)) ψ →
      ∀ (n : ℕ) (E : Config n), ValidOn (rel E) ψ := fun hψ n E =>
    Derives.sound (by simp) hψ
  induction h with
  | ax hφ => exact hφ
  | taut hφ => exact mem_MLas_of_valid hp hp1 (valid_of_empty (Derives.taut hφ))
  | K φ ψ => exact mem_MLas_of_valid hp hp1 (valid_of_empty (Derives.K φ ψ))
  | diaBox φ => exact mem_MLas_of_valid hp hp1 (valid_of_empty (Derives.diaBox φ))
  | boxDia φ => exact mem_MLas_of_valid hp hp1 (valid_of_empty (Derives.boxDia φ))
  | @mp φ ψ _ _ ih1 ih2 =>
    refine mem_MLas_of_lower hp hp1 (fun n => Pn p n (Formula.imp φ ψ) + Pn p n φ - 1) ?_ ?_
    · have := (ih1.add ih2).sub_const 1
      simpa using this
    · intro n
      refine (prob_and_ge hp hp1 _ _).trans (prob_mono hp hp1 fun E h V w => ?_)
      exact h.1 V w (h.2 V w)
  | @nec φ _ ih =>
    refine mem_MLas_of_lower hp hp1 (fun n => Pn p n φ) ih fun n =>
      prob_mono hp hp1 fun E h V w v _ => h V v
  | @subst φ σ _ ih =>
    refine mem_MLas_of_lower hp hp1 (fun n => Pn p n φ) ih fun n =>
      prob_mono hp hp1 fun E h V w => (sat_subst σ V φ w).2 (h _ w)

end normal

/-! ## The random frame is 2-step complete with probability tending to `1` -/

section twoStep

variable (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

omit hp hp1 in
lemma rowProb_eq {n : ℕ} (r : Fin n → Bool) : rowProb p (fun s => s = r) = rowW p r := by
  classical
  unfold rowProb
  rw [Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]
  simp

omit hp hp1 in
lemma rowProb_arrow_absent {n : ℕ} (v : Fin n) : rowProb p (fun s => s v = false) = 1 - p := by
  classical
  have : (fun s : Fin n → Bool => s v = false) =
      fun s => ∀ w, (fun w (b : Bool) => w = v → b = false) w (s w) := by
    funext s; simp
  rw [this]
  refine (rowProb_coords (p := p) (fun w (b : Bool) => w = v → b = false)).trans ?_
  rw [Finset.prod_eq_single v (fun w _ hw => by simp [hw, af]) (by simp)]
  simp [af]

/-- For fixed `u, v`, the probability that no `z ∉ {u, v}` has `u → z → v` is at most
`(1 - p²)^{n-2}`. -/
lemma prob_no_path_le {n : ℕ} (u v : Fin n) :
    prob p (fun E : Config n => ∀ z, z ≠ u → z ≠ v → ¬ (E u z = true ∧ E z v = true)) ≤
      (1 - p ^ 2) ^ (n - 2) := by
  classical
  -- condition on the row of `u`
  let c : Fin n → Bool → ℝ := fun w b => if w = u then 1 else if b = true ∧ w ≠ v then 1 - p else 1
  have key : ∀ r : Fin n → Bool,
      prob p (fun E : Config n => E u = r ∧
        ∀ z, z ≠ u → z ≠ v → ¬ (E u z = true ∧ E z v = true)) =
      rowW p r * ∏ w, c w (r w) := by
    intro r
    have : (fun E : Config n => E u = r ∧
        ∀ z, z ≠ u → z ≠ v → ¬ (E u z = true ∧ E z v = true)) =
        fun E => ∀ w, (fun w s => if w = u then s = r else (r w = true ∧ w ≠ v → s v = false))
          w (E w) := by
      funext E
      apply propext
      constructor
      · rintro ⟨hr, h⟩ w
        by_cases hw : w = u
        · simp [hw, hr]
        · simp only [hw, ↓reduceIte]
          rintro ⟨hrw, hwv⟩
          have := h w hw hwv
          rw [hr] at this
          simpa [hrw] using this
      · intro h
        have hr : E u = r := by simpa using h u
        refine ⟨hr, fun z hzu hzv ⟨h1, h2⟩ => ?_⟩
        have := h z
        simp only [hzu, ↓reduceIte] at this
        rw [hr] at h1
        simp [this ⟨h1, hzv⟩] at h2
    rw [this]
    refine (prob_rows (p := p) (fun w s => if w = u then s = r else
      (r w = true ∧ w ≠ v → s v = false))).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
    simp only [↓reduceIte, rowProb_eq]
    rw [← Finset.mul_prod_erase _ (fun w => c w (r w)) (Finset.mem_univ u)]
    simp only [c, ↓reduceIte, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    simp only [hwu, ↓reduceIte]
    by_cases h : r w = true ∧ w ≠ v
    · simp [h, rowProb_arrow_absent]
    · simp only [h, ↓reduceIte, false_implies]
      exact rowProb_true
  have total : prob p (fun E : Config n => ∀ z, z ≠ u → z ≠ v →
      ¬ (E u z = true ∧ E z v = true)) = ∑ r, rowW p r * ∏ w, c w (r w) := by
    rw [← Finset.sum_congr rfl fun r _ => key r]
    unfold prob
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_eq_single (E u) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
    simp
  rw [total]
  have hprod : ∑ r : Fin n → Bool, rowW p r * ∏ w, c w (r w) =
      ∏ w, ∑ b, af p b * c w b := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold rowW
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  -- each factor is `1` at `u` and `v`, and `1 - p²` elsewhere
  have hfac : ∀ w, ∑ b, af p b * c w b = if w = u ∨ w = v then 1 else 1 - p ^ 2 := by
    intro w
    by_cases hwu : w = u
    · simp [c, hwu, af]
    by_cases hwv : w = v
    · simp [c, hwv, af]
    · simp [c, hwu, hwv, af]
      ring
  simp only [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have h0 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have h1 : 1 - p ^ 2 ≤ 1 := by nlinarith
  apply pow_le_pow_of_le_one h0 h1
  -- at least `n - 2` points lie outside `{u, v}`
  have : (univ.filter fun w : Fin n => w = u ∨ w = v).card ≤ 2 := by
    calc (univ.filter fun w : Fin n => w = u ∨ w = v).card ≤ ({u, v} : Finset (Fin n)).card :=
          Finset.card_le_card fun w hw => by simpa using hw
      _ ≤ 2 := Finset.card_le_two
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun w : Fin n => w = u ∨ w = v)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- The probability that `𝒢_n` is not 2-step complete is at most `n²(1-p²)^{n-2}`. -/
theorem prob_not_twoStep_le (n : ℕ) :
    prob p (fun E : Config n => ¬ TwoStepComplete (rel E)) ≤ n ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
  classical
  calc prob p (fun E : Config n => ¬ TwoStepComplete (rel E))
      ≤ prob p (fun E : Config n => ∃ uv ∈ (univ : Finset (Fin n × Fin n)),
          ∀ z, z ≠ uv.1 → z ≠ uv.2 → ¬ (E uv.1 z = true ∧ E z uv.2 = true)) := by
        refine prob_mono hp hp1 fun E h => ?_
        simp only [TwoStepComplete, rel, not_forall, not_exists] at h
        obtain ⟨u, v, h⟩ := h
        exact ⟨(u, v), Finset.mem_univ _, fun z _ _ hz => h z hz⟩
    _ ≤ ∑ uv ∈ (univ : Finset (Fin n × Fin n)), (1 - p ^ 2) ^ (n - 2) :=
        (prob_exists_le hp hp1 _ _).trans
          (Finset.sum_le_sum fun uv _ => prob_no_path_le hp hp1 uv.1 uv.2)
    _ = n ^ 2 * (1 - p ^ 2) ^ (n - 2) := by
        simp [Finset.sum_const, Finset.card_univ, sq]

/-- For `0 < p ≤ 1`, the random frame is 2-step complete with probability tending to `1`. -/
theorem tendsto_prob_not_twoStep (hp0 : 0 < p) :
    Tendsto (fun n => prob p (fun E : Config n => ¬ TwoStepComplete (rel E))) atTop (𝓝 0) := by
  have hr0 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hr1 : 1 - p ^ 2 < 1 := by nlinarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - p ^ 2) ^ (n - 2)) atTop (𝓝 0) := by
    have hr : |1 - p ^ 2| < 1 := by rwa [abs_of_nonneg hr0]
    -- with `m = n - 2`: `(m + 2)² rᵐ = m² rᵐ + 4 m rᵐ + 4 rᵐ`
    have hm : Tendsto (fun m : ℕ => ((m : ℝ) + 2) ^ 2 * (1 - p ^ 2) ^ m) atTop (𝓝 0) := by
      have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
      have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
      have := (h2.add ((h1.const_mul 4).add (h0.const_mul 4)))
      simp only [mul_zero, add_zero] at this
      refine this.congr fun m => ?_
      ring
    refine (hm.comp (tendsto_sub_atTop_nat 2)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply]
    congr 2
    push_cast [hn]
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg hp hp1 _) (prob_not_twoStep_le hp hp1)

end twoStep

/-! ## (2.2): `χ_ℱ ∈ ML^as` iff `ℱ` is absent -/

/-- **(2.2)**: for `0 < p ≤ 1` and a finite frame `ℱ`, `χ_ℱ ∈ ML^as` iff `ℱ` is absent. -/
theorem chi_mem_MLas_iff_absent (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type*} [Fintype S]
    (RF : S → S → Prop) : chi RF ∈ MLas p S ↔ Absent p RF := by
  have hp := hp0.le
  set a : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ ValidOn (rel E) (chi RF))
  set b : ℕ → ℝ := fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)
  set t : ℕ → ℝ := fun n => prob p (fun E : Config n => ¬ TwoStepComplete (rel E))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_prob_not_twoStep hp hp1 hp0
  have hPa : ∀ n, Pn p n (chi RF) = 1 - a n := fun n => by
    have := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) (chi RF))
    simp only [Pn, a]; linarith
  -- on a 2-step complete frame with a point, refuting `χ_ℱ` is mapping onto `ℱ` (Lemma 2.2)
  have hab : ∀ n, 1 ≤ n → a n ≤ b n + t n := fun n hn => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (prob_mono hp hp1 fun E h => ?_).trans (prob_or_le hp hp1 _ _)
    by_cases h2 : TwoStepComplete (rel E)
    · exact Or.inl ((lemma_2_2 (rel E) h2 RF).1 h)
    · exact Or.inr h2
  have hba : ∀ n, 1 ≤ n → b n ≤ a n + t n := fun n hn => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (prob_mono hp hp1 fun E h => ?_).trans (prob_or_le hp hp1 _ _)
    by_cases h2 : TwoStepComplete (rel E)
    · exact Or.inl ((lemma_2_2 (rel E) h2 RF).2 h)
    · exact Or.inr h2
  have ha0 : ∀ n, 0 ≤ a n := fun n => prob_nonneg hp hp1 _
  have hb0 : ∀ n, 0 ≤ b n := fun n => prob_nonneg hp hp1 _
  constructor
  · intro h
    have ha : Tendsto a atTop (𝓝 0) := by
      have : Tendsto (fun n => 1 - Pn p n (chi RF)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
      exact this.congr fun n => by rw [hPa]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ha.add ht) (Eventually.of_forall hb0) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using hba n hn
  · intro h
    have ha : Tendsto a atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h.add ht) (Eventually.of_forall ha0)
        (by filter_upwards [eventually_ge_atTop 1] with n hn using hab n hn)
    have : Tendsto (fun n => 1 - a n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
    exact this.congr fun n => (hPa n).symm

end Modal.Random
