import Maths.Random.S093Sets

/-!
# S93, part 7: the device for near and swapped pairs

For a configuration `ω'` with `H_ω'`, (f) gives no arrows between `R'` and `Q'` (`s093N`) and (a)
gives the anchor arrows from `R' ∪ Q'` to `v'` (`s093Anc`). The book's device: for a set `U` of
points, `H_ω` implies `H^{-U}_ω` (`s093Hm`), which says nothing about an arrow that begins in `U`
and is not prescribed by `ω`; so for a set `K₂` of such arrows with given states,
`Pr(H_ω ∧ K₂) ≤ Pr(H^{-U}_ω) 2^{-|K₂|} ≤ π h₀^{-|U|} 2^{-|K₂|}` (`s093_device`).

With `X = R, Y = Q` (near pairs) or `X = Q, Y = R` (swapped pairs), `M' = R' \ X`, `B₀ = R' ∩ X`,
`K = Q' ∩ Y`, `J' = Q' \ Y`, the arrows used are those between `M'` and `K` and between `J'` and
`B₀` that `ω` does not prescribe; a point of `M'` or `J'` loses at most half of them, and only
if it lies in `T ∪ V` (`s093_presc`). So (`s093_A_bound`)
`2^{-|𝒜|} ≤ 16^{|J'||M'|} ∏_{z ∈ M'} w_q(z) ∏_{y ∈ J'} w_r(y)`,
`w_k(z) = 2^{-k}` on `T ∪ V`, `4^{-k}` elsewhere.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- No arrows between `R'` and `Q'`. -/
def s093N (R' Q' : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ R', ∀ w ∈ Q', x (u, w) = false ∧ x (w, u) = false

/-- The anchor arrows from `R' ∪ Q'` to `v'`. -/
def s093Anc (β : Fin 4 → Bool) (v' : Fin n) (R' Q' : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ R', x (u, v') = β 1) ∧ ∀ u ∈ Q', x (u, v') = β 2

/-- The weight of a new point. -/
noncomputable def s093w (Sp : Finset (Fin n)) (k : ℕ) (z : Fin n) : ℝ :=
  if z ∈ Sp then (1 / 2 : ℝ) ^ k else (1 / 4 : ℝ) ^ k

lemma s093w_nonneg (Sp : Finset (Fin n)) (k : ℕ) (z : Fin n) : 0 ≤ s093w Sp k z := by
  unfold s093w; split_ifs <;> positivity

section Imp

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- `H_ω'` gives (f) between `R'` and `Q'` and the anchor arrows. -/
lemma s093_H_imp (hω : ω ∈ s062Cfg n (s093sz q t)) {v : Fin n} (hv : v ∈ ω 0)
    {x : Fin n × Fin n → Bool} (hH : s093H β ω x) :
    s093N (ω 1) (ω 2) x ∧ s093Anc β v (ω 1) (ω 2) x := by
  have h12 := fun {u} (hu : u ∈ ω 1) => s093_not_mem hω (by decide : (1 : Fin 4) ≠ 2) hu
  have h10 := fun {u} (hu : u ∈ ω 1) => s093_not_mem hω (by decide : (1 : Fin 4) ≠ 0) hu
  have h20 := fun {u} (hu : u ∈ ω 2) => s093_not_mem hω (by decide : (2 : Fin 4) ≠ 0) hu
  have h21 := fun {u} (hu : u ∈ ω 2) => s093_not_mem hω (by decide : (2 : Fin 4) ≠ 1) hu
  refine ⟨fun u hu w hw => ⟨?_, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · have := (hH u).1 w (by simp [s093C, s093F, hu, hw])
    rw [this]; simp [s093val, h20 hw]
  · have := (hH w).1 u (by simp [s093C, s093F, hw, h21 hw, hu])
    rw [this]; simp [s093val, h10 hu]
  · have := (hH u).1 v (by simp [s093C, hv, s093_mem_S hu])
    rw [this]; simp [s093val, hv, h10 hu, hu]
  · have := (hH u).1 v (by simp [s093C, hv, s093_mem_S hu])
    rw [this]; simp [s093val, hv, h20 hu, h21 hu, hu]

end Imp

/-! ## The device -/

section Device

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

lemma s093_dep_Hm (U : Finset (Fin n)) :
    DependsOn (s093Hm β ω U) ({i | i.1 ∉ U} ∪ {i | i.1 ∈ U ∧ i.2 ∈ s093C ω i.1}) := by
  intro x y h
  refine forall_congr' fun u => and_congr (imp_congr_right fun hu => ?_)
    (imp_congr_right fun hu => ?_)
  · exact s093_dep_Pat' β u x y fun i hi => h i (Or.inr (by
      simp only [Set.mem_ofPred_eq] at hi ⊢; rw [hi.1]; exact ⟨hu, hi.2⟩))
  · exact s093_dep_Row β u x y fun i hi => h i (Or.inl (by
      simp only [Set.mem_ofPred_eq] at hi ⊢; rw [hi]; exact hu))

/-- `Pr(H^{-U}_ω) h₀^{|U|} ≤ π`. -/
lemma s093_pr_Hm_le (hω : ω ∈ s062Cfg n (s093sz q t)) (U : Finset (Fin n)) {h₀ : ℝ}
    (hh0 : 0 ≤ h₀) (hh : ∀ u, h₀ ≤ s093h ω u) :
    pr (1 / 2 : ℝ) (s093Hm β ω U) * h₀ ^ U.card ≤ s093pi n q t := by
  rw [← s093_pr_H_eq β hω, s093_pr_H β hω, s093_pr_Hm β hω]
  have e : h₀ ^ U.card = ∏ u, (if u ∈ U then h₀ else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun u _ => ?_) fun u _ => ?_
  · have := s093_h_nonneg (ω := ω) u
    split_ifs <;> positivity
  · split_ifs with hu
    · simp only [mul_one]; exact mul_le_mul_of_nonneg_left (hh u) (by positivity)
    · simp

/-- **The device.** -/
theorem s093_device (hω : ω ∈ s062Cfg n (s093sz q t)) (U : Finset (Fin n))
    (K₂ : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Bool)
    (hK : ∀ i ∈ K₂, i.1 ∈ U ∧ i.2 ∉ s093C ω i.1) {h₀ : ℝ} (hh0 : 0 < h₀)
    (hh : ∀ u, h₀ ≤ s093h ω u) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ K₂, x i = c i) * h₀ ^ U.card ≤
      s093pi n q t * (1 / 2 : ℝ) ^ K₂.card := by
  have h1 : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ K₂, x i = c i) ≤
      pr (1 / 2 : ℝ) (fun x => s093Hm β ω U x ∧ ∀ i ∈ K₂, x i = c i) :=
    pr_mono (by norm_num) (by norm_num) fun x ⟨hx, h2⟩ =>
      ⟨fun u => ⟨fun _ => (hx u).1, fun _ => hx u⟩, h2⟩
  have hdep2 : DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K₂, x i = c i) ↑K₂ :=
    fun x y h => forall₂_congr fun i hi => by rw [h i hi]
  have hdisj : Disjoint ({i : Fin n × Fin n | i.1 ∉ U} ∪
      {i | i.1 ∈ U ∧ i.2 ∈ s093C ω i.1}) (↑K₂ : Set (Fin n × Fin n)) := by
    refine Set.disjoint_left.2 fun i hi hi2 => ?_
    have := hK i hi2
    rcases hi with hi | hi
    · exact hi this.1
    · exact this.2 hi.2
  rw [pr_and (s093_dep_Hm β U) hdep2 hdisj, pr_allEq] at h1
  have h2 : ∏ i ∈ K₂, af (1 / 2 : ℝ) (c i) = (1 / 2 : ℝ) ^ K₂.card := by
    rw [Finset.prod_congr rfl fun i _ => s073_af_half (c i), Finset.prod_const]
  rw [h2] at h1
  have h3 := s093_pr_Hm_le β hω U hh0.le hh
  calc pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ K₂, x i = c i) * h₀ ^ U.card
      ≤ pr (1 / 2 : ℝ) (s093Hm β ω U) * (1 / 2 : ℝ) ^ K₂.card * h₀ ^ U.card :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = pr (1 / 2 : ℝ) (s093Hm β ω U) * h₀ ^ U.card * (1 / 2 : ℝ) ^ K₂.card := by ring
    _ ≤ s093pi n q t * (1 / 2 : ℝ) ^ K₂.card :=
        mul_le_mul_of_nonneg_right h3 (by positivity)

end Device

/-! ## The prescribed arrows between the new points and the old sets -/

section Presc

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The four facts on prescribed arrows, for `(X, Y) = (R, Q)` or `(Q, R)`. -/
lemma s093_presc (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {z w : Fin n} (hz : z ∉ ω a) :
    (w ∈ ω b → w ∈ s093C ω z → z ∈ ω 3) ∧ (w ∈ ω b → z ∈ s093C ω w → z ∈ ω 0) := by
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s093_not_mem hω h hu
  refine ⟨fun hw hc => ?_, fun hw hc => ?_⟩
  · simp only [s093C, s093F, mem_union] at hc
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h2 : z ∈ ω 2
      · simp only [hz, h2, ite_false, ite_true] at hc
        rcases hc with hc | hc
        · exact absurd hc (d (by decide) hw)
        · split_ifs at hc
          · exact absurd hc (d (by decide) hw)
          · simp at hc
      · by_cases h3 : z ∈ ω 3
        · exact h3
        · simp only [hz, h2, h3, ite_false] at hc
          rcases hc with hc | hc
          · simp at hc
          · split_ifs at hc
            · exact absurd hc (d (by decide) hw)
            · simp at hc
    · by_cases h1 : z ∈ ω 1
      · simp only [h1, ite_true] at hc
        rcases hc with hc | hc
        · exact absurd hc (d (by decide) hw)
        · split_ifs at hc
          · exact absurd hc (d (by decide) hw)
          · simp at hc
      · by_cases h3 : z ∈ ω 3
        · exact h3
        · simp only [hz, h1, h3, ite_false] at hc
          rcases hc with hc | hc
          · simp at hc
          · split_ifs at hc
            · exact absurd hc (d (by decide) hw)
            · simp at hc
  · simp only [s093C, s093F, mem_union] at hc
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hw1 : w ∉ ω 1 := d (by decide) hw
      simp only [hw1, hw, ite_false, ite_true] at hc
      rcases hc with hc | hc
      · exact absurd hc hz
      · simpa [s093_mem_S hw] using hc
    · simp only [hw, ite_true] at hc
      rcases hc with hc | hc
      · exact absurd hc hz
      · simpa [s093_mem_S hw] using hc

end Presc

end Modal.Random
