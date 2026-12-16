import Maths.Modal.Basic

/-!
# Characteristic formulae and Lemma 2.2

The characteristic formula of a finite frame `(S, RF)` (Goranko 2020, Definition 2.2; the 2002
thesis, Definition 3.24; the monograph, §2.2), with one variable per point of the frame:

  δ_F = ⋀ᵢ ◇◇pᵢ ∧ ⋁ᵢ pᵢ ∧ ⋀_{i≠j} (pᵢ → ¬pⱼ) ∧ ⋀_{sᵢ→sⱼ} (pᵢ → ◇pⱼ) ∧ ⋀_{sᵢ↛sⱼ} (pᵢ → ¬◇pⱼ),
  χ_F = ¬□□δ_F.

**Lemma 2.2** (monograph). Let `𝒢` be 2-step complete and `ℱ` finite. Then `𝒢 ⊭ χ_ℱ` iff `𝒢 ↠ ℱ`.

The Lean statement needs `𝒢` to be non-empty: on the empty frame every formula is valid, while the
empty map is a surjective p-morphism onto the empty frame. Frames are non-empty by convention.
-/

namespace Modal

open Formula

variable {S : Type*} [Fintype S]

open Classical in
/-- The description `δ_F` of a finite frame `(S, RF)`, in the five groups of the monograph.
Variables are the points of `S` themselves: the variable `i` stands for "this point is sent
to `i`". The groups: (1) every label is used; (2) at least one label; (3) at most one label;
(4) back, for the arrows of `RF`; (5) forth, for the missing arrows. -/
noncomputable def delta (RF : S → S → Prop) : Formula S :=
  conj (fAnd fun i => dia (dia (var i)))
  (conj (fOr fun i => var i)
  (conj (fAnd fun ij : S × S => if ij.1 = ij.2 then top
          else imp (var ij.1) (neg (var ij.2)))
  (conj (fAnd fun ij : S × S => if RF ij.1 ij.2 then imp (var ij.1) (dia (var ij.2))
          else top)
        (fAnd fun ij : S × S => if RF ij.1 ij.2 then top
          else imp (var ij.1) (neg (dia (var ij.2)))))))

/-- The characteristic formula `χ_F = ¬□□δ_F`. -/
noncomputable def chi (RF : S → S → Prop) : Formula S :=
  neg (box (box (delta RF)))

variable {W : Type*} {R : W → W → Prop} {V : S → Set W}

/-- What `δ_F` says at a point, group by group. -/
lemma sat_delta (RF : S → S → Prop) (w : W) :
    Sat R V (delta RF) w ↔
      (∀ i, ∃ v, R w v ∧ ∃ u, R v u ∧ u ∈ V i) ∧
      (∃ i, w ∈ V i) ∧
      (∀ i j, i ≠ j → w ∈ V i → w ∉ V j) ∧
      (∀ i j, RF i j → w ∈ V i → ∃ v, R w v ∧ v ∈ V j) ∧
      (∀ i j, ¬ RF i j → w ∈ V i → ∀ v, R w v → v ∉ V j) := by
  simp only [delta, sat_conj, sat_fAnd, sat_fOr, sat_dia, sat_var, Prod.forall]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : i = j <;> simp [h]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : RF i j <;> simp [h]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : RF i j <;> simp [h]

/-- On a 2-step complete frame, a valuation refutes `χ_F` at some point iff it makes `δ_F` true
at every point. -/
lemma not_sat_chi_iff (h2 : TwoStepComplete R) (RF : S → S → Prop) (w : W) :
    ¬ Sat R V (chi RF) w ↔ ∀ u, Sat R V (delta RF) u := by
  simp only [chi, sat_neg, sat_box, not_not]
  constructor
  · intro h u
    obtain ⟨m, hwm, hmu⟩ := h2 w u
    exact h m hwm u hmu
  · intro h m _ u _
    exact h u

/-- **Lemma 2.2** of the monograph. -/
theorem lemma_2_2 {G : Type*} [Nonempty G] (RG : G → G → Prop) (h2 : TwoStepComplete RG)
    (RF : S → S → Prop) :
    ¬ ValidOn RG (chi RF) ↔ MapsOnto RG RF := by
  constructor
  · -- Direction 1: a refuting valuation gives a surjective p-morphism.
    intro hnot
    simp only [ValidOn, not_forall] at hnot
    obtain ⟨V, w, hw⟩ := hnot
    have hδ := (not_sat_chi_iff h2 RF w).1 hw
    have hd : ∀ u, _ := fun u => (sat_delta (R := RG) (V := V) RF u).1 (hδ u)
    -- every point carries exactly one label
    have hex : ∀ u, ∃ i, u ∈ V i := fun u => (hd u).2.1
    have huniq : ∀ u i j, u ∈ V i → u ∈ V j → i = j := by
      intro u i j hi hj
      by_contra hne
      exact (hd u).2.2.1 i j hne hi hj
    let f : G → S := fun u => Classical.choose (hex u)
    have hf : ∀ u, u ∈ V (f u) := fun u => Classical.choose_spec (hex u)
    have hf_eq : ∀ u i, u ∈ V i → f u = i := fun u i hi => huniq u _ _ (hf u) hi
    refine ⟨f, ?_, ⟨?_, ?_⟩⟩
    · -- onto, from group (1)
      intro i
      obtain ⟨_, _, u, _, hu⟩ := (hd w).1 i
      exact ⟨u, hf_eq u i hu⟩
    · -- forth, from group (5)
      intro u v huv
      by_contra hno
      exact (hd u).2.2.2.2 (f u) (f v) hno (hf u) v huv (hf v)
    · -- back, from group (4)
      intro u t ht
      obtain ⟨v, huv, hv⟩ := (hd u).2.2.2.1 (f u) t ht (hf u)
      exact ⟨v, huv, hf_eq v t hv⟩
  · -- Direction 2: the fibres of a surjective p-morphism give a refuting valuation.
    rintro ⟨f, hsurj, hp⟩
    intro hvalid
    let V : S → Set G := fun i => {u | f u = i}
    obtain ⟨w⟩ := ‹Nonempty G›
    apply (not_sat_chi_iff (V := V) h2 RF w).2 _ (hvalid V w)
    intro u
    rw [sat_delta]
    refine ⟨?_, ⟨f u, rfl⟩, ?_, ?_, ?_⟩
    · -- (1) onto and 2-step completeness
      intro i
      obtain ⟨z, hz⟩ := hsurj i
      obtain ⟨m, hum, hmz⟩ := h2 u z
      exact ⟨m, hum, z, hmz, hz⟩
    · -- (3) f is a function
      intro i j hij hi hj
      exact hij (hi.symm.trans hj)
    · -- (4) back
      intro i j hij hi
      have : RF (f u) j := by simpa [V, show f u = i from hi] using hij
      obtain ⟨v, huv, hv⟩ := hp.back u j this
      exact ⟨v, huv, hv⟩
    · -- (5) forth
      intro i j hij hi v huv hv
      have := hp.forth u v huv
      simp only [V, Set.mem_ofPred_eq] at hi hv
      rw [hi, hv] at this
      exact hij this

end Modal
