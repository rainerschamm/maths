import Maths.Statements.S081
import Maths.Random.S059Tools

/-!
# S165 (Corollary 165 = Corollary 7.48), part 0: coded frames with further complete points

Statement file `thesis/statements/165-presence-theorems-with-complete-points.md`; monograph
chapter 7, `cor:presence-complete-points`.

The presence theorems of the table of Corollary 165 are stated in Lean for frames on
`Option (Fin m)` with central point `none`. `ℱ^{+r}` (`s081Plus RF r`) lives on
`Option (Fin m) ⊕ Fin r`. This file transports it to `Option (Fin (m + r))`:

* `s165back`: `none ↦ none`, `some i ↦ some i` for `i < m` (`Fin.castAdd`), `some (m + j) ↦` the
  new complete point `j` (`Fin.natAdd`).
* `s165Lift RF r`: the frame `ℱ^{+r}` on `Option (Fin (m + r))`.
* `s165_present_of_lift`: presence of `s165Lift RF r` gives presence of `s081Plus RF r` (they
  are isomorphic), every `p`.
* `s165_cases`, simp lemmas for `s165Lift`, and `s165pre` (the old points of a set of points).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {m r : ℕ}

/-- The points of `Option (Fin (m + r))` as points of `ℱ^{+r}`. -/
def s165back : Option (Fin (m + r)) → Option (Fin m) ⊕ Fin r
  | none => .inl none
  | some i => Fin.addCases (fun a => .inl (some a)) (fun j => .inr j) i

/-- The inverse. -/
def s165fwd : Option (Fin m) ⊕ Fin r → Option (Fin (m + r))
  | .inl none => none
  | .inl (some a) => some (Fin.castAdd r a)
  | .inr j => some (Fin.natAdd m j)

/-- `Option (Fin m) ⊕ Fin r ≃ Option (Fin (m + r))`. -/
def s165equiv (m r : ℕ) : Option (Fin m) ⊕ Fin r ≃ Option (Fin (m + r)) where
  toFun := s165fwd
  invFun := s165back
  left_inv a := by
    rcases a with (_ | a) | j
    · rfl
    · simp [s165fwd, s165back]
    · simp [s165fwd, s165back]
  right_inv a := by
    rcases a with _ | i
    · rfl
    · refine Fin.addCases (fun a => ?_) (fun j => ?_) i
      · simp [s165fwd, s165back]
      · simp [s165fwd, s165back]

/-- `ℱ^{+r}` on `Option (Fin (m + r))`: the old points `castAdd a`, the new complete points
`natAdd j`. -/
def s165Lift (RF : Option (Fin m) → Option (Fin m) → Prop) (r : ℕ) :
    Option (Fin (m + r)) → Option (Fin (m + r)) → Prop :=
  fun a b => s081Plus RF r (s165back a) (s165back b)

section Simp

variable {RF : Option (Fin m) → Option (Fin m) → Prop}

@[simp] lemma s165back_none : s165back (none : Option (Fin (m + r))) = .inl none := rfl

@[simp] lemma s165back_castAdd (a : Fin m) :
    s165back (some (Fin.castAdd r a)) = .inl (some a) := by
  simp [s165back]

@[simp] lemma s165back_natAdd (j : Fin r) :
    s165back (some (Fin.natAdd m j)) = (.inr j : Option (Fin m) ⊕ Fin r) := by
  simp [s165back]

@[simp] lemma s165Lift_none_none : s165Lift RF r none none ↔ RF none none := Iff.rfl

@[simp] lemma s165Lift_none_old (b : Fin m) :
    s165Lift RF r none (some (Fin.castAdd r b)) ↔ RF none (some b) := by
  simp [s165Lift]

@[simp] lemma s165Lift_old_none (a : Fin m) :
    s165Lift RF r (some (Fin.castAdd r a)) none ↔ RF (some a) none := by
  simp [s165Lift]

@[simp] lemma s165Lift_old_old (a b : Fin m) :
    s165Lift RF r (some (Fin.castAdd r a)) (some (Fin.castAdd r b)) ↔ RF (some a) (some b) := by
  simp [s165Lift]

@[simp] lemma s165Lift_new_left (j : Fin r) (b : Option (Fin (m + r))) :
    s165Lift RF r (some (Fin.natAdd m j)) b := by
  simp [s165Lift]

@[simp] lemma s165Lift_new_right (j : Fin r) (a : Option (Fin (m + r))) :
    s165Lift RF r a (some (Fin.natAdd m j)) := by
  simp [s165Lift]

end Simp

/-- Every point of `Fin (m + r)` is old or new. -/
lemma s165_cases (t : Fin (m + r)) : (∃ a, t = Fin.castAdd r a) ∨ ∃ j, t = Fin.natAdd m j := by
  refine Fin.addCases (fun a => Or.inl ⟨a, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) t

@[simp] lemma s165_castAdd_ne_natAdd (a : Fin m) (j : Fin r) :
    Fin.castAdd r a ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

@[simp] lemma s165_natAdd_ne_castAdd (a : Fin m) (j : Fin r) :
    Fin.natAdd m j ≠ Fin.castAdd r a := fun h => s165_castAdd_ne_natAdd a j h.symm

/-- The old points of a set of points of `Fin (m + r)`. -/
def s165pre (X : Finset (Fin (m + r))) : Finset (Fin m) :=
  univ.filter fun a => Fin.castAdd r a ∈ X

@[simp] lemma s165_mem_pre {X : Finset (Fin (m + r))} {a : Fin m} :
    a ∈ s165pre X ↔ Fin.castAdd r a ∈ X := by
  simp [s165pre]

/-- A set of old points is the image of its old points. -/
lemma s165_eq_map_pre {X : Finset (Fin (m + r))} {K : Finset (Fin m)}
    (hX : X ⊆ K.map (Fin.castAddEmb r)) : X = (s165pre X).map (Fin.castAddEmb r) := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, -, rfl⟩ := mem_map.1 (hX ht)
    exact mem_map.2 ⟨a, s165_mem_pre.2 ht, rfl⟩
  · intro ht
    obtain ⟨a, ha, rfl⟩ := mem_map.1 ht
    exact s165_mem_pre.1 ha

lemma s165_pre_map (K : Finset (Fin m)) : s165pre (K.map (Fin.castAddEmb r)) = K := by
  ext a; simp

/-- **Transport**: presence of `ℱ^{+r}` on `Option (Fin (m + r))` gives presence of
`s081Plus RF r`. -/
theorem s165_present_of_lift {p : ℝ} {RF : Option (Fin m) → Option (Fin m) → Prop}
    (h : Modal.Present p (s165Lift RF r)) : Modal.Present p (s081Plus RF r) :=
  Modal.s081_present_iso (s165equiv m r) (fun a b => by
    simp only [s165Lift]
    rw [show s165back (s165equiv m r a) = a from (s165equiv m r).left_inv a,
      show s165back (s165equiv m r b) = b from (s165equiv m r).left_inv b]) h

/-- The converse: presence of `s081Plus RF r` gives presence of `ℱ^{+r}` on
`Option (Fin (m + r))`. -/
theorem s165_lift_of_present {p : ℝ} {RF : Option (Fin m) → Option (Fin m) → Prop}
    (h : Modal.Present p (s081Plus RF r)) : Modal.Present p (s165Lift RF r) :=
  Modal.s081_present_iso (s165equiv m r).symm (fun a b => by
    simp only [s165Lift]; rfl) h

/-! ## Generic tools for the classes S and L -/

/-- **Lemma 38 with the map exposed**: the conclusion of `s059_mapsOnto`, for the given `f`. -/
theorem s165_pm_of_clusters {n : ℕ} {F : Type*} (RF : F → F → Prop)
    (x : Fin n × Fin n → Bool) (f : Fin n → F)
    (P : F → Finset (Fin n)) (hf : ∀ v t, f v = t ↔ v ∈ P t) (hne : ∀ t, (P t).Nonempty)
    (hforth : ∀ a b, ¬ RF a b → ∀ u ∈ P a, ∀ v ∈ P b, x (u, v) = false)
    (hback : ∀ a b, RF a b → ∀ u ∈ P a, ∃ v ∈ P b, x (u, v) = true) :
    Function.Surjective f ∧ IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f := by
  refine ⟨fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hne t; exact ⟨v, (hf v t).2 hv⟩
  · by_contra h
    have := hforth (f u) (f v) h u ((hf u _).1 rfl) v ((hf v _).1 rfl)
    rw [this] at huv; exact Bool.false_ne_true huv
  · obtain ⟨v, hv, hx⟩ := hback (f u) t ht u ((hf u _).1 rfl)
    exact ⟨v, hx, (hf v t).2 hv⟩

/-- `s059_mapsOnto_toF` with the map exposed. -/
theorem s165_pm_toF {n m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    (x : Fin n × Fin n → Bool) (X : Fin m → Finset (Fin n))
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (hne : ∀ i, (X i).Nonempty)
    (hA : ∃ v, ∀ i, v ∉ X i)
    (hforth : ∀ u v, ¬ RF (s059toF X u) (s059toF X v) → x (u, v) = false)
    (hback : ∀ u t, RF (s059toF X u) t → ∃ v, s059toF X v = t ∧ x (u, v) = true) :
    Function.Surjective (s059toF X) ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF (s059toF X) := by
  refine ⟨fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · rcases t with _ | i
    · obtain ⟨v, hv⟩ := hA; exact ⟨v, s059toF_none hv⟩
    · obtain ⟨v, hv⟩ := hne i; exact ⟨v, s059toF_some hX hv⟩
  · by_contra h
    rw [hforth u v h] at huv; exact Bool.false_ne_true huv
  · obtain ⟨v, hv, hx⟩ := hback u t ht
    exact ⟨v, hx, hv⟩

/-- The non-central points of `s059toF X` are the points of the clusters. -/
lemma s165_toF_noncentral {n m : ℕ} (X : Fin m → Finset (Fin n)) :
    (univ.filter fun z => s059toF X z ≠ none) ⊆ univ.biUnion X := by
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz
  by_contra h
  simp only [mem_biUnion, mem_univ, true_and, not_exists] at h
  exact hz (s059toF_none h)

open Filter Topology in
/-- `K L^j ≤ c n` eventually (`L = log₂ n`), for every `c > 0`. -/
lemma s165_L_pow_le (j : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, K * s059L n ^ j ≤ c * n := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ j / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
  have h1 := (h0.comp tendsto_natCast_atTop_atTop).const_mul (|K| / Real.log 2 ^ j)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hc), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : s059L n ^ j = Real.log n ^ j / Real.log 2 ^ j := by
    rw [s059L, Real.logb, div_pow]
  simp only [Function.comp, one_mul, add_zero] at hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  calc K * s059L n ^ j ≤ |K| * s059L n ^ j := by
        gcongr
        · rw [hL]; positivity
        · exact le_abs_self K
    _ = (|K| / Real.log 2 ^ j * (Real.log n ^ j / n)) * n := by
        rw [hL]; field_simp
    _ ≤ c * n := by gcongr

end Modal.Random
