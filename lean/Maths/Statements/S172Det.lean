import Maths.Statements.S189c
import Maths.Statements.S198

/-!
# S172, the deterministic part (monograph Theorem 10.21, `thm:almost-no-axiom-frames`, Step 2
and Step 4 of the proof of (a))

Labelled frames with `k` non-central points are `e : Fin k × Fin k → Bool` read as
`s198Frame e` (central point `none`, `some u → some v` iff `e (u, v)`). Fix a set `T` of
non-central points and numbers `j, g`. For `w ∉ T` the *data* of `w` (`s172Data T e w`) is the pair
(pattern `a_w = {s ∈ T : w → s}`, miss set `M_w = {s ∈ T : s ↛ w}`); everything in this file
except (G3) is a function of the data `D`, so of the arrows with one end in `T`.

* `w` is *bad* if `M_w = ∅` and `a_w ≠ T`; (G1) no `w ∉ T` is bad (`s172G1`).
* `C_a ∩ Ξ_s` is `s172CX T D a s`; `Σ⁰ = s172Sig0 T j` a fixed `j`-subset of `T`;
  `U_a = s172U T j D a` the points of `C_a` with `M_w ∩ Σ⁰ = ∅`;
  `Σ_a = Σ⁰ ∪ {min M_u : u ∈ U_a}` (`s172SigA`).
* (G2) (`s172G2`): for every `a ⊊ T` and `s ∈ T`, (i) `2jg ≤ |C_a ∩ Ξ_s|`, (ii) `|U_a| ≤ j`.
  (The book has `ω/5` in (i); the construction uses only `|Σ_a| g ≤ |C_a ∩ Ξ_s|`.)
* The reserved sets `R_{a,s}` (`s172Res`): pairwise disjoint `g`-subsets of `C_a ∩ Ξ_s`, `s ∈ Σ_a`,
  which exist under (G2) (`s172_reserve`, `s172_res_spec`).
* The group of `w ∉ T` with `a_w ≠ T` is `(a_w, σ(w))` (`s172Sig`): the `s` it is reserved for, or
  else some `s ∈ Σ_a ∩ M_w`.
* (G3) (`s172G3`): every `w ∉ T` has an arrow to a point `v ≠ w` of every reserved set `R_{a,s}`
  (`a ⊊ T`, `s ∈ Σ_a`). It implies the book's (G3) (`R_{a,s} ⊆ G_{a,s}`), and uses no loop.

**Theorem (Step 4).** `s172_cong`: if `T ≠ ∅`, `1 ≤ j ≤ |T|`, `2 ≤ g` and (G1), (G2), (G3) hold,
the division into `A = {x} ∪ C_T`, the singletons `{s}`, `s ∈ T`, and the groups (`s172Div`) is a
congruence of `s198Frame e`, proper (`s197Proper`), and its quotient has no sink. So
(`s172_not_axiom`) `s198Frame e` is not an axiom frame for any `0 < p < 1` (Theorem 99 for the
quotient, through `s189c_not_axiom_of`). `s172SC` is the event "a proper congruence whose quotient
has no sink"; `s172_SC_of` gives it from (G1)–(G3).

**Deviations.** The groups are the book's; the book's (G3) is replaced by the stronger condition on
the reserved sets only; in the no-sink argument a singleton `{s}` is missed by a group in the cell
`a = ∅` (the book: any cell with `a(s) = 0`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225

variable {k : ℕ}

/-- The pattern `a_w`: the points of `T` that `w` sees. -/
def s172Pat (T : Finset (Fin k)) (e : Fin k × Fin k → Bool) (w : Fin k) : Finset (Fin k) :=
  T.filter fun s => e (w, s) = true

/-- The miss set `M_w`: the points of `T` that do not see `w`. -/
def s172Miss (T : Finset (Fin k)) (e : Fin k × Fin k → Bool) (w : Fin k) : Finset (Fin k) :=
  T.filter fun s => e (s, w) = false

/-- The data of the points: `(a_w, M_w)` for `w ∉ T`, `(∅, ∅)` for `w ∈ T`. -/
def s172Data (T : Finset (Fin k)) (e : Fin k × Fin k → Bool) (w : Fin k) :
    Finset (Fin k) × Finset (Fin k) :=
  if w ∈ T then (∅, ∅) else (s172Pat T e w, s172Miss T e w)

/-- Data of the points. -/
abbrev s172D (k : ℕ) := Fin k → Finset (Fin k) × Finset (Fin k)

/-- `w` is bad: `M_w = ∅` and `a_w ≠ T`. -/
def s172Bad (T : Finset (Fin k)) (D : s172D k) (w : Fin k) : Prop :=
  (D w).2 = ∅ ∧ (D w).1 ≠ T

/-- (G1): no point outside `T` is bad. -/
def s172G1 (T : Finset (Fin k)) (D : s172D k) : Prop := ∀ w, w ∉ T → ¬ s172Bad T D w

/-- `C_a ∩ Ξ_s`. -/
def s172CX (T : Finset (Fin k)) (D : s172D k) (a : Finset (Fin k)) (s : Fin k) :
    Finset (Fin k) :=
  (univ \ T).filter fun w => (D w).1 = a ∧ s ∈ (D w).2

open Classical in
/-- `Σ⁰`: a fixed `j`-subset of `T` (all of `T` if `j > |T|`). -/
noncomputable def s172Sig0 (T : Finset (Fin k)) (j : ℕ) : Finset (Fin k) :=
  if h : j ≤ T.card then Classical.choose (exists_subset_card_eq h) else T

lemma s172Sig0_sub (T : Finset (Fin k)) (j : ℕ) : s172Sig0 T j ⊆ T := by
  unfold s172Sig0
  split_ifs with h
  · exact (Classical.choose_spec (exists_subset_card_eq h)).1
  · exact subset_refl _

lemma s172Sig0_card {T : Finset (Fin k)} {j : ℕ} (h : j ≤ T.card) : (s172Sig0 T j).card = j := by
  unfold s172Sig0
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec (exists_subset_card_eq h)).2

/-- `U_a`: the points of `C_a` missed by no point of `Σ⁰`. -/
noncomputable def s172U (T : Finset (Fin k)) (j : ℕ) (D : s172D k) (a : Finset (Fin k)) :
    Finset (Fin k) :=
  (univ \ T).filter fun w => (D w).1 = a ∧ Disjoint (D w).2 (s172Sig0 T j)

/-- A point of `M` (its least one), or `w` if `M = ∅`. -/
def s172Pick (M : Finset (Fin k)) (w : Fin k) : Fin k :=
  if h : M.Nonempty then M.min' h else w

lemma s172Pick_mem {M : Finset (Fin k)} (h : M.Nonempty) (w : Fin k) : s172Pick M w ∈ M := by
  unfold s172Pick; simp only [h, ↓reduceDIte]; exact min'_mem _ _

/-- `Σ_a = Σ⁰ ∪ {min M_u : u ∈ U_a}`. -/
noncomputable def s172SigA (T : Finset (Fin k)) (j : ℕ) (D : s172D k) (a : Finset (Fin k)) :
    Finset (Fin k) :=
  s172Sig0 T j ∪ (s172U T j D a).image fun u => s172Pick (D u).2 u

/-- (G2): (i) `2jg ≤ |C_a ∩ Ξ_s|` and (ii) `|U_a| ≤ j`, for `a ⊊ T`, `s ∈ T`. -/
noncomputable def s172G2 (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) : Prop :=
  ∀ a ∈ T.powerset, a ≠ T →
    (∀ s ∈ T, 2 * j * g ≤ (s172CX T D a s).card) ∧ (s172U T j D a).card ≤ j

/-- A valid reservation for the cell `a`. -/
noncomputable def s172ResOK (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (a : Finset (Fin k))
    (R : Fin k → Finset (Fin k)) : Prop :=
  (∀ s ∈ s172SigA T j D a, R s ⊆ s172CX T D a s ∧ (R s).card = g) ∧
    ∀ s ∈ s172SigA T j D a, ∀ s' ∈ s172SigA T j D a, s ≠ s' → Disjoint (R s) (R s')

open Classical in
/-- The reserved sets `R_{a,s}`. -/
noncomputable def s172Res (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (a : Finset (Fin k)) :
    Fin k → Finset (Fin k) :=
  if h : ∃ R, s172ResOK T j g D a R then Classical.choose h else fun _ => ∅

open Classical in
/-- The second component `σ(w)` of the group of `w`. -/
noncomputable def s172Sig (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (w : Fin k) : Fin k :=
  if h : ∃ s ∈ s172SigA T j D (D w).1, w ∈ s172Res T j g D (D w).1 s then Classical.choose h
  else s172Pick (s172SigA T j D (D w).1 ∩ (D w).2) w

open Classical in
/-- The blocks: `none` for `A`, `inl s` for `{s}`, `inr (a, σ)` for a group. -/
noncomputable def s172Lab (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) :
    Option (Fin k) → Option (Fin k ⊕ (Finset (Fin k) × Fin k))
  | none => none
  | some w => if w ∈ T then some (.inl w) else if (D w).1 = T then none
      else some (.inr ((D w).1, s172Sig T j g D w))

/-- The division into blocks. -/
noncomputable def s172Div (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) :
    Setoid (Option (Fin k)) := s197Div (s172Lab T j g D)

/-- (G3): every `w ∉ T` sees a point `v ≠ w` of every reserved set. -/
noncomputable def s172G3 (T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (e : Fin k × Fin k → Bool) :
    Prop :=
  ∀ w, w ∉ T → ∀ a ∈ T.powerset, a ≠ T → ∀ s ∈ s172SigA T j D a,
    ∃ v ∈ s172Res T j g D a s, v ≠ w ∧ e (w, v) = true

/-- The event: a proper congruence whose quotient has no sink. -/
def s172SC (e : Fin k × Fin k → Bool) : Prop :=
  ∃ θ : Setoid (Option (Fin k)), IsCongruence (s198Frame e) θ ∧ s197Proper θ ∧
    ∀ B : Quotient θ, B ≠ Quotient.mk _ none →
      ∃ C, C ≠ Quotient.mk _ none ∧ ¬ quotRel (s198Frame e) θ C B

/-! ## Reservations -/

/-- **Reservation**: if every `A s`, `s ∈ S`, has at least `|S| g` points, there are pairwise
disjoint `g`-subsets `R s ⊆ A s`. -/
theorem s172_reserve {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (A : α → Finset β) (g : ℕ) (h : ∀ s ∈ S, S.card * g ≤ (A s).card) :
    ∃ R : α → Finset β, (∀ s ∈ S, R s ⊆ A s ∧ (R s).card = g) ∧
      ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → Disjoint (R s) (R s') := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert s0 S hs0 ih =>
    have hc : (insert s0 S).card = S.card + 1 := card_insert_of_notMem hs0
    obtain ⟨R, hR, hd⟩ := ih fun s hs => by
      have := h s (mem_insert_of_mem hs)
      rw [hc] at this
      nlinarith
    set U := S.biUnion R
    have hU : U.card ≤ S.card * g := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun s hs => (hR s hs).2, sum_const, smul_eq_mul]
    have h0 := h s0 (mem_insert_self _ _)
    rw [hc] at h0
    have hfree : g ≤ (A s0 \ U).card := by
      have := le_card_sdiff U (A s0)
      have : S.card * g + g ≤ (A s0).card := by nlinarith
      omega
    obtain ⟨R0, hR0, hR0c⟩ := exists_subset_card_eq hfree
    refine ⟨fun s => if s = s0 then R0 else R s, fun s hs => ?_, fun s hs s' hs' hne => ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      · simp only [↓reduceIte]
        exact ⟨hR0.trans sdiff_subset, hR0c⟩
      · have : s ≠ s0 := fun h => hs0 (h ▸ hs)
        simp only [this, ↓reduceIte]
        exact hR s hs
    · have hdisj0 : ∀ s ∈ S, Disjoint R0 (R s) := fun s hs =>
        disjoint_left.2 fun v hv hv' =>
          (mem_sdiff.1 (hR0 hv)).2 (mem_biUnion.2 ⟨s, hs, hv'⟩)
      by_cases h1 : s = s0 <;> by_cases h2 : s' = s0
      · exact absurd (h1.trans h2.symm) hne
      · have hs'' : s' ∈ S := (mem_insert.1 hs').resolve_left h2
        simp only [h1, h2, ↓reduceIte]
        exact hdisj0 s' hs''
      · have hs'' : s ∈ S := (mem_insert.1 hs).resolve_left h1
        simp only [h1, h2, ↓reduceIte]
        exact (hdisj0 s hs'').symm
      · simp only [h1, h2, ↓reduceIte]
        exact hd s ((mem_insert.1 hs).resolve_left h1) s' ((mem_insert.1 hs').resolve_left h2) hne

section det

variable {T : Finset (Fin k)} {j g : ℕ} {D : s172D k}

lemma s172Data_out {e : Fin k × Fin k → Bool} {w : Fin k} (hw : w ∉ T) :
    s172Data T e w = (s172Pat T e w, s172Miss T e w) := by simp [s172Data, hw]

lemma s172Data_sub (e : Fin k × Fin k → Bool) (w : Fin k) :
    (s172Data T e w).1 ⊆ T ∧ (s172Data T e w).2 ⊆ T := by
  unfold s172Data
  split_ifs
  · simp
  · exact ⟨filter_subset _ _, filter_subset _ _⟩

lemma s172_mem_pat {e : Fin k × Fin k → Bool} {w s : Fin k} (hw : w ∉ T) :
    s ∈ (s172Data T e w).1 ↔ s ∈ T ∧ e (w, s) = true := by
  rw [s172Data_out hw]; simp [s172Pat]

lemma s172_mem_miss {e : Fin k × Fin k → Bool} {w s : Fin k} (hw : w ∉ T) :
    s ∈ (s172Data T e w).2 ↔ s ∈ T ∧ e (s, w) = false := by
  rw [s172Data_out hw]; simp [s172Miss]

lemma s172Sig0_card_le (T : Finset (Fin k)) (j : ℕ) : (s172Sig0 T j).card ≤ j := by
  by_cases h : j ≤ T.card
  · rw [s172Sig0_card h]
  · unfold s172Sig0; simp only [h, ↓reduceDIte]; omega

lemma s172_miss_ne (h1 : s172G1 T D) {w : Fin k} (hw : w ∉ T) (ha : (D w).1 ≠ T) :
    (D w).2.Nonempty := by
  by_contra h
  exact h1 w hw ⟨not_nonempty_iff_eq_empty.1 h, ha⟩

lemma s172SigA_sub (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D) {a : Finset (Fin k)}
    (ha : a ≠ T) : s172SigA T j D a ⊆ T := by
  intro s hs
  rcases mem_union.1 hs with hs | hs
  · exact s172Sig0_sub T j hs
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
    obtain ⟨hu1, hu2, -⟩ := mem_filter.1 hu
    have huT : u ∉ T := (mem_sdiff.1 hu1).2
    exact hD u (s172Pick_mem (s172_miss_ne h1 huT (hu2 ▸ ha)) u)

lemma s172SigA_card (a : Finset (Fin k)) (h : (s172U T j D a).card ≤ j) :
    (s172SigA T j D a).card ≤ 2 * j := by
  refine (card_union_le _ _).trans ?_
  have := s172Sig0_card_le T j
  have := card_image_le (s := s172U T j D a) (f := fun u => s172Pick (D u).2 u)
  omega

lemma s172_res_spec (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D) (h2 : s172G2 T j g D)
    {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) :
    s172ResOK T j g D a (s172Res T j g D a) := by
  classical
  obtain ⟨hi, hii⟩ := h2 a haT ha
  have hex : ∃ R, s172ResOK T j g D a R := by
    refine s172_reserve (s172SigA T j D a) (s172CX T D a) g fun s hs => ?_
    have hc := s172SigA_card (j := j) (D := D) a hii
    have := hi s (s172SigA_sub hD h1 ha hs)
    calc (s172SigA T j D a).card * g ≤ (2 * j) * g := Nat.mul_le_mul_right _ hc
      _ ≤ _ := this
  unfold s172Res
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma s172Sig_spec (hD1 : ∀ w, (D w).1 ⊆ T) (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D)
    (h2 : s172G2 T j g D) {w : Fin k} (hw : w ∉ T) (ha : (D w).1 ≠ T) :
    s172Sig T j g D w ∈ s172SigA T j D (D w).1 ∧ s172Sig T j g D w ∈ (D w).2 := by
  classical
  unfold s172Sig
  split_ifs with h
  · obtain ⟨hs, hR⟩ := Classical.choose_spec h
    refine ⟨hs, ?_⟩
    have hok := s172_res_spec hD h1 h2 (mem_powerset.2 (hD1 w)) ha
    exact (mem_filter.1 ((hok.1 _ hs).1 hR)).2.2
  · have hne : (s172SigA T j D (D w).1 ∩ (D w).2).Nonempty := by
      by_cases hdis : Disjoint (D w).2 (s172Sig0 T j)
      · have hwU : w ∈ s172U T j D (D w).1 := mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hw⟩, rfl, hdis⟩
        refine ⟨s172Pick (D w).2 w, mem_inter.2 ⟨mem_union_right _ (mem_image.2 ⟨w, hwU, rfl⟩),
          s172Pick_mem (s172_miss_ne h1 hw ha) w⟩⟩
      · obtain ⟨s, hs1, hs2⟩ := not_disjoint_iff.1 hdis
        exact ⟨s, mem_inter.2 ⟨mem_union_left _ hs2, hs1⟩⟩
    have := s172Pick_mem hne w
    exact ⟨(mem_inter.1 this).1, (mem_inter.1 this).2⟩

/-- A point of a reserved set lies in its group. -/
lemma s172_lab_res (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D)
    (h2 : s172G2 T j g D) {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) {s : Fin k}
    (hs : s ∈ s172SigA T j D a) {v : Fin k} (hv : v ∈ s172Res T j g D a s) :
    s172Lab T j g D (some v) = some (.inr (a, s)) := by
  classical
  have hok := s172_res_spec hD h1 h2 haT ha
  obtain ⟨hv1, hv2, -⟩ := mem_filter.1 ((hok.1 s hs).1 hv)
  have hvT : v ∉ T := (mem_sdiff.1 hv1).2
  subst hv2
  have hsig : s172Sig T j g D v = s := by
    unfold s172Sig
    have h : ∃ s ∈ s172SigA T j D (D v).1, v ∈ s172Res T j g D (D v).1 s := ⟨s, hs, hv⟩
    simp only [h, ↓reduceDIte]
    obtain ⟨hs', hR'⟩ := Classical.choose_spec h
    by_contra hne
    exact disjoint_left.1 (hok.2 _ hs' s hs hne) hR' hv
  simp only [s172Lab, hvT, ↓reduceIte, ha, hsig]

lemma s172_lab_none {c : Option (Fin k)} (h : s172Lab T j g D c = none) :
    c = none ∨ ∃ w, c = some w ∧ w ∉ T ∧ (D w).1 = T := by
  rcases c with _ | w
  · exact Or.inl rfl
  · right
    refine ⟨w, rfl, ?_⟩
    by_cases hw : w ∈ T <;> by_cases hp : (D w).1 = T <;> simp_all [s172Lab]

lemma s172_lab_inl {c : Option (Fin k)} {s : Fin k} (h : s172Lab T j g D c = some (.inl s)) :
    c = some s ∧ s ∈ T := by
  rcases c with _ | w
  · simp [s172Lab] at h
  · by_cases hw : w ∈ T <;> by_cases hp : (D w).1 = T <;> simp_all [s172Lab]

lemma s172_lab_inr {c : Option (Fin k)} {a : Finset (Fin k)} {s : Fin k}
    (h : s172Lab T j g D c = some (.inr (a, s))) :
    ∃ w, c = some w ∧ w ∉ T ∧ (D w).1 ≠ T ∧ (D w).1 = a ∧ s172Sig T j g D w = s := by
  rcases c with _ | w
  · simp [s172Lab] at h
  · refine ⟨w, rfl, ?_⟩
    by_cases hw : w ∈ T <;> by_cases hp : (D w).1 = T <;> simp_all [s172Lab]

lemma s172_lab_mem (w : Fin k) (hw : w ∈ T) : s172Lab T j g D (some w) = some (.inl w) := by
  simp [s172Lab, hw]

lemma s172_lab_full (w : Fin k) (hw : w ∉ T) (hp : (D w).1 = T) :
    s172Lab T j g D (some w) = none := by
  simp [s172Lab, hw, hp]

lemma s172_lab_grp (w : Fin k) (hw : w ∉ T) (hp : (D w).1 ≠ T) :
    s172Lab T j g D (some w) = some (.inr ((D w).1, s172Sig T j g D w)) := by
  simp [s172Lab, hw, hp]

variable {e : Fin k × Fin k → Bool}

/-- A point outside `T` sees every group. -/
lemma s172_sees_group (h1 : s172G1 T (s172Data T e)) (h2 : s172G2 T j g (s172Data T e))
    (h3 : s172G3 T j g (s172Data T e) e) {w' : Fin k} (hw' : w' ∉ T) {y : Fin k} (hy : y ∉ T)
    (hp : (s172Data T e y).1 ≠ T) :
    ∃ v', s198Frame e (some w') v' ∧
      s172Lab T j g (s172Data T e) (some y) = s172Lab T j g (s172Data T e) v' := by
  have hD1 : ∀ w, (s172Data T e w).1 ⊆ T := fun w => (s172Data_sub e w).1
  have hD2 : ∀ w, (s172Data T e w).2 ⊆ T := fun w => (s172Data_sub e w).2
  obtain ⟨hσ, -⟩ := s172Sig_spec hD1 hD2 h1 h2 hy hp
  obtain ⟨v0, hv0, -, he⟩ := h3 w' hw' _ (mem_powerset.2 (hD1 y)) hp _ hσ
  refine ⟨some v0, he, ?_⟩
  rw [s172_lab_grp y hy hp, s172_lab_res hD2 h1 h2 (mem_powerset.2 (hD1 y)) hp hσ hv0]

/-- **Step 4**: the division is a proper congruence whose quotient has no sink. -/
theorem s172_cong (hT : T.Nonempty) (hj1 : 1 ≤ j) (hjT : j ≤ T.card) (hg : 2 ≤ g)
    (h1 : s172G1 T (s172Data T e)) (h2 : s172G2 T j g (s172Data T e))
    (h3 : s172G3 T j g (s172Data T e) e) :
    IsCongruence (s198Frame e) (s172Div T j g (s172Data T e)) ∧
      s197Proper (s172Div T j g (s172Data T e)) ∧
      ∀ B : Quotient (s172Div T j g (s172Data T e)), B ≠ Quotient.mk _ none →
        ∃ C, C ≠ Quotient.mk _ none ∧
          ¬ quotRel (s198Frame e) (s172Div T j g (s172Data T e)) C B := by
  classical
  set D := s172Data T e with hDdef
  have hD1 : ∀ w, (D w).1 ⊆ T := fun w => (s172Data_sub e w).1
  have hD2 : ∀ w, (D w).2 ⊆ T := fun w => (s172Data_sub e w).2
  -- a group in the cell `∅` with two points
  obtain ⟨s0, hs0⟩ : (s172Sig0 T j).Nonempty := by
    rw [← card_pos, s172Sig0_card hjT]; omega
  have h0T : (∅ : Finset (Fin k)) ∈ T.powerset := empty_mem_powerset T
  have h0ne : (∅ : Finset (Fin k)) ≠ T := fun h => by rw [← h] at hT; simp at hT
  have hs0A : s0 ∈ s172SigA T j D ∅ := mem_union_left _ hs0
  have hok := s172_res_spec hD2 h1 h2 h0T h0ne
  have hRc : (s172Res T j g D ∅ s0).card = g := (hok.1 s0 hs0A).2
  obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.1 (by omega : 1 < (s172Res T j g D ∅ s0).card)
  have hlab1 := s172_lab_res hD2 h1 h2 h0T h0ne hs0A hv1
  have hlab2 := s172_lab_res hD2 h1 h2 h0T h0ne hs0A hv2
  obtain ⟨t0, ht0⟩ := hT
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro u u' v huu' huv
    change s172Lab T j g D u = s172Lab T j g D u' at huu'
    show ∃ v', _ ∧ s172Lab T j g D v = s172Lab T j g D v'
    rcases u' with _ | w'
    · exact ⟨v, trivial, rfl⟩
    by_cases hw'T : w' ∈ T
    · rw [s172_lab_mem w' hw'T] at huu'
      obtain ⟨rfl, -⟩ := s172_lab_inl huu'
      exact ⟨v, huv, rfl⟩
    rcases v with _ | y
    · exact ⟨none, trivial, rfl⟩
    by_cases hyT : y ∈ T
    · refine ⟨some y, ?_, rfl⟩
      show e (w', y) = true
      by_cases hp' : (D w').1 = T
      · have : y ∈ (D w').1 := by rw [hp']; exact hyT
        exact ((s172_mem_pat hw'T).1 this).2
      · rw [s172_lab_grp w' hw'T hp'] at huu'
        obtain ⟨w, rfl, hwT, -, hwa, -⟩ := s172_lab_inr huu'
        have hwy : e (w, y) = true := huv
        have : y ∈ (D w).1 := (s172_mem_pat hwT).2 ⟨hyT, hwy⟩
        rw [hwa] at this
        exact ((s172_mem_pat hw'T).1 this).2
    by_cases hpy : (D y).1 = T
    · exact ⟨none, trivial, by rw [s172_lab_full y hyT hpy]; rfl⟩
    · exact s172_sees_group h1 h2 h3 hw'T hyT hpy
  · intro h
    have : s172Lab T j g D none = s172Lab T j g D (some t0) := h none (some t0)
    rw [s172_lab_mem t0 ht0] at this
    simp [s172Lab] at this
  · intro h
    have := h (some v1) (some v2) (show s172Lab T j g D _ = s172Lab T j g D _ by
      rw [hlab1, hlab2])
    exact hv12 (Option.some_injective _ this)
  · intro B hB
    induction B using Quotient.inductionOn with
    | h u =>
      rcases u with _ | y
      · exact absurd rfl hB
      by_cases hyT : y ∈ T
      · refine ⟨Quotient.mk _ (some v1), fun h => ?_, ?_⟩
        · have h' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact h
          rw [hlab1] at h'
          simp [s172Lab] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact hc
          have hb' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact hb
          rw [hlab1] at hc'
          rw [s172_lab_mem y hyT] at hb'
          obtain ⟨rfl, -⟩ := s172_lab_inl hb'
          obtain ⟨w, rfl, hwT, -, hwa, -⟩ := s172_lab_inr hc'
          have hwy : e (w, y) = true := hcb
          have : y ∈ (D w).1 := (s172_mem_pat hwT).2 ⟨hyT, hwy⟩
          rw [hwa] at this
          simp at this
      by_cases hpy : (D y).1 = T
      · exfalso
        apply hB
        exact Quotient.sound (show s172Lab T j g D _ = s172Lab T j g D _ by
          rw [s172_lab_full y hyT hpy]; rfl)
      · obtain ⟨-, hσm⟩ := s172Sig_spec hD1 hD2 h1 h2 hyT hpy
        set σ := s172Sig T j g D y
        have hσT : σ ∈ T := hD2 y hσm
        refine ⟨Quotient.mk _ (some σ), fun h => ?_, ?_⟩
        · have h' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact h
          rw [s172_lab_mem σ hσT] at h'
          simp [s172Lab] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact hc
          have hb' : s172Lab T j g D _ = s172Lab T j g D _ := Quotient.exact hb
          rw [s172_lab_mem σ hσT] at hc'
          rw [s172_lab_grp y hyT hpy] at hb'
          obtain ⟨rfl, -⟩ := s172_lab_inl hc'
          obtain ⟨w, rfl, hwT, hwp, -, hws⟩ := s172_lab_inr hb'
          obtain ⟨-, hm⟩ := s172Sig_spec hD1 hD2 h1 h2 hwT hwp
          rw [hws] at hm
          have h1' := ((s172_mem_miss hwT).1 hm).2
          have hcb' : e (σ, w) = true := hcb
          rw [h1'] at hcb'
          exact absurd hcb' (by decide)

/-- (G1)–(G3) give a proper congruence whose quotient has no sink. -/
theorem s172_SC_of (hT : T.Nonempty) (hj1 : 1 ≤ j) (hjT : j ≤ T.card) (hg : 2 ≤ g)
    (h1 : s172G1 T (s172Data T e)) (h2 : s172G2 T j g (s172Data T e))
    (h3 : s172G3 T j g (s172Data T e) e) : s172SC e := by
  obtain ⟨hc, hp, hs⟩ := s172_cong hT hj1 hjT hg h1 h2 h3
  exact ⟨_, hc, hp, hs⟩

/-- A frame with a proper congruence whose quotient has no sink is not an axiom frame. -/
theorem s172_not_axiom_of_SC {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : s172SC e) :
    ¬ s168Axiom p (s198Frame e) := by
  obtain ⟨θ, hc, hp, hs⟩ := h
  exact s189c_not_axiom_of hp0 hp1 (s198Frame_central e) hc hp hs


end det

end Modal
