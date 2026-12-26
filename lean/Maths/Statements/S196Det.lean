import Maths.Statements.S172Det

/-!
# S196, stage 1: Lemma A with the reserved sets in `Q` (monograph Theorem 10.25,
`thm:axiom-share-upper`, the groups of a good `T` and `lem:196-congruence`)

Notation of `S172Det.lean`: labelled frames `e : Fin k × Fin k → Bool` read as `s198Frame e`;
for a set `T` the data `D = s172Data T e` (`(a_w, M_w)` for `w ∉ T`), `C_a ∩ Ξ_s = s172CX T D a s`,
`Σ⁰ = s172Sig0 T j`, `U_a = s172U T j D a`, `Σ_a = s172SigA T j D a`.

Theorem 196 takes the reserved points of the groups in a fixed set `Q` of points (the points
outside all pools). Here, for any `Q : Finset (Fin k)`:

* `s196CXQ Q T D a s = C_a ∩ Ξ_s ∩ Q`;
* (G2) with `Q` (`s196G2`): for every `a ⊊ T` and `s ∈ T`, (i) `2jg ≤ |C_a ∩ Ξ_s ∩ Q|` and
  (ii) `|U_a| ≤ j` (the book's (i) is `|C_a ∩ Ξ_s ∩ Q| ≥ ω/5`; with `j = ⌊ω/(10g)⌋` this implies
  `2jg ≤ ω/5`, and the construction uses only `|Σ_a| g ≤ |C_a ∩ Ξ_s ∩ Q|`);
* the reserved sets `G°_{a,s} = s196Res Q T j g D a s` (`a ⊊ T`, `s ∈ Σ_a`): pairwise disjoint
  `g`-subsets of `C_a ∩ Ξ_s ∩ Q` (`s196_res_spec`, under (G1) and (G2));
* the groups: `w ∉ T` with `a_w ≠ T` is in the group `(a_w, σ(w))` (`s196Sig`), `σ(w)` the `s` it
  is reserved for, or else some `s ∈ Σ_a ∩ M_w`; the division `s196Div` into
  `A = {x} ∪ C_T`, the singletons `{s}`, `s ∈ T`, and the groups;
* (G3) with `Q` (`s196G3`): every `w ∉ T` has an arrow to a point `v ≠ w` of every reserved set.

All of these except (G3) are functions of the data `D` only (by definition).

**Theorem** (`s196_cong`, the book's `lem:196-congruence`). If `T ≠ ∅`, `1 ≤ j ≤ |T|`, `2 ≤ g`,
and (G1), (G2) with `Q`, (G3) with `Q` hold, then `s196Div` is a proper congruence of
`s198Frame e` whose quotient has no sink; so `s172SC e` (`s196_SC_of`).

Also: `s196_res_sub` (`G°_{a,s} ⊆ C_a ∩ Ξ_s ∩ Q`, card `g`), `s196_res_disj`,
`s196_notG3_iff` (the witness form of `¬(G3)`: some `u ∉ T`, a cell `a ⊊ T`, `s ∈ Σ_a` with
no arrow from `u` to `G°_{a,s} \ {u}`), `s196_G2_mono` (`(G2)` with `Q` implies the
`(G2)` of `S172Det.lean`), `s196_G3_congr` ((G3) does not look at loops).

**Deviations.** As in `S172Det.lean`: the book's (G3) (every `w ∉ T` sees every group) is
replaced by the stronger condition on the reserved sets only, which is what the book's
witnesses in Step 3 use; in the no-sink argument a singleton `{s}` is missed by a group in the
cell `a = ∅`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225

variable {k : ℕ}

/-- `C_a ∩ Ξ_s ∩ Q`. -/
def s196CXQ (Q T : Finset (Fin k)) (D : s172D k) (a : Finset (Fin k)) (s : Fin k) :
    Finset (Fin k) :=
  s172CX T D a s ∩ Q

/-- (G2) with `Q`: (i) `2jg ≤ |C_a ∩ Ξ_s ∩ Q|` and (ii) `|U_a| ≤ j`, for `a ⊊ T`, `s ∈ T`. -/
noncomputable def s196G2 (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) : Prop :=
  ∀ a ∈ T.powerset, a ≠ T →
    (∀ s ∈ T, 2 * j * g ≤ (s196CXQ Q T D a s).card) ∧ (s172U T j D a).card ≤ j

/-- A valid reservation in `Q` for the cell `a`. -/
noncomputable def s196ResOK (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (a : Finset (Fin k))
    (R : Fin k → Finset (Fin k)) : Prop :=
  (∀ s ∈ s172SigA T j D a, R s ⊆ s196CXQ Q T D a s ∧ (R s).card = g) ∧
    ∀ s ∈ s172SigA T j D a, ∀ s' ∈ s172SigA T j D a, s ≠ s' → Disjoint (R s) (R s')

open Classical in
/-- The reserved sets `G°_{a,s}` (in `Q`). -/
noncomputable def s196Res (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (a : Finset (Fin k)) :
    Fin k → Finset (Fin k) :=
  if h : ∃ R, s196ResOK Q T j g D a R then Classical.choose h else fun _ => ∅

open Classical in
/-- The second component `σ(w)` of the group of `w`. -/
noncomputable def s196Sig (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (w : Fin k) : Fin k :=
  if h : ∃ s ∈ s172SigA T j D (D w).1, w ∈ s196Res Q T j g D (D w).1 s then Classical.choose h
  else s172Pick (s172SigA T j D (D w).1 ∩ (D w).2) w

open Classical in
/-- The blocks: `none` for `A`, `inl s` for `{s}`, `inr (a, σ)` for a group. -/
noncomputable def s196Lab (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) :
    Option (Fin k) → Option (Fin k ⊕ (Finset (Fin k) × Fin k))
  | none => none
  | some w => if w ∈ T then some (.inl w) else if (D w).1 = T then none
      else some (.inr ((D w).1, s196Sig Q T j g D w))

/-- The division into blocks. -/
noncomputable def s196Div (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) :
    Setoid (Option (Fin k)) := s197Div (s196Lab Q T j g D)

/-- (G3) with `Q`: every `w ∉ T` sees a point `v ≠ w` of every reserved set. -/
noncomputable def s196G3 (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k)
    (e : Fin k × Fin k → Bool) : Prop :=
  ∀ w, w ∉ T → ∀ a ∈ T.powerset, a ≠ T → ∀ s ∈ s172SigA T j D a,
    ∃ v ∈ s196Res Q T j g D a s, v ≠ w ∧ e (w, v) = true

section det

variable {Q T : Finset (Fin k)} {j g : ℕ} {D : s172D k}

lemma s196CXQ_sub (Q T : Finset (Fin k)) (D : s172D k) (a : Finset (Fin k)) (s : Fin k) :
    s196CXQ Q T D a s ⊆ s172CX T D a s := inter_subset_left

/-- (G2) with `Q` implies the (G2) of `S172Det.lean`. -/
lemma s196_G2_mono (h : s196G2 Q T j g D) : s172G2 T j g D := fun a ha hne =>
  ⟨fun s hs => ((h a ha hne).1 s hs).trans (card_le_card (s196CXQ_sub Q T D a s)),
    (h a ha hne).2⟩

lemma s196_res_spec (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D) (h2 : s196G2 Q T j g D)
    {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) :
    s196ResOK Q T j g D a (s196Res Q T j g D a) := by
  classical
  obtain ⟨hi, hii⟩ := h2 a haT ha
  have hex : ∃ R, s196ResOK Q T j g D a R := by
    refine s172_reserve (s172SigA T j D a) (s196CXQ Q T D a) g fun s hs => ?_
    have hc := s172SigA_card (j := j) (D := D) a hii
    have := hi s (s172SigA_sub hD h1 ha hs)
    calc (s172SigA T j D a).card * g ≤ (2 * j) * g := Nat.mul_le_mul_right _ hc
      _ ≤ _ := this
  unfold s196Res
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- The reserved sets: `G°_{a,s} ⊆ C_a ∩ Ξ_s ∩ Q`, with `g` points. -/
theorem s196_res_sub (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D) (h2 : s196G2 Q T j g D)
    {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) {s : Fin k}
    (hs : s ∈ s172SigA T j D a) :
    s196Res Q T j g D a s ⊆ s196CXQ Q T D a s ∧ (s196Res Q T j g D a s).card = g :=
  (s196_res_spec hD h1 h2 haT ha).1 s hs

/-- The reserved sets of one cell are pairwise disjoint. -/
theorem s196_res_disj (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D) (h2 : s196G2 Q T j g D)
    {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) {s s' : Fin k}
    (hs : s ∈ s172SigA T j D a) (hs' : s' ∈ s172SigA T j D a) (hne : s ≠ s') :
    Disjoint (s196Res Q T j g D a s) (s196Res Q T j g D a s') :=
  (s196_res_spec hD h1 h2 haT ha).2 s hs s' hs' hne

lemma s196Sig_spec (hD1 : ∀ w, (D w).1 ⊆ T) (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D)
    (h2 : s196G2 Q T j g D) {w : Fin k} (hw : w ∉ T) (ha : (D w).1 ≠ T) :
    s196Sig Q T j g D w ∈ s172SigA T j D (D w).1 ∧ s196Sig Q T j g D w ∈ (D w).2 := by
  classical
  unfold s196Sig
  split_ifs with h
  · obtain ⟨hs, hR⟩ := Classical.choose_spec h
    refine ⟨hs, ?_⟩
    have hok := s196_res_spec hD h1 h2 (mem_powerset.2 (hD1 w)) ha
    exact (mem_filter.1 (inter_subset_left ((hok.1 _ hs).1 hR))).2.2
  · have hne : (s172SigA T j D (D w).1 ∩ (D w).2).Nonempty := by
      by_cases hdis : Disjoint (D w).2 (s172Sig0 T j)
      · have hwU : w ∈ s172U T j D (D w).1 :=
          mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, hw⟩, rfl, hdis⟩
        refine ⟨s172Pick (D w).2 w, mem_inter.2 ⟨mem_union_right _ (mem_image.2 ⟨w, hwU, rfl⟩),
          s172Pick_mem (s172_miss_ne h1 hw ha) w⟩⟩
      · obtain ⟨s, hs1, hs2⟩ := not_disjoint_iff.1 hdis
        exact ⟨s, mem_inter.2 ⟨mem_union_left _ hs2, hs1⟩⟩
    have := s172Pick_mem hne w
    exact ⟨(mem_inter.1 this).1, (mem_inter.1 this).2⟩

/-- A point of a reserved set lies in its group. -/
lemma s196_lab_res (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D)
    (h2 : s196G2 Q T j g D) {a : Finset (Fin k)} (haT : a ∈ T.powerset) (ha : a ≠ T) {s : Fin k}
    (hs : s ∈ s172SigA T j D a) {v : Fin k} (hv : v ∈ s196Res Q T j g D a s) :
    s196Lab Q T j g D (some v) = some (.inr (a, s)) := by
  classical
  have hok := s196_res_spec hD h1 h2 haT ha
  obtain ⟨hv1, hv2, -⟩ := mem_filter.1 (inter_subset_left ((hok.1 s hs).1 hv))
  have hvT : v ∉ T := (mem_sdiff.1 hv1).2
  subst hv2
  have hsig : s196Sig Q T j g D v = s := by
    unfold s196Sig
    have h : ∃ s ∈ s172SigA T j D (D v).1, v ∈ s196Res Q T j g D (D v).1 s := ⟨s, hs, hv⟩
    simp only [h, ↓reduceDIte]
    obtain ⟨hs', hR'⟩ := Classical.choose_spec h
    by_contra hne
    exact disjoint_left.1 (hok.2 _ hs' s hs hne) hR' hv
  simp only [s196Lab, hvT, ↓reduceIte, ha, hsig]

lemma s196_lab_inl {c : Option (Fin k)} {s : Fin k}
    (h : s196Lab Q T j g D c = some (.inl s)) : c = some s ∧ s ∈ T := by
  rcases c with _ | w
  · simp [s196Lab] at h
  · by_cases hw : w ∈ T <;> by_cases hp : (D w).1 = T <;> simp_all [s196Lab]

lemma s196_lab_inr {c : Option (Fin k)} {a : Finset (Fin k)} {s : Fin k}
    (h : s196Lab Q T j g D c = some (.inr (a, s))) :
    ∃ w, c = some w ∧ w ∉ T ∧ (D w).1 ≠ T ∧ (D w).1 = a ∧ s196Sig Q T j g D w = s := by
  rcases c with _ | w
  · simp [s196Lab] at h
  · refine ⟨w, rfl, ?_⟩
    by_cases hw : w ∈ T <;> by_cases hp : (D w).1 = T <;> simp_all [s196Lab]

lemma s196_lab_mem (w : Fin k) (hw : w ∈ T) : s196Lab Q T j g D (some w) = some (.inl w) := by
  simp [s196Lab, hw]

lemma s196_lab_full (w : Fin k) (hw : w ∉ T) (hp : (D w).1 = T) :
    s196Lab Q T j g D (some w) = none := by
  simp [s196Lab, hw, hp]

lemma s196_lab_grp (w : Fin k) (hw : w ∉ T) (hp : (D w).1 ≠ T) :
    s196Lab Q T j g D (some w) = some (.inr ((D w).1, s196Sig Q T j g D w)) := by
  simp [s196Lab, hw, hp]

variable {e : Fin k × Fin k → Bool}

/-- **The witness form of `¬(G3)`.** -/
theorem s196_notG3_iff :
    ¬ s196G3 Q T j g D e ↔ ∃ u, u ∉ T ∧ ∃ a ∈ T.powerset, a ≠ T ∧ ∃ s ∈ s172SigA T j D a,
      ∀ v ∈ s196Res Q T j g D a s, v ≠ u → e (u, v) = false := by
  unfold s196G3
  simp only [not_forall, not_exists, not_and, Bool.not_eq_true, exists_prop]

/-- (G3) does not look at loops. -/
theorem s196_G3_congr {e' : Fin k × Fin k → Bool} (h : ∀ u v, u ≠ v → e (u, v) = e' (u, v)) :
    s196G3 Q T j g D e ↔ s196G3 Q T j g D e' := by
  unfold s196G3
  constructor
  · intro h3 w hw a ha hne s hs
    obtain ⟨v, hv, hvw, hev⟩ := h3 w hw a ha hne s hs
    exact ⟨v, hv, hvw, by rw [← h w v (Ne.symm hvw)]; exact hev⟩
  · intro h3 w hw a ha hne s hs
    obtain ⟨v, hv, hvw, hev⟩ := h3 w hw a ha hne s hs
    exact ⟨v, hv, hvw, by rw [h w v (Ne.symm hvw)]; exact hev⟩

/-- A point outside `T` sees every group. -/
lemma s196_sees_group (h1 : s172G1 T (s172Data T e)) (h2 : s196G2 Q T j g (s172Data T e))
    (h3 : s196G3 Q T j g (s172Data T e) e) {w' : Fin k} (hw' : w' ∉ T) {y : Fin k} (hy : y ∉ T)
    (hp : (s172Data T e y).1 ≠ T) :
    ∃ v', s198Frame e (some w') v' ∧
      s196Lab Q T j g (s172Data T e) (some y) = s196Lab Q T j g (s172Data T e) v' := by
  have hD1 : ∀ w, (s172Data T e w).1 ⊆ T := fun w => (s172Data_sub e w).1
  have hD2 : ∀ w, (s172Data T e w).2 ⊆ T := fun w => (s172Data_sub e w).2
  obtain ⟨hσ, -⟩ := s196Sig_spec hD1 hD2 h1 h2 hy hp
  obtain ⟨v0, hv0, -, he⟩ := h3 w' hw' _ (mem_powerset.2 (hD1 y)) hp _ hσ
  refine ⟨some v0, he, ?_⟩
  rw [s196_lab_grp y hy hp, s196_lab_res hD2 h1 h2 (mem_powerset.2 (hD1 y)) hp hσ hv0]

/-- **Lemma A with `Q`** (`lem:196-congruence`): the division is a proper congruence whose
quotient has no sink. -/
theorem s196_cong (hT : T.Nonempty) (hj1 : 1 ≤ j) (hjT : j ≤ T.card) (hg : 2 ≤ g)
    (h1 : s172G1 T (s172Data T e)) (h2 : s196G2 Q T j g (s172Data T e))
    (h3 : s196G3 Q T j g (s172Data T e) e) :
    IsCongruence (s198Frame e) (s196Div Q T j g (s172Data T e)) ∧
      s197Proper (s196Div Q T j g (s172Data T e)) ∧
      ∀ B : Quotient (s196Div Q T j g (s172Data T e)), B ≠ Quotient.mk _ none →
        ∃ C, C ≠ Quotient.mk _ none ∧
          ¬ quotRel (s198Frame e) (s196Div Q T j g (s172Data T e)) C B := by
  classical
  set D := s172Data T e with hDdef
  have hD1 : ∀ w, (D w).1 ⊆ T := fun w => (s172Data_sub e w).1
  have hD2 : ∀ w, (D w).2 ⊆ T := fun w => (s172Data_sub e w).2
  obtain ⟨s0, hs0⟩ : (s172Sig0 T j).Nonempty := by
    rw [← card_pos, s172Sig0_card hjT]; omega
  have h0T : (∅ : Finset (Fin k)) ∈ T.powerset := empty_mem_powerset T
  have h0ne : (∅ : Finset (Fin k)) ≠ T := fun h => by rw [← h] at hT; simp at hT
  have hs0A : s0 ∈ s172SigA T j D ∅ := mem_union_left _ hs0
  have hok := s196_res_spec hD2 h1 h2 h0T h0ne
  have hRc : (s196Res Q T j g D ∅ s0).card = g := (hok.1 s0 hs0A).2
  obtain ⟨v1, hv1, v2, hv2, hv12⟩ :=
    one_lt_card.1 (by omega : 1 < (s196Res Q T j g D ∅ s0).card)
  have hlab1 := s196_lab_res hD2 h1 h2 h0T h0ne hs0A hv1
  have hlab2 := s196_lab_res hD2 h1 h2 h0T h0ne hs0A hv2
  obtain ⟨t0, ht0⟩ := hT
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro u u' v huu' huv
    change s196Lab Q T j g D u = s196Lab Q T j g D u' at huu'
    change ∃ v', _ ∧ s196Lab Q T j g D v = s196Lab Q T j g D v'
    rcases u' with _ | w'
    · exact ⟨v, trivial, rfl⟩
    by_cases hw'T : w' ∈ T
    · rw [s196_lab_mem w' hw'T] at huu'
      obtain ⟨rfl, -⟩ := s196_lab_inl huu'
      exact ⟨v, huv, rfl⟩
    rcases v with _ | y
    · exact ⟨none, trivial, rfl⟩
    by_cases hyT : y ∈ T
    · refine ⟨some y, ?_, rfl⟩
      change e (w', y) = true
      by_cases hp' : (D w').1 = T
      · have : y ∈ (D w').1 := by rw [hp']; exact hyT
        exact ((s172_mem_pat hw'T).1 this).2
      · rw [s196_lab_grp w' hw'T hp'] at huu'
        obtain ⟨w, rfl, hwT, -, hwa, -⟩ := s196_lab_inr huu'
        have hwy : e (w, y) = true := huv
        have : y ∈ (D w).1 := (s172_mem_pat hwT).2 ⟨hyT, hwy⟩
        rw [hwa] at this
        exact ((s172_mem_pat hw'T).1 this).2
    by_cases hpy : (D y).1 = T
    · exact ⟨none, trivial, by rw [s196_lab_full y hyT hpy]; rfl⟩
    · exact s196_sees_group h1 h2 h3 hw'T hyT hpy
  · intro h
    have : s196Lab Q T j g D none = s196Lab Q T j g D (some t0) := h none (some t0)
    rw [s196_lab_mem t0 ht0] at this
    simp [s196Lab] at this
  · intro h
    have := h (some v1) (some v2) (show s196Lab Q T j g D _ = s196Lab Q T j g D _ by
      rw [hlab1, hlab2])
    exact hv12 (Option.some_injective _ this)
  · intro B hB
    induction B using Quotient.inductionOn with
    | h u =>
      rcases u with _ | y
      · exact absurd rfl hB
      by_cases hyT : y ∈ T
      · refine ⟨Quotient.mk _ (some v1), fun h => ?_, ?_⟩
        · have h' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact h
          rw [hlab1] at h'
          simp [s196Lab] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact hc
          have hb' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact hb
          rw [hlab1] at hc'
          rw [s196_lab_mem y hyT] at hb'
          obtain ⟨rfl, -⟩ := s196_lab_inl hb'
          obtain ⟨w, rfl, hwT, -, hwa, -⟩ := s196_lab_inr hc'
          have hwy : e (w, y) = true := hcb
          have : y ∈ (D w).1 := (s172_mem_pat hwT).2 ⟨hyT, hwy⟩
          rw [hwa] at this
          simp at this
      by_cases hpy : (D y).1 = T
      · exfalso
        apply hB
        exact Quotient.sound (show s196Lab Q T j g D _ = s196Lab Q T j g D _ by
          rw [s196_lab_full y hyT hpy]; rfl)
      · obtain ⟨-, hσm⟩ := s196Sig_spec hD1 hD2 h1 h2 hyT hpy
        set σ := s196Sig Q T j g D y
        have hσT : σ ∈ T := hD2 y hσm
        refine ⟨Quotient.mk _ (some σ), fun h => ?_, ?_⟩
        · have h' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact h
          rw [s196_lab_mem σ hσT] at h'
          simp [s196Lab] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact hc
          have hb' : s196Lab Q T j g D _ = s196Lab Q T j g D _ := Quotient.exact hb
          rw [s196_lab_mem σ hσT] at hc'
          rw [s196_lab_grp y hyT hpy] at hb'
          obtain ⟨rfl, -⟩ := s196_lab_inl hc'
          obtain ⟨w, rfl, hwT, hwp, -, hws⟩ := s196_lab_inr hb'
          obtain ⟨-, hm⟩ := s196Sig_spec hD1 hD2 h1 h2 hwT hwp
          rw [hws] at hm
          have h1' := ((s172_mem_miss hwT).1 hm).2
          have hcb' : e (σ, w) = true := hcb
          rw [h1'] at hcb'
          exact absurd hcb' (by decide)

/-- (G1), (G2) with `Q` and (G3) with `Q` give a proper congruence whose quotient has no
sink. -/
theorem s196_SC_of (hT : T.Nonempty) (hj1 : 1 ≤ j) (hjT : j ≤ T.card) (hg : 2 ≤ g)
    (h1 : s172G1 T (s172Data T e)) (h2 : s196G2 Q T j g (s172Data T e))
    (h3 : s196G3 Q T j g (s172Data T e) e) : s172SC e := by
  obtain ⟨hc, hp, hs⟩ := s196_cong hT hj1 hjT hg h1 h2 h3
  exact ⟨_, hc, hp, hs⟩

end det

end Modal
