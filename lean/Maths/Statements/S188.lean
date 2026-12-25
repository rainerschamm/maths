import Maths.Statements.S182

/-!
# S188 (monograph Proposition 10.20, `prop:out-twins`): twins need logarithmically many points

Notation as in `Maths/Statements/S182.lean`: a frame `RF` on `Option Y` (central point `none`),
`S225Simple` (no sink, no proper congruence). An *extension of `RF` by the points `Z`*
(`s188Ext RF G`) is a frame `G` on `Option (Y ⊕ Z)` whose restriction to `x` and `Y` is `RF`.

**Out-twins** (`s188OutTwin RF y y'`, Definition 10.19): `y ≠ y'` have the same arrows to every
other point (`x` included), and `[y → y or y → y'] ↔ [y' → y' or y' → y]`. An *out-twin set*
(`s188OutTwinSet RF S`) is a set of non-central points any two of which are an out-twin pair.

**Proposition 188.**
(a) `S188a`: if `S` is an out-twin set of `RF` and `G` is a simple extension of `RF` by `Z`, then
  `|S| ≤ 2^|Z|`. (The book assumes `t = |S| ≥ 2`; not needed.) The core, `s188_outtypes_ne`: two
  points of an out-twin pair have different out-types `{w ∈ Z : y → w}` in `G`.
(b) `S188b`: for the complete frame `𝒞_k` (`fun _ _ => True` on `Option Y`, `k = |Y|`) every simple
  extension `G` by `Z` with the central point `none` has `k + 1 ≤ 2^|Z|` (`S188b_log`:
  `log₂(k+1) ≤ |Z|`). (The book assumes `k ≥ 1`; for `k = 0` the bound is trivial.)
(c) `S188c`: the least number `r(𝒞_k)` of extra points of a simple frame with the central point
  `none` that extends `𝒞_k` (`s188rC k`, the `sInf` over `r` of the existence of such an extension
  by `Fin r`) satisfies `k + 1 ≤ 2^r(𝒞_k)`, `log₂(k+1) ≤ r(𝒞_k)` and
  `r(𝒞_k) ≤ max(5, ⌈4 + 3 log₃ k⌉)` (`s182r k`, Theorem 182(b)).

**Sharper upper bound** (`S188c_sharp`): `r(𝒞_k) ≤ r` for every `r ≥ 3` with `k + 1 ≤ 2^(r-1)`
(from `S182b_sharp`), so `⌈log₂(k+1)⌉ ≤ r(𝒞_k) ≤ max(3, ⌈log₂(k+1)⌉ + 1)`: the lower bound of (b)
is attained up to one point, for every `k`.

**Proof.** The book's: merging two points of an out-twin set with the same out-type (the block
`{y, y'}`, other points single) is a proper congruence (`s197Div` of the map sending `y'` to `y`);
for (b), a point of `𝒞_k` that sees all of `Z` can be merged with `x`, and `Z ≠ ∅` since
`𝒞_k` has sinks.

**Not formalised.** The small cases (`r(𝒞_k) = ⌈log₂(k+1)⌉` for `k ≤ 7`, by computer) and the
example without twins in the usual sense in the remarks.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {Y Z : Type*}

/-- An extension of `RF` by the points `Z`: the restriction of `G` to `x` and `Y` is `RF`. -/
def s188Ext (RF : Option Y → Option Y → Prop) (G : Option (Y ⊕ Z) → Option (Y ⊕ Z) → Prop) :
    Prop :=
  ∀ a b, RF a b ↔ G (a.map Sum.inl) (b.map Sum.inl)

/-- An out-twin pair (Definition 10.19). -/
def s188OutTwin (RF : Option Y → Option Y → Prop) (y y' : Y) : Prop :=
  y ≠ y' ∧ (∀ u : Option Y, u ≠ some y → u ≠ some y' → (RF (some y) u ↔ RF (some y') u)) ∧
    ((RF (some y) (some y) ∨ RF (some y) (some y')) ↔
      (RF (some y') (some y') ∨ RF (some y') (some y)))

/-- An out-twin set. -/
def s188OutTwinSet (RF : Option Y → Option Y → Prop) (S : Finset Y) : Prop :=
  ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → s188OutTwin RF y y'

lemma s188OutTwin.symm {RF : Option Y → Option Y → Prop} {y y' : Y} (h : s188OutTwin RF y y') :
    s188OutTwin RF y' y :=
  ⟨h.1.symm, fun u h1 h2 => (h.2.1 u h2 h1).symm, h.2.2.symm⟩

section

variable {RF : Option Y → Option Y → Prop} {G : Option (Y ⊕ Z) → Option (Y ⊕ Z) → Prop}

/-- One direction of the congruence condition for the block `{p, q}`. -/
lemma s188_step (hext : s188Ext RF G) {p q : Y} (ht : s188OutTwin RF p q)
    (hot : ∀ w, G (some (.inl p)) (some (.inr w)) ↔ G (some (.inl q)) (some (.inr w)))
    {v : Option (Y ⊕ Z)} (hv : G (some (.inl p)) v) :
    ∃ v', G (some (.inl q)) v' ∧ (v = v' ∨ ((v = some (.inl p) ∨ v = some (.inl q)) ∧
      (v' = some (.inl p) ∨ v' = some (.inl q)))) := by
  rcases v with _ | a | w
  · refine ⟨none, ?_, Or.inl rfl⟩
    have h1 := (hext (some p) none).2 hv
    exact (hext (some q) none).1 ((ht.2.1 none (by simp) (by simp)).1 h1)
  · have h1 := (hext (some p) (some a)).2 hv
    by_cases hap : a = p
    · subst hap
      rcases ht.2.2.1 (Or.inl h1) with h | h
      · exact ⟨some (.inl q), (hext _ _).1 h, Or.inr ⟨Or.inl rfl, Or.inr rfl⟩⟩
      · exact ⟨some (.inl a), (hext _ _).1 h, Or.inl rfl⟩
    by_cases haq : a = q
    · subst haq
      rcases ht.2.2.1 (Or.inr h1) with h | h
      · exact ⟨some (.inl a), (hext _ _).1 h, Or.inl rfl⟩
      · exact ⟨some (.inl p), (hext _ _).1 h, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩⟩
    refine ⟨some (.inl a), (hext _ _).1 ((ht.2.1 (some a) ?_ ?_).1 h1), Or.inl rfl⟩
    · simpa using hap
    · simpa using haq
  · exact ⟨some (.inr w), (hot w).1 hv, Or.inl rfl⟩

/-- **The core of Proposition 188(a)**: in a simple extension, the two points of an out-twin pair
of `RF` have different out-types. -/
theorem s188_outtypes_ne (hext : s188Ext RF G) (hs : S225Simple G none) {y y' : Y}
    (ht : s188OutTwin RF y y')
    (hot : ∀ w, G (some (.inl y)) (some (.inr w)) ↔ G (some (.inl y')) (some (.inr w))) :
    False := by
  classical
  let f : Option (Y ⊕ Z) → Option (Y ⊕ Z) := fun u => if u = some (.inl y') then some (.inl y)
    else u
  have hfy : f (some (.inl y)) = some (.inl y) := by simp [f]
  have hfy' : f (some (.inl y')) = some (.inl y) := by simp [f]
  have hf : ∀ u, f u = u ∨ (u = some (.inl y') ∧ f u = some (.inl y)) := by
    intro u; by_cases h : u = some (.inl y')
    · exact Or.inr ⟨h, by simp [f, h]⟩
    · exact Or.inl (by simp [f, h])
  -- `f` identifies exactly `y` and `y'`
  have hpair : ∀ u u', f u = f u' → u ≠ u' →
      (u = some (.inl y) ∧ u' = some (.inl y')) ∨ (u = some (.inl y') ∧ u' = some (.inl y)) := by
    intro u u' h hne
    rcases hf u with h1 | ⟨h1, h1'⟩ <;> rcases hf u' with h2 | ⟨h2, h2'⟩
    · exact absurd (h1 ▸ h2 ▸ h) hne
    · left; exact ⟨by rw [← h1, h, h2'], h2⟩
    · right; exact ⟨h1, by rw [← h2, ← h, h1']⟩
    · exact absurd (h1.trans h2.symm) hne
  have hfv : ∀ v v', (v = v' ∨ ((v = some (.inl y) ∨ v = some (.inl y')) ∧
      (v' = some (.inl y) ∨ v' = some (.inl y')))) → f v = f v' := by
    rintro v v' (rfl | ⟨h1 | h1, h2 | h2⟩) <;> subst_vars <;> simp only [hfy, hfy']
  refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
  · intro u u' v huu' huv
    rw [s197Div_iff] at huu'
    by_cases he : u = u'
    · exact ⟨v, he ▸ huv, rfl⟩
    rcases hpair u u' huu' he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨v', h1, h2⟩ := s188_step hext ht hot huv
      exact ⟨v', h1, hfv v v' (by rcases h2 with h2 | h2 <;> [exact Or.inl h2; exact Or.inr h2])⟩
    · obtain ⟨v', h1, h2⟩ := s188_step hext ht.symm (fun w => (hot w).symm) huv
      refine ⟨v', h1, hfv v v' ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2.symm, h3.symm⟩
  · have := h none (some (.inl y))
    rw [s197Div_iff, hfy] at this
    simp [f] at this
  · have := h (some (.inl y)) (some (.inl y')) (by rw [s197Div_iff, hfy, hfy'])
    exact ht.1 (by simpa using this)

/-- The out-type of a point of `Y`: the points of `Z` it sees. -/
noncomputable def s188OT [Fintype Z] (G : Option (Y ⊕ Z) → Option (Y ⊕ Z) → Prop) (y : Y) :
    Finset Z := by
  classical exact Finset.univ.filter fun w => G (some (.inl y)) (some (.inr w))

lemma s188_mem_OT [Fintype Z] {y : Y} {w : Z} :
    w ∈ s188OT G y ↔ G (some (.inl y)) (some (.inr w)) := by
  classical
  simp [s188OT]

/-- **Proposition 188(a).** -/
theorem S188a [Fintype Z] (hext : s188Ext RF G) (hs : S225Simple G none) {S : Finset Y}
    (hS : s188OutTwinSet RF S) : S.card ≤ 2 ^ Fintype.card Z := by
  classical
  have hinj : Set.InjOn (s188OT G) S := by
    intro y hy y' hy' h
    by_contra hne
    refine s188_outtypes_ne hext hs (hS y hy y' hy' hne) fun w => ?_
    rw [← s188_mem_OT (G := G) (y := y) (w := w), ← s188_mem_OT (G := G) (y := y') (w := w),
      h]
  have := Finset.card_le_card_of_injOn (s188OT G) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  simpa [Fintype.card_finset] using this

end

section complete

variable {G : Option (Y ⊕ Z) → Option (Y ⊕ Z) → Prop}

/-- **Proposition 188(b)**: a simple extension of the complete frame `𝒞_k` by `Z` has
`k + 1 ≤ 2^|Z|`. -/
theorem S188b [Fintype Y] [Fintype Z] (hext : s188Ext (fun _ _ => True) G)
    (hc : IsCentral G none) (hs : S225Simple G none) :
    Fintype.card Y + 1 ≤ 2 ^ Fintype.card Z := by
  classical
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
  · simpa [Fintype.card_eq_zero] using Nat.one_le_two_pow
  -- `Z ≠ ∅`: the points of `𝒞_k` are sinks otherwise
  have hZ : Nonempty Z := by
    obtain ⟨q, hq, hn⟩ := hs.1 (some (.inl y0)) (by simp)
    rcases q with _ | a | w
    · exact absurd rfl hq
    · exact absurd ((hext (some a) (some y0)).1 trivial) hn
    · exact ⟨w⟩
  obtain ⟨w0⟩ := hZ
  have hall : ∀ y, s188OT G y ≠ Finset.univ := by
    intro y hy
    have hyw : ∀ w, G (some (.inl y)) (some (.inr w)) := fun w =>
      s188_mem_OT.1 (hy ▸ Finset.mem_univ w)
    have hyall : ∀ v, G (some (.inl y)) v := by
      intro v
      rcases v with _ | a | w
      · exact (hext (some y) none).1 trivial
      · exact (hext (some y) (some a)).1 trivial
      · exact hyw w
    let f : Option (Y ⊕ Z) → Option (Y ⊕ Z) := fun u => if u = some (.inl y) then none else u
    have hfy : f (some (.inl y)) = none := by simp [f]
    have hfn : f none = none := by simp [f]
    refine s197_not_proper hs (s := s197Div f) ?_ ⟨fun h => ?_, fun h => ?_⟩
    · intro u u' v huu' huv
      rw [s197Div_iff] at huu'
      refine ⟨v, ?_, rfl⟩
      by_cases hu' : u' = some (.inl y)
      · exact hu' ▸ hyall v
      by_cases hu'n : u' = none
      · exact hu'n ▸ (hc.2 v).1
      -- `u'` is fixed by `f`, so `u = u'`
      have hfu' : f u' = u' := by simp [f, hu']
      have : u = u' := by
        by_cases hu : u = some (.inl y)
        · rw [hu, hfy] at huu'; exact absurd (huu'.trans hfu').symm hu'n
        · have hfu : f u = u := by simp [f, hu]
          rw [hfu, hfu'] at huu'; exact huu'
      exact this ▸ huv
    · have := h none (some (.inr w0))
      rw [s197Div_iff, hfn] at this
      simp [f] at this
    · have := h none (some (.inl y)) (by rw [s197Div_iff, hfy, hfn])
      simp at this
  have hinj : Set.InjOn (s188OT G) (Finset.univ : Finset Y) := by
    intro y _ y' _ h
    by_contra hne
    refine s188_outtypes_ne hext hs (RF := fun _ _ => True)
      ⟨hne, fun _ _ _ => Iff.rfl, iff_of_true (Or.inl trivial) (Or.inl trivial)⟩ fun w => ?_
    rw [← s188_mem_OT (G := G) (y := y) (w := w), ← s188_mem_OT (G := G) (y := y') (w := w),
      h]
  have := Finset.card_le_card_of_injOn (s188OT G) (t := Finset.univ.erase Finset.univ)
    (fun y _ => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hall y, Finset.mem_univ _⟩)) hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
  simp only [Finset.card_univ, Fintype.card_finset] at this
  have hpos : 1 ≤ 2 ^ Fintype.card Z := Nat.one_le_two_pow
  omega

/-- **Proposition 188(b)**, as `log₂(k+1) ≤ r`. -/
theorem S188b_log [Fintype Y] [Fintype Z] (hext : s188Ext (fun _ _ => True) G)
    (hc : IsCentral G none) (hs : S225Simple G none) :
    Real.logb 2 (Fintype.card Y + 1) ≤ Fintype.card Z := by
  have h := S188b hext hc hs
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast h

end complete

/-! ## (c) -/

/-- `r(𝒞_k)`: the least `r` such that the complete frame with `k` non-central points has a simple
extension by `r` points (with the central point `none`). -/
noncomputable def s188rC (k : ℕ) : ℕ :=
  sInf {r | ∃ G : Option (Fin k ⊕ Fin r) → Option (Fin k ⊕ Fin r) → Prop,
    IsCentral G none ∧ S225Simple G none ∧ s188Ext (fun _ _ => True) G}

lemma s188_rC_le (k r : ℕ) (h : ∃ G : Option (Fin k ⊕ Fin r) → Option (Fin k ⊕ Fin r) → Prop,
    IsCentral G none ∧ S225Simple G none ∧ s188Ext (fun _ _ => True) G) :
    s188rC k ≤ r :=
  Nat.sInf_le h

/-- **Sharper upper bound**: `r(𝒞_k) ≤ r` for every `r ≥ 3` with `k + 1 ≤ 2^(r-1)`. -/
theorem S188c_sharp (k r : ℕ) (hr : 3 ≤ r) (hk : k + 1 ≤ 2 ^ (r - 1)) : s188rC k ≤ r :=
  s188_rC_le k r (S182b_sharp (Y := Fin k) (RF := fun _ _ => True)
    ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩ hr (by simpa using hk))

/-- **Proposition 188(c)**: `log₂(k+1) ≤ r(𝒞_k) ≤ max(5, ⌈4 + 3 log₃ k⌉)`. -/
theorem S188c (k : ℕ) :
    k + 1 ≤ 2 ^ s188rC k ∧ Real.logb 2 (k + 1) ≤ s188rC k ∧ s188rC k ≤ s182r k := by
  have hup : s188rC k ≤ s182r k :=
    s188_rC_le k _ (S182b (Y := Fin k) (RF := fun _ _ => True)
      ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩ (by simp))
  have hne : {r | ∃ G : Option (Fin k ⊕ Fin r) → Option (Fin k ⊕ Fin r) → Prop,
      IsCentral G none ∧ S225Simple G none ∧ s188Ext (fun _ _ => True) G}.Nonempty :=
    ⟨_, S182b (Y := Fin k) (RF := fun _ _ => True) ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
      (le_refl (s182r (Fintype.card (Fin k))))⟩
  obtain ⟨G, hc, hs, hext⟩ := Nat.sInf_mem hne
  have hb := S188b hext hc hs
  have hl := S188b_log hext hc hs
  simp only [Fintype.card_fin] at hb hl
  exact ⟨hb, by exact_mod_cast hl, hup⟩

end Modal
