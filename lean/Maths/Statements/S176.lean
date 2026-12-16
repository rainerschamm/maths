import Maths.Statements.S168

/-!
# S176 (monograph Theorem 10.14, `thm:axiom-extensions`): axiom one-point extensions

**Statement (book).** Let `0 < p < 1` and let `ℱ` be an axiom frame for `p` with `k ≥ 1`
non-central points `V`. Suppose every proper congruence of `ℱ` in which `{x}` is a block has a
complete quotient. Let `Σ` be the set of sinks of `ℱ`, and let `(O, ℓ)` satisfy `Σ ⊆ O`,
`O ≠ ∅`, `O ≠ V`, and `(O, ℓ)` a twin of no `z ∈ V`. Then `ℱ^{O,ℓ}` is an axiom frame for `p`.
(`ℱ^{O,ℓ}`: a new point `w`, seen by no old non-central point, `x ↔ w`, `w → y` iff `y ∉ O`,
a loop at `w` iff `ℓ`. `(O, ℓ)` is a twin of `z` if `O \ {z} = N(z) \ {z}` and
`[z → z] ↔ [z ∉ O or ℓ]`.)

**Formal statement.** `ℱ` on a finite type `W` with central point `x`; `ℱ^{O,ℓ}` is
`s176Ext RF x O ℓ` on `Option W` (`none` is `w`; `O : Set W`, `ℓ : Prop`; `w → x` always, so
whether `x ∈ O` is irrelevant). `s176Twin` is the twin condition, with `O \ {z} = N(z) \ {z}`
read on the non-central points. "Axiom frame" is `s168Axiom` (S167(d') on any finite type; on
`Fin n` it is `s167Axiom`). `S176`: under the hypotheses above (`IsSink` of S99 for `Σ ⊆ O`;
the hypothesis on the quotients for congruences with at least two and fewer than `|W|` blocks
and `{x}` a block), `s168Axiom p (s176Ext RF x O ℓ)`, every `0 < p < 1`.

**Proof.** The book's. Absent by S99 (no sink). For a proper congruence `θ` of the extension, its
restriction `θ'` to `W` is a congruence of `ℱ`. Case 1 (`{w}` a block): `{x}` is a block of `θ`,
`θ'` is proper (else `θ` would be discrete), so `ℱ/θ'` is complete and the quotient has the
anchor set `{{w}}` (S10, with `O ≠ V`). Cases 2 and 3 (`w` shares a block with an old point
`z₀`): `a ↦ [a]` maps `ℱ` onto the quotient, and it is not injective (otherwise `O = ∅` if
`z₀ = x`, and `(O, ℓ)` is a twin of `z₀` otherwise), so the quotient is an image of `ℱ` with
fewer points, not absent as `ℱ` is an axiom frame. The book's further description of the
quotients (isomorphic to `ℱ/θ'` in cases 2, 3) is used only in this weaker form; the coverage
counts are not formalised.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

variable {p : ℝ} {W : Type*}

/-- The one-point extension `ℱ^{O,ℓ}` on `Option W` (`none` is the new point `w`). -/
def s176Ext (RF : W → W → Prop) (x : W) (O : Set W) (ℓ : Prop) : Option W → Option W → Prop
  | some a, some b => RF a b
  | some a, none => a = x
  | none, some b => b = x ∨ b ∉ O
  | none, none => ℓ

/-- `(O, ℓ)` is a twin of `z`. -/
def s176Twin (RF : W → W → Prop) (x : W) (O : Set W) (ℓ : Prop) (z : W) : Prop :=
  (∀ y, y ≠ x → y ≠ z → (y ∈ O ↔ ¬ RF z y)) ∧ (RF z z ↔ (z ∉ O ∨ ℓ))

/-- The restriction of a setoid on `Option W` to `W`. -/
def s176Res (θ : Setoid (Option W)) : Setoid W where
  r a b := θ (some a) (some b)
  iseqv := ⟨fun _ => θ.iseqv.refl _, fun h => θ.iseqv.symm h, fun h1 h2 => θ.iseqv.trans h1 h2⟩

/-- **S176 = Theorem 10.14.** -/
theorem S176 [Fintype W] [DecidableEq W] (hp0 : 0 < p) (hp1 : p < 1) {RF : W → W → Prop}
    {x : W} (hx : IsCentral RF x) (hF : s168Axiom p RF)
    (hrig : ∀ θ : Setoid W, IsCongruence RF θ → 2 ≤ Nat.card (Quotient θ) →
      Nat.card (Quotient θ) < Nat.card W → (∀ u, θ u x → u = x) → ∀ a b, quotRel RF θ a b)
    {O : Set W} {ℓ : Prop} (hSig : ∀ s, IsSink RF x s → s ∈ O) (hOne : ∃ o ∈ O, o ≠ x)
    (hOV : ∃ z, z ≠ x ∧ z ∉ O) (htwin : ∀ z, z ≠ x → ¬ s176Twin RF x O ℓ z) :
    s168Axiom p (s176Ext RF x O ℓ) := by
  classical
  set E := s176Ext RF x O ℓ with hE
  have hxc : IsCentral E (some x) := ⟨hx.1, fun u => by
    rcases u with _ | b
    · exact ⟨rfl, Or.inl rfl⟩
    · exact hx.2 b⟩
  obtain ⟨o, hoO, hox⟩ := hOne
  obtain ⟨zO, hzOx, hzO⟩ := hOV
  -- absent
  have hA : Absent p E := by
    refine S099 hp0 hp1 hxc ⟨none, by simp⟩ ?_
    rintro s ⟨hsx, hs⟩
    rcases s with _ | b
    · exact hox (hs (some o) (by simpa using hox))
    · have hbx : b ≠ x := fun h => hsx (by rw [h])
      by_cases hsk : ∀ y, y ≠ x → RF y b
      · have hbO := hSig b ⟨hbx, hsk⟩
        have := hs none (by simp)
        rcases this with h | h
        · exact hbx h
        · exact h hbO
      · push Not at hsk
        obtain ⟨y, hyx, hyb⟩ := hsk
        exact hyb (hs (some y) (by simpa using hyx))
  refine s168_axiom_of hp0 hp1 hxc hA fun θ hc _ hθlt => ?_
  -- the restriction is a congruence
  set θ' := s176Res θ
  have hc' : IsCongruence RF θ' := by
    intro u u' v huu' huv
    obtain ⟨v'', hv'', hsv⟩ := hc (some u) (some u') (some v) huu' huv
    rcases v'' with _ | v'
    · have hu' : u' = x := hv''
      subst hu'
      exact ⟨v, (hx.2 v).1, θ'.iseqv.refl v⟩
    · exact ⟨v', hv'', hsv⟩
  have hFin : Finite (Quotient θ) := inferInstance
  by_cases h1 : ∀ v, θ v none → v = none
  · -- Case 1: `{w}` is a block
    have hxblock : ∀ b, θ (some b) (some x) → b = x := by
      intro b hb
      obtain ⟨v', hv', hsv'⟩ := hc (some x) (some b) none (θ.iseqv.symm hb) rfl
      rw [h1 v' (θ.iseqv.symm hsv')] at hv'
      exact hv'
    have hθ'2 : 2 ≤ Nat.card (Quotient θ') := by
      have hne : Quotient.mk θ' o ≠ Quotient.mk θ' x := fun h =>
        hox (hxblock o (@Quotient.exact _ θ' _ _ h))
      by_contra hlt
      push Not at hlt
      have : Nat.card (Quotient θ') ≤ 1 := by omega
      have hsub : Subsingleton (Quotient θ') := (Finite.card_le_one_iff_subsingleton).1 this
      exact hne (Subsingleton.elim _ _)
    have hθ'lt : Nat.card (Quotient θ') < Nat.card W := by
      by_contra hge
      push Not at hge
      have hbij := (Quotient.mk_surjective (s := θ')).bijective_of_nat_card_le hge
      have hinj : Function.Injective (Quotient.mk θ) := by
        intro u v huv
        have huv' := Quotient.exact huv
        rcases u with _ | a <;> rcases v with _ | b
        · rfl
        · exact (h1 _ (θ.iseqv.symm huv')).symm
        · exact h1 _ huv'
        · exact congrArg some (hbij.1 (Quotient.sound huv'))
      exact absurd (Nat.card_le_card_of_injective _ hinj) (not_le.2 hθlt)
    have hcomp := hrig θ' hc' hθ'2 hθ'lt (fun u hu => hxblock u hu)
    -- the anchor set `{[w]}`
    have hwz : ∀ b, Quotient.mk θ (some b) ≠ Quotient.mk θ none := fun b h =>
      Option.some_ne_none b (h1 _ (Quotient.exact h))
    have hanchor : S008.IsAnchorSet (quotRel E θ) {Quotient.mk θ none} := by
      refine ⟨fun c d hc hd => ?_, fun α hα => ?_⟩
      · induction c using Quotient.inductionOn with | h cu => ?_
        induction d using Quotient.inductionOn with | h dv => ?_
        rcases cu with _ | u
        · exact absurd (Finset.mem_singleton_self _) hc
        rcases dv with _ | v
        · exact absurd (Finset.mem_singleton_self _) hd
        obtain ⟨u0, v0, hu0, hv0, h⟩ := hcomp (Quotient.mk θ' u) (Quotient.mk θ' v)
        exact ⟨some u0, some v0, Quotient.sound (@Quotient.exact _ θ' _ _ hu0),
          Quotient.sound (@Quotient.exact _ θ' _ _ hv0), h⟩
      · rw [Finset.mem_powerset, Finset.subset_singleton_iff] at hα
        rcases hα with rfl | rfl
        · refine ⟨Quotient.mk θ (some zO), by simpa using hwz zO, fun s hs => ?_, fun s hs => ?_⟩
          · rw [Finset.mem_singleton] at hs
            subst hs
            simp only [Finset.notMem_empty, iff_false]
            rintro ⟨u0, v0, hu0, hv0, h⟩
            rw [h1 v0 (Quotient.exact hv0)] at h
            rcases u0 with _ | b
            · exact hwz zO (hu0.symm)
            · have hb : b = x := h
              subst hb
              exact hzOx (hxblock zO (θ.iseqv.symm (Quotient.exact hu0)))
          · rw [Finset.mem_singleton] at hs
            subst hs
            exact ⟨none, some zO, rfl, rfl, Or.inr hzO⟩
        · refine ⟨Quotient.mk θ (some x), by simpa using hwz x, fun s hs => ?_, fun s hs => ?_⟩
          · rw [Finset.mem_singleton] at hs
            subst hs
            exact iff_of_true ⟨some x, none, rfl, rfl, rfl⟩ (Finset.mem_singleton_self _)
          · rw [Finset.mem_singleton] at hs
            subst hs
            exact ⟨none, some x, rfl, rfl, Or.inl rfl⟩
    have : Fintype (Quotient θ) := Fintype.ofFinite _
    exact s168_not_absent_of_present (Modal.S008.S010 hp0 hp1 hanchor)
  · -- Cases 2 and 3: `w` shares a block with an old point `z₀`
    push Not at h1
    obtain ⟨v0, hv0, hv0n⟩ := h1
    obtain ⟨z0, rfl⟩ := Option.ne_none_iff_exists'.1 hv0n
    have hz0 : θ none (some z0) := θ.iseqv.symm hv0
    let φ : W → Quotient θ := fun a => Quotient.mk θ (some a)
    have hφs : Function.Surjective φ := by
      intro t
      induction t using Quotient.inductionOn with | h u => ?_
      rcases u with _ | a
      · exact ⟨z0, Quotient.sound (θ.iseqv.symm hz0)⟩
      · exact ⟨a, rfl⟩
    have hφ : IsPMorphism RF (quotRel E θ) φ := by
      refine ⟨fun a b h => ⟨some a, some b, rfl, rfl, h⟩, fun a t h => ?_⟩
      obtain ⟨v, hv, hvt⟩ := hc.mk_pmorphism.2.back (some a) t h
      rcases v with _ | b
      · have ha : a = x := hv
        subst ha
        exact ⟨z0, (hx.2 z0).1, (Quotient.sound (θ.iseqv.symm hz0)).trans hvt⟩
      · exact ⟨b, hv, hvt⟩
    refine hF.not_absent hp0.le hp1.le ?_ ⟨φ, hφs, hφ⟩
    by_contra hge
    push Not at hge
    have hinj := (hφs.bijective_of_nat_card_le hge).1
    have hsep : ∀ a b, θ (some a) (some b) → a = b := fun a b h => hinj (Quotient.sound h)
    -- the class of `some y`
    have hcls : ∀ y v, θ (some y) v → v = some y ∨ (v = none ∧ y = z0) := by
      intro y v h
      rcases v with _ | b
      · exact Or.inr ⟨rfl, hsep y z0 (θ.iseqv.trans h hz0)⟩
      · exact Or.inl (by rw [hsep y b h])
    by_cases hz0x : z0 = x
    · subst hz0x
      obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some o) (θ.iseqv.symm hz0) ((hx.2 o).1)
      rcases hcls o v' hsv' with rfl | ⟨rfl, rfl⟩
      · rcases hv' with h | h
        · exact hox h
        · exact h hoO
      · exact hox rfl
    · refine htwin z0 hz0x
        ⟨fun y hyx hyz => ⟨fun hyO hzy => ?_, fun hzy => ?_⟩, ⟨fun hzz => ?_, ?_⟩⟩
      · obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some y) (θ.iseqv.symm hz0) hzy
        rcases hcls y v' hsv' with rfl | ⟨rfl, h⟩
        · rcases hv' with h | h
          · exact hyx h
          · exact h hyO
        · exact hyz h
      · by_contra hyO
        obtain ⟨v', hv', hsv'⟩ := hc none (some z0) (some y) hz0 (Or.inr hyO)
        rcases hcls y v' hsv' with rfl | ⟨rfl, h⟩
        · exact hzy hv'
        · exact hyz h
      · obtain ⟨v', hv', hsv'⟩ := hc (some z0) none (some z0) (θ.iseqv.symm hz0) hzz
        rcases hcls z0 v' hsv' with rfl | ⟨rfl, -⟩
        · rcases hv' with h | h
          · exact absurd h hz0x
          · exact Or.inl h
        · exact Or.inr hv'
      · intro hor
        have : ∃ v, E none v ∧ θ v (some z0) := by
          rcases hor with h | h
          · exact ⟨some z0, Or.inr h, θ.iseqv.refl _⟩
          · exact ⟨none, h, hz0⟩
        obtain ⟨v, hv, hvz⟩ := this
        obtain ⟨v', hv', hsv'⟩ := hc none (some z0) v hz0 hv
        rcases v' with _ | b
        · exact absurd hv' hz0x
        · have : θ (some z0) (some b) := θ.iseqv.trans (θ.iseqv.symm hvz) hsv'
          rw [← hsep z0 b this] at hv'
          exact hv'

end Modal
