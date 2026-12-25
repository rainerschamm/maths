import Maths.Statements.S189Gad

/-!
# S189, part (b), the deterministic step (monograph Theorem 10.32(b), `thm:gadget-two-log-k`)

The family `𝒲(𝓕, n)` (§10 of the monograph, before Theorem 10.31). `𝓕` is a frame `RF` on
`Option V` with the central point `none` (the gadget), `W` a set of further points, and
`e : W × (V ⊕ W) → Bool` the arrows from the points of `W` (loops included). The frame
`s189G RF e` on `Option (V ⊕ W)` has: the arrows of `RF` among `V`, no arrow from `V` to `W`,
`w → c` iff `e (w, c)` for `w ∈ W`, and the central point `none`. So the members of `𝒲(𝓕, n)`
are the `2^{nk}` maps `e` (`k = |V| + |W|`).

This file proves what the book's proof of (b) uses about a frame of the family that is not
simple:
* `s189G_central`, `s189G_noSink`: the central point; no sink (`V ≠ ∅`, `RF` has no sink).
* `s189_restrict`: a congruence `θ` of the frame other than the one with one block separates the
  points of `V ∪ {x}` (its restriction is a congruence of the simple `RF`).
* `s189Label θ`: the *labelling* of `W` by `θ`: `w` gets `none` (a block of its own, the set
  `Q`), `some none` (the least point `r_P` of a larger block inside `W`), or `some (some y)`,
  *anchored* at the point `y` of its block: `y = x` (`w ∈ A_W`), `y = v ∈ V` (`w ∈ W_v`), or
  `y = r_P`.
* `s189_bad`: if `s189G RF e` is not simple, some labelling `ℓ` satisfies the events
  `s189E1 RF ℓ e` (it is valid, not all of `W` is in `Q`, and every anchored `w` agrees with its
  anchor on every point `c` of `S ∪ Q`, `S` the points of `V` without points of `W` in their
  block: (R1) to (R3) of the book on the blocks of one point) and `s189E2 RF (coarse ℓ) e`
  (every `w ∈ W_v` has no arrow to `N(v)` and none to the points of the pure blocks, (R2)).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

variable {V W : Type*}

/-- The frame of `𝒲(𝓕, n)` with the arrows `e` from the points of `W`. -/
def s189G (RF : Option V → Option V → Prop) (e : W × (V ⊕ W) → Bool) :
    Option (V ⊕ W) → Option (V ⊕ W) → Prop
  | some (.inl a), some (.inl b) => RF (some a) (some b)
  | some (.inl _), some (.inr _) => False
  | some (.inr w), some c => e (w, c) = true
  | _, _ => True

section frame

variable {RF : Option V → Option V → Prop} {e : W × (V ⊕ W) → Bool}

lemma s189G_central : IsCentral (s189G RF e) none :=
  ⟨trivial, fun u => by rcases u with _ | _ | _ <;> exact ⟨trivial, trivial⟩⟩

/-- No sink: no point of `V` sees a point of `W`, and `RF` has no sink. -/
lemma s189G_noSink [Nonempty V] (hs : S225Simple RF none) :
    ∀ y, y ≠ none → ∃ y', y' ≠ none ∧ ¬ s189G RF e y' y := by
  intro y hy
  rcases y with _ | v | w
  · exact absurd rfl hy
  · obtain ⟨q, hq, hn⟩ := hs.1 (some v) (by simp)
    rcases q with _ | b
    · exact absurd rfl hq
    · exact ⟨some (.inl b), by simp, hn⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨some (.inl v), by simp, fun h => h⟩

/-- **Restriction**: a congruence of the frame with more than one block separates `V ∪ {x}`. -/
theorem s189_restrict [Nonempty V] (hc : IsCentral RF none) (hs : S225Simple RF none)
    {θ : Setoid (Option (V ⊕ W))} (hθ : IsCongruence (s189G RF e) θ) (hall : ¬ ∀ u v, θ u v) :
    ∀ a b : Option V, θ (a.map Sum.inl) (b.map Sum.inl) → a = b := by
  let eV : Option V → Option (V ⊕ W) := Option.map Sum.inl
  let s0 : Setoid (Option V) :=
    ⟨fun a b => θ (eV a) (eV b),
      ⟨fun a => θ.refl (eV a), fun h => θ.symm h, fun h h' => θ.trans h h'⟩⟩
  have hs0 : IsCongruence RF s0 := by
    intro a a' b haa' hab
    have hG : s189G RF e (eV a) (eV b) := by
      rcases a with _ | a
      · trivial
      rcases b with _ | b
      · trivial
      · exact hab
    obtain ⟨c, h1, h2⟩ := hθ (eV a) (eV a') (eV b) haa' hG
    rcases a' with _ | a'
    · exact ⟨b, (hc.2 b).1, θ.refl _⟩
    rcases c with _ | u | w
    · exact ⟨none, (hc.2 _).2, h2⟩
    · exact ⟨some u, h1, h2⟩
    · exact absurd h1 (fun h => h)
  rcases hs.2 s0 hs0 with h1 | h1
  · exfalso
    apply hall
    obtain ⟨v0⟩ := ‹Nonempty V›
    have hx : ∀ p, θ p none := by
      intro p
      rcases p with _ | v | w
      · exact θ.refl _
      · exact h1 (some v) none
      · obtain ⟨c, hc1, hc2⟩ := hθ none (some (.inl v0)) (some (.inr w)) (h1 none (some v0))
          trivial
        rcases c with _ | u | w'
        · exact hc2
        · exact θ.trans hc2 (h1 (some u) none)
        · exact absurd hc1 (fun h => h)
    exact fun u v => θ.trans (hx u) (θ.symm (hx v))
  · exact h1

end frame

/-! ## Labellings -/

/-- The labels: `none` (the set `Q`), `some none` (the least point of a larger pure block), and
`some (some y)` (anchored at the point `y`). -/
abbrev s189Lab (V W : Type*) := Option (Option (Option (V ⊕ W)))

/-- The points `c ∈ S ∪ Q` of a labelling. -/
def s189InX (ℓ : W → s189Lab V W) : V ⊕ W → Prop
  | .inl v => ∀ w, ℓ w ≠ some (some (some (.inl v)))
  | .inr t => ℓ t = none

/-- A valid labelling: an anchor in `W` is the least point of a larger block, and every least
point has a point anchored at it. -/
def s189Valid (ℓ : W → s189Lab V W) : Prop :=
  (∀ w r, ℓ w = some (some (some (.inr r))) → ℓ r = some none) ∧
    ∀ r, ℓ r = some none → ∃ w, ℓ w = some (some (some (.inr r)))

/-- The event of regime 1: valid, `D ≠ ∅`, and every anchored point agrees with its anchor on
`S ∪ Q`. -/
def s189E1 (RF : Option V → Option V → Prop) (ℓ : W → s189Lab V W)
    (e : W × (V ⊕ W) → Bool) : Prop :=
  s189Valid ℓ ∧ (∃ w, ℓ w ≠ none) ∧
    ∀ w y, ℓ w = some (some y) → ∀ c, s189InX ℓ c → (e (w, c) = true ↔ s189G RF e y (some c))

/-- The coarse labels of regime 2: `none` (pure), `some none` (`A_W`), `some (some v)` (`W_v`). -/
def s189Coarse : s189Lab V W → Option (Option V)
  | some (some none) => some none
  | some (some (some (.inl v))) => some (some v)
  | _ => none

/-- The event of regime 2: a point of `W_v` has no arrow to `N(v)` and none to a pure point. -/
def s189E2 (RF : Option V → Option V → Prop) (g : W → Option (Option V))
    (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ w v, g w = some (some v) →
    (∀ u, ¬ RF (some v) (some u) → e (w, .inl u) = false) ∧
      ∀ t, g t = none → e (w, .inr t) = false

section label

variable [Fintype W] [LinearOrder W]

open Classical in
/-- The least point of the block of `w` among the points of `W`. -/
noncomputable def s189Rep (θ : Setoid (Option (V ⊕ W))) (w : W) : W :=
  (Finset.univ.filter fun t => θ (some (.inr w)) (some (.inr t))).min'
    ⟨w, by simp⟩

open Classical in
lemma s189Rep_rel (θ : Setoid (Option (V ⊕ W))) (w : W) :
    θ (some (.inr w)) (some (.inr (s189Rep θ w))) := by
  have := Finset.min'_mem (Finset.univ.filter fun t => θ (some (.inr w)) (some (.inr t)))
    ⟨w, by simp⟩
  exact (Finset.mem_filter.1 this).2

lemma s189Rep_eq {θ : Setoid (Option (V ⊕ W))} {w t : W}
    (h : θ (some (.inr w)) (some (.inr t))) : s189Rep θ w = s189Rep θ t := by
  classical
  unfold s189Rep
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h' => θ.trans (θ.symm h) h', fun h' => θ.trans h h'⟩

open Classical in
/-- The labelling of `W` by a congruence `θ`. -/
noncomputable def s189Label (θ : Setoid (Option (V ⊕ W))) (w : W) : s189Lab V W :=
  if θ (some (.inr w)) none then some (some none)
  else if h : ∃ v, θ (some (.inr w)) (some (.inl v)) then some (some (some (.inl h.choose)))
  else if ∀ c, θ c (some (.inr w)) → c = some (.inr w) then none
  else if s189Rep θ w = w then some none
  else some (some (some (.inr (s189Rep θ w))))

variable {θ : Setoid (Option (V ⊕ W))}

lemma s189Label_anchor {w : W} {y : Option (V ⊕ W)} (h : s189Label θ w = some (some y)) :
    θ (some (.inr w)) y := by
  unfold s189Label at h
  split_ifs at h with h1 h2 h3 h4
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first | exact h1 | exact h2.choose_spec | exact s189Rep_rel θ w

lemma s189Label_none {w : W} (h : s189Label θ w = none) :
    ∀ c, θ c (some (.inr w)) → c = some (.inr w) := by
  unfold s189Label at h
  split_ifs at h with h1 h2 h3 h4
  exact h3

lemma s189Label_pure {w : W} (h : s189Coarse (s189Label θ w) = none) :
    ¬ θ (some (.inr w)) none ∧ ∀ v, ¬ θ (some (.inr w)) (some (.inl v)) := by
  unfold s189Label at h
  split_ifs at h with h1 h2 h3 h4 <;> simp only [s189Coarse, reduceCtorEq] at h
  all_goals exact ⟨h1, fun v hv => h2 ⟨v, hv⟩⟩

lemma s189Label_rep_of {w : W} (h1 : ¬ θ (some (.inr w)) none)
    (h2 : ¬ ∃ v, θ (some (.inr w)) (some (.inl v)))
    (h3 : ¬ ∀ c, θ c (some (.inr w)) → c = some (.inr w)) :
    s189Label θ w = if s189Rep θ w = w then some none
      else some (some (some (.inr (s189Rep θ w)))) := by
  unfold s189Label
  rw [ite_eq_right h1, dite_eq_right h2, ite_eq_right h3]

/-- The labelling by a congruence is valid. -/
lemma s189Label_valid : s189Valid (s189Label θ) := by
  constructor
  · intro w r h
    unfold s189Label at h
    split_ifs at h with h1 h2 h3 h4
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
    simp only [Sum.inr.injEq] at h
    subst h
    have hwr := s189Rep_rel θ w
    have g1 : ¬ θ (some (.inr (s189Rep θ w))) none := fun h => h1 (θ.trans hwr h)
    have g2 : ¬ ∃ v, θ (some (.inr (s189Rep θ w))) (some (.inl v)) :=
      fun ⟨v, hv⟩ => h2 ⟨v, θ.trans hwr hv⟩
    have g3 : ¬ ∀ c, θ c (some (.inr (s189Rep θ w))) → c = some (.inr (s189Rep θ w)) :=
      fun h => h4 (by simpa using (h _ hwr).symm)
    rw [s189Label_rep_of g1 g2 g3, ← s189Rep_eq hwr, ite_eq_left rfl]
  · intro r h
    unfold s189Label at h
    split_ifs at h with h1 h2 h3 h4
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
    push Not at h3
    obtain ⟨c, hc, hcr⟩ := h3
    rcases c with _ | v | w
    · exact absurd (θ.symm hc) h1
    · exact absurd ⟨v, θ.symm hc⟩ h2
    have hwr : θ (some (.inr w)) (some (.inr r)) := hc
    have hne : w ≠ r := fun h => hcr (by rw [h])
    have g1 : ¬ θ (some (.inr w)) none := fun h => h1 (θ.trans (θ.symm hwr) h)
    have g2 : ¬ ∃ v, θ (some (.inr w)) (some (.inl v)) :=
      fun ⟨v, hv⟩ => h2 ⟨v, θ.trans (θ.symm hwr) hv⟩
    have g3 : ¬ ∀ c, θ c (some (.inr w)) → c = some (.inr w) :=
      fun h => hne (by simpa using (h _ (θ.symm hwr)).symm)
    refine ⟨w, ?_⟩
    rw [s189Label_rep_of g1 g2 g3, s189Rep_eq hwr, h4, ite_eq_right hne.symm]

variable [Nonempty V] {RF : Option V → Option V → Prop} {e : W × (V ⊕ W) → Bool}

omit [Nonempty V] in
/-- The points of `S ∪ Q` are blocks of their own. -/
lemma s189Label_X (hd : ∀ a b : Option V, θ (a.map Sum.inl) (b.map Sum.inl) → a = b)
    {c : V ⊕ W} (hc : s189InX (s189Label θ) c) : ∀ c', θ c' (some c) → c' = some c := by
  rcases c with v | t
  · intro c' h
    rcases c' with _ | u | w
    · exact absurd (hd none (some v) h) (by simp)
    · have := hd (some u) (some v) h
      simp only [Option.some.injEq] at this
      rw [this]
    · exfalso
      have hex : ∃ v', θ (some (.inr w)) (some (.inl v')) := ⟨v, h⟩
      have hx : ¬ θ (some (.inr w)) none := fun h' =>
        absurd (hd (some v) none (θ.trans (θ.symm h) h')) (by simp)
      apply hc w
      unfold s189Label
      rw [ite_eq_right hx, dite_eq_left hex]
      have := hd (some hex.choose) (some v) (θ.trans (θ.symm hex.choose_spec) h)
      simp only [Option.some.injEq] at this
      rw [this]
  · exact s189Label_none hc

omit [Fintype W] [LinearOrder W] [Nonempty V] in
/-- `θ a b` and `c` a block of its own: `a` sees `c` iff `b` does. -/
lemma s189_single {G : Option (V ⊕ W) → Option (V ⊕ W) → Prop} (hθ : IsCongruence G θ)
    {a b c : Option (V ⊕ W)} (hab : θ a b) (hc : ∀ c', θ c' c → c' = c) : G a c ↔ G b c := by
  constructor
  · intro h
    obtain ⟨c', h1, h2⟩ := hθ a b c hab h
    rwa [hc c' (θ.symm h2)] at h1
  · intro h
    obtain ⟨c', h1, h2⟩ := hθ b a c (θ.symm hab) h
    rwa [hc c' (θ.symm h2)] at h1

/-- **The structure of a frame of the family that is not simple.** -/
theorem s189_bad (hc : IsCentral RF none) (hs : S225Simple RF none)
    (hns : ¬ S225Simple (s189G RF e) none) :
    ∃ ℓ : W → s189Lab V W, s189E1 RF ℓ e ∧ s189E2 RF (fun w => s189Coarse (ℓ w)) e := by
  have hθex : ∃ θ : Setoid (Option (V ⊕ W)), IsCongruence (s189G RF e) θ ∧
      ¬ (∀ u v, θ u v) ∧ ¬ (∀ u v, θ u v → u = v) := by
    by_contra hno
    apply hns
    refine ⟨s189G_noSink hs, fun θ hθ => ?_⟩
    by_cases h : ∀ u v, θ u v
    · exact Or.inl h
    · right
      by_contra h'
      exact hno ⟨θ, hθ, h, h'⟩
  obtain ⟨θ, hθ, hall, hdisc⟩ := hθex
  have hd := s189_restrict hc hs hθ hall
  refine ⟨s189Label θ, ⟨s189Label_valid, ?_, ?_⟩, ?_⟩
  · by_contra hno
    push Not at hno
    apply hdisc
    intro u v huv
    rcases v with _ | v | t
    · rcases u with _ | u | w
      · rfl
      · exact absurd (hd (some u) none huv) (by simp)
      · exact (s189Label_none (hno w) none (θ.symm huv)).symm
    · rcases u with _ | u | w
      · exact absurd (hd none (some v) huv) (by simp)
      · have := hd (some u) (some v) huv
        simp only [Option.some.injEq] at this
        rw [this]
      · exact (s189Label_none (hno w) _ (θ.symm huv)).symm
    · exact s189Label_none (hno t) u huv
  · intro w y hy c hcX
    exact s189_single hθ (s189Label_anchor hy) (s189Label_X hd hcX)
  · intro w v hv
    simp only at hv
    have hwv : θ (some (.inr w)) (some (.inl v)) := by
      apply s189Label_anchor (y := some (.inl v))
      rcases hl : s189Label θ w with _ | (_ | (_ | (v' | t))) <;> rw [hl] at hv <;>
        simp only [s189Coarse, Option.some.injEq, reduceCtorEq] at hv
      rw [hv]
    constructor
    · intro u hu
      by_contra hne
      have h1 : s189G RF e (some (.inr w)) (some (.inl u)) := by
        show e (w, .inl u) = true; simpa using hne
      obtain ⟨c', hc1, hc2⟩ := hθ _ _ _ hwv h1
      rcases c' with _ | u' | t
      · exact absurd (hd (some u) none hc2) (by simp)
      · have := hd (some u) (some u') hc2
        simp only [Option.some.injEq] at this
        subst this
        exact hu hc1
      · exact hc1
    · intro t ht
      by_contra hne
      have h1 : s189G RF e (some (.inr w)) (some (.inr t)) := by
        show e (w, .inr t) = true; simpa using hne
      obtain ⟨c', hc1, hc2⟩ := hθ _ _ _ hwv h1
      obtain ⟨p1, p2⟩ := s189Label_pure ht
      rcases c' with _ | u' | t'
      · exact p1 hc2
      · exact p2 u' hc2
      · exact hc1

end label

end Modal
