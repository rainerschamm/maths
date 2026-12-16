import Maths.Statements.S217.Defs

/-!
# S217(a): the structure lemma

Let a point `r` have the type `τ†` in a model on a frame, and let `D` be the set of the points of
type
`d₁`. Then `D ≠ ∅`, `r ∉ D`, and
* (b1) there is no arrow inside `D`, none between `r` and `D` in either direction, and `r ↛ r`;
* (b2) `r` has a successor of 2-type `B`, and every such successor `b` has `b ≠ r`, `b ∉ D` and no
arrow
  between `b` and `D` in either direction;
* (b3) for every such `b`, every successor `v ∉ D` of `r` satisfies one of: `v` has an arrow into
`D`;
  or there is no arrow between `v` and `D` in either direction; or `v` has no arrow to `r`, none to
`b`
  and none into `D`.
-/

namespace Modal.S217

open Formula

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

section unfold

variable (R V)

/-- The colour of a point: `p` is true there. -/
def col (u : W) : Prop := u ∈ V 0

end unfold

lemma sat_P (u : W) : Sat R V P u ↔ col V u := Iff.rfl

lemma sat_gG0 (u : W) : Sat R V gG0 u ↔
    ¬ col V u ∧ (∃ v, R u v ∧ col V v) ∧ ∃ v, R u v ∧ ¬ col V v := by
  simp [gG0, sat_P]

lemma sat_gG1 (u : W) : Sat R V gG1 u ↔
    col V u ∧ (∃ v, R u v ∧ col V v) ∧ ∃ v, R u v ∧ ¬ col V v := by
  simp [gG1, sat_P]

lemma sat_gD1 (u : W) : Sat R V gD1 u ↔
    col V u ∧ (∃ v, R u v ∧ ¬ col V v) ∧ ∀ v, R u v → ¬ col V v := by
  simp [gD1, sat_P]

lemma sat_gE0 (u : W) : Sat R V gE0 u ↔
    ¬ col V u ∧ (∃ v, R u v ∧ ¬ col V v) ∧ ∀ v, R u v → ¬ col V v := by
  simp [gE0, sat_P]

lemma sat_alpha (u : W) : Sat R V alpha u ↔
    ¬ col V u ∧ (∃ v, R u v ∧ Sat R V gG0 v) ∧ (∃ v, R u v ∧ Sat R V gG1 v) ∧
      (∃ v, R u v ∧ Sat R V gD1 v) ∧ (∃ v, R u v ∧ Sat R V gE0 v) ∧
      ∀ v, R u v → (Sat R V gG0 v ∨ Sat R V gG1 v ∨ Sat R V gD1 v ∨ Sat R V gE0 v) := by
  simp [alpha, sat_P]

lemma sat_beta (u : W) : Sat R V beta u ↔
    col V u ∧ (∃ v, R u v ∧ Sat R V gG0 v) ∧ (∃ v, R u v ∧ Sat R V gG1 v) ∧
      ∀ v, R u v → (Sat R V gG0 v ∨ Sat R V gG1 v) := by
  simp [beta, sat_P]

lemma sat_zeta (u : W) : Sat R V zeta u ↔
    ¬ col V u ∧ (∃ v, R u v ∧ Sat R V gG0 v) ∧ ∀ v, R u v → Sat R V gG0 v := by
  simp [zeta, sat_P]

lemma sat_tauHat (u : W) : Sat R V tauHat u ↔
    col V u ∧ (∃ v, R u v ∧ Sat R V alpha v) ∧ (∃ v, R u v ∧ Sat R V beta v) ∧
      (∃ v, R u v ∧ Sat R V zeta v) ∧
      ∀ v, R u v → (Sat R V alpha v ∨ Sat R V beta v ∨ Sat R V zeta v) := by
  simp [tauHat, sat_P]

/-- **S217(a)**, the structure lemma. `D` is the set of the points of type `d₁`. -/
theorem S217a {r : W} (hr : Sat R V tauHat r) :
    let D := {u | Sat R V gD1 u}
    D.Nonempty ∧ r ∉ D ∧
    -- (b1)
    (∀ u ∈ D, ∀ v ∈ D, ¬ R u v) ∧ (∀ u ∈ D, ¬ R r u ∧ ¬ R u r) ∧ ¬ R r r ∧
    -- (b2)
    (∃ b, R r b ∧ Sat R V beta b) ∧
    (∀ b, R r b → Sat R V beta b → b ≠ r ∧ b ∉ D ∧ ∀ u ∈ D, ¬ R b u ∧ ¬ R u b) ∧
    -- (b3)
    (∀ b, R r b → Sat R V beta b → ∀ v, R r v → v ∉ D →
      (∃ u ∈ D, R v u) ∨ (∀ u ∈ D, ¬ R v u ∧ ¬ R u v) ∨
      (¬ R v r ∧ ¬ R v b ∧ ∀ u ∈ D, ¬ R v u)) := by
  intro D
  rw [sat_tauHat] at hr
  obtain ⟨hcr, ⟨a, hra, ha⟩, ⟨b₀, hrb₀, hb₀⟩, ⟨y, hry, hy⟩, hall⟩ := hr
  -- facts about the points of `D`
  have hDcol : ∀ u ∈ D, col V u := fun u hu => ((sat_gD1 u).1 hu).1
  have hDsucc : ∀ u ∈ D, ∀ v, R u v → ¬ col V v := fun u hu => ((sat_gD1 u).1 hu).2.2
  -- a point of 2-type `B` has colour 1 and no successor in `D`
  have hBcol : ∀ b, Sat R V beta b → col V b := fun b hb => ((sat_beta b).1 hb).1
  have hBnoD : ∀ b, Sat R V beta b → ∀ u ∈ D, ¬ R b u := by
    intro b hb u hu hbu
    rcases ((sat_beta b).1 hb).2.2.2 u hbu with h | h
    · exact ((sat_gG0 u).1 h).1 (hDcol u hu)
    · obtain ⟨v, huv, hv⟩ := ((sat_gG1 u).1 h).2.1
      exact hDsucc u hu v huv hv
  have hBnotD : ∀ b, Sat R V beta b → b ∉ D := by
    intro b hb hbD
    obtain ⟨v, hbv, hv⟩ := ((sat_beta b).1 hb).2.2.1
    exact hDsucc b hbD v hbv ((sat_gG1 v).1 hv).1
  -- no successor of `r` lies in `D`
  have hrnoD : ∀ u ∈ D, ¬ R r u := by
    intro u hu hru
    rcases hall u hru with h | h | h
    · exact ((sat_alpha u).1 h).1 (hDcol u hu)
    · obtain ⟨v, huv, hv⟩ := ((sat_beta u).1 h).2.2.1
      exact hDsucc u hu v huv ((sat_gG1 v).1 hv).1
    · exact ((sat_zeta u).1 h).1 (hDcol u hu)
  -- the successor `y` of 2-type `C'` has the 1-type `e₀`; so `r ↛ r`
  have hy_succ : ∀ v, R y v → ¬ col V v := fun v hyv => ((sat_gG0 v).1 (((sat_zeta y).1 hy).2.2 v
      hyv)).1
  have hnoloop : ¬ R r r := by
    intro hrr
    rcases hall r hrr with h | h | h
    · exact ((sat_alpha r).1 h).1 hcr
    · rcases ((sat_beta r).1 h).2.2.2 y hry with h' | h'
      · obtain ⟨v, hyv, hv⟩ := ((sat_gG0 y).1 h').2.1
        exact hy_succ v hyv hv
      · exact ((sat_zeta y).1 hy).1 ((sat_gG1 y).1 h').1
    · exact ((sat_zeta r).1 h).1 hcr
  have hrnotD : r ∉ D := fun hrD => hDsucc r hrD b₀ hrb₀ (hBcol b₀ hb₀)
  refine ⟨?_, hrnotD, ?_, ?_, hnoloop, ⟨b₀, hrb₀, hb₀⟩, ?_, ?_⟩
  · obtain ⟨u, hau, hu⟩ := ((sat_alpha a).1 ha).2.2.2.1
    exact ⟨u, hu⟩
  · intro u hu v hv huv
    exact hDsucc u hu v huv (hDcol v hv)
  · intro u hu
    exact ⟨hrnoD u hu, fun hur => hDsucc u hu r hur hcr⟩
  · intro b hrb hb
    refine ⟨fun h => hnoloop (h ▸ hrb), hBnotD b hb, fun u hu => ⟨hBnoD b hb u hu, ?_⟩⟩
    exact fun hub => hDsucc u hu b hub (hBcol b hb)
  · intro b _ hb v hrv _
    rcases hall v hrv with h | h | h
    · obtain ⟨u, hvu, hu⟩ := ((sat_alpha v).1 h).2.2.2.1
      exact Or.inl ⟨u, hu, hvu⟩
    · exact Or.inr (Or.inl fun u hu => ⟨hBnoD v h u hu, fun huv => hDsucc u hu v huv (hBcol v h)⟩)
    · have hsucc : ∀ w, R v w → ¬ col V w := fun w hvw => ((sat_gG0 w).1 (((sat_zeta v).1 h).2.2 w
        hvw)).1
      exact Or.inr (Or.inr ⟨fun h' => hsucc r h' hcr, fun h' => hsucc b h' (hBcol b hb),
        fun u hu h' => hsucc u h' (hDcol u hu)⟩)

end Modal.S217
