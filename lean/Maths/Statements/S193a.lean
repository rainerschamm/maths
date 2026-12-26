import Maths.Statements.S189Frame

/-!
# S193(a) (monograph Theorem 10.35(a), `thm:gadget-log-k`): no mixed blocks in `𝒲₄(𝓕, n)`

Notation of `Maths/Statements/S189Frame.lean`: the family `𝒲(𝓕, n)` is given by the maps
`e : W × (V ⊕ W) → Bool` (the arrows from the points of `W`), the frame is `s189G RF e` on
`Option (V ⊕ W)` with the central point `none`, the gadget `𝓕` is `RF` on `Option V`, and
`N(v)` is the set of points `u` of `V` with `¬ RF (some v) (some u)`.

`𝒲₄(𝓕, n)` (`s193E1 e`): every point of `W` has arrows to at least four points of `V`.

**Theorem 193(a).** Let `𝓕` be simple with `|N(v)| ≥ |V| - 3` for every `v`. In a frame of
`𝒲₄(𝓕, n)` no proper congruence has a block that contains a point of `V` and a point of `W`.

* `s193_meet`: (E1) and `|N(v)| ≥ |V| - 3` give, for `w ∈ W` and `v ∈ V`, a point `u ∈ N(v)`
  with `w → u` (a counting step: `w` has at least four arrows into `V`, `v` at most three).
* `S193a`: the theorem, for every congruence with at least two blocks (in particular every
  proper congruence), every finite `V` and `W` (for `W = ∅` there is nothing to show; for
  `W ≠ ∅`, (E1) forces `|V| ≥ 4`).

**Proof.** The book's: the restriction of the congruence to `V ∪ {x}` is a congruence of the
simple `𝓕` (`s189_restrict`), so the points of `V` lie in distinct blocks, none with `x`; a point
`w ∈ W` in the block of `v ∈ V` has, by (R2), no arrow into `N(v)`, against `s193_meet`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225

variable {V W : Type*} [Fintype V]

/-- (E1), the family `𝒲₄(𝓕, n)`: every point of `W` has arrows to at least four points of `V`. -/
def s193E1 (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ w, 4 ≤ (univ.filter fun v => e (w, .inl v) = true).card

open Classical in
/-- **The counting step**: a point of `W` with at least four arrows into `V` has an arrow into
`N(v)` when `|N(v)| ≥ |V| - 3`. -/
lemma s193_meet {RF : Option V → Option V → Prop}
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {e : W × (V ⊕ W) → Bool} {w : W} (hw : 4 ≤ (univ.filter fun v => e (w, .inl v) = true).card)
    (v : V) : ∃ u, ¬ RF (some v) (some u) ∧ e (w, .inl u) = true := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun u => RF (some v) (some u))
  rw [card_univ] at hsplit
  have h3 : (univ.filter fun u => RF (some v) (some u)).card <
      (univ.filter fun u => e (w, .inl u) = true).card := by
    have := hN v
    omega
  obtain ⟨u, hu1, hu2⟩ := exists_mem_notMem_of_card_lt_card h3
  refine ⟨u, fun h => hu2 (mem_filter.2 ⟨mem_univ _, h⟩), (mem_filter.1 hu1).2⟩

open Classical in
/-- **Theorem 193(a)**: in a frame of `𝒲₄(𝓕, n)`, a congruence with at least two blocks has no
block with a point of `V` and a point of `W`. -/
theorem S193a {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    {e : W × (V ⊕ W) → Bool} (he : s193E1 e) {θ : Setoid (Option (V ⊕ W))}
    (hθ : IsCongruence (s189G RF e) θ) (htwo : ∃ a b, ¬ θ a b) :
    ∀ v w, ¬ θ (some (.inl v)) (some (.inr w)) := by
  intro v w hvw
  have hne : Nonempty V := by
    have := he w
    have hpos : 0 < (univ.filter fun v => e (w, .inl v) = true).card := by omega
    obtain ⟨u, -⟩ := card_pos.1 hpos
    exact ⟨u⟩
  have hall : ¬ ∀ u v, θ u v := fun h => by
    obtain ⟨a, b, hab⟩ := htwo
    exact hab (h a b)
  have hd := s189_restrict hc hs hθ hall
  obtain ⟨u, hvu, hwu⟩ := s193_meet hN (he w) v
  have h1 : s189G RF e (some (.inr w)) (some (.inl u)) := hwu
  obtain ⟨c, hc1, hc2⟩ := hθ _ _ _ (θ.symm hvw) h1
  rcases c with _ | u' | t
  · exact absurd (hd (some u) none hc2) (by simp)
  · have := hd (some u) (some u') hc2
    simp only [Option.some.injEq] at this
    subst this
    exact hvu hc1
  · exact hc1

end Modal
