import Maths.Statements.S197

/-!
# S182 (monograph Theorem 10.17, `thm:inside-simple`): every frame inside simple frames

Notation (statement 182, §10 of the monograph). Frames have a central point `x`; here a frame on
`Option α` has the central point `none` and the non-central points `some a`. A frame is **simple**
(`S225Simple`, Theorem 175) if it has no sink and no proper congruence. An *extension* of a frame
`RF` on `Option Y` by the points `V` is a frame `G` on `Option (Y ⊕ V)` with
`RF a b ↔ G (a.map inl) (b.map inl)`: its restriction to `x` and `Y` is `RF` (so `RF` is an
induced subframe of `G`).

**The construction** (`s182G RF RH R`, Definition before Theorem 10.17): `RF` any frame on
`Option Y`, `RH` a frame on `Option V`, sets `R y ⊆ V` (`R : Y → Finset V`). On `Option (Y ⊕ V)`:
the arrows of `RF` among `Y`, those of `RH` among `V`, no arrow from `V` to `Y`, `y → v` iff
`v ∉ R y`, and `x` central.

**Theorem 182.**
(a) `S182a`: if `RF`, `RH` have the central point `none`, `RH` is simple, every `R y` is non-empty,
  `R` is injective, and (the condition the proof uses) for all `v ∈ V`, `y ∈ Y` some `u ∈ N(v)`
  is not in `R y`, then `s182G RF RH R` has the central point `none`, is simple, and is an
  extension of `RF`. `S182a_card` is the book's form: `|N(v)| ≥ t` for every `v` and
  `1 ≤ |R y| ≤ t - 1`. `S182a_axiom`: the frame is an axiom frame for every `0 < p < 1` (`V`, `Y`
  finite, `V` non-empty), via `s197_axiom_of_rigid` (Theorem 175(a) for simple frames).
(b) `S182b`: every frame `RF` on `Option Y` (`Y` finite, `k = |Y|`, `none` central) has, for every
  `r ≥ r(k) = max(5, ⌈4 + 3 log₃ k⌉)` (`s182r`), an extension by `Fin r` (so a frame with `k + r`
  non-central points) that is simple and has the central point `none`; `S182b_axiom`: it is an
  axiom frame for every `0 < p < 1`.

**A sharper bound** (`S182b_sharp`): the same holds for every `r ≥ 3` with `k + 1 ≤ 2^(r-1)`, that
is `r ≥ max(3, 1 + ⌈log₂(k+1)⌉)`. `s182_r_bound` shows that `r ≥ r(k)` implies this, so (b) is
derived from it.

**Proof, and how it differs from the book's.** (a) is the book's proof (restriction of a
congruence to `V ∪ {x}`, then the cases one block / single points), with the book's cardinality
condition `|N(v)| ≥ t > |R_y|` replaced by what it is used for: some `u ∈ N(v) ∖ R_y`. (b) The
book takes for `H` the gadget `𝓕_r` of Theorem 181(a) (`|N(v)| ≥ ⌈(r-1)/3⌉`, sets `R_y` of size
`t - 1`) for `r = r(k)`, and reaches the larger sizes by Theorem 175(b) and a count of the pairs
`(O, ℓ)` that are not twins. Here instead: for every `r ≥ 3` the explicit gadget `s182Gad r`
(points `0, …, r-1`: `1` has a loop and no other arrow, `2 → 0`, and `j ≥ 3` sees `1, …, j-1`;
no other arrows) is simple (`s182_gad_simple`, by Theorem 175(b), `s225_ext_simple`, adding the
points one at a time), and its last point `r - 1` is seen by no non-central point, itself
included; so `u = r - 1` works in (a) for every `R_y ⊆ {0, …, r-2}`, and the `R_y` are taken from
the binary digits of the index of `y` plus one (`s182Rset`). This gives all sizes `r ≥ 3` with
`k + 1 ≤ 2^(r-1)` directly, without Theorem 181 or the twin count. Theorem 181(a) and the count
`2^(j+1) - 3j - 2` of non-twin pairs are not formalised.

**Not formalised.** The gadget `𝓕_r` of Theorem 181(a) and its bound `|N(v)| ≥ (r-1)/3`; the
count of non-twin pairs in the proof of Theorem 175(d). (They are not needed for (b), see above.)
"In particular … `k + O(log k)`" is the content of `S182b` with `r(k)`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

/-! ## The construction and part (a) -/

/-- The frame `𝒢` of Theorem 182 on `Option (Y ⊕ V)`. -/
def s182G {Y V : Type*} (RF : Option Y → Option Y → Prop) (RH : Option V → Option V → Prop)
    (R : Y → Finset V) : Option (Y ⊕ V) → Option (Y ⊕ V) → Prop
  | some (.inl y), some (.inl y') => RF (some y) (some y')
  | some (.inl y), some (.inr v) => v ∉ R y
  | some (.inr _), some (.inl _) => False
  | some (.inr v), some (.inr v') => RH (some v) (some v')
  | _, _ => True

section partA

variable {Y V : Type*} {RF : Option Y → Option Y → Prop} {RH : Option V → Option V → Prop}
  {R : Y → Finset V}

lemma s182G_central : IsCentral (s182G RF RH R) none :=
  ⟨trivial, fun u => by rcases u with _ | _ | _ <;> exact ⟨trivial, trivial⟩⟩

lemma s182G_ext (hF : IsCentral RF none) (a b : Option Y) :
    RF a b ↔ s182G RF RH R (a.map Sum.inl) (b.map Sum.inl) := by
  rcases a with _ | a <;> rcases b with _ | b
  · exact iff_of_true hF.1 trivial
  · exact iff_of_true (hF.2 _).1 trivial
  · exact iff_of_true (hF.2 _).2 trivial
  · exact Iff.rfl

/-- **Theorem 182(a)** (with the condition `∃ u ∈ N(v) ∖ R_y` that the proof uses). -/
theorem S182a (hF : IsCentral RF none) (hHc : IsCentral RH none) (hH : S225Simple RH none)
    (hne : ∀ y, (R y).Nonempty) (hinj : Function.Injective R)
    (hsep : ∀ v y, ∃ u, ¬ RH (some v) (some u) ∧ u ∉ R y) :
    IsCentral (s182G RF RH R) none ∧ S225Simple (s182G RF RH R) none ∧
      ∀ a b, RF a b ↔ s182G RF RH R (a.map Sum.inl) (b.map Sum.inl) := by
  refine ⟨s182G_central, ⟨?_, ?_⟩, s182G_ext hF⟩
  · -- no sink
    intro p hp
    rcases p with _ | y | v
    · exact absurd rfl hp
    · obtain ⟨v, -⟩ := hne y
      exact ⟨some (.inr v), by simp, fun h => h⟩
    · obtain ⟨q, hq, hn⟩ := hH.1 (some v) (by simp)
      rcases q with _ | b
      · exact absurd rfl hq
      · exact ⟨some (.inr b), by simp, hn⟩
  intro s hs
  have sy : ∀ {u v}, s u v → s v u := fun h => s.symm h
  have tr : ∀ {u v t}, s u v → s v t → s u t := fun h h' => s.trans h h'
  let eV : Option V → Option (Y ⊕ V) := Option.map Sum.inr
  let s0 : Setoid (Option V) :=
    ⟨fun a b => s (eV a) (eV b), ⟨fun a => s.refl (eV a), fun h => sy h, fun h h' => tr h h'⟩⟩
  have hs0r : ∀ a b, s0 a b ↔ s (eV a) (eV b) := fun _ _ => Iff.rfl
  have hs0 : IsCongruence RH s0 := by
    intro u u' v huu' huv
    have hG : s182G RF RH R (eV u) (eV v) := by
      rcases u with _ | u
      · trivial
      rcases v with _ | v
      · trivial
      · exact huv
    obtain ⟨q, h1, h2⟩ := hs (eV u) (eV u') (eV v) huu' hG
    rcases q with _ | y | b
    · exact ⟨none, by rcases u' with _ | u' <;> exact (hHc.2 _).2, h2⟩
    · rcases u' with _ | u'
      · exact ⟨v, (hHc.2 v).1, s0.refl v⟩
      · exact absurd h1 (fun h => h)
    · refine ⟨some b, ?_, h2⟩
      rcases u' with _ | u'
      · exact (hHc.2 _).1
      · exact h1
  rcases hH.2 s0 hs0 with hall | hd
  · -- one block
    left
    have hV : ∀ v : V, s (some (.inr v)) none := fun v => (hs0r (some v) none).1 (hall _ _)
    have hu : ∀ p, s p none := by
      intro p
      rcases p with _ | y | v
      · exact s.refl _
      · obtain ⟨v, -⟩ := hne y
        obtain ⟨q, hq, hsq⟩ := hs none (some (.inr v)) (some (.inl y)) (sy (hV v)) trivial
        rcases q with _ | y' | b
        · exact hsq
        · exact absurd hq (fun h => h)
        · exact tr hsq (hV b)
      · exact hV v
    exact fun u v => tr (hu u) (sy (hu v))
  · -- every point of `V ∪ {x}` alone
    right
    have hd' : ∀ a b, s (eV a) (eV b) → a = b := fun a b h => hd a b ((hs0r a b).2 h)
    have hVx : ∀ u : V, ¬ s (some (.inr u)) none := fun u h => by
      have := hd' (some u) none h
      simp at this
    have L2 : ∀ y v, ¬ s (some (.inl y)) (some (.inr v)) := by
      intro y v h
      obtain ⟨u, hu1, hu2⟩ := hsep v y
      obtain ⟨q, hq, hsq⟩ := hs _ _ (some (.inr u)) h (show u ∉ R y from hu2)
      rcases q with _ | y' | b
      · exact hVx u hsq
      · exact hq
      · obtain rfl : u = b := by simpa using hd' (some u) (some b) hsq
        exact hu1 hq
    have L3 : ∀ y, ¬ s (some (.inl y)) none := by
      intro y h
      obtain ⟨u, hu⟩ := hne y
      obtain ⟨q, hq, hsq⟩ := hs none (some (.inl y)) (some (.inr u)) (sy h) trivial
      rcases q with _ | y' | b
      · exact hVx u hsq
      · exact L2 y' u (sy hsq)
      · obtain rfl : u = b := by simpa using hd' (some u) (some b) hsq
        exact hq hu
    have L4 : ∀ y y', s (some (.inl y)) (some (.inl y')) → ∀ u, u ∉ R y → u ∉ R y' := by
      intro y y' h u hu
      obtain ⟨q, hq, hsq⟩ := hs _ _ (some (.inr u)) h (show u ∉ R y from hu)
      rcases q with _ | y'' | b
      · exact absurd hsq (hVx u)
      · exact absurd (sy hsq) (L2 y'' u)
      · obtain rfl : u = b := by simpa using hd' (some u) (some b) hsq
        exact hq
    have L5 : ∀ y y', s (some (.inl y)) (some (.inl y')) → y = y' := by
      intro y y' h
      refine hinj (Finset.ext fun u => ⟨fun h1 => ?_, fun h1 => ?_⟩)
      · by_contra h2
        exact (L4 y' y (sy h) u h2) h1
      · by_contra h2
        exact (L4 y y' h u h2) h1
    intro p q hpq
    rcases p with _ | y | v <;> rcases q with _ | y' | v'
    · rfl
    · exact absurd (sy hpq) (L3 y')
    · exact absurd (sy hpq) (hVx v')
    · exact absurd hpq (L3 y)
    · rw [L5 y y' hpq]
    · exact absurd hpq (L2 y v')
    · exact absurd hpq (hVx v)
    · exact absurd (sy hpq) (L2 y' v)
    · simpa using hd' (some v) (some v') hpq

/-- **Theorem 182(a)**, the book's form: `|N(v)| ≥ t` for every `v ∈ V`, and
`1 ≤ |R_y| ≤ t - 1` with the `R_y` distinct. -/
theorem S182a_card [Fintype V] [DecidableRel RH] (hF : IsCentral RF none)
    (hHc : IsCentral RH none) (hH : S225Simple RH none) {t : ℕ}
    (hN : ∀ v, t ≤ (Finset.univ.filter fun u => ¬ RH (some v) (some u)).card)
    (hR : ∀ y, 1 ≤ (R y).card ∧ (R y).card ≤ t - 1) (hinj : Function.Injective R) :
    IsCentral (s182G RF RH R) none ∧ S225Simple (s182G RF RH R) none ∧
      ∀ a b, RF a b ↔ s182G RF RH R (a.map Sum.inl) (b.map Sum.inl) := by
  refine S182a hF hHc hH (fun y => Finset.card_pos.1 (hR y).1) hinj fun v y => ?_
  have hlt : (R y).card < (Finset.univ.filter fun u => ¬ RH (some v) (some u)).card := by
    have := hR y; have := hN v; omega
  obtain ⟨u, hu, hnu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨u, (Finset.mem_filter.1 hu).2, hnu⟩

/-- A simple frame is rigid. -/
lemma s182_rigid_of_simple {W : Type*} {G : W → W → Prop} {x : W} (hs : S225Simple G x) :
    s197Rigid G x :=
  ⟨hs.1, fun _ hc hp => (s197_not_proper hs hc hp).elim⟩

/-- **Theorem 182(a)**: the frame is an axiom frame for every `0 < p < 1`. -/
theorem S182a_axiom [Finite Y] [Finite V] [Nonempty V] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF : IsCentral RF none) (hHc : IsCentral RH none) (hH : S225Simple RH none)
    (hne : ∀ y, (R y).Nonempty) (hinj : Function.Injective R)
    (hsep : ∀ v y, ∃ u, ¬ RH (some v) (some u) ∧ u ∉ R y) : s168Axiom p (s182G RF RH R) := by
  obtain ⟨hc, hs, -⟩ := S182a hF hHc hH hne hinj hsep
  obtain ⟨v⟩ := ‹Nonempty V›
  exact s197_axiom_of_rigid hp0 hp1 hc ⟨some (.inr v), by simp⟩ (s182_rigid_of_simple hs)

end partA

/-! ## The gadget -/

/-- The arrows of the gadget among its points `0, …, r-1`: `1 → 1`, `2 → 0`, and `j → i` for
`3 ≤ j`, `1 ≤ i < j`. -/
def s182A (a b : ℕ) : Prop := (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (3 ≤ a ∧ 1 ≤ b ∧ b < a)

/-- The gadget with `r` non-central points, on `Option (Fin r)`. -/
def s182Gad (r : ℕ) : Option (Fin r) → Option (Fin r) → Prop
  | some a, some b => s182A a.val b.val
  | _, _ => True

lemma s182Gad_central (r : ℕ) : IsCentral (s182Gad r) none :=
  ⟨trivial, fun u => by rcases u with _ | _ <;> exact ⟨trivial, trivial⟩⟩

/-- The gadget with one point is `K₂`, which is simple. -/
lemma s182_gad_simple_one : S225Simple (s182Gad 1) none := by
  have h0 : ∀ u : Option (Fin 1), u = none ∨ u = some 0 := by
    intro u; rcases u with _ | u
    · exact Or.inl rfl
    · exact Or.inr (by rw [Subsingleton.elim u 0])
  refine ⟨fun y hy => ⟨some 0, by simp, ?_⟩, fun s _ => ?_⟩
  · rcases h0 y with rfl | rfl
    · exact absurd rfl hy
    · simp [s182Gad, s182A]
  · by_cases h : s none (some 0)
    · left
      have hu : ∀ u, s u none := by
        intro u; rcases h0 u with rfl | rfl
        · exact s.refl _
        · exact s.symm h
      exact fun u v => s.trans (hu u) (s.symm (hu v))
    · right
      intro u v huv
      rcases h0 u with rfl | rfl <;> rcases h0 v with rfl | rfl
      · rfl
      · exact absurd huv h
      · exact absurd (s.symm huv) h
      · rfl

/-- The arithmetic of the twin condition for the gadget. -/
lemma s182_twin_arith (r c : ℕ) (hr : 1 ≤ r) (hc : c < r)
    (hloop : s182A c c ↔ s182A r c ∨ s182A r r)
    (hall : ∀ a < r, a ≠ c → (s182A r a ↔ s182A c a)) : False := by
  by_cases hcase : (c + 1 = r ∧ 3 ≤ r) ∨ r = 1 ∨ (r = 2 ∧ c = 0)
  · have h1 : s182A r c ∨ s182A r r := by unfold s182A; omega
    have h2 := hloop.2 h1
    unfold s182A at h2
    omega
  · by_cases h2 : r = 2
    · have h := (hall 0 (by omega) (by omega)).1 (by unfold s182A; omega)
      unfold s182A at h; omega
    · have h := (hall (r - 1) (by omega) (by omega)).1 (by unfold s182A; omega)
      unfold s182A at h; omega

/-- **The gadget is simple** for every `r ≥ 1` (Theorem 175(b), one point at a time). -/
theorem s182_gad_simple : ∀ r, 1 ≤ r → S225Simple (s182Gad r) none := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact s182_gad_simple_one
  | succ r hr ih =>
    have := s225_ext_simple (W := Option (Fin (r + 1))) (W0 := Option (Fin r))
      (R := s182Gad (r + 1)) (R0 := s182Gad r) (e := Option.map Fin.castSucc)
      (Option.map_injective (Fin.castSucc_injective _)) (w := some (Fin.last r))
      (fun u => by
        rcases u with _ | u
        · exact Or.inr ⟨none, rfl⟩
        · by_cases hu : u.val < r
          · exact Or.inr ⟨some ⟨u.val, hu⟩, by simp⟩
          · have := u.isLt
            exact Or.inl (by simp only [Option.some.injEq, Fin.ext_iff, Fin.val_last]; omega))
      (fun a => by
        rcases a with _ | a
        · simp
        · simpa [Fin.ext_iff] using (Fin.castSucc_lt_last a).ne)
      (fun a b => by
        rcases a with _ | a <;> rcases b with _ | b
        · exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl
        · simp only [Option.map_some, s182Gad, Fin.val_castSucc])
      (x0 := none) (s182Gad_central _)
      (fun a ha => by
        rcases a with _ | a
        · exact absurd rfl ha
        · have := a.isLt
          simp only [Option.map_some, s182Gad, Fin.val_castSucc, Fin.val_last, s182A]
          omega)
      (by
        by_cases h2 : r = 2
        · exact ⟨some ⟨1, by omega⟩, by simp, by
            simp only [Option.map_some, s182Gad, Fin.val_castSucc, Fin.val_last, s182A]; omega⟩
        · exact ⟨some ⟨0, by omega⟩, by simp, by
            simp only [Option.map_some, s182Gad, Fin.val_castSucc, Fin.val_last, s182A]; omega⟩)
      (fun z hz ⟨hall, hloop⟩ => by
        rcases z with _ | c
        · exact hz rfl
        simp only [Option.map_some, s182Gad, Fin.val_castSucc, Fin.val_last] at hloop
        refine s182_twin_arith r c hr c.isLt hloop fun a ha hac => ?_
        have h := hall (some ⟨a, ha⟩) (by simp) (by simpa [Fin.ext_iff] using hac)
        simpa only [Option.map_some, s182Gad, Fin.val_castSucc, Fin.val_last] using h)
      ih
    simpa using this

/-- The last point of the gadget (`r ≥ 3`) is seen by no non-central point. -/
lemma s182_gad_unseen {r : ℕ} (hr : 3 ≤ r) (v : Fin r) :
    ¬ s182Gad r (some v) (some ⟨r - 1, by omega⟩) := by
  have := v.isLt
  simp only [s182Gad, s182A]
  omega

/-! ## Part (b) -/

/-- The sets `R_y` from the binary digits of the index of `y` plus one. -/
noncomputable def s182Rset {Y : Type*} [Fintype Y] (r : ℕ) (y : Y) : Finset (Fin r) :=
  Finset.univ.filter fun u : Fin r => u.val + 1 < r ∧ (Fintype.equivFin Y y + 1 : ℕ).testBit u.val

/-- **Theorem 182(b), sharper form**: for every `r ≥ 3` with `k + 1 ≤ 2^(r-1)`. -/
theorem S182b_sharp {Y : Type*} [Fintype Y] {RF : Option Y → Option Y → Prop}
    (hF : IsCentral RF none) {r : ℕ} (hr : 3 ≤ r) (hk : Fintype.card Y + 1 ≤ 2 ^ (r - 1)) :
    ∃ G : Option (Y ⊕ Fin r) → Option (Y ⊕ Fin r) → Prop,
      IsCentral G none ∧ S225Simple G none ∧ ∀ a b, RF a b ↔ G (a.map Sum.inl) (b.map Sum.inl) := by
  refine ⟨_, S182a (R := s182Rset r) hF (s182Gad_central r) (s182_gad_simple r (by omega))
    ?_ ?_ ?_⟩
  · -- non-empty
    intro y
    have hlt : (Fintype.equivFin Y y : ℕ) + 1 < 2 ^ (r - 1) := by
      have := (Fintype.equivFin Y y).isLt; omega
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (x := (Fintype.equivFin Y y : ℕ) + 1)
      (by omega)
    have hir : i < r - 1 := by
      by_contra h
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num)
        (by omega : r - 1 ≤ i)))
      rw [this] at hi; exact absurd hi (by simp)
    exact ⟨⟨i, by omega⟩, by
      simp only [s182Rset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hi⟩⟩
  · -- injective
    intro y y' h
    have hb : ∀ y : Y, ∀ i, r - 1 ≤ i → (Fintype.equivFin Y y + 1 : ℕ).testBit i = false := by
      intro y i hi
      have := (Fintype.equivFin Y y).isLt
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega)
        (Nat.pow_le_pow_right (by norm_num) hi))
    have heq : (Fintype.equivFin Y y : ℕ) + 1 = (Fintype.equivFin Y y' : ℕ) + 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < r - 1
      · have := congrArg (fun S => (⟨i, by omega⟩ : Fin r) ∈ S) h
        simp only [s182Rset, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
        have hi' : i + 1 < r := by omega
        simp only [hi', true_and] at this
        exact Bool.eq_iff_iff.2 this
      · rw [hb y i (by omega), hb y' i (by omega)]
    exact (Fintype.equivFin Y).injective (Fin.ext (by omega))
  · -- the last point separates
    intro v y
    refine ⟨⟨r - 1, by omega⟩, s182_gad_unseen hr v, ?_⟩
    simp [s182Rset]
    omega

/-- `r(k) = max(5, ⌈4 + 3 log₃ k⌉)`. -/
noncomputable def s182r (k : ℕ) : ℕ := max 5 ⌈(4 : ℝ) + 3 * Real.logb 3 k⌉₊

/-- `r ≥ r(k)` implies `r ≥ 5` and `k + 1 ≤ 2^(r-1)` (the book's `3^((r-4)/3) ≥ k`). -/
lemma s182_r_bound {k r : ℕ} (h : s182r k ≤ r) : 5 ≤ r ∧ k + 1 ≤ 2 ^ (r - 1) := by
  have h5 : 5 ≤ r := le_trans (le_max_left _ _) h
  refine ⟨h5, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.one_le_two_pow
  have hc : (4 : ℝ) + 3 * Real.logb 3 k ≤ r := Nat.ceil_le.1 (le_trans (le_max_right _ _) h)
  have hlog : Real.logb 3 k ≤ ((r : ℝ) - 4) / 3 := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) ≤ (3 : ℝ) ^ (((r : ℝ) - 4) / 3) :=
    (Real.logb_le_iff_le_rpow (by norm_num) hkpos).1 hlog
  have h3 : (k : ℝ) ^ 3 ≤ (3 : ℝ) ^ (r - 4) := by
    have := pow_le_pow_left₀ hkpos.le h1 3
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (((r : ℝ) - 4) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      at this
    have hr4 : (((r : ℝ) - 4) / 3 * ((3 : ℕ) : ℝ)) = ((r - 4 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 4 ≤ r)]; ring
    rw [hr4, Real.rpow_natCast] at this
    exact this
  have h3n : k ^ 3 ≤ 3 ^ (r - 4) := by exact_mod_cast h3
  have h8 : 3 ^ (r - 4) ≤ (2 ^ (r - 4)) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have hk2 : k ≤ 2 ^ (r - 4) := (Nat.pow_le_pow_iff_left (by norm_num)).1 (h3n.trans h8)
  have : 2 ^ (r - 1) = 8 * 2 ^ (r - 4) := by
    rw [show r - 1 = 3 + (r - 4) by omega, pow_add]; norm_num
  omega

/-- **Theorem 182(b)**: every frame with `k` non-central points has, for every `r ≥ r(k)`, a simple
extension by `r` points (a simple frame with `k + r` non-central points containing it as an induced
subframe). -/
theorem S182b {Y : Type*} [Fintype Y] {RF : Option Y → Option Y → Prop}
    (hF : IsCentral RF none) {r : ℕ} (hr : s182r (Fintype.card Y) ≤ r) :
    ∃ G : Option (Y ⊕ Fin r) → Option (Y ⊕ Fin r) → Prop,
      IsCentral G none ∧ S225Simple G none ∧ ∀ a b, RF a b ↔ G (a.map Sum.inl) (b.map Sum.inl) := by
  obtain ⟨h5, hk⟩ := s182_r_bound hr
  exact S182b_sharp hF (by omega) hk

/-- **Theorem 182(b)**, with "axiom frame for every `0 < p < 1`". -/
theorem S182b_axiom {Y : Type*} [Fintype Y] {RF : Option Y → Option Y → Prop}
    (hF : IsCentral RF none) {r : ℕ} (hr : s182r (Fintype.card Y) ≤ r) :
    ∃ G : Option (Y ⊕ Fin r) → Option (Y ⊕ Fin r) → Prop,
      IsCentral G none ∧ S225Simple G none ∧ (∀ a b, RF a b ↔ G (a.map Sum.inl) (b.map Sum.inl)) ∧
      ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p G := by
  obtain ⟨h5, -⟩ := s182_r_bound hr
  obtain ⟨G, hc, hs, hext⟩ := S182b hF hr
  refine ⟨G, hc, hs, hext, fun p hp0 hp1 => ?_⟩
  exact s197_axiom_of_rigid hp0 hp1 hc ⟨some (.inr ⟨0, by omega⟩), by simp⟩
    (s182_rigid_of_simple hs)

end Modal
