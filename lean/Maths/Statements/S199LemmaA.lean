import Maths.Statements.S199a

/-!
# S199(c), Lemma A (monograph Theorem 10.41, proof of (c)): the special points are blocks on
their own

The family `ℬ` of the proof of Theorem 199(c). A frame `R` on `W` with a central point `x`;
special points `sp 1, …, sp s` (distinct, non-central; the book's `u_1, …, u_s`), `2 ≤ h < s`,
the first `h` of them the *coordinates*; `W₀` the non-central points that are not special; bits
`cv j i` (`h + 2 ≤ j ≤ s`, `1 ≤ i ≤ h`, the book's vectors `c_j`) with `cv j 1` false. The sets
`C_j` (`s199C`): for `2 ≤ j ≤ h + 1` the points of `W₀` without arrows to `sp 1, …, sp (j-1)`;
for `h + 2 ≤ j ≤ s` the points of `W₀` with the arrows `cv j` to the coordinates. `X_j`
(`s199X`): `{sp 1, …, sp j}` for `j ≤ h + 1`, `{sp 1, sp 2, sp j}` otherwise. Conditions:
* (F0) `sp 1` has no arrows to non-central points, and every other special point has an arrow
  to `sp 1`;
* (E2) for `2 ≤ j ≤ s`, `sp j` misses `C_j`;
* (E3) for `2 ≤ j ≤ s`, `C_j ≠ ∅` and every non-central point outside `X_j` has an arrow into
  `C_j`;
* (E4) no non-empty `B' ⊆ C_2` without arrows inside it such that every point of `C_2 ∖ B'`
  that receives an arrow from `B'` has an arrow into `B'`.

**Lemma A.** In a frame of `ℬ` every proper congruence has every special point as a block on its
own; a frame of `ℬ` has no sink. — `S199_lemmaA` (for every congruence with at least two blocks,
`IsCongruence`, the back condition; "proper" is not needed beyond two blocks), with the two
steps `s199A_first` (the block of `sp 1`, from (E4)) and `s199A_step` (the step, for an abstract
set `T` of points that are blocks on their own and a set `C` closed under "the same arrows to
`T`").

**Proof.** The book's. The book's congruence conditions (i) and (ii) are used in the form of the
back condition (`IsCongruence`) with the central point. The vectors `c_j` need not be distinct
and `cv j 2` is not used here (both are used only in the probabilistic part).

**Not formalised (rest of Theorem 199(c), (d)).** The probabilistic part of (c) (the weighted
configurations, `τ`, the Chernoff step, (E3) and (E4) in random frames with `E*`, the congruences
with special points as blocks by regime 1 of Theorem 189(b), the final count), hence (c), (d) and
Lemma 201(b).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

variable {W : Type*} {R : W → W → Prop} {x : W}

/-- The block of `x` sees every block: from `x` central and the back condition. -/
lemma s199A_sees (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {a : W}
    (ha : θ a x) (b : W) : ∃ v, R a v ∧ θ b v :=
  hc x a b (θ.symm ha) (hx.2 b).1

/-- **Lemma A, first step**: the block of `sp 1` is `{sp 1}`. -/
theorem s199A_first (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ)
    (htwo : ∃ a b, ¬ θ a b) {s1 : W} (hF0 : ∀ v, v ≠ x → ¬ R s1 v)
    {C2 : Set W} (hC2 : ∀ p, p ≠ x → p ≠ s1 → ¬ R p s1 → p ∈ C2)
    (hC2' : ∀ p ∈ C2, ¬ R p s1)
    (hE4 : ∀ B' : Set W, B' ⊆ C2 → (∃ b, b ∈ B') → (∀ a ∈ B', ∀ b ∈ B', ¬ R a b) →
      (∀ v ∈ C2, v ∉ B' → (∃ a ∈ B', R a v) → ∃ b ∈ B', R v b) → False) :
    ∀ w, θ w s1 → w = s1 := by
  -- `s1` is not in the block of `x`
  have hA : ¬ θ s1 x := by
    intro h
    obtain ⟨a, b, hab⟩ := htwo
    have hv : ∃ v, ¬ θ v x := by
      by_contra hno
      push Not at hno
      exact hab (θ.trans (hno a) (θ.symm (hno b)))
    obtain ⟨v, hv⟩ := hv
    obtain ⟨v', hR, hvv'⟩ := s199A_sees hx hc h v
    by_cases hv'x : v' = x
    · exact hv (hv'x ▸ hvv')
    · exact hF0 v' hv'x hR
  -- every arrow out of the block of `s1` goes into the block of `x`
  have hout : ∀ b, θ b s1 → ∀ y, R b y → θ y x := by
    intro b hb y hR
    obtain ⟨y', hR', hyy'⟩ := hc b s1 y hb hR
    by_cases hy'x : y' = x
    · exact hy'x ▸ hyy'
    · exact absurd hR' (hF0 y' hy'x)
  intro w hw
  by_contra hne
  let B' : Set W := {b | θ b s1 ∧ b ≠ s1}
  have hB'C : B' ⊆ C2 := by
    intro b ⟨hb, hbs⟩
    refine hC2 b (fun h => hA (θ.trans (θ.symm hb) (h ▸ θ.refl b))) hbs fun hR => ?_
    exact hA (hout b hb s1 hR)
  refine hE4 B' hB'C ⟨w, hw, hne⟩ ?_ ?_
  · intro a ⟨ha, _⟩ b ⟨hb, _⟩ hR
    exact hA (θ.trans (θ.symm hb) (hout a ha b hR))
  · intro v hvC hvB ⟨a, ⟨ha, _⟩, hR⟩
    have hvA : θ v x := hout a ha v hR
    obtain ⟨y, hRy, hy⟩ := s199A_sees hx hc hvA s1
    have hys : y ≠ s1 := fun h => hC2' v hvC (h ▸ hRy)
    exact ⟨y, ⟨θ.symm hy, hys⟩, hRy⟩

/-- **Lemma A, the step**, for an abstract set `T` of points that are blocks on their own (with
`s1 ∈ T`) and a set `C` of points without arrows to `s1`, closed under "the same arrows to
`T`". -/
theorem s199A_step (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {T : Set W}
    (hT : ∀ t ∈ T, ∀ w, θ w t → w = t) {s1 : W} (hs1 : s1 ∈ T) {C : Set W}
    (hCs1 : ∀ c ∈ C, ¬ R c s1) (hCne : ∀ c ∈ C, c ≠ s1)
    (hCcl : ∀ c ∈ C, ∀ p, p ≠ x → p ≠ s1 → ¬ R p s1 → (∀ t ∈ T, R p t ↔ R c t) → p ∈ C)
    {y : W} (hne : ∃ c, c ∈ C) (hE2 : ∀ c ∈ C, ¬ R y c)
    (hE3 : ∀ v, v ≠ x → (∀ c ∈ C, ¬ R v c) → v = y ∨ v ∈ T) :
    ∀ w, θ w y → w = y := by
  have hnA : ∀ c ∈ C, ¬ θ c x := by
    intro c hcC h
    obtain ⟨v, hR, hv⟩ := s199A_sees hx hc h s1
    rw [hT s1 hs1 v (θ.symm hv)] at hR
    exact hCs1 c hcC hR
  -- `C` is a union of blocks
  have hcl : ∀ c ∈ C, ∀ p, θ p c → p ∈ C := by
    intro c hcC p hp
    have hsame : ∀ t ∈ T, R p t ↔ R c t := by
      intro t ht
      constructor
      · intro hR
        obtain ⟨v, hR', hv⟩ := hc p c t hp hR
        rwa [hT t ht v (θ.symm hv)] at hR'
      · intro hR
        obtain ⟨v, hR', hv⟩ := hc c p t (θ.symm hp) hR
        rwa [hT t ht v (θ.symm hv)] at hR'
    refine hCcl c hcC p (fun h => hnA c hcC (θ.trans (θ.symm hp) (h ▸ θ.refl p))) ?_ ?_ hsame
    · intro h
      exact hCne c hcC (hT s1 hs1 c (h ▸ θ.symm hp))
    · exact fun hR => hCs1 c hcC ((hsame s1 hs1).1 hR)
  have hyA : ¬ θ y x := by
    intro h
    obtain ⟨c0, hc0⟩ := hne
    obtain ⟨v, hR, hv⟩ := s199A_sees hx hc h c0
    exact hE2 v (hcl c0 hc0 v (θ.symm hv)) hR
  intro w hw
  have hmiss : ∀ c ∈ C, ¬ R w c := by
    intro c hcC hR
    obtain ⟨v, hR', hv⟩ := hc w y c hw hR
    exact hE2 v (hcl c hcC v (θ.symm hv)) hR'
  have hwx : w ≠ x := fun h => hyA (θ.trans (θ.symm hw) (h ▸ θ.refl w))
  rcases hE3 w hwx hmiss with h | h
  · exact h
  · exact (hT w h y (θ.symm hw)).symm

/-! ## The family `ℬ` -/

/-- The sets `C_j` of the proof of Theorem 199(c). -/
def s199C (R : W → W → Prop) (x : W) (sp : ℕ → W) (h s : ℕ) (cv : ℕ → ℕ → Prop) (j : ℕ) :
    Set W :=
  {w | w ≠ x ∧ (∀ i, 1 ≤ i → i ≤ s → w ≠ sp i) ∧
    if j ≤ h + 1 then ∀ i, 1 ≤ i → i + 1 ≤ j → ¬ R w (sp i)
    else ∀ i, 1 ≤ i → i ≤ h → (R w (sp i) ↔ cv j i)}

/-- The sets `X_j`. -/
def s199X (sp : ℕ → W) (h : ℕ) (j : ℕ) : Set W :=
  if j ≤ h + 1 then {w | ∃ i, 1 ≤ i ∧ i ≤ j ∧ w = sp i} else {sp 1, sp 2, sp j}

/-- **Lemma A** (Theorem 199(c)): in a frame of `ℬ` every congruence with at least two blocks
has every special point as a block on its own, and there is no sink. -/
theorem S199_lemmaA (hx : IsCentral R x) {sp : ℕ → W} {h s : ℕ} {cv : ℕ → ℕ → Prop}
    (hh : 2 ≤ h) (hhs : h < s) (hspx : ∀ i, 1 ≤ i → i ≤ s → sp i ≠ x)
    (hcv1 : ∀ j, ¬ cv j 1)
    (hF0a : ∀ v, v ≠ x → ¬ R (sp 1) v) (hF0b : ∀ i, 2 ≤ i → i ≤ s → R (sp i) (sp 1))
    (hE2 : ∀ j, 2 ≤ j → j ≤ s → ∀ w ∈ s199C R x sp h s cv j, ¬ R (sp j) w)
    (hE3 : ∀ j, 2 ≤ j → j ≤ s → (∃ w, w ∈ s199C R x sp h s cv j) ∧
      ∀ v, v ≠ x → v ∉ s199X sp h j → ∃ w ∈ s199C R x sp h s cv j, R v w)
    (hE4 : ∀ B' : Set W, B' ⊆ s199C R x sp h s cv 2 → (∃ b, b ∈ B') →
      (∀ a ∈ B', ∀ b ∈ B', ¬ R a b) →
      (∀ v ∈ s199C R x sp h s cv 2, v ∉ B' → (∃ a ∈ B', R a v) → ∃ b ∈ B', R v b) → False) :
    (∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ R y' y) ∧
    ∀ θ : Setoid W, IsCongruence R θ → (∃ a b, ¬ θ a b) →
      ∀ i, 1 ≤ i → i ≤ s → ∀ w, θ w (sp i) → w = sp i := by
  have hs1x : sp 1 ≠ x := hspx 1 le_rfl (by omega)
  refine ⟨fun y hy => ⟨sp 1, hs1x, hF0a y hy⟩, fun θ hc htwo => ?_⟩
  set C := s199C R x sp h s cv with hCdef
  -- membership in `W₀` for a non-central point other than `sp 1` without an arrow to `sp 1`
  have hW0 : ∀ p, p ≠ x → p ≠ sp 1 → ¬ R p (sp 1) → ∀ i, 1 ≤ i → i ≤ s → p ≠ sp i := by
    intro p _ hp1 hR i hi1 his h
    rcases Nat.lt_or_ge i 2 with hi | hi
    · obtain rfl : i = 1 := by omega
      exact hp1 h
    · exact hR (h ▸ hF0b i hi his)
  have hCs1 : ∀ j, 2 ≤ j → ∀ c ∈ C j, ¬ R c (sp 1) := by
    intro j hj c hcC
    obtain ⟨-, -, hpat⟩ := hcC
    split_ifs at hpat with hjh
    · exact hpat 1 le_rfl (by omega)
    · exact fun hR => hcv1 j ((hpat 1 le_rfl (by omega)).1 hR)
  have hCne : ∀ j, ∀ c ∈ C j, c ≠ sp 1 := fun j c hcC => hcC.2.1 1 le_rfl (by omega)
  -- the block of `sp 1`
  have h1 : ∀ w, θ w (sp 1) → w = sp 1 := by
    refine s199A_first hx hc htwo hF0a (C2 := C 2) (fun p hpx hp1 hR => ?_)
      (hCs1 2 le_rfl) hE4
    refine ⟨hpx, hW0 p hpx hp1 hR, ?_⟩
    simp only [show 2 ≤ h + 1 by omega, ↓reduceIte]
    intro i hi1 hi2
    obtain rfl : i = 1 := by omega
    exact hR
  -- the chain: `sp 1, …, sp j` are blocks on their own for `j ≤ h + 1`
  have hchain : ∀ j, 1 ≤ j → j ≤ h + 1 → ∀ i, 1 ≤ i → i ≤ j → ∀ w, θ w (sp i) → w = sp i := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro _ i hi1 hi2; obtain rfl : i = 1 := by omega
              exact h1
    | succ j hj ih =>
      intro hjh i hi1 hi2
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact ih (by omega) i hi1 (by omega)
      obtain rfl : i = j + 1 := by omega
      -- the step with `T = {sp 1, …, sp j}`
      let T : Set W := {t | ∃ i, 1 ≤ i ∧ i ≤ j ∧ t = sp i}
      have hT : ∀ t ∈ T, ∀ w, θ w t → w = t := by
        rintro t ⟨i, hi1, hi2, rfl⟩
        exact ih (by omega) i hi1 hi2
      have hpat : ∀ c, c ∈ C (j + 1) ↔ c ≠ x ∧ (∀ i, 1 ≤ i → i ≤ s → c ≠ sp i) ∧
          ∀ i, 1 ≤ i → i + 1 ≤ j + 1 → ¬ R c (sp i) := by
        intro c
        simp only [hCdef, s199C, Set.mem_ofPred_eq]
        simp only [hjh, ↓reduceIte]
      refine s199A_step hx hc hT ⟨1, le_rfl, hj, rfl⟩ (C := C (j + 1)) (hCs1 _ (by omega))
        (hCne _) ?_ (hE3 _ (by omega) (by omega)).1 (hE2 _ (by omega) (by omega)) ?_
      · intro c hcC p hpx hp1 hR hsame
        rw [hpat] at hcC ⊢
        refine ⟨hpx, hW0 p hpx hp1 hR, fun i hi1 hi2 hRp => hcC.2.2 i hi1 hi2 ?_⟩
        exact (hsame (sp i) ⟨i, hi1, by omega, rfl⟩).1 hRp
      · intro v hvx hmiss
        by_contra hno
        push Not at hno
        have hvX : v ∉ s199X sp h (j + 1) := by
          simp only [s199X, hjh, ↓reduceIte, Set.mem_ofPred_eq]
          rintro ⟨i, hi1, hi2, rfl⟩
          rcases Nat.lt_or_ge i (j + 1) with hlt | hge
          · exact hno.2 ⟨i, hi1, by omega, rfl⟩
          · exact hno.1 (by rw [show i = j + 1 by omega])
        obtain ⟨w, hwC, hR⟩ := (hE3 _ (by omega) (by omega)).2 v hvx hvX
        exact hmiss w hwC hR
  intro i hi1 his
  rcases Nat.lt_or_ge (h + 1) i with hlt | hge
  · -- the second layer, with `T = {sp 1, …, sp h}`
    let T : Set W := {t | ∃ i, 1 ≤ i ∧ i ≤ h ∧ t = sp i}
    have hT : ∀ t ∈ T, ∀ w, θ w t → w = t := by
      rintro t ⟨i, hi1, hi2, rfl⟩
      exact hchain h (by omega) (by omega) i hi1 hi2
    have hpat : ∀ c, c ∈ C i ↔ c ≠ x ∧ (∀ i', 1 ≤ i' → i' ≤ s → c ≠ sp i') ∧
        ∀ i', 1 ≤ i' → i' ≤ h → (R c (sp i') ↔ cv i i') := by
      intro c
      simp only [hCdef, s199C, Set.mem_ofPred_eq]
      simp only [show ¬ i ≤ h + 1 by omega, ↓reduceIte]
    refine s199A_step hx hc hT ⟨1, le_rfl, by omega, rfl⟩ (C := C i) (hCs1 _ (by omega))
      (hCne _) ?_ (hE3 _ (by omega) his).1 (hE2 _ (by omega) his) ?_
    · intro c hcC p hpx hp1 hR hsame
      rw [hpat] at hcC ⊢
      refine ⟨hpx, hW0 p hpx hp1 hR, fun i' hi1 hi2 => ?_⟩
      rw [hsame (sp i') ⟨i', hi1, hi2, rfl⟩]
      exact hcC.2.2 i' hi1 hi2
    · intro v hvx hmiss
      by_contra hno
      push Not at hno
      have hvX : v ∉ s199X sp h i := by
        simp only [s199X, show ¬ i ≤ h + 1 by omega, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl)
        · exact hno.2 ⟨1, le_rfl, by omega, rfl⟩
        · exact hno.2 ⟨2, by omega, hh, rfl⟩
        · exact hno.1 rfl
      obtain ⟨w, hwC, hR⟩ := (hE3 _ (by omega) his).2 v hvx hvX
      exact hmiss w hwC hR
  · exact hchain (h + 1) (by omega) le_rfl i hi1 hge

end Modal
