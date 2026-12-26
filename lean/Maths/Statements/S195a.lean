import Maths.Random.S225Simple

/-!
# S195(a) (monograph Theorem 10.33(a)): the gadget points and the special points are blocks

Notation of statement 195. A frame `R` on `W` with a central point `x` (`IsCentral`). The
*gadget* is a frame `RF` on `Vt` with central point `x0`, embedded by an injective map
`ι : Vt → W` with `ι x0 = x` and `R (ι a) (ι b) ↔ RF a b`; its non-central points `ι a`, `a ≠ x0`,
form the set `V` (`s195V ι x0`), and they have no arrow out of `V ∪ {x}` (no arrow from `V` to
`W`). The *special points* are `sp 1, …, sp s`, the coordinates `sp 1, …, sp h`; the four
`V`-patterns are sets `b 0, …, b 3 ⊆ W` (read on `V`), the vectors `c_j` are `cv j i` for
`1 ≤ i ≤ h`. The sets `C_j` (`s195C`): the non-central points outside `V` that are not special and
* `j = 1`: have the `V`-pattern `b 1`;
* `2 ≤ j ≤ h + 1`: have the `V`-pattern `b 0`, arrows to `sp 1, …, sp (j-2)` and none to
  `sp (j-1)`;
* `j ≥ h + 2`: have the `V`-pattern `b 2` and, for `i ≤ h`, `R w (sp i) ↔ cv j i`.

Conditions of the family `ℬ`: (E0) every special point has the `V`-pattern `b 3`; (E1) every
point of `W` has arrows to at least four points of `V` (used here only through its consequence
(E1′) below); (E2) `sp j` has no arrow into `C_j`; (E3) `C_j ≠ ∅` and every point of `W` other
than `sp j` has an arrow into `C_j`. The patterns `b 0, b 1, b 2` are not `𝟏` and differ from `b 3`
on `V`.

**Theorem 195(a).** In a frame of `ℬ` every congruence with at least two blocks (in particular
every proper congruence) has each point of `V` and each special point as a block on its own.

* `S195a`: the theorem, for a simple gadget (`S225Simple RF x0`), with (E1) in the form
  (E1′) `s195Meet`: for every point `w` of `W` and every `v ∈ V` there is `u ∈ V` with
  `¬ R v u` and `R w u`. (E1′) follows from (E1) when every gadget point has arrows to at most
  `|V| - 4 + 1` points of `V` (for `|V| = 6`: at most three, the book's `|N(v)| ≥ r - 3`), since
  then `w` sees more points of `V` than `v` does; this counting step is done for the concrete
  family in `Maths/Statements/S195Simple.lean`.
* Steps: `s195_sep` (the restriction to `V ∪ {x}` is a congruence of the simple gadget, so it
  separates `V ∪ {x}` unless `θ` has one block), `s195_V` (no point of `W` shares a block with a
  point of `V`: by (E1′) and (R2)), `s195_step` (the claim of the book's proof, for an abstract
  set `T` of points that are blocks on their own and a set `C`), `s195_special` (the induction).
* `s195_noSink`: a frame with a gadget without a sink and no arrow from `V` to `W` has no sink
  (the book's appeal to Theorem 181(b)).

**Proof.** The book's. Proposition 167(b) is used in the form of the back condition
(`IsCongruence`) with the central point.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.S225

variable {W : Type*} {R : W → W → Prop} {x : W}

/-- The block of `x` sees every block. -/
lemma s195_sees (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {a : W}
    (ha : θ a x) (b : W) : ∃ v, R a v ∧ θ b v :=
  hc x a b (θ.symm ha) (hx.2 b).1

/-! ## The gadget -/

/-- The non-central gadget points. -/
def s195V {Vt : Type*} (ι : Vt → W) (x0 : Vt) : Set W := {w | ∃ a, a ≠ x0 ∧ ι a = w}

/-- (E1′): every point outside `V ∪ {x}` sees a point of `V` that `v` misses, for every `v ∈ V`. -/
def s195Meet (R : W → W → Prop) (x : W) (V : Set W) : Prop :=
  ∀ w, w ≠ x → w ∉ V → ∀ v ∈ V, ∃ u ∈ V, ¬ R v u ∧ R w u

/-- **The restriction to the gadget**: a congruence with two blocks separates `V ∪ {x}`. -/
theorem s195_sep {Vt : Type*} {RF : Vt → Vt → Prop} {x0 : Vt} (hs : S225Simple RF x0)
    {ι : Vt → W} (hιx : ι x0 = x) (hRF : ∀ a b, R (ι a) (ι b) ↔ RF a b)
    (hclosed : ∀ a, a ≠ x0 → ∀ y, R (ι a) y → ∃ b, ι b = y) (hx : IsCentral R x)
    {θ : Setoid W} (hc : IsCongruence R θ) (htwo : ∃ a b, ¬ θ a b) :
    ∀ a b, θ (ι a) (ι b) → a = b := by
  let θ' : Setoid Vt := ⟨fun a b => θ (ι a) (ι b),
    ⟨fun _ => θ.refl _, fun h => θ.symm h, fun h h' => θ.trans h h'⟩⟩
  have hc' : IsCongruence RF θ' := by
    intro a a' b haa' hab
    obtain ⟨v', h1, h2⟩ := hc (ι a) (ι a') (ι b) haa' ((hRF a b).2 hab)
    by_cases ha' : a' = x0
    · refine ⟨b, ?_, θ.refl _⟩
      rw [ha', ← hRF, hιx]
      exact (hx.2 _).1
    · obtain ⟨b', rfl⟩ := hclosed a' ha' v' h1
      exact ⟨b', (hRF a' b').1 h1, h2⟩
  rcases hs.2 θ' hc' with hall | hdis
  · intro a b _
    by_cases hex : ∃ a0, a0 ≠ x0
    · exfalso
      obtain ⟨a0, ha0⟩ := hex
      have hxa : θ (ι a0) x := by
        have : θ (ι a0) (ι x0) := hall a0 x0
        rwa [hιx] at this
      have htot : ∀ w, θ w x := by
        intro w
        obtain ⟨w', h1, h2⟩ := s195_sees hx hc hxa w
        obtain ⟨b', rfl⟩ := hclosed a0 ha0 w' h1
        have : θ (ι b') (ι x0) := hall b' x0
        rw [hιx] at this
        exact θ.trans h2 this
      obtain ⟨a', b', hab⟩ := htwo
      exact hab (θ.trans (htot a') (θ.symm (htot b')))
    · push Not at hex
      rw [hex a, hex b]
  · exact fun a b h => hdis a b h

/-- **No point of `W` shares a block with a point of `V`** (the book: by (R2) and (E1)). -/
theorem s195_V (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {V : Set W}
    (hxV : x ∉ V) (hsep : ∀ v ∈ V, ∀ w, θ w v → (w = x ∨ w ∈ V) → w = v)
    (hout : ∀ v ∈ V, ∀ y, R v y → y = x ∨ y ∈ V) (hmeet : s195Meet R x V) :
    ∀ v ∈ V, ∀ w, θ w v → w = v := by
  have _ := hx
  intro v hv w hw
  by_cases hwV : w = x ∨ w ∈ V
  · exact hsep v hv w hw hwV
  push Not at hwV
  obtain ⟨u, huV, hvu, hwu⟩ := hmeet w hwV.1 hwV.2 v hv
  obtain ⟨u', h1, h2⟩ := hc w v u hw hwu
  rcases hout v hv u' h1 with hu' | hu'
  · subst hu'
    exact absurd (hsep u huV u' (θ.symm h2) (Or.inl rfl) ▸ huV) hxV
  · have := hsep u huV u' (θ.symm h2) (Or.inr hu')
    exact absurd (this ▸ h1) hvu

/-- **The claim of the proof of (a)**, for an abstract set `T` of points that are blocks on their
own and a set `C`: every point of `C` misses a point of `T`, `C` is closed under "the same arrows
to `T`" outside `T ∪ {x}`, `C ≠ ∅`, `y` has no arrow into `C`, and every point outside
`T ∪ {x, y}` has one. Then `{y}` is a block. -/
theorem s195_step (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {T : Set W}
    (hT : ∀ t ∈ T, ∀ w, θ w t → w = t) {C : Set W} (hCx : ∀ c ∈ C, ∃ t ∈ T, ¬ R c t)
    (hCcl : ∀ c ∈ C, ∀ p, p ≠ x → p ∉ T → (∀ t ∈ T, R p t ↔ R c t) → p ∈ C)
    {y : W} (hne : ∃ c, c ∈ C) (hE2 : ∀ c ∈ C, ¬ R y c)
    (hE3 : ∀ v, v ≠ x → (∀ c ∈ C, ¬ R v c) → v = y ∨ v ∈ T) :
    ∀ w, θ w y → w = y := by
  have hnA : ∀ c ∈ C, ¬ θ c x := by
    intro c hcC h
    obtain ⟨t, htT, hct⟩ := hCx c hcC
    obtain ⟨v, hR, hv⟩ := s195_sees hx hc h t
    rw [hT t htT v (θ.symm hv)] at hR
    exact hct hR
  have hcl : ∀ c ∈ C, ∀ p, θ p c → p ∈ C := by
    intro c hcC p hp
    by_cases hpT : p ∈ T
    · rw [← hT p hpT c (θ.symm hp)]; exact hcC
    have hsame : ∀ t ∈ T, R p t ↔ R c t := by
      intro t ht
      constructor
      · intro hR
        obtain ⟨v, hR', hv⟩ := hc p c t hp hR
        rwa [hT t ht v (θ.symm hv)] at hR'
      · intro hR
        obtain ⟨v, hR', hv⟩ := hc c p t (θ.symm hp) hR
        rwa [hT t ht v (θ.symm hv)] at hR'
    refine hCcl c hcC p (fun h => hnA c hcC ?_) hpT hsame
    exact θ.trans (θ.symm hp) (h ▸ θ.refl p)
  have hyA : ¬ θ y x := by
    intro h
    obtain ⟨c0, hc0⟩ := hne
    obtain ⟨v, hR, hv⟩ := s195_sees hx hc h c0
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

/-- The sets `C_j` of the family `ℬ` (book indices `1 ≤ j ≤ s`). -/
def s195C (R : W → W → Prop) (x : W) (V : Set W) (sp : ℕ → W) (h s : ℕ) (b : ℕ → Set W)
    (cv : ℕ → ℕ → Prop) (j : ℕ) : Set W :=
  {w | w ≠ x ∧ w ∉ V ∧ (∀ i, 1 ≤ i → i ≤ s → w ≠ sp i) ∧
    if j = 1 then ∀ v ∈ V, (R w v ↔ v ∈ b 1)
    else if j ≤ h + 1 then (∀ v ∈ V, (R w v ↔ v ∈ b 0)) ∧
      (∀ i, 1 ≤ i → i + 1 < j → R w (sp i)) ∧ ¬ R w (sp (j - 1))
    else (∀ v ∈ V, (R w v ↔ v ∈ b 2)) ∧ ∀ i, 1 ≤ i → i ≤ h → (R w (sp i) ↔ cv j i)}

/-- The `V`-pattern of a point of `C_j`: `b 1`, `b 0` or `b 2`. -/
lemma s195C_pat {V : Set W} {sp : ℕ → W} {h s : ℕ} {b : ℕ → Set W} {cv : ℕ → ℕ → Prop}
    {j : ℕ} {w : W} (hw : w ∈ s195C R x V sp h s b cv j) :
    ∃ l, l ≤ 2 ∧ ∀ v ∈ V, (R w v ↔ v ∈ b l) := by
  obtain ⟨-, -, -, hw⟩ := hw
  split_ifs at hw with h1 h2
  · exact ⟨1, by omega, hw⟩
  · exact ⟨0, by omega, hw.1⟩
  · exact ⟨2, le_rfl, hw.1⟩

/-- **The special points are blocks on their own**, given that the points of `V` are. -/
theorem s195_special (hx : IsCentral R x) {θ : Setoid W} (hc : IsCongruence R θ) {V : Set W}
    {sp : ℕ → W} {h s : ℕ} {b : ℕ → Set W} {cv : ℕ → ℕ → Prop} (hhs : h < s)
    (hVb : ∀ v ∈ V, ∀ w, θ w v → w = v)
    (hb1 : ∀ l, l ≤ 2 → ∃ v ∈ V, v ∉ b l)
    (hb3 : ∀ l, l ≤ 2 → ∃ v ∈ V, ¬ (v ∈ b 3 ↔ v ∈ b l))
    (hE0 : ∀ i, 1 ≤ i → i ≤ s → ∀ v ∈ V, (R (sp i) v ↔ v ∈ b 3))
    (hE2 : ∀ j, 1 ≤ j → j ≤ s → ∀ c ∈ s195C R x V sp h s b cv j, ¬ R (sp j) c)
    (hE3 : ∀ j, 1 ≤ j → j ≤ s → (∃ c, c ∈ s195C R x V sp h s b cv j) ∧
      ∀ w, w ≠ x → w ∉ V → w ≠ sp j → ∃ c ∈ s195C R x V sp h s b cv j, R w c) :
    ∀ i, 1 ≤ i → i ≤ s → ∀ w, θ w (sp i) → w = sp i := by
  set C := s195C R x V sp h s b cv with hCdef
  -- the general step for `T = V ∪ {sp i | 1 ≤ i ≤ m}`
  have step : ∀ j m, 1 ≤ j → j ≤ s → m ≤ s →
      (∀ i, 1 ≤ i → i ≤ m → ∀ w, θ w (sp i) → w = sp i) →
      (∀ c ∈ C j, ∀ p, p ≠ x → p ∉ V → (∀ i, 1 ≤ i → i ≤ s → p ≠ sp i) →
        (∀ v ∈ V, (R p v ↔ R c v)) → (∀ i, 1 ≤ i → i ≤ m → (R p (sp i) ↔ R c (sp i))) →
        p ∈ C j) →
      ∀ w, θ w (sp j) → w = sp j := by
    intro j m hj1 hjs hms hind hcl
    let T : Set W := V ∪ {w | ∃ i, 1 ≤ i ∧ i ≤ m ∧ w = sp i}
    refine s195_step hx hc (T := T) ?_ ?_ ?_ (hE3 j hj1 hjs).1 (hE2 j hj1 hjs) ?_
    · rintro t (ht | ⟨i, hi1, him, rfl⟩)
      · exact hVb t ht
      · exact hind i hi1 him
    · intro c hcC
      obtain ⟨l, hl, hpat⟩ := s195C_pat hcC
      obtain ⟨v, hvV, hvb⟩ := hb1 l hl
      exact ⟨v, Or.inl hvV, fun hR => hvb ((hpat v hvV).1 hR)⟩
    · intro c hcC p hpx hpT hsame
      have hpV : p ∉ V := fun h => hpT (Or.inl h)
      have hpsp : ∀ i, 1 ≤ i → i ≤ s → p ≠ sp i := by
        intro i hi1 his hpi
        obtain ⟨l, hl, hpat⟩ := s195C_pat hcC
        obtain ⟨v, hvV, hvb⟩ := hb3 l hl
        apply hvb
        rw [← hE0 i hi1 his v hvV, ← hpi, hsame v (Or.inl hvV), hpat v hvV]
      exact hcl c hcC p hpx hpV hpsp (fun v hv => hsame v (Or.inl hv))
        (fun i hi1 him => hsame (sp i) (Or.inr ⟨i, hi1, him, rfl⟩))
    · intro v hvx hmiss
      by_cases hvV : v ∈ V
      · exact Or.inr (Or.inl hvV)
      by_cases hvj : v = sp j
      · exact Or.inl hvj
      obtain ⟨c, hcC, hR⟩ := (hE3 j hj1 hjs).2 v hvx hvV hvj
      exact absurd hR (hmiss c hcC)
  -- closure of `C j` given the arrows to `V` and to `sp 1, …, sp m`
  have hclos : ∀ j m, 1 ≤ j → (j ≤ h + 1 → j - 1 ≤ m) → (h + 1 < j → h ≤ m) →
      ∀ c ∈ C j, ∀ p, p ≠ x → p ∉ V → (∀ i, 1 ≤ i → i ≤ s → p ≠ sp i) →
        (∀ v ∈ V, (R p v ↔ R c v)) → (∀ i, 1 ≤ i → i ≤ m → (R p (sp i) ↔ R c (sp i))) →
        p ∈ C j := by
    intro j m hj1 hm1 hm2 c hcC p hpx hpV hpsp hV hsp
    obtain ⟨-, -, -, hcp⟩ := hcC
    refine ⟨hpx, hpV, hpsp, ?_⟩
    split_ifs at hcp ⊢ with h1 h2
    · exact fun v hv => (hV v hv).trans (hcp v hv)
    · refine ⟨fun v hv => (hV v hv).trans (hcp.1 v hv), fun i hi1 hij => ?_, ?_⟩
      · exact (hsp i hi1 (by omega)).2 (hcp.2.1 i hi1 hij)
      · rw [hsp (j - 1) (by omega) (hm1 h2)]; exact hcp.2.2
    · refine ⟨fun v hv => (hV v hv).trans (hcp.1 v hv), fun i hi1 hih => ?_⟩
      exact (hsp i hi1 (hih.trans (hm2 (by omega)))).trans (hcp.2 i hi1 hih)
  -- the chain
  have hchain : ∀ j, j ≤ h + 1 → ∀ i, 1 ≤ i → i ≤ j → ∀ w, θ w (sp i) → w = sp i := by
    intro j
    induction j with
    | zero => intro _ i hi1 hi; omega
    | succ j ih =>
      intro hj i hi1 hij
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact ih (by omega) i hi1 (by omega)
      · obtain rfl : i = j + 1 := by omega
        refine step (j + 1) j (by omega) (by omega) (by omega)
          (fun i hi1 hi => ih (by omega) i hi1 hi) ?_
        exact hclos (j + 1) j (by omega) (fun _ => by omega) (fun h' => by omega)
  intro i hi1 his
  by_cases hih : i ≤ h + 1
  · exact hchain (h + 1) le_rfl i hi1 hih
  · refine step i h hi1 his (by omega) (fun i' hi1' hi' => hchain (h + 1) le_rfl i' hi1'
      (by omega)) ?_
    exact hclos i h hi1 (fun h' => by omega) (fun _ => le_rfl)

/-- **Theorem 195(a)**: in a frame of `ℬ` (with a simple gadget, no arrow from `V` to `W`, (E0),
(E1′), (E2), (E3)), every congruence with at least two blocks has each point of `V` and each
special point as a block on its own. -/
theorem S195a {Vt : Type*} {RF : Vt → Vt → Prop} {x0 : Vt} (hs : S225Simple RF x0)
    {ι : Vt → W} (hι : Function.Injective ι) (hιx : ι x0 = x)
    (hRF : ∀ a b, R (ι a) (ι b) ↔ RF a b)
    (hclosed : ∀ a, a ≠ x0 → ∀ y, R (ι a) y → ∃ b, ι b = y) (hx : IsCentral R x)
    {sp : ℕ → W} {h s : ℕ} {b : ℕ → Set W} {cv : ℕ → ℕ → Prop} (hhs : h < s)
    (hb1 : ∀ l, l ≤ 2 → ∃ v ∈ s195V ι x0, v ∉ b l)
    (hb3 : ∀ l, l ≤ 2 → ∃ v ∈ s195V ι x0, ¬ (v ∈ b 3 ↔ v ∈ b l))
    (hE0 : ∀ i, 1 ≤ i → i ≤ s → ∀ v ∈ s195V ι x0, (R (sp i) v ↔ v ∈ b 3))
    (hE1 : s195Meet R x (s195V ι x0))
    (hE2 : ∀ j, 1 ≤ j → j ≤ s → ∀ c ∈ s195C R x (s195V ι x0) sp h s b cv j, ¬ R (sp j) c)
    (hE3 : ∀ j, 1 ≤ j → j ≤ s → (∃ c, c ∈ s195C R x (s195V ι x0) sp h s b cv j) ∧
      ∀ w, w ≠ x → w ∉ s195V ι x0 → w ≠ sp j →
        ∃ c ∈ s195C R x (s195V ι x0) sp h s b cv j, R w c)
    {θ : Setoid W} (hc : IsCongruence R θ) (htwo : ∃ a b, ¬ θ a b) :
    (∀ v ∈ s195V ι x0, ∀ w, θ w v → w = v) ∧
      ∀ i, 1 ≤ i → i ≤ s → ∀ w, θ w (sp i) → w = sp i := by
  have hsep := s195_sep hs hιx hRF hclosed hx hc htwo
  have hxV : x ∉ s195V ι x0 := by
    rintro ⟨a, ha, hax⟩
    exact ha (hι (hax.trans hιx.symm))
  have hV : ∀ v ∈ s195V ι x0, ∀ w, θ w v → w = v := by
    refine s195_V hx hc hxV ?_ ?_ hE1
    · rintro v ⟨a, -, rfl⟩ w hw hwV
      rcases hwV with rfl | ⟨a', -, rfl⟩
      · rw [← hιx] at hw ⊢
        rw [hsep x0 a hw]
      · rw [hsep a' a hw]
    · rintro v ⟨a, ha, rfl⟩ y hy
      obtain ⟨b', rfl⟩ := hclosed a ha y hy
      by_cases hb' : b' = x0
      · exact Or.inl (hb' ▸ hιx)
      · exact Or.inr ⟨b', hb', rfl⟩
  exact ⟨hV, s195_special hx hc hhs hV hb1 hb3 hE0 hE2 hE3⟩

/-- **No sink** (the book's appeal to Theorem 181(b)): if the gadget has no sink and its points
see no point outside `V ∪ {x}`, a point outside `V ∪ {x}` is missed by some point of `V`. -/
theorem s195_noSink {Vt : Type*} {RF : Vt → Vt → Prop} {x0 : Vt} (hs : S225Simple RF x0)
    {ι : Vt → W} (hι : Function.Injective ι) (hιx : ι x0 = x)
    (hRF : ∀ a b, R (ι a) (ι b) ↔ RF a b)
    (hclosed : ∀ a, a ≠ x0 → ∀ y, R (ι a) y → ∃ b, ι b = y) (hne : ∃ a, a ≠ x0) :
    ∀ y, y ≠ x → ∃ y', y' ≠ x ∧ ¬ R y' y := by
  intro y hy
  by_cases hyV : ∃ a, ι a = y
  · obtain ⟨a, rfl⟩ := hyV
    have hax : a ≠ x0 := fun h => hy (h ▸ hιx)
    obtain ⟨a', ha', hn⟩ := hs.1 a hax
    refine ⟨ι a', fun h => ha' (hι (h.trans hιx.symm)), fun hR => hn ((hRF a' a).1 hR)⟩
  · obtain ⟨a, ha⟩ := hne
    refine ⟨ι a, fun h => ha (hι (h.trans hιx.symm)), fun hR => ?_⟩
    obtain ⟨b', hb'⟩ := hclosed a ha y hR
    exact hyV ⟨b', hb'⟩

end Modal
