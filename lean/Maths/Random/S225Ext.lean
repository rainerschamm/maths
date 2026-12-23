import Maths.Random.S225Simple
import Maths.Random.S236Types
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs

/-!
# S225(b): simple frames of every size (monograph Theorem 225(b), first part)

Types with one variable as in `Maths/Random/S236Types.lean`; simple frames as in
`Maths/Random/S225Simple.lean` (statement 175: no sink, no proper congruence).

**Statement (book, 225(b), first sentence).** Let a 3-type `τ` with one variable be realised at a
non-central point `r` of a simple frame `𝒢` with `j ≥ 5` non-central points. Then `τ` is realised
at a non-central point of a simple frame with `N` non-central points for every `N ≥ j`.

**Formal statements.**
* `s225ExtR R x U`, `s225ExtV V x`: the frame `𝒢^{O,1}` on `Fin (k+1)` of the proof: a new point
  `w = last k` of the colour of `x`, with a loop, arrows to and from `x`, arrows to the points of
  `U` and no arrow from an old non-central point (`O` = the non-central points outside `U`).
* `s225_ext_tp3`: if `U` contains a point of the colour other than that of `x` whenever that colour
  occurs, every old non-central point keeps its 3-type.
* `s225_exists_U`: with `j ≥ 5` non-central points there is a `U` with that property, `U` not all
  the non-central points, and `(O, 1)` a twin of no `z` (the book's count: more than `2j` choices,
  at most two of them twins of each `z`).
* `s225_step`: one step; **`S225b_sizes`**: the statement, for frames on `Fin k` (`k = j + 1`
  points, `k ≥ 6`), every `N ≥ k`, every valuation.

The proof is the book's. Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.S225

open Modal Modal.S236 Finset

variable {k : ℕ}

/-! ## The extension -/

/-- The extended frame on `Fin (k + 1)`; the new point is `Fin.last k`. -/
def s225ExtR (R : Fin k → Fin k → Prop) (x : Fin k) (U : Finset (Fin k)) :
    Fin (k + 1) → Fin (k + 1) → Prop := fun i j =>
  if hi : i.val < k then (if hj : j.val < k then R ⟨i, hi⟩ ⟨j, hj⟩ else (⟨i, hi⟩ : Fin k) = x)
  else (if hj : j.val < k then ((⟨j, hj⟩ : Fin k) = x ∨ (⟨j, hj⟩ : Fin k) ∈ U) else True)

/-- The valuation: the new point gets the variables of `x`. -/
def s225ExtV (V : ℕ → Set (Fin k)) (x : Fin k) : ℕ → Set (Fin (k + 1)) := fun a =>
  {i | if hi : i.val < k then (⟨i, hi⟩ : Fin k) ∈ V a else x ∈ V a}

variable {R : Fin k → Fin k → Prop} {x : Fin k} {U : Finset (Fin k)} {V : ℕ → Set (Fin k)}

@[simp] lemma s225_ext_cs (a b : Fin k) :
    s225ExtR R x U a.castSucc b.castSucc ↔ R a b := by
  simp [s225ExtR]

@[simp] lemma s225_ext_cs_last (a : Fin k) :
    s225ExtR R x U a.castSucc (Fin.last k) ↔ a = x := by
  simp [s225ExtR]

@[simp] lemma s225_ext_last_cs (b : Fin k) :
    s225ExtR R x U (Fin.last k) b.castSucc ↔ (b = x ∨ b ∈ U) := by
  simp [s225ExtR]

@[simp] lemma s225_ext_last_last : s225ExtR R x U (Fin.last k) (Fin.last k) := by
  simp [s225ExtR]

@[simp] lemma s225_extV_cs (a : ℕ) (b : Fin k) : b.castSucc ∈ s225ExtV V x a ↔ b ∈ V a := by
  simp [s225ExtV]

@[simp] lemma s225_extV_last (a : ℕ) : Fin.last k ∈ s225ExtV V x a ↔ x ∈ V a := by
  simp [s225ExtV]

lemma s225_col_cs (b : Fin k) : col (s225ExtV V x) b.castSucc = col V b := by
  classical
  simp [col]

lemma s225_col_last : col (s225ExtV V x) (Fin.last k) = col V x := by
  classical
  simp [col]

/-- The generic step: the type built from `f'` at an old point is the old one, if the point is
not `x` or the new point has the `f`-value of `x`. -/
lemma s225_tpOf_cs {α : Type*} [Fintype α] (hx : IsCentral R x) (f : Fin k → α)
    (f' : Fin (k + 1) → α) (hf : ∀ b, f' b.castSucc = f b) (a : Fin k)
    (ha : a ≠ x ∨ f' (Fin.last k) = f x) :
    tpOf (s225ExtR R x U) (s225ExtV V x) f' a.castSucc = tpOf R V f a := by
  refine Prod.ext (s225_col_cs a) ?_
  ext t
  rw [mem_tpOf, mem_tpOf]
  constructor
  · rintro ⟨w', h1, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last w' with ⟨w, rfl⟩ | rfl
    · exact ⟨w, (s225_ext_cs a w).1 h1, (hf w).symm⟩
    · have hax : a = x := (s225_ext_cs_last a).1 h1
      subst hax
      exact ⟨a, hx.1, (ha.resolve_left (fun h => h rfl)).symm⟩
  · rintro ⟨w, h1, rfl⟩
    exact ⟨w.castSucc, (s225_ext_cs a w).2 h1, hf w⟩

/-- The 1-types of the old points do not change. -/
lemma s225_ext_tp1 (hx : IsCentral R x) (b : Fin k) :
    tp1 (s225ExtR R x U) (s225ExtV V x) b.castSucc = tp1 R V b :=
  s225_tpOf_cs hx _ _ (fun b => s225_col_cs b) b (Or.inr s225_col_last)

/-- The 1-type of the new point is that of `x`, if `U` has a point of the other colour when that
colour occurs. -/
lemma s225_ext_tp1_last (hx : IsCentral R x)
    (hU : (∃ y ∈ U, col V y ≠ col V x) ∨ ∀ w, col V w = col V x) :
    tp1 (s225ExtR R x U) (s225ExtV V x) (Fin.last k) = tp1 R V x := by
  refine Prod.ext s225_col_last ?_
  ext t
  rw [tp1, tp1, mem_tpOf, mem_tpOf]
  constructor
  · rintro ⟨w', -, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last w' with ⟨w, rfl⟩ | rfl
    · exact ⟨w, (hx.2 w).1, (s225_col_cs w).symm⟩
    · exact ⟨x, hx.1, s225_col_last.symm⟩
  · rintro ⟨w, -, rfl⟩
    by_cases hw : col V w = col V x
    · exact ⟨x.castSucc, (s225_ext_last_cs x).2 (Or.inl rfl), by rw [s225_col_cs, hw]⟩
    · rcases hU with ⟨y, hyU, hy⟩ | hall
      · refine ⟨y.castSucc, (s225_ext_last_cs y).2 (Or.inr hyU), ?_⟩
        rw [s225_col_cs]
        revert hy hw
        cases col V y <;> cases col V w <;> cases col V x <;> simp
      · exact absurd (hall w) hw

/-- **The type of `r` does not change** (with the same hypothesis on `U`). -/
lemma s225_ext_tp3 (hx : IsCentral R x)
    (hU : (∃ y ∈ U, col V y ≠ col V x) ∨ ∀ w, col V w = col V x) {a : Fin k} (ha : a ≠ x) :
    tp3 (s225ExtR R x U) (s225ExtV V x) a.castSucc = tp3 R V a := by
  have h1 : ∀ b, tp1 (s225ExtR R x U) (s225ExtV V x) b.castSucc = tp1 R V b :=
    fun b => s225_ext_tp1 hx b
  have h2 : ∀ b, tp2 (s225ExtR R x U) (s225ExtV V x) b.castSucc = tp2 R V b :=
    fun b => s225_tpOf_cs hx _ _ h1 b (Or.inr (s225_ext_tp1_last hx hU))
  exact s225_tpOf_cs hx _ _ h2 a (Or.inl ha)

/-! ## Simplicity of the extension -/

lemma s225_ext_central (hx : IsCentral R x) : IsCentral (s225ExtR R x U) x.castSucc := by
  refine ⟨(s225_ext_cs x x).2 hx.1, fun u => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last u with ⟨b, rfl⟩ | rfl
  · exact ⟨(s225_ext_cs x b).2 (hx.2 b).1, (s225_ext_cs b x).2 (hx.2 b).2⟩
  · exact ⟨(s225_ext_cs_last x).2 rfl, (s225_ext_last_cs x).2 (Or.inl rfl)⟩

/-- The extension is simple if `U` misses some non-central point and `(O, 1)` is a twin of no
non-central `z` (with `ℓ = 1`: `z` has a loop and `U ∖ {z}` is the set of the non-central
successors of `z` other than `z`). -/
lemma s225_ext_simple' (hx : IsCentral R x) (hs : S225Simple R x)
    (hO : ∃ a, a ≠ x ∧ a ∉ U)
    (htw : ∀ z, z ≠ x → ¬ (R z z ∧ ∀ a, a ≠ x → a ≠ z → (a ∈ U ↔ R z a))) :
    S225Simple (s225ExtR R x U) x.castSucc := by
  refine s225_ext_simple (Fin.castSucc_injective k) (w := Fin.last k)
    (fun u => (Fin.eq_castSucc_or_eq_last u).elim (fun ⟨b, h⟩ => Or.inr ⟨b, h.symm⟩) Or.inl)
    (fun a => (Fin.castSucc_lt_last a).ne) (fun a b => (s225_ext_cs a b).symm)
    (s225_ext_central hx) (fun a ha h => ha ((s225_ext_cs_last a).1 h)) ?_ ?_ hs
  · obtain ⟨a, hax, haU⟩ := hO
    refine ⟨a, hax, fun h => ?_⟩
    rcases (s225_ext_last_cs a).1 h with h | h
    · exact hax h
    · exact haU h
  · rintro z hz ⟨hall, hloop⟩
    refine htw z hz ⟨hloop.2 (Or.inr s225_ext_last_last), fun a hax haz => ?_⟩
    rw [← hall a hax haz, s225_ext_last_cs]
    exact ⟨Or.inr, fun h => h.resolve_left hax⟩

/-! ## The choice of `U` -/

/-- `2j + 2 ≤ 2^(j-1)` for `j ≥ 5`. -/
lemma s225_pow_ineq (j : ℕ) (hj : 5 ≤ j) : 2 * j + 2 ≤ 2 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring
    omega

/-- The counting lemma: if for each `z ∈ Vs` the "bad" sets `U ⊆ Vs` agree off `z`, there is a
`U ⊆ Vs` containing `y₀`, different from `Vs`, bad for no `z`. -/
lemma s225_count {β : Type*} [DecidableEq β] (Vs : Finset β) (y₀ : β) (hy₀ : y₀ ∈ Vs)
    (hj : 5 ≤ Vs.card) (B : β → Finset β → Prop)
    (hB : ∀ z ∈ Vs, ∀ U U', U ⊆ Vs → U' ⊆ Vs → B z U → B z U' → U.erase z = U'.erase z) :
    ∃ U ⊆ Vs, y₀ ∈ U ∧ U ≠ Vs ∧ ∀ z ∈ Vs, ¬ B z U := by
  classical
  set C := (Vs.erase y₀).powerset.image (insert y₀) with hC
  have hCcard : C.card = 2 ^ (Vs.card - 1) := by
    rw [hC, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem hy₀]
    intro A hA A' hA' h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      at hA hA'
    have hA0 : y₀ ∉ A := fun h => by simpa using hA h
    have hA0' : y₀ ∉ A' := fun h => by simpa using hA' h
    have := congrArg (fun S => S.erase y₀) h
    simpa [Finset.erase_insert hA0, Finset.erase_insert hA0'] using this
  have hCsub : ∀ U ∈ C, U ⊆ Vs ∧ y₀ ∈ U := by
    intro U hU
    simp only [hC, Finset.mem_image, Finset.mem_powerset] at hU
    obtain ⟨A, hA, rfl⟩ := hU
    exact ⟨Finset.insert_subset hy₀ (hA.trans (Finset.erase_subset _ _)),
      Finset.mem_insert_self _ _⟩
  -- the bad candidates
  set Bad := insert Vs (Vs.biUnion fun z => C.filter fun U => B z U) with hBad
  have hzcard : ∀ z ∈ Vs, (C.filter fun U => B z U).card ≤ 2 := by
    intro z hz
    by_cases hne : (C.filter fun U => B z U).Nonempty
    · obtain ⟨U₀, hU₀⟩ := hne
      rw [Finset.mem_filter] at hU₀
      have hsub : (C.filter fun U => B z U) ⊆ {U₀.erase z, insert z (U₀.erase z)} := by
        intro U hU
        rw [Finset.mem_filter] at hU
        have he := hB z hz U U₀ (hCsub U hU.1).1 (hCsub U₀ hU₀.1).1 hU.2 hU₀.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hzU : z ∈ U
        · right; rw [← he, Finset.insert_erase hzU]
        · left; rw [← he, Finset.erase_eq_of_notMem hzU]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hBadcard : Bad.card ≤ 2 * Vs.card + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := (Finset.card_biUnion_le (s := Vs) (t := fun z => C.filter fun U => B z U)).trans
      (Finset.sum_le_sum hzcard)
    simp only [Finset.sum_const, smul_eq_mul] at this
    omega
  have hlt : Bad.card < C.card := by
    have := s225_pow_ineq _ hj
    omega
  obtain ⟨U, hUC, hUB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hUV, hyU⟩ := hCsub U hUC
  refine ⟨U, hUV, hyU, fun h => hUB (h ▸ Finset.mem_insert_self _ _), fun z hz hb => hUB ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hUC, hb⟩⟩)

/-- **The choice of `U`** (`j ≥ 5` non-central points). -/
lemma s225_exists_U (hk : 6 ≤ k) (x : Fin k) (R : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) :
    ∃ U : Finset (Fin k), ((∃ y ∈ U, col V y ≠ col V x) ∨ ∀ w, col V w = col V x) ∧
      (∃ a, a ≠ x ∧ a ∉ U) ∧
      ∀ z, z ≠ x → ¬ (R z z ∧ ∀ a, a ≠ x → a ≠ z → (a ∈ U ↔ R z a)) := by
  classical
  set Vs := (Finset.univ : Finset (Fin k)).erase x with hVs
  have hVcard : Vs.card = k - 1 := by rw [hVs, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hmem : ∀ a, a ∈ Vs ↔ a ≠ x := fun a => by simp [hVs]
  -- `y₀`: a point of the other colour if there is one, else any non-central point
  obtain ⟨y₀, hy₀, hy₀c⟩ : ∃ y₀ ∈ Vs, (∃ y, col V y ≠ col V x) → col V y₀ ≠ col V x := by
    by_cases h : ∃ y, col V y ≠ col V x
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, (hmem y).2 fun h => hy (h ▸ rfl), fun _ => hy⟩
    · obtain ⟨y, hy⟩ : Vs.Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨y, hy, fun h' => absurd h' h⟩
  obtain ⟨U, hUV, hyU, hne, hbad⟩ := s225_count Vs y₀ hy₀ (by omega)
    (fun z U => R z z ∧ ∀ a ∈ Vs, a ≠ z → (a ∈ U ↔ R z a))
    (fun z _ U U' hU hU' ⟨_, h1⟩ ⟨_, h2⟩ => by
      ext a
      simp only [Finset.mem_erase]
      by_cases ha : a ∈ Vs
      · exact and_congr_right fun haz => (h1 a ha haz).trans (h2 a ha haz).symm
      · exact ⟨fun h => absurd (hU h.2) ha, fun h => absurd (hU' h.2) ha⟩)
  refine ⟨U, ?_, ?_, fun z hz ⟨hl, hall⟩ => hbad z ((hmem z).2 hz)
    ⟨hl, fun a ha haz => hall a ((hmem a).1 ha) haz⟩⟩
  · by_cases h : ∃ y, col V y ≠ col V x
    · exact Or.inl ⟨y₀, hyU, hy₀c h⟩
    · push Not at h
      exact Or.inr h
  · obtain ⟨a, haV, haU⟩ : ∃ a ∈ Vs, a ∉ U := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm hUV h)
    exact ⟨a, (hmem a).1 haV, haU⟩

/-! ## (b) -/

/-- One step: a simple frame with `k ≥ 6` points (`j ≥ 5` non-central) has a simple one-point
extension in which every old non-central point keeps its 3-type. -/
theorem s225_step (hk : 6 ≤ k) {R : Fin k → Fin k → Prop} {x : Fin k} {V : ℕ → Set (Fin k)}
    (hx : IsCentral R x) (hs : S225Simple R x) :
    ∃ (R' : Fin (k + 1) → Fin (k + 1) → Prop) (V' : ℕ → Set (Fin (k + 1))),
      IsCentral R' x.castSucc ∧ S225Simple R' x.castSucc ∧
      ∀ a, a ≠ x → tp3 R' V' a.castSucc = tp3 R V a := by
  obtain ⟨U, hU, hO, htw⟩ := s225_exists_U hk x R V
  exact ⟨s225ExtR R x U, s225ExtV V x, s225_ext_central hx, s225_ext_simple' hx hs hO htw,
    fun a ha => s225_ext_tp3 hx hU ha⟩

/-- **S225(b), first part**: a 3-type realised at a non-central point `r` of a simple frame with
`k ≥ 6` points (`j = k - 1 ≥ 5` non-central points) is realised at a non-central point of a simple
frame with `N` points, for every `N ≥ k`. -/
theorem S225b_sizes {k : ℕ} (hk : 6 ≤ k) {G : Fin k → Fin k → Prop} {x r : Fin k}
    {V : ℕ → Set (Fin k)} (hx : IsCentral G x) (hs : S225Simple G x) (hr : r ≠ x) :
    ∀ N, k ≤ N → ∃ (G' : Fin N → Fin N → Prop) (V' : ℕ → Set (Fin N)) (x' r' : Fin N),
      IsCentral G' x' ∧ S225Simple G' x' ∧ r' ≠ x' ∧ tp3 G' V' r' = tp3 G V r := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact ⟨G, V, x, r, hx, hs, hr, rfl⟩
  | succ N hN ih =>
    obtain ⟨G', V', x', r', hx', hs', hr', ht⟩ := ih
    obtain ⟨G'', V'', hx'', hs'', ht''⟩ := s225_step (by omega) (V := V') hx' hs'
    exact ⟨G'', V'', x'.castSucc, r'.castSucc, hx'', hs'',
      fun h => hr' (Fin.castSucc_injective _ h), (ht'' r' hr').trans ht⟩

end Modal.S225
