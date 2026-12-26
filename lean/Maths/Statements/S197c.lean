import Maths.Statements.S195
import Maths.Statements.S200Prob

/-!
# S197(c) from Theorem 195 (monograph, statement 197(c)), for `k ≥ 2^18 + 1`

**Theorem 197(c)** (the count). For `k ≥ 2^18 + 1` at least `2^{k² - 9.82k}` labelled frames
with `k` non-central points are rigid and not simple (and so axiom frames for every
`0 < p < 1`). — `S197c_count'`: `2^{k² - 9.82k} ≤ s200R k`, with `s200R k`
(`Maths/Statements/S200Prob.lean`) the number of labelled frames `e : Fin k × Fin k → Bool`
with `s197Rigid`, not `S225Simple`, and `s168Axiom p` for every `0 < p < 1`. The earlier
`S197c_count` (`Maths/Statements/S200.lean`) has the same conclusion for `k ≥ 2^38`.

**Proof (the book's).** Let `κ = k - 1`. Take the simple frames `ℱ₀` with `κ` non-central
points of Theorem 195(b) for the explicit choice (`S195b_std`) that in addition satisfy (H) on
`W₀` (`¬ s195BadH`; counted there), with `z` the gadget point `0` (no arrows). Add the point
`t` (the last point): `t ↔ x`, `t → y` for every `y ≠ z`, `z → t`, a loop at `t` or not. This is
the frame of Theorem 197(b); here it is written as `ℱ₀` extended by `t` without the arrow
`z → t` (`s197cE0`, simple by Theorem 175(b), `s225_ext_simple`) plus the arrow `z → t`
(`s197cE`), and Theorem 197(a) (`S197a_rigid`, `S197a_axiom`) applies directly, so no
transport along an isomorphism is needed. (H) holds for every point: the gadget points miss
the point `6`, the special points see `z` (`b 3 = 𝟏`), the points of `W₀` by `¬ s195BadH`.
The map `(ℱ₀, loop) ↦ 𝒢` is injective, so `s200R k ≥ 2 · 2^{κ² - 7.82κ} ≥ 2^{k² - 9.82k}`.

* `s197c_simple0`, `s197c_rigid`: the construction for any labelled frame `e` on `Fin κ` that
  is simple, has a point `z` without arrows, and in which every `y ≠ z` misses a point `≠ z`
  or sees `z` (`s197cH`).
* `s197c_card`: `2 |S| ≤ s200R (κ + 1)` for every set `S` of such frames.

**Not formalised.** The statement on the classes `N'_k` (it needs the passage to isomorphism
classes for frames that are not simple, as `S199d_classes` does for simple ones).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

variable {κ : ℕ}

/-- The frame `e` on `Fin κ` extended by the last point `t`: `t → y` for `y ≠ z`, a loop at `t`
iff `ℓ`, no arrow into `t` from non-central points. -/
def s197cE0 (z : Fin κ) (e : Fin κ × Fin κ → Bool) (ℓ : Bool) :
    Fin (κ + 1) × Fin (κ + 1) → Bool := fun p =>
  Fin.lastCases (Fin.lastCases ℓ (fun j => decide (j ≠ z)) p.2)
    (fun i => Fin.lastCases false (fun j => e (i, j)) p.2) p.1

/-- The frame of Theorem 197(b): `s197cE0` with the arrow `z → t`. -/
def s197cE (z : Fin κ) (e : Fin κ × Fin κ → Bool) (ℓ : Bool) : Fin (κ + 1) × Fin (κ + 1) → Bool :=
  Function.update (s197cE0 z e ℓ) (z.castSucc, Fin.last κ) true

/-- (H) for every point: every `y ≠ z` misses a point `≠ z` or sees `z`. -/
def s197cH (z : Fin κ) (e : Fin κ × Fin κ → Bool) : Prop :=
  ∀ y, y ≠ z → (∃ c, c ≠ z ∧ e (y, c) = false) ∨ e (y, z) = true

@[simp] lemma s197cE0_cc (z : Fin κ) (e) (ℓ) (i j : Fin κ) :
    s197cE0 z e ℓ (i.castSucc, j.castSucc) = e (i, j) := by simp [s197cE0]

@[simp] lemma s197cE0_cl (z : Fin κ) (e) (ℓ) (i : Fin κ) :
    s197cE0 z e ℓ (i.castSucc, Fin.last κ) = false := by simp [s197cE0]

@[simp] lemma s197cE0_lc (z : Fin κ) (e) (ℓ) (j : Fin κ) :
    s197cE0 z e ℓ (Fin.last κ, j.castSucc) = decide (j ≠ z) := by simp [s197cE0]

@[simp] lemma s197cE0_ll (z : Fin κ) (e) (ℓ) : s197cE0 z e ℓ (Fin.last κ, Fin.last κ) = ℓ := by
  simp [s197cE0]

/-- The embedding of the old points. -/
def s197cEmb : Option (Fin κ) → Option (Fin (κ + 1)) := Option.map Fin.castSucc

/-- **The extension without `z → t` is simple** (Theorem 175(b)). -/
lemma s197c_simple0 {z : Fin κ} {e : Fin κ × Fin κ → Bool} (hs : S225Simple (s198Frame e) none)
    (hz0 : ∀ j, e (z, j) = false) (hH : s197cH z e) (hc2 : ∃ c : Fin κ, c ≠ z) (ℓ : Bool) :
    S225Simple (s198Frame (s197cE0 z e ℓ)) none := by
  have h := s225_ext_simple (W := Option (Fin (κ + 1))) (W0 := Option (Fin κ))
    (R := s198Frame (s197cE0 z e ℓ)) (R0 := s198Frame e) (e := s197cEmb)
    (Option.map_injective (Fin.castSucc_injective κ)) (w := some (Fin.last κ))
    (fun u => by
      rcases u with _ | u
      · exact Or.inr ⟨none, rfl⟩
      · induction u using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast j => exact Or.inr ⟨some j, rfl⟩)
    (fun a => by
      rcases a with _ | a
      · simp [s197cEmb]
      · simp only [s197cEmb, Option.map_some, ne_eq, Option.some.injEq]
        exact (Fin.castSucc_lt_last a).ne)
    (fun a b => by
      rcases a with _ | a <;> rcases b with _ | b <;> simp [s197cEmb, s198Frame])
    (x0 := none) (s198Frame_central _)
    (fun a ha h => by
      rcases a with _ | a
      · exact ha rfl
      · change s197cE0 z e ℓ (a.castSucc, Fin.last κ) = true at h
        simp at h)
    ⟨some z, by simp, fun h => by
      change s197cE0 z e ℓ (Fin.last κ, z.castSucc) = true at h
      simp at h⟩
    (fun y hy ⟨h1, h2⟩ => by
      rcases y with _ | y
      · exact hy rfl
      have hR : ∀ c : Fin κ, s198Frame (s197cE0 z e ℓ) (some (Fin.last κ)) (s197cEmb (some c)) ↔
          c ≠ z := fun c => by
        change s197cE0 z e ℓ (Fin.last κ, c.castSucc) = true ↔ _
        simp
      by_cases hyz : y = z
      · subst hyz
        -- `z` misses every point; `t` sees a point `c ≠ z`
        obtain ⟨c, hc⟩ := hc2
        have := (h1 (some c) (by simp) (by simpa using hc)).1 ((hR c).2 hc)
        change e (y, c) = true at this
        rw [hz0] at this; exact Bool.noConfusion this
      rcases hH y hyz with ⟨c, hcz, hc⟩ | hc
      · by_cases hcy : c = y
        · subst hcy
          have := h2.2 (Or.inl ((hR c).2 hcz))
          change e (c, c) = true at this
          rw [hc] at this; exact Bool.noConfusion this
        · have := (h1 (some c) (by simp) (by simpa using hcy)).1 ((hR c).2 hcz)
          change e (y, c) = true at this
          rw [hc] at this; exact Bool.noConfusion this
      · have := (h1 (some z) (by simp) (by simpa using Ne.symm hyz)).2 hc
        exact (hR z).1 this rfl)
    hs
  exact h

/-- **Theorem 197(a) applied**: the frame `s197cE z e ℓ` is rigid, not simple, and an axiom frame
for every `0 < p < 1`. -/
lemma s197c_rigid {z : Fin κ} {e : Fin κ × Fin κ → Bool} (hs : S225Simple (s198Frame e) none)
    (hz0 : ∀ j, e (z, j) = false) (hH : s197cH z e) (hc2 : ∃ c : Fin κ, c ≠ z) (ℓ : Bool) :
    s197Rigid (s198Frame (s197cE z e ℓ)) none ∧ ¬ S225Simple (s198Frame (s197cE z e ℓ)) none ∧
      ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame (s197cE z e ℓ)) := by
  have hadd : s198Frame (s197cE z e ℓ) =
      s197Add (s198Frame (s197cE0 z e ℓ)) (some z.castSucc) (some (Fin.last κ)) :=
    s200_add _ _ _
  have hs0 := s197c_simple0 hs hz0 hH hc2 ℓ
  have hx := s198Frame_central (s197cE0 z e ℓ)
  have hzx : (some z.castSucc : Option (Fin (κ + 1))) ≠ none := Option.some_ne_none _
  have hz : ∀ y, y ≠ none → ¬ s198Frame (s197cE0 z e ℓ) (some z.castSucc) y := by
    intro y hy h
    rcases y with _ | y
    · exact hy rfl
    induction y using Fin.lastCases with
    | last =>
      change s197cE0 z e ℓ (z.castSucc, Fin.last κ) = true at h
      simp at h
    | cast j =>
      change s197cE0 z e ℓ (z.castSucc, j.castSucc) = true at h
      rw [s197cE0_cc, hz0] at h; exact Bool.noConfusion h
  have htx : (some (Fin.last κ) : Option (Fin (κ + 1))) ≠ none := Option.some_ne_none _
  have htz : (some (Fin.last κ) : Option (Fin (κ + 1))) ≠ some z.castSucc := by
    simp only [ne_eq, Option.some.injEq]
    exact (Fin.castSucc_lt_last z).ne'
  have hN : ∀ y, y ≠ none → y ≠ some z.castSucc → y ≠ some (Fin.last κ) →
      s198Frame (s197cE0 z e ℓ) (some (Fin.last κ)) y := by
    intro y hy hyz hyt
    rcases y with _ | y
    · exact absurd rfl hy
    induction y using Fin.lastCases with
    | last => exact absurd rfl hyt
    | cast j =>
      change s197cE0 z e ℓ (Fin.last κ, j.castSucc) = true
      rw [s197cE0_lc]
      exact decide_eq_true fun h => hyz (by rw [h])
  have hY : ∃ y, y ≠ none ∧ y ≠ some z.castSucc ∧ y ≠ some (Fin.last κ) := by
    obtain ⟨c, hc⟩ := hc2
    refine ⟨some c.castSucc, Option.some_ne_none _, ?_, ?_⟩
    · simp only [ne_eq, Option.some.injEq, Fin.castSucc_inj]; exact hc
    · simp only [ne_eq, Option.some.injEq]; exact (Fin.castSucc_lt_last c).ne
  rw [hadd]
  obtain ⟨h1, h2⟩ := S197a_rigid hx hs0 hzx hz htx htz hN hY
  exact ⟨h1, h2, fun p hp0 hp1 => S197a_axiom hp0 hp1 hx hs0 hzx hz htx htz hN hY⟩

/-- The map `(e, ℓ) ↦ s197cE z e ℓ` is injective. -/
lemma s197c_inj (z : Fin κ) {e e' : Fin κ × Fin κ → Bool} {ℓ ℓ' : Bool}
    (h : s197cE z e ℓ = s197cE z e' ℓ') : e = e' ∧ ℓ = ℓ' := by
  have hval : ∀ (f : Fin κ × Fin κ → Bool) (m : Bool) (i j : Fin κ),
      s197cE z f m (i.castSucc, j.castSucc) = f (i, j) := fun f m i j => by
    unfold s197cE
    rw [Function.update_of_ne (fun h => by
      have := congrArg Prod.snd h
      exact (Fin.castSucc_lt_last j).ne this)]
    exact s197cE0_cc z f m i j
  have hl : ∀ (f : Fin κ × Fin κ → Bool) (m : Bool),
      s197cE z f m (Fin.last κ, Fin.last κ) = m := fun f m => by
    unfold s197cE
    rw [Function.update_of_ne (fun h => by
      have := congrArg Prod.fst h
      exact (Fin.castSucc_lt_last z).ne this.symm)]
    exact s197cE0_ll z f m
  refine ⟨funext fun ⟨i, j⟩ => ?_, ?_⟩
  · rw [← hval e ℓ i j, ← hval e' ℓ' i j, h]
  · rw [← hl e ℓ, ← hl e' ℓ', h]

open Classical in
/-- **The count**: `2 |S| ≤ s200R (κ + 1)` for every set `S` of simple frames with a point `z`
without arrows and (H). -/
lemma s197c_card (z : Fin κ) (hc2 : ∃ c : Fin κ, c ≠ z) (S : Finset (Fin κ × Fin κ → Bool))
    (hS : ∀ e ∈ S, S225Simple (s198Frame e) none ∧ (∀ j, e (z, j) = false) ∧ s197cH z e) :
    2 * S.card ≤ s200R (κ + 1) := by
  have hc : (S ×ˢ (univ : Finset Bool)).card = 2 * S.card := by
    rw [card_product, card_univ, Fintype.card_bool, mul_comm]
  rw [← hc]
  unfold s200R
  refine card_le_card_of_injOn (fun q => s197cE z q.1 q.2) (fun q hq => ?_) ?_
  · obtain ⟨hqS, -⟩ := mem_product.1 hq
    obtain ⟨h1, h2, h3⟩ := hS q.1 hqS
    exact mem_filter.2 ⟨mem_univ _, s197c_rigid h1 h2 h3 hc2 q.2⟩
  · intro q _ q' _ hqq
    obtain ⟨h1, h2⟩ := s197c_inj z hqq
    exact Prod.ext h1 h2

/-! ## The frames of Theorem 195(b) -/

/-- In a frame of `ℬ` (explicit choice) with `¬ s195BadH`, the gadget point `0` has no arrows,
and (H) holds. -/
lemma s197c_family {κ : ℕ} (hκ : 2 ^ 18 ≤ κ) {e : Fin κ × Fin κ → Bool}
    (hT : s195T (s195S κ) s195bStd (s195cvStd (s195H κ)) s195GStd (s195_hk hκ) e) :
    (∀ j, e (⟨0, by omega⟩, j) = false) ∧ s197cH ⟨0, by omega⟩ e := by
  have hF := hT.1.1.1
  have hlin := s195_lin hκ
  have hS6 : s195S κ + 6 ≤ κ := by omega
  refine ⟨fun j => ?_, fun y hy => ?_⟩
  · by_cases hj : j.val < 6
    · have := s195_F0_G hF (0 : Fin 6) ⟨j.val, hj⟩ (by simp; omega) (by simp)
      simp only [Fin.eta] at this
      rw [show (⟨(0 : Fin 6).val, _⟩ : Fin κ) = ⟨0, by omega⟩ from rfl] at this
      rw [this]; exact s195_GStd_zero _
    · exact s195_F0_out hF (g := ⟨0, by omega⟩) (by simp) (by omega)
  · by_cases hy6 : y.val < 6
    · exact Or.inl ⟨⟨6, by omega⟩, fun h => by simp [Fin.ext_iff] at h,
        s195_F0_out hF hy6 (by simp)⟩
    by_cases hys : y.val < s195S κ + 6
    · right
      have := s195_F0_sp hF (u := y) (by omega) hys (0 : Fin 6) (by simp; omega)
      rw [show (⟨(0 : Fin 6).val, _⟩ : Fin κ) = ⟨0, by omega⟩ from rfl] at this
      rw [this]; rfl
    · left
      have hW : y ∈ s199cW0 (s195S κ + 6) := mem_filter.2 ⟨mem_univ _, by omega⟩
      have hB := hT.2.2
      unfold s195BadH at hB
      push Not at hB
      obtain ⟨q, hq, hq'⟩ := hB y hW
      refine ⟨q, fun h => ?_, by simpa using hq'⟩
      rw [Fin.ext_iff] at h; simp at h; omega

/-- **Theorem 197(c), the count, for `k ≥ 2^18 + 1`**: at least `2^{k² - 9.82k}` labelled frames
with `k` non-central points are rigid, not simple, and axiom frames for every `0 < p < 1`. -/
theorem S197c_count' {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 9.82 * k) ≤ (s200R k : ℝ) := by
  classical
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  have hκ : 2 ^ 18 ≤ κ := by omega
  set S := univ.filter fun e : Fin κ × Fin κ → Bool =>
    s195T (s195S κ) s195bStd (s195cvStd (s195H κ)) s195GStd (s195_hk hκ) e
  have h1 : (2 : ℝ) ^ ((κ : ℝ) ^ 2 - 7.82 * κ) ≤ S.card := S195b_std hκ (s195_hk hκ)
  have h2 : 2 * S.card ≤ s200R (κ + 1) := by
    refine s197c_card ⟨0, by omega⟩ ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ S fun e he => ?_
    have hT := (mem_filter.1 he).2
    exact ⟨hT.2.1, (s197c_family hκ hT).1, (s197c_family hκ hT).2⟩
  have h2r : (2 : ℝ) * S.card ≤ s200R (κ + 1) := by exact_mod_cast h2
  have h3 : (2 : ℝ) ^ (((κ + 1 : ℕ) : ℝ) ^ 2 - 9.82 * ((κ + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((κ : ℝ) ^ 2 - 7.82 * κ) := by
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have e : ((κ : ℝ) + 1) ^ 2 - 9.82 * ((κ : ℝ) + 1) = ((κ : ℝ) ^ 2 - 7.82 * κ) - 8.82 := by ring
    rw [e]
    linarith
  linarith

end Modal
