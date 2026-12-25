import Maths.Statements.S182

/-!
# S189, part (a) (monograph Theorem 10.32(a), `thm:gadget-two-log-k`): a simple gadget whose
points miss all but at most one point

**Theorem 189(a).** For every `m ≥ 1` there is a simple frame `𝓕*_m` with `m` non-central points
in which `|N(v)| ≥ m - 3` for every `v` (`N(v)`: the non-central points to which `v` has no
arrow, `v` itself included if it has no loop).

**Formal statement.** `S189a`: the frame `s189Gad m` on `Option (Fin m)` (central point `none`)
is simple (`S225Simple`), and `m - 1 ≤ |N(v)|` for every `v`, so in particular `m - 3 ≤ |N(v)|`
(`S189a_book`).

**Proof, and how it differs from the book's.** The book builds `𝓕*_m` in the family `T_m` of
Theorem 175(d) by a count of the pairs `(O, ℓ)` with `|O| ≥ j - 2` that are not twins. Here the
frame is explicit: `1 → 1`, `2 → 0`, and `j → j - 1` for `j ≥ 3`; no other arrows among the
non-central points. Every point sees at most one non-central point, so `|N(v)| ≥ m - 1` (sharper
than the book's `m - 3`). It is simple by Theorem 175(b) (`s225_ext_simple`), adding the points
one at a time, as for the gadget of Theorem 182 (`s182_gad_simple`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Modal.S225

/-- The arrows of the gadget among `0, …, m-1`: `1 → 1`, `2 → 0`, `j → j - 1` for `j ≥ 3`. -/
def s189A (a b : ℕ) : Prop := (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (3 ≤ a ∧ b + 1 = a)

/-- The gadget `𝓕*_m` on `Option (Fin m)`, central point `none`. -/
def s189Gad (m : ℕ) : Option (Fin m) → Option (Fin m) → Prop
  | some a, some b => s189A a.val b.val
  | _, _ => True

instance s189A_dec (a b : ℕ) : Decidable (s189A a b) := by unfold s189A; infer_instance

instance s189Gad_dec (m : ℕ) : DecidableRel (s189Gad m) := fun a b => by
  rcases a with _ | a <;> rcases b with _ | b <;> unfold s189Gad <;> infer_instance

lemma s189Gad_central (m : ℕ) : IsCentral (s189Gad m) none :=
  ⟨trivial, fun u => by rcases u with _ | _ <;> exact ⟨trivial, trivial⟩⟩

lemma s189_gad_simple_one : S225Simple (s189Gad 1) none := by
  have h0 : ∀ u : Option (Fin 1), u = none ∨ u = some 0 := by
    intro u; rcases u with _ | u
    · exact Or.inl rfl
    · exact Or.inr (by rw [Subsingleton.elim u 0])
  refine ⟨fun y hy => ⟨some 0, by simp, ?_⟩, fun s _ => ?_⟩
  · rcases h0 y with rfl | rfl
    · exact absurd rfl hy
    · simp [s189Gad, s189A]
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

lemma s189_twin_arith (r c : ℕ) (hr : 1 ≤ r) (hc : c < r)
    (hloop : s189A c c ↔ s189A r c ∨ s189A r r)
    (hall : ∀ a < r, a ≠ c → (s189A r a ↔ s189A c a)) : False := by
  by_cases hcase : r = 1 ∨ (r = 2 ∧ c = 0) ∨ (3 ≤ r ∧ c + 1 = r)
  · have h1 : s189A r c ∨ s189A r r := by unfold s189A; omega
    have h2 := hloop.2 h1
    unfold s189A at h2
    omega
  · by_cases h2 : r = 2
    · have h := (hall 0 (by omega) (by omega)).1 (by unfold s189A; omega)
      unfold s189A at h; omega
    · have h := (hall (r - 1) (by omega) (by omega)).1 (by unfold s189A; omega)
      unfold s189A at h; omega

/-- **The gadget is simple** for every `m ≥ 1`. -/
theorem s189_gad_simple : ∀ m, 1 ≤ m → S225Simple (s189Gad m) none := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact s189_gad_simple_one
  | succ r hr ih =>
    have := s225_ext_simple (W := Option (Fin (r + 1))) (W0 := Option (Fin r))
      (R := s189Gad (r + 1)) (R0 := s189Gad r) (e := Option.map Fin.castSucc)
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
        · simp only [Option.map_some, s189Gad, Fin.val_castSucc])
      (x0 := none) (s189Gad_central _)
      (fun a ha => by
        rcases a with _ | a
        · exact absurd rfl ha
        · have := a.isLt
          simp only [Option.map_some, s189Gad, Fin.val_castSucc, Fin.val_last, s189A]
          omega)
      (by
        by_cases h2 : r = 2
        · exact ⟨some ⟨1, by omega⟩, by simp, by
            simp only [Option.map_some, s189Gad, Fin.val_castSucc, Fin.val_last, s189A]; omega⟩
        · exact ⟨some ⟨0, by omega⟩, by simp, by
            simp only [Option.map_some, s189Gad, Fin.val_castSucc, Fin.val_last, s189A]; omega⟩)
      (fun z hz ⟨hall, hloop⟩ => by
        rcases z with _ | c
        · exact hz rfl
        simp only [Option.map_some, s189Gad, Fin.val_castSucc, Fin.val_last] at hloop
        refine s189_twin_arith r c hr c.isLt hloop fun a ha hac => ?_
        have h := hall (some ⟨a, ha⟩) (by simp) (by simpa [Fin.ext_iff] using hac)
        simpa only [Option.map_some, s189Gad, Fin.val_castSucc, Fin.val_last] using h)
      ih
    simpa using this

/-- Every point of the gadget sees at most one non-central point: `|N(v)| ≥ m - 1`. -/
theorem s189_gad_miss (m : ℕ) (v : Fin m) :
    m - 1 ≤ (Finset.univ.filter fun u : Fin m => ¬ s189Gad m (some v) (some u)).card := by
  classical
  have hsub : (Finset.univ.filter fun u : Fin m => s189Gad m (some v) (some u)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [s189Gad, s189A] at ha' hb'
    exact Fin.ext (by omega)
  have := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun u : Fin m => s189Gad m (some v) (some u))
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **Theorem 189(a)** (sharper form): `𝓕*_m` is simple, and `|N(v)| ≥ m - 1` for every `v`. -/
theorem S189a (m : ℕ) (hm : 1 ≤ m) :
    IsCentral (s189Gad m) none ∧ S225Simple (s189Gad m) none ∧
      ∀ v : Fin m, m - 1 ≤ (Finset.univ.filter fun u => ¬ s189Gad m (some v) (some u)).card :=
  ⟨s189Gad_central m, s189_gad_simple m hm, s189_gad_miss m⟩

/-- **Theorem 189(a)**, the book's form: `|N(v)| ≥ m - 3`. -/
theorem S189a_book (m : ℕ) (hm : 1 ≤ m) :
    S225Simple (s189Gad m) none ∧
      ∀ v : Fin m, m - 3 ≤ (Finset.univ.filter fun u => ¬ s189Gad m (some v) (some u)).card :=
  ⟨s189_gad_simple m hm, fun v => le_trans (by omega) (s189_gad_miss m v)⟩

end Modal
