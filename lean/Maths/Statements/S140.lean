import Maths.Statements.S142

/-!
# S140 = Theorem 140 (an anchor with a seed whose class is split by the anchor), monograph
Theorem A.43: verified

Source: `thesis/statements/140-anchor-seed-split-class.md`, monograph appendix A1
(`\stno{140}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c, z` with
(J1) `h` is a host for `y`, and `y` has a loop; (J2) `s ↛ s`, `c ↛ s`, `z ↛ s`, `h → s` (`y → s`
free); (J3) every point has an arrow to `c`; (J4) every point other than `y` has an arrow to `z`,
and `y ↛ z`; (J5) `z ↛ y`, `c → y` (`s → y` free). All other arrows are present. Then `ℱ` is
present. Corollary: the six-point classes 8232439, 16113147, 7708151, 16096759 are present.

## What is verified

* **`S140_full`**: every frame with (J1)–(J5) (`S140Hyp`) is present at `p = 1/2`;
  `S140_full_chi`;
* `S140_hyp_classes` (by `decide`), `S140_classes`, `S140_classes_chi`: the four classes of the
  corollary, with the book's labellings.

## How the proof differs from the book

The book proves Theorem 140 on its own, as Theorem 64 with one more set in every count, and
notes that Theorem 142 generalises it. Here Theorem 140 is **derived from Theorem 142**
(`S140Hyp.toS142Hyp`): with `c₁ = c`, `c₂ = z`, (J1)–(J5) give (E1)–(E3), and
`(a₁, b₁) = (1, 1) ≠ (0, 0) = (a₂, b₂)` with `ρ₁ = 0`, `ρ₂ = 1`, so `ι + ρ₁ + ρ₂ ≤ 2` and case
(D) holds. The configurations, the event `H_ω` and the partition are then those of Theorem 142
(`C₁ = C`, `C₂ = R`, the arrows `v → R` prescribed absent, `v → C` not prescribed), which are the
book's for Theorem 140; the second moment is that of Theorem 142 (see
`Maths/Statements/S142.lean` for its differences from the book). The book's clause "all other
arrows are present" is not needed as a hypothesis: it follows from (J1)–(J4).

Not reviewed by a person.
-/

namespace Modal.Random

/-- **The hypotheses of Theorem 140**: a central point `x`, the non-central points
`y, h, s, c, z` and (J1)–(J5). -/
structure S140Hyp {X : Type*} (RF : X → X → Prop) (x y h s c z : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c ∨ t = z
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ y ≠ z ∧ h ≠ s ∧ h ≠ c ∧ h ≠ z ∧ s ≠ c ∧ s ≠ z ∧
    c ≠ z ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c ∧ x ≠ z
  /-- (J1) `h` is a host for `y`, and `y` has a loop. -/
  j1 : s017IsHost RF x h y ∧ RF y y
  /-- (J2) `s ↛ s`, `c ↛ s`, `z ↛ s`, `h → s`. -/
  j2 : ¬ RF s s ∧ ¬ RF c s ∧ ¬ RF z s ∧ RF h s
  /-- (J3) every point has an arrow to `c`. -/
  j3 : ∀ t, RF t c
  /-- (J4) every point other than `y` has an arrow to `z`, and `y ↛ z`. -/
  j4 : (∀ t, t ≠ y → RF t z) ∧ ¬ RF y z
  /-- (J5) `z ↛ y` and `c → y`. -/
  j5 : ¬ RF z y ∧ RF c y

/-- **Theorem 140 is a case of Theorem 142** (`c₁ = c`, `c₂ = z`, case (D)). -/
lemma S140Hyp.toS142Hyp {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S140Hyp RF x y h s c z) : S142Hyp RF x y h s c z := by
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  refine ⟨H.points, H.central, H.distinct, H.j1.1, ⟨H.j2.1, H.j2.2.1, H.j2.2.2.1, ?_⟩,
    fun t ht => ⟨H.j3 t, H.j4.1 t ht⟩, ?_⟩
  · intro t ht1 ht2 ht3 ht4
    rcases H.points t with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (H.central.2 s).1
    · exact absurd rfl ht4
    · exact H.j2.2.2.2
    · exact absurd rfl ht1
    · exact absurd rfl ht2
    · exact absurd rfl ht3
  · left
    have hcy := H.j5.2
    have hzy := H.j5.1
    have hyc' := H.j3 y
    constructor
    · rintro ⟨h1, -⟩
      exact hzy (h1.1 hcy)
    · rintro ⟨-, h2 | h2, -⟩
      · exact h2 hyc'
      · exact hzy (h2.1 hcy)

/-- **Theorem 140**: under (J1)–(J5), the frame is present at `p = 1/2`. -/
theorem S140_full {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S140Hyp RF x y h s c z) : Modal.Present (1 / 2) RF :=
  S142_full H.toS142Hyp

/-- The characteristic formula of a coded frame with (J1)–(J5) is not in `ML^as(1/2)`. -/
theorem S140_full_chi {code : ℕ} {y h s c z : Option (Fin 5)}
    (H : S140Hyp (s017codeFrame 5 code) none y h s c z) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S142_full_chi H.toS142Hyp

/-- `decide` for the hypotheses of a coded frame. -/
macro "s140_dec" : tactic =>
  `(tactic| (constructor <;> (try unfold s017IsHost) <;> (try unfold IsCentral) <;> decide))

/-- **The four six-point classes of the corollary satisfy (J1)–(J5)** (`y, h, s, c, z` as in the
table of the corollary, `y_i` = `some (i - 1)`). -/
theorem S140_hyp_classes :
    S140Hyp (s017codeFrame 5 8232439) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S140Hyp (s017codeFrame 5 16113147) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S140Hyp (s017codeFrame 5 7708151) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S140Hyp (s017codeFrame 5 16096759) none (some 3) (some 0) (some 4) (some 1) (some 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> s140_dec

/-- **The four classes of the corollary are present.** -/
theorem S140_classes :
    Modal.Present (1 / 2) (s017codeFrame 5 8232439) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113147) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7708151) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16096759) := by
  obtain ⟨h1, h2, h3, h4⟩ := S140_hyp_classes
  exact ⟨S140_full h1, S140_full h2, S140_full h3, S140_full h4⟩

/-- **Their characteristic formulae are not in `ML^as(1/2)`.** -/
theorem S140_classes_chi :
    Modal.chi (s017codeFrame 5 8232439) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113147) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7708151) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16096759) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S140_hyp_classes
  exact ⟨S140_full_chi h1, S140_full_chi h2, S140_full_chi h3, S140_full_chi h4⟩

end Modal.Random
