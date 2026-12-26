import Maths.Statements.SAxTargets

/-!
# S20 (monograph Corollary 4.20, `cor:eighteen-axioms`): the eighteen frames are axiom frames

Statement file `020-eighteen-axioms.md`. **Statement (book).** The eighteen frames with three
non-central points `20, 21, 28, 29, 73, 82, 83, 89, 98, 99, 105, 113, 115, 121, 211, 214, 285,
309` are axiom frames. So each `χ_ℱ` is in `ML^as \ ML^r` and does not follow from `ML^r`
together with the formulae of all other absent frames. Absence and `χ_ℱ ∈ ML^as \ ML^r`
are `S020` (`Maths/Statements/S017.lean`, every `0 < p < 1`, by S17).

**Formal statements** (frames `s017codeFrame 3 c`, `c ∈ s020codes`):
* `S020_axiom`: for every `0 < p < 1`, each of the eighteen frames is an axiom frame
  (`s168Axiom p`).
* `S020_independent` (with S12): `χ` of each (on `Fin 4`, `saxFin 3 c`) does not follow from
  `ML^r` and the characteristic formulae of the absent frames not isomorphic to it.
* `S020_images`: every proper image (on `Fin k`, `k < 4`) of each of them is an image of one of
  the four present frames `saxT0`: the complete frames with one and two points and frames 5 and
  11 with two non-central points (S8).

**Proof.** Not the book's (no kernel, no map onto `K₅` or `K₉`, and the classification with two
non-central points); a computation: for each frame and each of its proper congruences (1 to 8)
the table `s020AxTab c` has a map onto one of the frames `saxT0` with that kernel; checked by
`decide +kernel` (`s020_axOK`) with the test `saxAxOK` of `SAxCheck.lean`. The images with two
non-central points that occur are frames 5 and 11 only.

**Not formalised.** The table before the corollary (10, 104, 3044 classes; 3, 71, 2705 with
(S1) and (S2); 1, 18, 361 not absent by kernel or transfer): it needs the enumeration of the
classes up to isomorphism.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- Class 20: 1 proper congruences. -/
def s020AxTab20 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0])]

/-- Class 21: 1 proper congruences. -/
def s020AxTab21 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0])]

/-- Class 28: 1 proper congruences. -/
def s020AxTab28 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0])]

/-- Class 29: 1 proper congruences. -/
def s020AxTab29 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0])]

/-- Class 73: 8 proper congruences. -/
def s020AxTab73 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (2, [0, 0, 1, 2]), (1, [0, 1, 0, 1]),
  (2, [0, 1, 0, 2]), (1, [0, 1, 1, 1]), (2, [0, 1, 1, 2])]

/-- Class 82: 4 proper congruences. -/
def s020AxTab82 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (2, [0, 0, 1, 2])]

/-- Class 83: 4 proper congruences. -/
def s020AxTab83 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (2, [0, 0, 1, 2])]

/-- Class 89: 7 proper congruences. -/
def s020AxTab89 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (2, [0, 0, 1, 2]), (1, [0, 1, 0, 1]),
  (3, [1, 0, 1, 2]), (1, [0, 1, 1, 1])]

/-- Class 98: 2 proper congruences. -/
def s020AxTab98 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1])]

/-- Class 99: 3 proper congruences. -/
def s020AxTab99 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 1, 0, 1])]

/-- Class 105: 7 proper congruences. -/
def s020AxTab105 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (1, [0, 1, 0, 1]), (2, [0, 1, 0, 2]),
  (1, [0, 1, 1, 1]), (2, [0, 2, 1, 2])]

/-- Class 113: 5 proper congruences. -/
def s020AxTab113 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (1, [0, 1, 0, 1]), (3, [1, 0, 1, 2])]

/-- Class 115: 4 proper congruences. -/
def s020AxTab115 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (1, [0, 1, 0, 1])]

/-- Class 121: 7 proper congruences. -/
def s020AxTab121 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (1, [0, 1, 0, 1]), (3, [1, 0, 1, 2]),
  (1, [0, 1, 1, 1]), (2, [0, 2, 1, 2])]

/-- Class 211: 8 proper congruences. -/
def s020AxTab211 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (2, [0, 0, 1, 2]), (1, [1, 0, 1, 1]),
  (3, [0, 1, 0, 2]), (1, [1, 0, 0, 1]), (3, [0, 1, 2, 2])]

/-- Class 214: 8 proper congruences. -/
def s020AxTab214 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 0, 1, 1]), (1, [1, 0, 1, 1]), (3, [0, 1, 0, 2]),
  (1, [1, 0, 0, 1]), (2, [2, 0, 1, 2]), (2, [1, 0, 2, 2])]

/-- Class 285: 5 proper congruences. -/
def s020AxTab285 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [0, 1, 0, 1]), (3, [1, 0, 1, 2]), (1, [1, 0, 0, 1])]

/-- Class 309: 8 proper congruences. -/
def s020AxTab309 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0]), (1, [0, 0, 0, 1]), (1, [1, 1, 0, 1]), (3, [0, 0, 1, 2]), (1, [0, 1, 0, 1]),
  (3, [1, 0, 1, 2]), (1, [1, 0, 0, 1]), (3, [0, 1, 1, 2])]

/-- The tables by code. -/
def s020AxTab : ℕ → List (ℕ × List ℕ)
  | 20 => s020AxTab20
  | 21 => s020AxTab21
  | 28 => s020AxTab28
  | 29 => s020AxTab29
  | 73 => s020AxTab73
  | 82 => s020AxTab82
  | 83 => s020AxTab83
  | 89 => s020AxTab89
  | 98 => s020AxTab98
  | 99 => s020AxTab99
  | 105 => s020AxTab105
  | 113 => s020AxTab113
  | 115 => s020AxTab115
  | 121 => s020AxTab121
  | 211 => s020AxTab211
  | 214 => s020AxTab214
  | 285 => s020AxTab285
  | 309 => s020AxTab309
  | _ => []

theorem s020_axOK : s020codes.all (fun c => saxAxOK 3 c saxT0 (s020AxTab c)) = true := by
  decide +kernel

/-- **The images of the eighteen frames.** -/
theorem S020_images : ∀ c ∈ s020codes, ∀ {k : ℕ} {G : Fin k → Fin k → Prop}, k < 4 →
    MapsOnto (s017codeFrame 3 c) G → ∃ H ∈ saxT0, MapsOnto (s017codeFrame H.1 H.2) G := by
  intro c hc k G hk hon
  have h := s020_axOK
  simp only [List.all_eq_true] at h
  exact sax_image (h c hc) hk hon

/-- **S20 = Corollary 4.20**: the eighteen frames are axiom frames, for every `0 < p < 1`. -/
theorem S020_axiom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ c ∈ s020codes, s168Axiom p (s017codeFrame 3 c) := by
  intro c hc
  have h := s020_axOK
  simp only [List.all_eq_true] at h
  exact sax_axiom hp0.le hp1.le (h c hc)
    (fun H hH => s168_not_absent_of_present (saxT0_present hp0 hp1 H hH))
    (S020 hp0 hp1 c hc).1

/-- **S20, the independence** (with S12). -/
theorem S020_independent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ c ∈ s020codes, ¬ Derives (s012Others p (saxFin 3 c)) (chiNat (saxFin 3 c)) :=
  fun c hc => sax_independent hp0.le hp1.le (S020_axiom hp0 hp1 c hc)

end Modal
