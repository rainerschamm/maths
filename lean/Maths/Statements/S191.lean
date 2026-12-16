import Maths.Random.S191Reduce
import Maths.Random.S191Pair

/-!
# S191 = Theorem 191 (determined schemes whose root is a mutual pair), monograph chapter 6

Source: `thesis/statements/191-determined-schemes-with-a-pair-root.md`, monograph chapter 6
(`\stno{191}`), checker `thesis/scripts/thm191_check.py`.

**Status: partial (conditional).** Theorem 191 says: at `p = 1/2`, a frame with a scheme with a
pair root, window starts with `Φ_min > 0` and overlap constant `τ < 1` is present. Verified here:

* the notion of a scheme with a pair root for frames on `Option (Fin m)` with central `none`,
  when **every non-central point is small** (`K = V`, true of all 37 seven-point classes) and
  **without leaf groups** (`S191Scheme`, `s191Valid`: (S2); (S3) with a depth function for
  "following `ρ` leads to a root"; (S4); at most one Z-child and one D-child per point), and the
  book's events (closedness, (R1), (R2), (R3): `s191Closed`, `s191Good`);
* **Lemma A(a)** (`s191_unique`): a good root determines its configuration, by the book's
  induction over the depth (`s191_Z_eq`, `s191_D_eq`: `Z(P_t) = ⋃_{c ∈ N_t} P_c`,
  `D(P_Y) = ⋃_{Y ↛ c} P_c`);
* **Lemma A(b)** (`s191_partition`): a good root gives an `ℱ`-partition when every point has a
  successor outside the configuration; it needs only closedness, (R1) and (R2);
* **the reduction** (`S191_reduction`): if the cluster sizes are at least 1 and sum to at most
  `8L`, and `E[W²]/E[W]² → 1` for the number `W` of good configurations (by Lemma A(a) the
  number of good roots), the frame is present at `p = 1/2`;
* **Lemma P(a)**: two roots share `e(I) = 2(i₁₁i₂₂ + i₁₂i₂₁) = |I|L - Δ_I` arrows
  (`s191_card_Ar_inter`, `s191_e_eq`); **Lemma P(b)** (`s191_lemmaPb`: `Δ_I ≥ ε²L²` off the
  three kinds, assuming `(1/2 + 2ε)L ≤ k_i ≤ L`); the three kinds exclude one another
  (`s191_kinds_exclusive`);
* the schemes of the 29 of the 37 seven-point classes of the statement that have no leaf group,
  and of frames 40699 and 46973 (Theorem 79), satisfy `s191Valid`, and the codes have exactly the
  absent arrows that the source lists (`S191_classes`, `S191_40699`, `S191_46973`, `decide`).

**Not verified**, so the presence of the 29 classes is *not* established here: the sizes and
windows, the exponent `Φ` and `Φ_min > 0` (Lemma B, formula (2)), the overlap constant `τ < 1`
(the exact LP certificates of the checker), Lemma P(c), Lemmas C and D and section 8, i.e. the
hypothesis `E[W²]/E[W]² → 1`. Leaf groups (8 of the 37 classes) are not covered. For frames
40699 and 46973 presence is verified independently (S79, `S079`).
Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Theorem 191, the verified reduction**: a frame with central `none` and any cluster sizes
`k n` with `1 ≤ k n a` and `∑ k n ≤ 8L` is present at `p = 1/2` as soon as the number `W` of
good configurations (closed root and `G_ω`) has `E[W] > 0` and `E[W²]/E[W]² → 1`. -/
theorem S191_reduction {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]
    (S : S191Scheme m) (hcen : Modal.IsCentral RF none) (k : ℕ → Fin m → ℕ)
    (hk : ∀ᶠ n in atTop, ∀ a, 1 ≤ k n a)
    (ht : ∀ᶠ n : ℕ in atTop, ((∑ a, k n a : ℕ) : ℝ) ≤ 8 * s059L n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ex (1 / 2) (s062W (s191Data RF S n (k n))))
    (hratio : Tendsto (fun n => ex (1 / 2) (fun x => s062W (s191Data RF S n (k n)) x ^ 2) /
      ex (1 / 2) (s062W (s191Data RF S n (k n))) ^ 2) atTop (𝓝 1)) :
    Modal.Present (1 / 2) RF :=
  s191_present_of_ratio hcen k hk ht hpos hratio

/-- The 29 seven-point classes of Theorem 191 without leaf groups: code, the absent arrows among
the non-central points as the source lists them (`i` is `y_{i+1}`), and the scheme (roots,
sources, depths) found by `thm191_check.py` on the unsettled list of commit `ccfa98e`. -/
def s191Classes : List (ℕ × Finset (Fin 6 × Fin 6) × S191Scheme 6) := [
  ⟨42345691071, {(1, 0), (1, 5), (4, 2), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (false, 1), some (true, 5), some (false, 4), some (false, 5), none, none],
      ![2, 1, 1, 1, 0, 0]⟩⟩,
  ⟨42345691133, {(0, 1), (1, 5), (4, 2), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 5), some (false, 4), some (false, 5), none, none],
      ![2, 1, 1, 1, 0, 0]⟩⟩,
  ⟨42411751421, {(0, 1), (1, 5), (3, 2), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 5), some (false, 3), some (false, 5), none, none],
      ![2, 1, 2, 1, 0, 0]⟩⟩,
  ⟨42411752445, {(0, 1), (1, 4), (3, 2), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 4), some (false, 3), some (false, 5), none, none],
      ![2, 1, 2, 1, 0, 0]⟩⟩,
  ⟨42412662775, {(0, 3), (2, 1), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 3), some (false, 2), some (true, 5), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412662779, {(0, 2), (2, 1), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 2), some (false, 2), some (true, 5), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412662781, {(0, 1), (2, 1), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (false, 2), some (true, 5), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412670459, {(0, 2), (1, 3), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 2), some (true, 3), some (true, 5), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412670655, {(1, 0), (1, 2), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (false, 1), some (true, 2), some (true, 5), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412670717, {(0, 1), (1, 2), (2, 5), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 2), some (true, 5), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412728311, {(0, 3), (2, 1), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 3), some (false, 2), some (true, 4), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412728315, {(0, 2), (2, 1), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 2), some (false, 2), some (true, 4), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412728317, {(0, 1), (2, 1), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (false, 2), some (true, 4), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412735995, {(0, 2), (1, 3), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 2), some (true, 3), some (true, 4), some (false, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412736191, {(1, 0), (1, 2), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (false, 1), some (true, 2), some (true, 4), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42412736253, {(0, 1), (1, 2), (2, 4), (4, 5), (5, 3), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 2), some (true, 4), some (false, 5), none, none],
      ![3, 2, 1, 1, 0, 0]⟩⟩,
  ⟨42849005563, {(0, 2), (2, 0), (4, 1), (4, 2), (5, 3), (5, 4)},
    ⟨0, 2, ![none, some (false, 4), none, some (false, 5), some (true, 2), some (true, 4)],
      ![0, 2, 0, 3, 1, 2]⟩⟩,
  ⟨42881974239, {(0, 5), (2, 4), (3, 1), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 5), some (false, 3), none, some (false, 5), none, some (true, 4)],
      ![2, 3, 0, 2, 0, 1]⟩⟩,
  ⟨42881974263, {(0, 3), (2, 4), (3, 1), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 3), some (false, 3), none, some (false, 5), none, some (true, 4)],
      ![3, 3, 0, 2, 0, 1]⟩⟩,
  ⟨42882496503, {(0, 3), (1, 5), (2, 4), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 3), some (true, 5), none, some (false, 5), none, some (true, 4)],
      ![3, 2, 0, 2, 0, 1]⟩⟩,
  ⟨42882496509, {(0, 1), (1, 5), (2, 4), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 1), some (true, 5), none, some (false, 5), none, some (true, 4)],
      ![3, 2, 0, 2, 0, 1]⟩⟩,
  ⟨42882498045, {(0, 1), (1, 3), (2, 4), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 1), some (true, 3), none, some (false, 5), none, some (true, 4)],
      ![4, 3, 0, 2, 0, 1]⟩⟩,
  ⟨42882498239, {(1, 0), (1, 2), (2, 4), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (false, 1), some (true, 2), none, some (false, 5), none, some (true, 4)],
      ![2, 1, 0, 2, 0, 1]⟩⟩,
  ⟨42882498301, {(0, 1), (1, 2), (2, 4), (4, 2), (5, 3), (5, 4)},
    ⟨2, 4, ![some (true, 1), some (true, 2), none, some (false, 5), none, some (true, 4)],
      ![2, 1, 0, 2, 0, 1]⟩⟩,
  ⟨42882555615, {(0, 5), (1, 2), (2, 1), (4, 2), (5, 3), (5, 4)},
    ⟨1, 2, ![some (true, 5), none, none, some (false, 5), some (true, 2), some (true, 4)],
      ![3, 0, 0, 3, 1, 2]⟩⟩,
  ⟨42882555639, {(0, 3), (1, 2), (2, 1), (4, 2), (5, 3), (5, 4)},
    ⟨1, 2, ![some (true, 3), none, none, some (false, 5), some (true, 2), some (true, 4)],
      ![4, 0, 0, 3, 1, 2]⟩⟩,
  ⟨42882555837, {(0, 1), (1, 0), (2, 1), (4, 2), (5, 3), (5, 4)},
    ⟨0, 1, ![none, none, some (true, 1), some (false, 5), some (true, 2), some (true, 4)],
      ![0, 0, 1, 4, 2, 3]⟩⟩,
  ⟨50994281979, {(0, 2), (1, 3), (2, 4), (3, 5), (4, 5), (5, 4)},
    ⟨4, 5, ![some (true, 2), some (true, 3), some (true, 4), some (true, 5), none, none],
      ![2, 2, 1, 1, 0, 0]⟩⟩,
  ⟨50994315005, {(0, 1), (1, 2), (2, 3), (3, 5), (4, 5), (5, 4)},
    ⟨4, 5, ![some (true, 1), some (true, 2), some (true, 3), some (true, 5), none, none],
      ![4, 3, 2, 1, 0, 0]⟩⟩]

/-- The absent arrows of the frame with code `c` among its non-central points. -/
def s191AbsentSet (m c : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter fun ab => ¬ s017codeFrame m c (some ab.1) (some ab.2)

lemma s191Classes_length : s191Classes.length = 29 := by decide

/-- **The 29 classes**: each code has the listed absent arrows, and its scheme is valid. -/
theorem S191_classes : ∀ e ∈ s191Classes,
    s191AbsentSet 6 e.1 = e.2.1 ∧ s191Valid (s017codeFrame 6 e.1) e.2.2 := by
  decide

/-- Frame 40699 (missing `13 31 42 43`): roots `y₁, y₃`, `y₄` the Z-child of `y₃`, `y₂` the
D-child of `y₄`. -/
theorem S191_40699 : s191AbsentSet 4 40699 = {(0, 2), (2, 0), (3, 1), (3, 2)} ∧
    s191Valid (s017codeFrame 4 40699)
      ⟨0, 2, ![none, some (false, 3), none, some (true, 2)], ![0, 2, 0, 1]⟩ := by
  decide

/-- Frame 46973 (missing `12 24 34 43`): roots `y₃, y₄`, `y₂` the Z-child of `y₄`, `y₁` the
Z-child of `y₂`. -/
theorem S191_46973 : s191AbsentSet 4 46973 = {(0, 1), (1, 3), (2, 3), (3, 2)} ∧
    s191Valid (s017codeFrame 4 46973)
      ⟨2, 3, ![some (true, 1), some (true, 3), none, none], ![2, 1, 0, 0]⟩ := by
  decide

/-- A pair alone (`K₉`, absent by Theorem 7) also has a valid scheme: the scheme alone proves
nothing; the exponent condition `Φ_min > 0` (not verified here) is what excludes it. -/
theorem S191_pair_alone : s191AbsentSet 2 9 = {(0, 1), (1, 0)} ∧
    s191Valid (s017codeFrame 2 9) ⟨0, 1, ![none, none], ![0, 0]⟩ := by
  decide

end Modal.Random
