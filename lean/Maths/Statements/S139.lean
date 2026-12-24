import Maths.Statements.S107

/-!
# S139 = Theorem 139 (an anchor with a seed and a source that need not send an arrow to the
anchor), monograph Theorem A.40 (appendix A1)

Source: `thesis/statements/139-anchor-seed-source-without-arrow-to-anchor.md`, monograph
appendix A1 (`\stno{139}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c, z` with
(I1)–(I3) of Theorem 64 and (I4\*): `z` has arrows to every point except possibly `y`; `s ↛ z`;
every point other than `s` and `y` has an arrow to `z`. Then `ℱ` is present (`z → y`, `y → z`,
the loop at `y`, `s → y`, `c → y` free; the case `z → y` is Theorem 107). Corollary: the
fourteen six-point classes 4054519, 8248827, 3792119, 3792375, 3923191, 3923447, 4054263,
4062587, 7845551, 7847613, 8248699, 8252795, 8252923, 8256891 are present (and 4062715,
8257019, known before, satisfy (I1)–(I4\*)).

## What is verified (a reduction, not the theorem)

**Update (24 Dec 2026):** `S139Count` is now proved (`S139_count` in `Maths/Statements/S139Full.lean`), so the theorem is verified there (`S139_full`, `S139_classes`). Originally: the theorem was not verified here, the reason given in `Maths/Statements/S107.lean`: the
second moment needs a requirement on the outside points that mixes the arrow `u → v` (here
present if `z → y`, *absent* if `z ↛ y`), the absent arrow `v → u` (if `y ↛ z`) and the arrows
from `S` (the last part of (h7\*), which makes `Q` determined by `(v, S)`); no verified
second-moment engine has such requirements. Verified:

* `S139_of`: **if** `S139Count` holds (the book's `P(W = 0) → 0` with (h7\*) in place of (h7),
  for every value of the free arrows, now including `ζ = [z → y]`), every frame with
  (I1)–(I3), (I4\*) (`S139Hyp`) is present at `p = 1/2`; `S139_chi_of`. `S139Count` implies
  `S107Count` (`s139_count_107`), so this also gives Theorem 107 under the same hypothesis.
* The partition of the book's proof of Theorem 139 (`s107_partition`, which covers both
  theorems: for `z ↛ y`, `P_z = Q ⊆ Zv(v)`, `P_h = Zv(v) \ (T ∪ Q)`, `A = Pre(v) \ T`; the map
  sends the points outside `S ∪ C ∪ Q ∪ {v}` to `x` or `h` by their arrow to `v`).
* `S139_hyp_classes`: the fourteen classes of the corollary with the book's labellings and the
  two known before satisfy (I1)–(I3), (I4\*), and `z ↛ y` in all sixteen, by `decide`;
  `S139_classes_of`: the fourteen are present under `S139Count`.

## Referee notes

No error found in the parts formalised. The labelling of the table is the only one for each of
the sixteen classes, and the column `y → z` of the table is right (scratch computation). The
book's partition for `z ↛ y` is the one formalised; as it says, only the definition of `P_h` and
`A` changes, and the last part of (h7\*) is not needed for the partition.
-/

namespace Modal.Random

open Filter Topology

/-- The hypotheses of Theorem 139: (I1)–(I3) and (I4\*). -/
abbrev S139Hyp {X : Type*} (RF : X → X → Prop) (x y h s c z : X) : Prop :=
  S107Base RF x y h s c z

/-- **The unverified core of Theorem 139**: for every value of the free arrows (`b₁ = [s → y]`,
`b₂ = [c → y]`, `ℓ = [y → y]`, `ζ = [z → y]`, `η = [y → z]`), the probability that no extended
configuration `(v, S, C, Q)` of the book's sizes satisfies `H⁺` (with (h7\*)) tends to `0`. -/
def S139Count : Prop :=
  ∀ b₁ b₂ ℓ ζ η : Bool, Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
    s107W0 b₁ b₂ ℓ ζ η (s107k n) (s107c n) (s107e n) xs)) atTop (𝓝 0)

/-- The core of Theorem 139 contains that of Theorem 107. -/
lemma s139_count_107 (hC : S139Count) : S107Count := fun b₁ b₂ ℓ η => hC b₁ b₂ ℓ true η

/-- **Theorem 139, conditional on its second moment** (`S139Count`): under (I1)–(I3), (I4\*),
the frame is present at `p = 1/2`. -/
theorem S139_of (hC : S139Count) {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S139Hyp RF x y h s c z) : Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨ζ, hζ⟩ : ∃ b : Bool, (RF z y ↔ b = true) := ⟨decide (RF z y), by simp⟩
  obtain ⟨η, hη⟩ : ∃ b : Bool, (RF y z ↔ b = true) := ⟨decide (RF y z), by simp⟩
  exact s107_present_of H hb₁ hb₂ hℓ hζ hη s107k s107c s107e s107_sizes (hC b₁ b₂ ℓ ζ η)

/-- The characteristic formula of a coded frame with (I1)–(I3), (I4\*) is not in `ML^as(1/2)`,
under `S139Count`. -/
theorem S139_chi_of (hC : S139Count) {code : ℕ} {y h s c z : Option (Fin 5)}
    (H : S139Hyp (s017codeFrame 5 code) none y h s c z) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S139_of hC H)

/-- **The sixteen six-point classes satisfy (I1)–(I3), (I4\*) with `z ↛ y`** (`y, h, s, c, z`
as in the table of the corollary; the last two were known to be present before). -/
theorem S139_hyp_classes :
    (S139Hyp (s017codeFrame 5 4054519) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 4054519 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 8248827) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8248827 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 3792119) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 3792119 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 3792375) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 3792375 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 3923191) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 3923191 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 3923447) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 3923447 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 4054263) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
      ¬ s017codeFrame 5 4054263 (some 2) (some 3)) ∧
    (S139Hyp (s017codeFrame 5 4062587) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 4062587 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 7845551) none (some 4) (some 0) (some 1) (some 2) (some 3) ∧
      ¬ s017codeFrame 5 7845551 (some 3) (some 4)) ∧
    (S139Hyp (s017codeFrame 5 7847613) none (some 4) (some 2) (some 1) (some 0) (some 3) ∧
      ¬ s017codeFrame 5 7847613 (some 3) (some 4)) ∧
    (S139Hyp (s017codeFrame 5 8248699) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8248699 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 8252795) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8252795 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 8252923) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8252923 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 8256891) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8256891 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 4062715) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 4062715 (some 3) (some 2)) ∧
    (S139Hyp (s017codeFrame 5 8257019) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
      ¬ s017codeFrame 5 8257019 (some 3) (some 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first | decide | s107_dec

/-- **The fourteen classes of the corollary are present, under `S139Count`.** -/
theorem S139_classes_of (hC : S139Count) :
    Modal.Present (1 / 2) (s017codeFrame 5 4054519) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8248827) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3792119) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3792375) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3923191) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3923447) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4054263) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4062587) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7845551) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7847613) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8248699) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8252795) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8252923) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8256891) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, ⟨h5, -⟩, ⟨h6, -⟩, ⟨h7, -⟩, ⟨h8, -⟩, ⟨h9, -⟩,
    ⟨h10, -⟩, ⟨h11, -⟩, ⟨h12, -⟩, ⟨h13, -⟩, ⟨h14, -⟩, -⟩ := S139_hyp_classes
  exact ⟨S139_of hC h1, S139_of hC h2, S139_of hC h3, S139_of hC h4, S139_of hC h5,
    S139_of hC h6, S139_of hC h7, S139_of hC h8, S139_of hC h9, S139_of hC h10,
    S139_of hC h11, S139_of hC h12, S139_of hC h13, S139_of hC h14⟩

end Modal.Random
