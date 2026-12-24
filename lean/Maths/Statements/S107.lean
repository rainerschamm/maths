import Maths.Random.S107Part
import Maths.Statements.S112

/-!
# S107 = Theorem 107 (an anchor with a seed and a source), monograph Theorem A.37 (appendix A1)

Source: `thesis/statements/107-anchor-seed-source.md`, monograph appendix A1 (`\stno{107}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c, z` with
(I1)–(I3) of Theorem 64 (`h` a host for `y`; among `h, s, c` the only absent arrows `c → s` and
the loop at `s`; `y → s`, `y → c`) and (I4) (`z` has arrows to every point, `s ↛ z`, every point
other than `s` and `y` has an arrow to `z`; `y → z` free). Then `ℱ` is present. Corollary: the
eleven six-point classes 8370173, 4193527, 8370109, 3931383, 3931639, 8369917, 8369839,
8371901, 4062455, 3800311, 3800567 are present (and five more satisfy (I1)–(I4)).

## What is verified (a reduction, not the theorem)

**Update (24 Dec 2026):** `S107Count` is now proved (`S107_count` in `Maths/Statements/S107Full.lean`), so the theorem is verified there (`S107_full`, `S107_classes`). This file holds the reduction: everything except the second moment:

* `S107_of`: **if** `S107Count` holds (the book's claim `P(W = 0) → 0` for its extended
  configurations `(v, S, C, Q)`, its event `H⁺` = (h1)–(h8), and its sizes
  `√2 L < n 2^{-k} ≤ 2√2 L`, `c = ⌈L⌉ + 1`, `e = ⌈L⌉`; for each value of the free arrows), then
  every frame with (I1)–(I4) (`S107Hyp`) is present at `p = 1/2`; `S107_chi_of`.
* The deterministic part of the book's proof: a good extended configuration gives an
  `ℱ`-partition on the event `E_*` (`s107_partition`, Lemma 38), and `Pr(¬ E_*) → 0`
  (`s064_notEv_tendsto`), with the sizes `s107_sizes` (`Maths/Random/S107Part.lean`).
* `S107_hyp_classes`: the sixteen six-point classes (the eleven of the corollary with the
  book's labellings and the five known before: 4062711, 4193783, 8371965, 8372191, 8372157)
  satisfy (I1)–(I4), by `decide`; `S107_classes_of`: the eleven are present under `S107Count`.

**Why the second moment is not done.** The last part of (h7) ("every point `u` outside
`T ∪ Q ∪ {v}` that sends an arrow to `v` (and, if `y ↛ z`, receives none from `v`) receives an
arrow from `S`") is a requirement on the outside points that mixes a *present* arrow `u → v`, an
*absent* arrow `v → u` and arrows *from* `S`. None of the verified second-moment engines has
such a requirement: `S062Data`/`s064_present_half`/`s184_present_half` and the general framework
`GenSM` (`Spec`/`Req`) only have requirements "an arrow into `X`" or "an arrow from `X`" for one
set `X`. It cannot be dropped or replaced by a single-set requirement:

* without it `Q` is not determined by `(v, S)`; the pairs with the same `(v, S)` and different
  `Q` then contribute, relative to `E[W]²`, about `max_i C(e,i)² i! (dU)^{-i} / E[W₆₄]`, which
  is about `e^{(1.06 - 0.58) L}` at `γ = 1.4`, `d = 1/4` (a heuristic estimate with a Poisson
  pool), so the second moment fails;
* the single-set replacement "receives an arrow from `S`" (or from `S ∪ {v}` if `y ↛ z`) costs
  `e^{-U}` (resp. `e^{-U/2}`) in place of `e^{-dU}`; the exponent of `E[W]` per `L` becomes
  `3 - ln 2 + ln d + 3 ln γ - (1 + a)γ` (`a = 1`, resp. `1/2`), at most `-0.17` for `d = 1/2`
  and exactly `0` at its maximum `γ = 2` for `d = 1/4`;
* the pool approach of Theorem 149 (`Q` read off inside the good event, with probability → 1)
  needs a pool of mean `dU ≥ (1 + δ) L`, i.e. `γ ≥ (1 + δ)/d`; but on a window of ratio 2 above
  `2(1 + δ)` the exponent `2 + 2 ln γ - γ - ln 2` of Theorem 64 becomes negative (`-0.023` at
  `γ = 4.2`), so this fails already for `d = 1/2` (the book's reason why Lemma 103 does not
  apply).

So `P(W = 0) → 0` needs a second-moment engine with requirements given by an arbitrary pattern of
arrows between an outside point and the support (present or absent), and then the book's four
ranges (its `Λ` with the cross terms `x_{CS'} x_{SQ'} + x_{SC'} x_{QS'}`, the crude range II
through pairs of independent sets, range III, range IV) and its first moment with the Poisson
factor `(dU)^e e^{-dU}/e!`. This is the same obstacle as Theorem 149, `t = 1` (`S149.lean`).

## Referee notes

No error found in the parts formalised. The labellings of the corollary are the book's (unique,
except 8371901, which has a second one); the absent arrows listed in the corollary agree with
the codes (checked in a scratch computation). The partition uses only (h1)–(h6), the
prescriptions of (h7) and (h8), as the second referee of the statement file noted ("the last
part of (h7) is not needed for the partition").
-/

namespace Modal.Random

open Filter Topology

/-- **The unverified core of Theorem 107**: for every value of the free arrows (`b₁ = [s → y]`,
`b₂ = [c → y]`, `ℓ = [y → y]`, `η = [y → z]`; `z → y` present), the probability that no extended
configuration `(v, S, C, Q)` of the book's sizes satisfies `H⁺` tends to `0`. -/
def S107Count : Prop :=
  ∀ b₁ b₂ ℓ η : Bool, Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
    s107W0 b₁ b₂ ℓ true η (s107k n) (s107c n) (s107e n) xs)) atTop (𝓝 0)

/-- **Theorem 107, conditional on its second moment** (`S107Count`): under (I1)–(I4), the frame
is present at `p = 1/2`. -/
theorem S107_of (hC : S107Count) {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S107Hyp RF x y h s c z) : Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨η, hη⟩ : ∃ b : Bool, (RF y z ↔ b = true) := ⟨decide (RF y z), by simp⟩
  exact s107_present_of H.toS107Base hb₁ hb₂ hℓ (by simp [H.zy]) hη s107k s107c s107e
    s107_sizes (hC b₁ b₂ ℓ η)

/-- The characteristic formula of a coded frame with (I1)–(I4) is not in `ML^as(1/2)`, under
`S107Count`. -/
theorem S107_chi_of (hC : S107Count) {code : ℕ} {y h s c z : Option (Fin 5)}
    (H : S107Hyp (s017codeFrame 5 code) none y h s c z) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S107_of hC H)

/-- `decide` for the hypotheses of a coded frame. -/
macro "s107_dec" : tactic =>
  `(tactic| (constructor <;> (try unfold s017IsHost) <;> (try unfold IsCentral) <;> decide))

/-- **The sixteen six-point classes satisfy (I1)–(I4)** (`y, h, s, c, z` as in the corollary;
the last five were known to be present before). -/
theorem S107_hyp_classes :
    S107Hyp (s017codeFrame 5 8370173) none (some 1) (some 0) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 4193527) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 8370109) none (some 1) (some 0) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 3931383) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 3931639) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 8369917) none (some 1) (some 0) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 8369839) none (some 4) (some 0) (some 1) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 8371901) none (some 1) (some 0) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 4062455) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 3800311) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 3800567) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 4062711) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 4193783) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S107Hyp (s017codeFrame 5 8371965) none (some 1) (some 0) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 8372191) none (some 0) (some 1) (some 4) (some 2) (some 3) ∧
    S107Hyp (s017codeFrame 5 8372157) none (some 1) (some 0) (some 4) (some 2) (some 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    s107_dec

/-- **The eleven classes of the corollary are present, under `S107Count`.** -/
theorem S107_classes_of (hC : S107Count) :
    Modal.Present (1 / 2) (s017codeFrame 5 8370173) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4193527) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8370109) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3931383) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3931639) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8369917) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8369839) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8371901) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4062455) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3800311) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3800567) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := S107_hyp_classes
  exact ⟨S107_of hC h1, S107_of hC h2, S107_of hC h3, S107_of hC h4, S107_of hC h5,
    S107_of hC h6, S107_of hC h7, S107_of hC h8, S107_of hC h9, S107_of hC h10, S107_of hC h11⟩

end Modal.Random
