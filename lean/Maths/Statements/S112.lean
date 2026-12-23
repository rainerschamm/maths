import Maths.Random.S112Lim
import Maths.Statements.S121

/-!
# S112 = Theorem 112 (`thm:seed-class-typed`, monograph Theorem A.1, appendix A1)

**Statement.** Let `p = 1/2`. A frame `F` with a central point `x` and non-central points `s`,
`c` and the further points `T` (all others) with

* (T1) `s ↛ s`, `c ↛ s`, `t → s` for every `t ∈ T`;
* (T2) `c → c`, `s → c`;
* (T3) all arrows among the points of `T` (loops included) are present;
* (T4) `s → t` for all `t ∈ T` except possibly one, `r`, and then `r → c`, `c → r`;
* (T5) some `f ∈ T`, `f ≠ r`, has `f ↛ c` and `c → f`

is present.

**What is verified.** `S112`: the general theorem, for every frame `RF` on `Option (Fin m)`
with central point `none` satisfying `S112Hyp RF P` ((T1)–(T5) as above, with
`P = (s, c, f, r)` and the bits `[t → c]`, `[c → t]`). `S112_chi`: for coded frames, `χ_F ∉
ML^as(1/2)`. The twelve examples of the book, each checked against (T1)–(T5) by `decide`:
frames 221 (`m = 3`), 30139, 30203, 16253, 30651, 30655 (`m = 4`), and the six-point classes
16047863, 16048119, 16113399, 16121591, 8370043, 8372091 (`m = 5`) are present, and their
characteristic formulae are not in `ML^as` at `p = 1/2`. Only the axioms `propext`,
`Classical.choice`, `Quot.sound`. Not verified: the remarks after the theorem (that the
statement is false without (T5) for frames 213, 29883, 29951; "why γ ≥ 1.6 and χ = 0.4"; "at
most one point r").

**How the proof differs from the book's.** The outline is the book's (a seed `S`, independent
with a class `C = Z(S) \ S` of `c₀ = ⌊0.4 L⌋` points; pools cut out of blocks by their arrows to
and from `C`; Lemma 38 for the partition; the second moment of `W''`), with these changes:

* Sizes: `k` with `1.2 L < n 2^{-k} ≤ 2.4 L` (the book: `γ ∈ [1.6, 3.2)`). The second moment of
  `W''` is the verified `s200_half` with `κ = 2/5`, where `(7/5)(1 + log γ) - γ ≥ 1/5` on
  `[1.2, 2.4]` (`s112_phi`); the book's bracket `1 + ln γ + χ(1 + ln(γ/χ)) - γ` is not used.
* Blocks: fixed blocks of indices `W_t = [t w, (t+1) w)` with `w = ⌊n/(100(m+1))⌋` for the
  further points `t ≠ f, r`, and the big block `[m w, n)`; the book divides `V' \ R_S` into
  `|T| + 1` equal blocks.
* `P_r` (if there is `r`): the points of the big block outside `S ∪ C ∪ Z_C` that receive no
  arrow from `S` (the book: all of `R_S`, then conditioned on its arrows into `C`; here `P_r`
  lies outside `Z_C` by construction). Its size is bounded below by Chebyshev
  (`≥ (11/12)·0.97·1.2 L > 1.06 L`) instead of Chernoff, and a union bound gives the arrows
  into it.
* Clusters: each further point `t ≠ f, r` gets its whole pool (the book: the first `⌈2L⌉`
  points for types B, D, N); `P_f` is `Z_C` minus the pools (the book: `P_{f₁}` for one point
  `f₁` of type Z); `A` is the rest.
* Probability: the failure event (`s112Fail`) is bounded in two stages of conditioning
  (`s059_stage`): the arrows into `C` (fixing `Z_C`), then the arrows from `C` into the blocks
  of types B and D and from `S` into the big block (fixing the pools and `P_r`); deviations by
  Chebyshev, the required arrows by union bounds. The bound (`s112B`) is
  `(5L + 2400m(m+1) + m + 8) 2^{-L/20} + 144/L`.
* The reduction to the second moment is the verified `s059_present_of_W''`.

Files: `Maths/Random/S112Frame.lean` (the construction), `S112Map.lean` (the partition),
`S112Prob.lean` (the failure event), `S112Est.lean` (the bound at the sizes), `S112Lim.lean`
(sizes and assembly).
-/

namespace Modal.Random

/-- **Theorem 112** (general): a frame with (T1)–(T5) is present at `p = 1/2`. -/
theorem S112 {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S112D m}
    (H : S112Hyp RF P) : Modal.Present (1 / 2) RF :=
  s112_present H

/-- A present coded frame: its characteristic formula is not in `ML^as`. -/
lemma s112_chi_notMem {m c : ℕ} (h : Modal.Present (1 / 2) (s017codeFrame m c)) :
    Modal.chi (s017codeFrame m c) ∉ MLas (1 / 2) (Option (Fin m)) := by
  intro hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num) h hm
  have hself : Modal.MapsOnto (s017codeFrame m c) (s017codeFrame m c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame m c) (s017codeFrame_central m c).twoStepComplete
    (s017codeFrame m c)).2 hself hv

/-- **Theorem 112** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S112_chi {m code : ℕ} {P : S112D m} (H : S112Hyp (s017codeFrame m code) P) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S112 H)

/-! ## The examples -/

/-- The data `(s, c, f, r)` for a coded frame, with the type bits read off the code. -/
def s112Dc (m code : ℕ) (s c f : Fin m) (r : Option (Fin m)) : S112D m where
  s := s
  c := c
  f := f
  r := r
  tc := fun t => s017codeB m code (some t) (some c)
  fc := fun t => s017codeB m code (some c) (some t)

lemma s112_hyp_221 : S112Hyp (s017codeFrame 3 221) (s112Dc 3 221 2 1 0 none) := by
  constructor <;> decide

lemma s112_hyp_30139 : S112Hyp (s017codeFrame 4 30139) (s112Dc 4 30139 3 2 0 none) := by
  constructor <;> decide

lemma s112_hyp_30203 : S112Hyp (s017codeFrame 4 30203) (s112Dc 4 30203 3 2 0 none) := by
  constructor <;> decide

lemma s112_hyp_16253 : S112Hyp (s017codeFrame 4 16253) (s112Dc 4 16253 3 1 0 (some 2)) := by
  constructor <;> decide

lemma s112_hyp_30651 : S112Hyp (s017codeFrame 4 30651) (s112Dc 4 30651 3 2 0 none) := by
  constructor <;> decide

lemma s112_hyp_30655 : S112Hyp (s017codeFrame 4 30655) (s112Dc 4 30655 3 2 1 none) := by
  constructor <;> decide

lemma s112_hyp_16047863 :
    S112Hyp (s017codeFrame 5 16047863) (s112Dc 5 16047863 4 3 0 none) := by
  constructor <;> decide

lemma s112_hyp_16048119 :
    S112Hyp (s017codeFrame 5 16048119) (s112Dc 5 16048119 4 3 0 none) := by
  constructor <;> decide

lemma s112_hyp_16113399 :
    S112Hyp (s017codeFrame 5 16113399) (s112Dc 5 16113399 4 3 0 none) := by
  constructor <;> decide

lemma s112_hyp_16121591 :
    S112Hyp (s017codeFrame 5 16121591) (s112Dc 5 16121591 4 3 0 none) := by
  constructor <;> decide

lemma s112_hyp_8370043 :
    S112Hyp (s017codeFrame 5 8370043) (s112Dc 5 8370043 4 2 0 (some 3)) := by
  constructor <;> decide

lemma s112_hyp_8372091 :
    S112Hyp (s017codeFrame 5 8372091) (s112Dc 5 8372091 4 2 0 (some 3)) := by
  constructor <;> decide

theorem S112_221 : Modal.Present (1 / 2) (s017codeFrame 3 221) := S112 s112_hyp_221
theorem S112_30139 : Modal.Present (1 / 2) (s017codeFrame 4 30139) := S112 s112_hyp_30139
theorem S112_30203 : Modal.Present (1 / 2) (s017codeFrame 4 30203) := S112 s112_hyp_30203
theorem S112_16253 : Modal.Present (1 / 2) (s017codeFrame 4 16253) := S112 s112_hyp_16253
theorem S112_30651 : Modal.Present (1 / 2) (s017codeFrame 4 30651) := S112 s112_hyp_30651
theorem S112_30655 : Modal.Present (1 / 2) (s017codeFrame 4 30655) := S112 s112_hyp_30655

/-- **Theorem 112, the six-point classes**: classes 16047863, 16048119, 16113399, 16121591,
8370043 and 8372091 are present at `p = 1/2`, and their characteristic formulae are not in
`ML^as`. -/
theorem S112_six :
    Modal.Present (1 / 2) (s017codeFrame 5 16047863) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16048119) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113399) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121591) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8370043) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8372091) :=
  ⟨S112 s112_hyp_16047863, S112 s112_hyp_16048119, S112 s112_hyp_16113399,
    S112 s112_hyp_16121591, S112 s112_hyp_8370043, S112 s112_hyp_8372091⟩

theorem S112_six_chi :
    Modal.chi (s017codeFrame 5 16047863) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16048119) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113399) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121591) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8370043) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8372091) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S112_chi s112_hyp_16047863, S112_chi s112_hyp_16048119, S112_chi s112_hyp_16113399,
    S112_chi s112_hyp_16121591, S112_chi s112_hyp_8370043, S112_chi s112_hyp_8372091⟩

end Modal.Random
