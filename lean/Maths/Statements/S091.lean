import Maths.Statements.S017
import Maths.Random.S091Seed
import Maths.Random.S091LeavesMain

/-!
# S91, S106, S111, S145 (monograph chapter 5, section "Ties at the margin")

Source: `thesis/statements/091-chain-with-hosted-point.md`, `106-two-leaves-tie.md`,
`111-seed-on-forced-cycles.md`, `145-mutual-pair-two-leaves-tie.md` and the monograph, chapter 5,
section `sec:ties` (`thm:chain-hosted-tie`, `thm:two-leaves-tie`, `cor:two-leaves-tie`,
`thm:pair-two-leaves-tie`, `cor:pair-two-leaves-tie`, `thm:seed-forced-cycles`,
`cor:seed-forced-cycles`), all at `p = 1/2`. Theorem 92 (ties make a frame almost absent) is
not part of this file.

## The common frame (`Maths/Random/S091Tools.lean`)

In each theorem the criterion of Theorem 90 holds for every set `S ⊊ V` except one set `S₀`.
`s091_absent_of_S0` is the proof of Theorem 90 (`S090`) with `S₀` taken out of the union bound:
if the event of `(S₀, B_j)` (configurations with (N1)–(N4)) has probability at most `f n → 0`
for all `j ≤ M`, the frame is absent, with `Pr(𝒢_n ↠ ℱ) ≤ (M + 1) f n + n^{-η}`.
`s091_reduce` reduces the event of `S₀` to the good configurations (the bad ones cost `1/n`,
`s088_bad`) and bounds each through `s090_good_core`.

**Hypothesis (4) is narrower than the book's.** The book allows the other sets to be bounded by
Theorems 88, 90, 108, 109 (and 110 for Theorem 111); here only Theorems 88 and 90
(`s090Criterion` for the other sets), since 108–110 are not formalised. This is enough for every
class named below; it excludes the two classes 8101627 and 8363771 of Theorem 91, which need
the addendum to Theorem 109.

## S91 (`thm:chain-hosted-tie`)

**Statement** (`S091`, hypotheses `S091Hyp`). `p = 1/2`; `S₀ = {s, c, b, y}` four distinct
points; (1) `S₀` is not excluded and its forced points are exactly `s, c, b`; (2) `s ↛ s`,
`c ↛ s` or `s ↛ c`, `c ↛ b` or `b ↛ c`; (3) at least two of `s, c, b` have no arrow to `y`;
(4) every other `S ⊊ V` is excluded, crudely bounded or sharply bounded with leaves (Theorem 90).
Then `ℱ` is absent, and `χ_ℱ ∈ ML^as` (`S091_chi`). The central point is not used.

**Rate** (`S091_rate`): `Pr ≤ (M + 1) F₉₁(log₂ n) + n^{-η}` with
`F₉₁(L) = 2^{-L} + (2/e)((6 + log₂ τ_m)/√(πL) + 2·2^{-L/2}) + 2 b_m³(τ_m⁴ (3/4)^{L/2} +
2 τ_m⁶ 2^{-L})`, `τ_m, b_m` powers of `L`: `O(log log n/√log n)`. The book states
`C/√log n`; the extra `log log n` (the width of the window of sizes) is not removed.

**Proof (verified; the structure is the book's, the bounding differs).** For a good configuration
of `S₀` with sizes `a, c, d` (`s, c, b`, all `≥ K₁`) and `e = |P_y|`, the probability of (N1),
the forcing at `s, c, b` and (N4) (`s091W_eq`) is at most `2 · 2^{-a² - ca - cd} e^{-u_a - u_c -
u_d} · Y`, with `u_k = n 2^{-k}` and `Y` the factor of `y`.
* `e = 1` (the book's part 2): `Y = 2^{-a-c-d}`; the term is at most
  `2 π(u_a/2, a) π(u_a/2, c) π(u_c, d) e^{-1}` with `π(x, k) = x^k e^{-x}/k!` (`s091_part2_pt`):
  the factor `n` of the choice of `v` becomes `u_d e^{-u_d} ≤ 1/e`. Summing `d` and `c`
  (`∑_k π(x, k) ≤ 1`) leaves `∑_a π(u_a/2, a)`, which is at most `(K + 6 - K₁)/√(2πK₁) +
  2·2^{-K₁}` (`s091_window`: Stirling inside the window, `π ≤ 2^{-a}` above it).
* `e ≥ 2` (the book's part 1, there by the paid-point bound of Theorem 90): the chain is at
  most `n²` (`s091_chain_le`) and `Y ≤ 2^{-2eK₁}(1 - 2^{-e})^{K₁}` by (3) (`s091Y_le`), so the
  sum over `e ≥ 2` is at most `n² (r² (3/4)^{K₁} + 2r³)`, `r = n 2^{-2K₁} ≤ τ²/n`
  (`s091_host_sum`). Hypothesis (3) is used only here, as in the book.

**Corollary** (`S091_cor`): fourteen classes with five non-central points (chapter 2 coding,
`s017codeFrame 5`), for which the classifier's rule TIE applies by Theorem 91 with Theorems 88
and 90 alone: 8099575, 8099831, 8101495, 8107767, 8109687, 8361719, 8361975, 8363639,
8369911, 8371831, 16039855, 16054269, 16103343, 16121467. For each, the hypotheses are checked
by `decide`: every set other than `S₀` and `S₁ = {y₁, …, y₅}` is excluded, and `S₁` is crudely
bounded with one or two pendants (`s091_crude_of`, condition (U3) through integer values of
`f_H`). The book's remark names sixteen classes; the two others (8101627, 8363771) need the
addendum to Theorem 109 and are **not** verified.

## S111 (`thm:seed-forced-cycles`)

**Statement** (`S111`, hypotheses `S111Hyp`): `S₀ = {a, b, c, z}`, forced points exactly
`a, b, c`, covered by cycles of absent arrows (`s088CycleCover` with a permutation `σ`, any
cover by cycles of length 1, 2, 3); `z ↛ z`; `z ↛ t₀` or `t₀ ↛ z` for some `t₀ ∈ {a, b, c}`;
at least two of `a, b, c` have an arrow to `z`; every other set as in Theorem 90. Absent.
**Rate** (`S111_rate`): `O((log log n)³/√log n)`; the book's `(log n)^{-3/2}` is not verified.
**Proof** (`Maths/Random/S091Seed.lean`): the core is `∏_x π(u_{k_{σx}}, k_x)` (`s111Core_le`),
the seed sum `F` is at most `b e^{(log τ)²/(4 log 2)}` (`s111F_global`) or `8L + 1` when
`u_{k_{t₀}} ≤ 2L` (`s111F_window`: the two pins give `π(2K₁2^{-δ}, δ) (u/(2K₁))^δ`); a window
of core sizes `[K₁, K + 4]` with Stirling inside, and outside one factor at most `2^{-K₁}`
(a large cluster) or `e^{-K₁/4}` (`k_{t₀} ≤ K - 1`, ratio `≥ 2`) (`s111_point`). The book's
Step 3 (offsets and cross terms) is replaced by this window argument.
**Corollary** (`S111_cor`): classes 8189935, 8255215, 8257011, 8371927 (all with a cycle of
length three, `σ = (a b c)`), hypotheses by `decide`.

## S106 (`thm:two-leaves-tie`) and S145 (`thm:pair-two-leaves-tie`)

**Statements** (`S106`, `S106Hyp`; `S145`, `S145Hyp`): the book's, with hypothesis (3) for the
other sets by Theorem 90. Absent. **Rate**: `O((log log n)³/(log n)^{3/2})` (`s106Fb`); the
book's `(log n)^{-2}` is not verified.
**Proof** (`Maths/Random/S091Leaves*.lean`): a good configuration gives the event of three
clusters (`s106_E3_of`); for a fixed value of the region `R` (points outside the three clusters
receiving no arrow from `P_b`), the definition of `R`, (n1) and (n2') form a block
(`s148_pr_block`) independent of the leaves event, whose probability is at most
`min(1, N₂)` (`s106_prob_lv`, `s106_prob_blk_lv`): the book's conditioning and Markov step as a
sum over the values of `R` (`s106_prob_E3`). The binomial weights are bounded by Poisson weights
(`s106_Phi_le`); `Θ = e^{-u₂} ∑_r π(λ, r) min(1, N₂)` is at most `T(K)` (the book's `T_b`,
`T_c` and `T_a`, with `u_{x₁} + u_{x₂} ≥ 4L` for two leaves with `x₁ + x₂ ≤ 2K - 2`,
`s106Θ_le_T`), and at most `2(eλ/(2K₁))^{2K₁}` when `P_b` is far above `K` (`s106Θ_small`). The
heads (`s106_head`, `s145_head`) are products of Poisson weights; a window `[K₁, K + 4]³` and
explicit decay outside it (`s106_point`, `s145_point`).
**Corollaries** (`S106_cor`, `S145_cor`): classes 16118783, 16241663 (`s, c, b, l₁, l₂ =
y₅, y₄, y₃, y₁, y₂`) and 18841591 (`r, q, b, l₁, l₂ = y₁, y₄, y₅, y₂, y₃`); every other set is
excluded (by `decide`).

## Not verified

That the named classes are axiom frames (no kernel, no smaller absent image); the classifier
counts; the book's sharper rates; Theorems 108–110 (hence the two classes 8101627, 8363771);
Theorem 92.
-/

namespace Modal.Random

open Finset Filter Topology

section S091

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {s c b y : V}

/-- **S91 (Theorem 5.21, `thm:chain-hosted-tie`)**: under the hypotheses `S091Hyp`, the frame
is absent for `p = 1/2`. -/
theorem S091 (H : S091Hyp RF s c b y) : Absent (1 / 2) RF := s091_absent H

/-- **S91 with a rate.** -/
theorem S091_rate (H : S091Hyp RF s c b y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s091F91 (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s091_rate H

/-- `F₉₁(log₂ n) → 0`. -/
theorem S091_rate_tendsto (H : S091Hyp RF s c b y) : Tendsto (fun n : ℕ =>
    s091F91 (Fintype.card V) (s087L (1 - 1 / 2) n)) atTop (𝓝 0) :=
  (s091F91_tendsto (Fintype.card_pos_iff.2 ⟨s⟩)).comp
    (s087_L_tendsto (by norm_num) (by norm_num))

/-- **S91, consequence**: `χ_ℱ ∈ ML^as` for `p = 1/2`. -/
theorem S091_chi (H : S091Hyp RF s c b y) : Modal.chi RF ∈ MLas (1 / 2) V :=
  (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S091 H)

variable {a z t0 : V} {σ : Equiv.Perm V}

/-- **S111 (Theorem 5.25, `thm:seed-forced-cycles`)**: under the hypotheses `S111Hyp`, the
frame is absent for `p = 1/2`. -/
theorem S111 (H : S111Hyp RF a b c z t0 σ) : Absent (1 / 2) RF := s111_absent H

/-- **S111 with a rate**: `F₁₁₁(L) = O((log L)³/√L)`. -/
theorem S111_rate (H : S111Hyp RF a b c z t0 σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s111F111 (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s111_rate H

theorem S111_rate_tendsto (H : S111Hyp RF a b c z t0 σ) : Tendsto (fun n : ℕ =>
    s111F111 (Fintype.card V) (s087L (1 - 1 / 2) n)) atTop (𝓝 0) :=
  (s111F111_tendsto (Fintype.card_pos_iff.2 ⟨a⟩)).comp
    (s087_L_tendsto (by norm_num) (by norm_num))

/-- **S111, consequence**: `χ_ℱ ∈ ML^as` for `p = 1/2`. -/
theorem S111_chi (H : S111Hyp RF a b c z t0 σ) : Modal.chi RF ∈ MLas (1 / 2) V :=
  (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S111 H)

variable {l1 l2 r q : V}

/-- **S106 (Theorem 5.22, `thm:two-leaves-tie`)**: under `S106Hyp`, absent for `p = 1/2`. -/
theorem S106 (H : S106Hyp RF s c b l1 l2) : Absent (1 / 2) RF := s106_absent H

/-- **S106 with a rate**: `F(L) = O((log L)³/L^{3/2})`. -/
theorem S106_rate (H : S106Hyp RF s c b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s106_rate H

/-- **S145 (Theorem 5.24, `thm:pair-two-leaves-tie`)**: under `S145Hyp`, absent for
`p = 1/2`. -/
theorem S145 (H : S145Hyp RF r q b l1 l2) : Absent (1 / 2) RF := s145_absent H

/-- **S145 with a rate.** -/
theorem S145_rate (H : S145Hyp RF r q b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s145_rate H

theorem S106_rate_tendsto {M : ℕ} (hM : 1 ≤ M) : Tendsto (fun n : ℕ =>
    s106Fb M (s087L (1 - 1 / 2) n)) atTop (𝓝 0) :=
  (s106Fb_tendsto hM).comp (s087_L_tendsto (by norm_num) (by norm_num))

end S091

/-! ## Finite checks on coded frames -/

/-- Unfold the definitions of Theorem 88 and decide. -/
macro "s091_dec" : tactic => `(tactic| (
  try unfold s088Excluded
  try unfold s088E1
  try unfold s088E2
  try unfold s088E3
  try unfold s088Forced
  try unfold s088Qpairs
  try unfold s091fZ
  try unfold s088PiStar
  try unfold s088Gstar
  try unfold s088pattern
  decide))

/-- The set of all five non-central points. -/
def s091S1 : Finset (Option (Fin 5)) := {some 0, some 1, some 2, some 3, some 4}

section cor91

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8099575`. -/
theorem S091_hyp_8099575 :
    S091Hyp (s017codeFrame 5 8099575) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8099831`. -/
theorem S091_hyp_8099831 :
    S091Hyp (s017codeFrame 5 8099831) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 2))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8101495`. -/
theorem S091_hyp_8101495 :
    S091Hyp (s017codeFrame 5 8101495) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8107767`. -/
theorem S091_hyp_8107767 :
    S091Hyp (s017codeFrame 5 8107767) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8109687`. -/
theorem S091_hyp_8109687 :
    S091Hyp (s017codeFrame 5 8109687) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8361719`. -/
theorem S091_hyp_8361719 :
    S091Hyp (s017codeFrame 5 8361719) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8361975`. -/
theorem S091_hyp_8361975 :
    S091Hyp (s017codeFrame 5 8361975) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 2))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8363639`. -/
theorem S091_hyp_8363639 :
    S091Hyp (s017codeFrame 5 8363639) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8369911`. -/
theorem S091_hyp_8369911 :
    S091Hyp (s017codeFrame 5 8369911) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `8371831`. -/
theorem S091_hyp_8371831 :
    S091Hyp (s017codeFrame 5 8371831) (some 4) (some 2) (some 1) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `16039855`. -/
theorem S091_hyp_16039855 :
    S091Hyp (s017codeFrame 5 16039855) (some 1) (some 3) (some 2) (some 4) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 4))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `16054269`. -/
theorem S091_hyp_16054269 :
    S091Hyp (s017codeFrame 5 16054269) (some 4) (some 3) (some 2) (some 1) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 1))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `16103343`. -/
theorem S091_hyp_16103343 :
    S091Hyp (s017codeFrame 5 16103343) (some 1) (some 2) (some 3) (some 4) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 4))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 for class `16121467`. -/
theorem S091_hyp_16121467 :
    S091Hyp (s017codeFrame 5 16121467) (some 4) (some 3) (some 1) (some 2) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  miss := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 2))
      (by s091_dec) (by decide) (by s091_dec) (by decide)
      (by decide) (by s091_dec))

/-- The fourteen classes of Theorem 91 checked here, with their points `s, c, b, y`. -/
theorem S091_cor : ∀ code ∈ [8099575, 8099831, 8101495, 8107767, 8109687, 8361719, 8361975,
    8363639, 8369911, 8371831, 16039855, 16054269, 16103343, 16121467],
    Absent (1 / 2) (s017codeFrame 5 code) ∧
      Modal.chi (s017codeFrame 5 code) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 code) ∉ MLr (Option (Fin 5)) := by
  intro code hcode
  have hA : Absent (1 / 2) (s017codeFrame 5 code) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact S091 S091_hyp_8099575
    · exact S091 S091_hyp_8099831
    · exact S091 S091_hyp_8101495
    · exact S091 S091_hyp_8107767
    · exact S091 S091_hyp_8109687
    · exact S091 S091_hyp_8361719
    · exact S091 S091_hyp_8361975
    · exact S091 S091_hyp_8363639
    · exact S091 S091_hyp_8369911
    · exact S091 S091_hyp_8371831
    · exact S091 S091_hyp_16039855
    · exact S091 S091_hyp_16054269
    · exact S091 S091_hyp_16103343
    · exact S091 S091_hyp_16121467
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 code⟩⟩

end cor91

section cor111

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 111 for class `8189935`. -/
theorem S111_hyp_8189935 :
    S111Hyp (s017codeFrame 5 8189935) (some 1) (some 2) (some 3) (some 4) (some 3)
      (Equiv.swap (some 1) (some 2) * Equiv.swap (some 2) (some 3)) where
  hab := by decide
  hac := by decide
  haz := by decide
  hbc := by decide
  hbz := by decide
  hcz := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  cycles := by unfold s088CycleCover; decide
  loop := by s091_dec
  ht0 := by decide
  zt0 := by s091_dec
  pins := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 111 for class `8255215`. -/
theorem S111_hyp_8255215 :
    S111Hyp (s017codeFrame 5 8255215) (some 1) (some 2) (some 3) (some 4) (some 3)
      (Equiv.swap (some 1) (some 2) * Equiv.swap (some 2) (some 3)) where
  hab := by decide
  hac := by decide
  haz := by decide
  hbc := by decide
  hbz := by decide
  hcz := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  cycles := by unfold s088CycleCover; decide
  loop := by s091_dec
  ht0 := by decide
  zt0 := by s091_dec
  pins := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 111 for class `8257011`. -/
theorem S111_hyp_8257011 :
    S111Hyp (s017codeFrame 5 8257011) (some 0) (some 2) (some 3) (some 4) (some 3)
      (Equiv.swap (some 0) (some 2) * Equiv.swap (some 2) (some 3)) where
  hab := by decide
  hac := by decide
  haz := by decide
  hbc := by decide
  hbz := by decide
  hcz := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  cycles := by unfold s088CycleCover; decide
  loop := by s091_dec
  ht0 := by decide
  zt0 := by s091_dec
  pins := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 1} (s091α1 (some 1) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 111 for class `8371927`. -/
theorem S111_hyp_8371927 :
    S111Hyp (s017codeFrame 5 8371927) (some 0) (some 1) (some 3) (some 4) (some 3)
      (Equiv.swap (some 0) (some 1) * Equiv.swap (some 1) (some 3)) where
  hab := by decide
  hac := by decide
  haz := by decide
  hbc := by decide
  hbz := by decide
  hcz := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  cycles := by unfold s088CycleCover; decide
  loop := by s091_dec
  ht0 := by decide
  zt0 := by s091_dec
  pins := by s091_dec
  others := s091_others_of _ s091S1 (by s091_dec)
    (s091_crude_of _ {some 2} (s091α1 (some 2) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec))

/-- **Corollary of Theorem 111** (`cor:seed-forced-cycles`): the four classes are absent. -/
theorem S111_cor : ∀ code ∈ [8189935, 8255215, 8257011, 8371927],
    Absent (1 / 2) (s017codeFrame 5 code) ∧
      Modal.chi (s017codeFrame 5 code) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 code) ∉ MLr (Option (Fin 5)) := by
  intro code hcode
  have hA : Absent (1 / 2) (s017codeFrame 5 code) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl | rfl | rfl
    · exact s111_absent S111_hyp_8189935
    · exact s111_absent S111_hyp_8255215
    · exact s111_absent S111_hyp_8257011
    · exact s111_absent S111_hyp_8371927
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 code⟩⟩

end cor111

section cor106

/-- Every set other than `S₀` is excluded. -/
lemma s091_others_excl {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop}
    [DecidableRel RF] {p : ℝ} (S0 : Finset V)
    (hEx : ∀ S : Finset V, S ≠ univ → S ≠ S0 → s088Excluded RF S) :
    ∀ S : Finset V, S ≠ univ → S ≠ S0 →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S :=
  fun S h1 h2 => Or.inl (hEx S h1 h2)

set_option maxRecDepth 100000 in
theorem S106_hyp_16118783 :
    S106Hyp (s017codeFrame 5 16118783) (some 4) (some 3) (some 2) (some 0) (some 1) where
  dsc := by decide
  dsb := by decide
  dsl := by decide
  dsm := by decide
  dcb := by decide
  dcl := by decide
  dcm := by decide
  dbl := by decide
  dbm := by decide
  dlm := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  bl1 := by s091_dec
  bl2 := by s091_dec
  others := s091_others_excl _ (by s091_dec)

set_option maxRecDepth 100000 in
theorem S106_hyp_16241663 :
    S106Hyp (s017codeFrame 5 16241663) (some 4) (some 3) (some 2) (some 0) (some 1) where
  dsc := by decide
  dsb := by decide
  dsl := by decide
  dsm := by decide
  dcb := by decide
  dcl := by decide
  dcm := by decide
  dbl := by decide
  dbm := by decide
  dlm := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  loop := by s091_dec
  cs := by s091_dec
  cb := by s091_dec
  bl1 := by s091_dec
  bl2 := by s091_dec
  others := s091_others_excl _ (by s091_dec)

set_option maxRecDepth 100000 in
theorem S145_hyp_18841591 :
    S145Hyp (s017codeFrame 5 18841591) (some 0) (some 3) (some 4) (some 1) (some 2) where
  drq := by decide
  drb := by decide
  drl := by decide
  drm := by decide
  dqb := by decide
  dql := by decide
  dqm := by decide
  dbl := by decide
  dbm := by decide
  dlm := by decide
  notExcl := by s091_dec
  forced := by s091_dec
  rq := by s091_dec
  qr := by s091_dec
  qb := by s091_dec
  bl1 := by s091_dec
  bl2 := by s091_dec
  others := s091_others_excl _ (by s091_dec)

/-- **Corollary of Theorem 106** (`cor:two-leaves-tie`). -/
theorem S106_cor : ∀ code ∈ [16118783, 16241663],
    Absent (1 / 2) (s017codeFrame 5 code) ∧
      Modal.chi (s017codeFrame 5 code) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 code) ∉ MLr (Option (Fin 5)) := by
  intro code hcode
  have hA : Absent (1 / 2) (s017codeFrame 5 code) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl
    · exact S106 S106_hyp_16118783
    · exact S106 S106_hyp_16241663
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 code⟩⟩

/-- **Corollary of Theorem 145** (`cor:pair-two-leaves-tie`). -/
theorem S145_cor :
    Absent (1 / 2) (s017codeFrame 5 18841591) ∧
      Modal.chi (s017codeFrame 5 18841591) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 18841591) ∉ MLr (Option (Fin 5)) := by
  have hA := S145 S145_hyp_18841591
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 _⟩⟩

end cor106

end Modal.Random
