import Maths.Statements.S008
import Maths.Random.S039Asym
import Maths.Random.S039T57Asym

/-!
# S39 = monograph Theorem 7.4 (`thm:in-seeds`), S40 = Lemma 7.5 (`lem:in-seeds-construction`)

Statement files `thesis/statements/039-*.md`, `040-*.md`; chapter
`thesis/monograph/chapters/07-presence-by-construction.tex`.

**Theorem 39.** Let `0 < p < 1`, `q = 1 - p`. Suppose the non-central points of a frame `ℱ` with
central point `x` are divided into seed points `s_1, …, s_a` (`a ≥ 1`), class points
`c_1, …, c_a` and bulk points with
* (H1) `c_i ↛ s_i`;
* (H2) every other arrow among the non-central points is present, except possibly the loop at a
  seed point and an arrow from a bulk point to a class point;
* (H3) at most one seed point has no loop;
* (H4) with `I` the set of `i` such that some bulk point misses `c_i`: for every non-empty
  `J ⊆ I` a bulk point misses exactly the `c_i`, `i ∈ J`;
* (H5) if the seed point without a loop is `s_i` with `i ∈ I`, then `q > 1/e`.
Then the probability that a random frame has an `ℱ`-partition tends to `1`.

## Verified

* `S039`: Theorem 39 exactly as stated (hypotheses (H1)–(H5) as in the book; (H5) as
  `1 < e q`), for every `0 < p < 1`. `S039_notI`: the case where the seed point without a loop
  has its index outside `I` (no condition on `q`).
* `S039_221`, `S039_30651`, `S039_30655`, `S039_half`: frames `221`, `30651`, `30655` (the
  frames of the case with a seed point without a loop) are present for `q > 1/e`, in particular
  at `p = 1/2`; `S039_221_hyp`, `S039_30651_hyp`, `S039_30655_hyp`: the book's roles (seed `y₄`,
  class `y₃`, bulk `y₁, y₂`; for 221 seed `y₃`, class `y₂`) satisfy (H1)–(H4) with `I = {1}`
  (`decide`).
* `S057_present` (Theorem 57, presence part of the last sentence): under (H1)–(H4) only, `ℱ` is
  present when `q > 1/e` or `Φ₁(1/(eq)) > 0`, i.e. for `q > 1/(eγ₊)` (the identification with
  `γ₊` is the one-line remark of `s200_present221`, not formalised); `S057_present_of_gt`:
  explicitly for `q > 1/(4e)` (`p < 0.908`); `S057_30651_30655`.
* All with only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## How (differences from the book's proof)

* All seed points looped: `S039_looped` (`Maths/Statements/S008.lean`), seeds fixed in advance.
* The seed point `s_{i₀}` without a loop (`Maths/Random/S039Fixed.lean`, `S039Bev.lean`,
  `S039EW.lean`, `S039Asym.lean`): **not** the book's count `I*` of independent `k₁`-sets with
  Markov's inequality for `B*`. Instead the second moment of `W''` (the number of independent
  `k`-sets of `Fin n` whose class `Z(S) \ S` has exactly `c` points, `c = ⌊n q^k⌋`), as in the
  proof of Theorem 57(a): `s059_present_of_W''_core` and `s200_second_moment`. For a seed `S` and
  its class `A`, the other seeds are placed in `(S ∪ A)ᶜ` (so they depend on `S` and `A`); the
  construction of Lemma 40 is then run conditionally on `S` independent with class exactly `A`,
  with an explicit failure bound (`s039_fixed`), and `lo = hi = c` as the window of that class
  (`s039_pr_not_Bev_le`, the stage B bound with general windows). This removes the three gaps
  reported earlier: the second moment over subsets of the complement of the other seeds (no
  longer needed: `S` ranges over all of `Fin n`), the Chebyshev window for `C₁` (the class is
  conditioned to its exact size), and the case `1 ∉ I` (`α = 2`, a class of about `2L` points;
  `s039_log_EW_ge` allows `c ≤ K L`).
* Sizes: `α = (q + 1/e)/2` if `i₀ ∈ I` (then `α > 1/e` and `α/q = θ₁ < 1` by (H5)), `α = 2` if
  `i₀ ∉ I`; `α L < U = n q^k ≤ α L/q`, `c = ⌊U⌋`; the other seeds as in the book with
  `τ = η/(4a)`, `η = 1 - θ₁` (or `1`). `E W'' ≥ exp((1 + log α)L - O(log L)) → ∞`.
* The book's (H5) is used exactly once: `α > 1/e` with `α/q < 1` needs `q > 1/e`.

## Lemma 40

Lemma 40 for given seeds is `pr_seeds_fail_le` (`Maths/Random/S008SeedsProb.lean`) for any
seeds, conditionally on the independence of the unlooped seed (with the book's window
`(3μ/4, 5μ/4)`), and `s039_fixed` for a seed conditioned on its class. Both are variants (fixed
reservoirs instead of the round-robin deal; Chebyshev instead of Chernoff); the book's explicit
`ε_n` is not verified.

## Not verified

* Theorem 57(a) in its sequence form (`ψ(n_i) ≥ δ` along a sequence of sizes) and 57(b)
  (`ψ(n_i) ≤ -δ` gives probability `→ 0`; it needs Theorem 55(b), not verified even for frame
  221), hence not the oscillation for `q < 1/(eγ₊)`.
* For Theorem 57(a) the sizes differ from the book's: the class of `s_{i₀}` has
  `c = min(⌊U⌋, ⌊L - K log_{1/q} L⌋)`, `K = 2 + 5a/(2q)`, and the other classes with index in `I`
  have about `2 log_{1/q} L` points (the book: `c ≤ L - 3a√L` and classes of about `√L`
  points); `S039T57*.lean`.
* The book's explicit `ε_n` of Lemma 40 (see above).

## Comparison with the classifier (by reading, not machine-checked)

`CentralFrames.inSeeds` / `inSeedsCheck` (Java): a class point `c` of seed `s` is chosen with
`c ↛ s`, `c → c`, `s → c`; `inSeedsCheck` requires `c_i ↛ s_i`, every other arrow among the
non-central points present except loops at seeds and arrows from bulk to class points (H1, H2),
at most one missing loop (H3), and every non-empty subset of the union of the bulk points'
missed sets occurs as a missed set (H4). It does not test (H5) (`q > 1/e` holds at `p = 1/2`).
So SEED via `inSeeds` is exactly (H1)–(H4); with (H5) automatic at `p = 1/2`, `S039` covers
every frame the rule accepts at `p = 1/2` (through the in-seed part); for the frames with an
unlooped seed whose class point is missed by a bulk point `S039` gives presence for `q > 1/e`
and `S057_present` for `q > 1/(eγ₊)`.
-/

namespace Modal.S008

open Modal Modal.Random Finset Filter Topology

variable {p : ℝ} {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} [DecidableRel RF]

/-- **S39 = Theorem 7.4 (in-seeds).** Let `ℱ` have a central point `x`, and divide its
non-central points into seed points `s_i`, class points `c_i` (`i < a`, `a ≥ 1`) and bulk points
(`x` counted as a bulk point) with (H1) `c_i ↛ s_i`; (H2) every other arrow among the
non-central points present, except possibly the loop at a seed point and an arrow from a bulk
point to a class point; (H3) at most one seed point without a loop; (H4) for every non-empty
`J ⊆ I` a non-central bulk point that misses exactly the class points `c_i`, `i ∈ J`; (H5) if
the seed point `s_i` without a loop has `i ∈ I`, then `q > 1/e`. Then `ℱ` is present. -/
theorem S039 (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (H5 : ∀ i, ¬ RF (D.seed i) (D.seed i) → i ∈ D.Iset RF → 1 < Real.exp 1 * (1 - p)) :
    Present p RF := by
  by_cases h : ∃ i₀, ¬ RF (D.seed i₀) (D.seed i₀)
  · obtain ⟨i₀, h0⟩ := h
    have : Nonempty F := ⟨x⟩
    exact s039_present_unlooped hp0 hp1 (inSeedHyp_of_book hx D hxD H1 H2 H4) ha i₀ h0
      (fun i hi => H3 i i₀ hi h0) (H5 i₀ h0)
  · push Not at h
    exact S039_looped hp0 hp1 hx D ha hxD H1 H2 h H4

/-- **S39 when one seed point has no loop and its index is not in `I`**: no condition on `q`. -/
theorem S039_notI (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (H5' : ∀ i, ¬ RF (D.seed i) (D.seed i) → i ∉ D.Iset RF) : Present p RF :=
  S039 hp0 hp1 hx D ha hxD H1 H2 H3 H4 fun i hi hI => absurd hI (H5' i hi)

/-! ## Examples: the frames with a seed point without a loop -/

/-- The roles in frame `221`: seed `y₃`, class `y₂` (bulk `y₁`). -/
def d221 : InSeedData (Option (Fin 3)) 1 where
  seed := ![some 2]
  cls := ![some 1]
  seed_inj := by decide
  cls_inj := by decide
  seed_ne_cls := by decide

/-- The roles in frames `30651`, `30655`: seed `y₄`, class `y₃` (bulk `y₁`, `y₂`). -/
def d3065x : InSeedData (Option (Fin 4)) 1 where
  seed := ![some 3]
  cls := ![some 2]
  seed_inj := by decide
  cls_inj := by decide
  seed_ne_cls := by decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Frame `221` satisfies (H1)–(H4) with `I = {1}` and its seed point without a loop. -/
theorem S039_221_hyp :
    (∀ i, ¬ s017codeFrame 3 221 (d221.cls i) (d221.seed i)) ∧
    (∀ u v, u ≠ none → v ≠ none → ¬ s017codeFrame 3 221 u v →
      (∃ i, u = d221.cls i ∧ v = d221.seed i) ∨ (∃ i, u = d221.seed i ∧ v = d221.seed i) ∨
      (d221.bulk u ∧ ∃ j, v = d221.cls j)) ∧
    (∀ i, ¬ s017codeFrame 3 221 (d221.seed i) (d221.seed i)) ∧
    d221.Iset (s017codeFrame 3 221) = {0} ∧ d221.bulk none ∧ d221.bulk (some 0) ∧
    d221.missed (s017codeFrame 3 221) (some 0) = {0} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Frame `30655` (absent `y₂ → y₃`, `y₃ → y₄`, loop at `y₄`) satisfies (H1)–(H4) with
`I = {1}`. -/
theorem S039_30655_hyp :
    (∀ i, ¬ s017codeFrame 4 30655 (d3065x.cls i) (d3065x.seed i)) ∧
    (∀ u v, u ≠ none → v ≠ none → ¬ s017codeFrame 4 30655 u v →
      (∃ i, u = d3065x.cls i ∧ v = d3065x.seed i) ∨
      (∃ i, u = d3065x.seed i ∧ v = d3065x.seed i) ∨ (d3065x.bulk u ∧ ∃ j, v = d3065x.cls j)) ∧
    (∀ i, ¬ s017codeFrame 4 30655 (d3065x.seed i) (d3065x.seed i)) ∧
    d3065x.Iset (s017codeFrame 4 30655) = {0} ∧ d3065x.bulk none ∧ d3065x.bulk (some 1) ∧
    d3065x.missed (s017codeFrame 4 30655) (some 1) = {0} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Frame `30651` (also absent `y₁ → y₃`) satisfies (H1)–(H4) with `I = {1}`. -/
theorem S039_30651_hyp :
    (∀ i, ¬ s017codeFrame 4 30651 (d3065x.cls i) (d3065x.seed i)) ∧
    (∀ u v, u ≠ none → v ≠ none → ¬ s017codeFrame 4 30651 u v →
      (∃ i, u = d3065x.cls i ∧ v = d3065x.seed i) ∨
      (∃ i, u = d3065x.seed i ∧ v = d3065x.seed i) ∨ (d3065x.bulk u ∧ ∃ j, v = d3065x.cls j)) ∧
    (∀ i, ¬ s017codeFrame 4 30651 (d3065x.seed i) (d3065x.seed i)) ∧
    d3065x.Iset (s017codeFrame 4 30651) = {0} ∧ d3065x.bulk none ∧ d3065x.bulk (some 1) ∧
    d3065x.missed (s017codeFrame 4 30651) (some 1) = {0} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- (H4) when `I = {0}` and a bulk point `b ≠ x` misses exactly `{0}`. -/
lemma s039_H4_single {a : ℕ} {x : F} {D : InSeedData F a} {i : Fin a} (hI : D.Iset RF = {i})
    {b : F} (hb : D.bulk b) (hbx : b ≠ x) (hm : D.missed RF b = {i}) :
    ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J := by
  intro J hJ hne
  rw [hI] at hJ
  rcases Finset.subset_singleton_iff.1 hJ with h | h
  · rw [h] at hne; exact absurd hne Finset.not_nonempty_empty
  · exact ⟨b, hb, hbx, by rw [hm, h]⟩

/-- **Frame `221` is present for `q > 1/e`** (Theorem 32, as a case of Theorem 39). -/
theorem S039_221 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Present p (s017codeFrame 3 221) := by
  obtain ⟨H1, H2, H3, HI, hx, hb, hm⟩ := S039_221_hyp
  exact S039 hp0 hp1 (s017codeFrame_central 3 221) d221 (by norm_num) hx H1 H2
    (fun i j _ _ => Subsingleton.elim i j) (s039_H4_single HI hb (by decide) hm)
    (fun _ _ _ => hq)

/-- **Frame `30655` is present for `q > 1/e`.** -/
theorem S039_30655 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Present p (s017codeFrame 4 30655) := by
  obtain ⟨H1, H2, H3, HI, hx, hb, hm⟩ := S039_30655_hyp
  exact S039 hp0 hp1 (s017codeFrame_central 4 30655) d3065x (by norm_num) hx H1 H2
    (fun i j _ _ => Subsingleton.elim i j) (s039_H4_single HI hb (by decide) hm)
    (fun _ _ _ => hq)

/-- **Frame `30651` is present for `q > 1/e`.** -/
theorem S039_30651 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Present p (s017codeFrame 4 30651) := by
  obtain ⟨H1, H2, H3, HI, hx, hb, hm⟩ := S039_30651_hyp
  exact S039 hp0 hp1 (s017codeFrame_central 4 30651) d3065x (by norm_num) hx H1 H2
    (fun i j _ _ => Subsingleton.elim i j) (s039_H4_single HI hb (by decide) hm)
    (fun _ _ _ => hq)

/-- At `p = 1/2` the three frames are present. -/
theorem S039_half : Present (1 / 2) (s017codeFrame 3 221) ∧ Present (1 / 2) (s017codeFrame 4 30651)
    ∧ Present (1 / 2) (s017codeFrame 4 30655) := by
  have hq : 1 < Real.exp 1 * (1 - 1 / 2) := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  exact ⟨S039_221 (by norm_num) (by norm_num) hq, S039_30651 (by norm_num) (by norm_num) hq,
    S039_30655 (by norm_num) (by norm_num) hq⟩

/-! ## Theorem 57(a): presence for `q > 1/(eγ₊)` -/

/-- `Φ₁(x) > 0` for `1 ≤ x < 4` (as `s200_Φ_pos`, which is in a heavier module). -/
lemma s039_Φ_pos {x : ℝ} (h1 : 1 ≤ x) (h4 : x < 4) : 0 < s200Φ x := by
  unfold s200Φ
  have hx0 : 0 < x := by linarith
  by_cases he : Real.exp 1 ≤ x
  · have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  · push Not at he
    have he3 := Real.exp_one_lt_d9
    have hl := Real.one_sub_inv_le_log_of_pos hx0
    have : 0 < 4 - 2 * x⁻¹ - x := by
      have e : 4 - 2 * x⁻¹ - x = (4 * x - 2 - x ^ 2) / x := by field_simp
      rw [e]
      exact div_pos (by nlinarith) hx0
    linarith

/-- **S57 = Theorem 7.6, presence part.** Under (H1)–(H4) of Theorem 39 (no condition (H5)),
`ℱ` is present when `q > 1/e` or `Φ₁(1/(eq)) > 0` (`Φ₁(γ) = 2 + 2 log γ - γ`); for `q ≤ 1/e`
the latter says `1/(eq) < γ₊`, the larger root of `Φ₁`, i.e. `q > 1/(eγ₊) = 0.068677…`
(the identification with `γ₊` is the remark of `s200_present221`, not formalised). -/
theorem S057_present (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (hq : 1 < Real.exp 1 * (1 - p) ∨ 0 < s200Φ (1 / (Real.exp 1 * (1 - p)))) :
    Present p RF := by
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact S039 hp0 hp1 hx D ha hxD H1 H2 H3 H4 fun _ _ _ => h
  · have hΦ := hq.resolve_left h
    have hq0 : 0 < 1 - p := by linarith
    have hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)) := by
      push Not at h
      rw [le_div_iff₀ (by positivity)]; linarith
    by_cases hu : ∃ i₀, ¬ RF (D.seed i₀) (D.seed i₀) ∧ i₀ ∈ D.Iset RF
    · obtain ⟨i₀, h0, hI⟩ := hu
      have : Nonempty F := ⟨x⟩
      exact s039_present_57 hp0 hp1 (inSeedHyp_of_book hx D hxD H1 H2 H4) ha i₀ h0
        (fun i hi => H3 i i₀ hi h0) hI hx1 hΦ
    · push Not at hu
      exact S039 hp0 hp1 hx D ha hxD H1 H2 H3 H4 fun i hi hI => absurd hI (hu i hi)

/-- **S57, explicit part of the range**: under (H1)–(H4), `ℱ` is present for `q > 1/(4e)`
(`p < 1 - 1/(4e) ≈ 0.908`). -/
theorem S057_present_of_gt (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (hq : 1 / (4 * Real.exp 1) < 1 - p) : Present p RF := by
  refine S057_present hp0 hp1 hx D ha hxD H1 H2 H3 H4 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · right
    push Not at h
    have hq0 : 0 < 1 - p := by linarith
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    refine s039_Φ_pos ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hq
      linarith

/-- **Frames `30651` and `30655` are present for `q > 1/(4e)`** (the frames of Theorem 57). -/
theorem S057_30651_30655 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 / (4 * Real.exp 1) < 1 - p) :
    Present p (s017codeFrame 4 30651) ∧ Present p (s017codeFrame 4 30655) := by
  obtain ⟨H1, H2, H3, HI, hx, hb, hm⟩ := S039_30651_hyp
  obtain ⟨H1', H2', H3', HI', hx', hb', hm'⟩ := S039_30655_hyp
  exact ⟨S057_present_of_gt hp0 hp1 (s017codeFrame_central 4 30651) d3065x (by norm_num) hx H1
      H2 (fun i j _ _ => Subsingleton.elim i j) (s039_H4_single HI hb (by decide) hm) hq,
    S057_present_of_gt hp0 hp1 (s017codeFrame_central 4 30655) d3065x (by norm_num) hx' H1'
      H2' (fun i j _ _ => Subsingleton.elim i j) (s039_H4_single HI' hb' (by decide) hm') hq⟩

end Modal.S008
