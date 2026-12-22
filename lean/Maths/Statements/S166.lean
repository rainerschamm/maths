import Maths.Random.S166B
import Maths.Statements.S159

/-!
# S166 = Corollary 166 (monograph chapter 8, `\stno{166}`): the oscillating frames of
Theorem 147 and of Corollary 94, with further complete points

Source: `thesis/statements/166-oscillating-frames-with-complete-points.md` and the monograph,
chapter 8. At `p = 1/2`. `ℱ^{+r}` is `s081Plus RF r` (`ℱ` with `r` further complete points,
`Maths/Statements/S081.lean`); `π_n(ℋ) = Pr(𝒢_n ↠ ℋ)` is `s071pi (1/2) ℋ n`.

## Statement (book)

Let `p = 1/2` and `r ≥ 1`.
(a) For the eight frames of Theorem 147: `π_n(ℱ^{+r}) → 0` along a set of sizes of density `1`,
and along every sequence of sizes as in Theorem 147 with constant `K ≥ 3` the lower limit is at
least `(1 - 4/K²)²`; so `liminf = 0`, `limsup = 1`.
(b) If `ℱ` satisfies (P1)–(P3) of Theorem 93, the conclusion of Theorem 93 holds for `ℱ^{+r}`
with the same `c_*` (and a `q₀` that may depend on `r`); and part 4 of Theorem 161 holds for
`ℱ^{+r}`.
(c) For the six frames of Corollary 94: `π_n(ℱ^{+r}) - π_n(ℱ) → 0`, hence the statements of
Theorem 161 about the probability hold for `ℱ^{+r}`; `ℱ^{+r}` is oscillating.

## What is verified (all for every `r`, also `r = 0`)

* **The upper side** (`s166_pi_le`, any frame with a central point, any `0 ≤ p ≤ 1`):
  `π_n(ℱ^{+r}) ≤ π_n(ℱ)` for every `n`.
* **(a)**, for every frame with `S147Hyp`: `S166a` (**with the constant of the Lean proof of
  Theorem 147**, not the book's): for `K > 0`, `0 < δ ≤ 1/10` with `3δ + e^{4-K/2} < 1` and
  every sequence of sizes for `K` (`s147Sizes`), eventually
  `π_n(ℱ^{+r}) ≥ 2 - (1 + 7δ/5)/(1 - 3δ - e^{4-K/2})²`; so the lower limit along the sequence
  is at least `2 - (1 - e^{4-K/2})^{-2}`, which tends to `1` as `K → ∞` (the book:
  `(1 - 4/K²)²`). `S166a_liminf`: `π_n(ℱ^{+r}) → 0` along a set of sizes of density `1`;
  `S166a_limsup`: `π_n(ℱ^{+r}) > 1 - ε` for infinitely many `n`, every `ε > 0`;
  `S166a_oscillating`: no limit. `S166a_classes`: all this for the eight classes of the source.
* **(b), first half**, for every frame with `S093Hyp`: `S166b`: there is `q₀ ≥ 40000`
  (depending on `r`) with `π_n(ℱ^{+r}) ≥ c_*` for all `q ≥ q₀` and all `n` in the window
  `𝒩_q` of Theorem 93, with the same `c_* = e^{-35}/(12 + 8e^{-35})` (`s093c`) as in the Lean
  proof of Theorem 93. `S166b_frequently`, `S166b_not_absent`.
* **(c), the conclusion "oscillating"**: `S166b_oscillating`: if `ℱ` has (P1)–(P3) and is
  almost absent, then `ℱ^{+r}` is almost absent, has no limit, lower limit `0`, and
  `π_n(ℱ^{+r}) ≥ c_*` infinitely often. `S166c_six`: for the six classes of Corollary 94 with
  `r` further complete points, moreover `limsup π_n(ℱ^{+r}) ≤ λ* ≤ 0.0908` (from the Lean
  version of Theorem 159 and the upper side).

## Not verified

* (b), second half (part 4 of Theorem 161 for `ℱ^{+r}`: lower limit `≥ 1 - e^{-λ(a)}` at the
  sizes `n_q`) and (c) in its full form (`π_n(ℱ^{+r}) - π_n(ℱ) → 0`, the limit along the
  sequences of part 1 of Theorem 161, `limsup = 1 - e^{-λ*} = 0.0860`, the set of limit
  points): they rest on the Poisson limit of Theorem 161, of which only Claim 1 is in Lean.
* The book's constant `(1 - 4/K²)²` in (a) (as for Theorem 147 itself).

## Proof, and how it differs from the book's

The upper side is the book's (`ℱ^{+r} ↠ ℱ`, `s081_plus_mapsOnto`). For the lower side the book
applies Lemma 163 on the event `E_{r,1}` to the partitions of Theorems 147 and 93, whose central
cluster is `Pre(v)` less a set `X` of fewer than `7L` points. Here the construction of
Lemma 163 is used (`s081_mapsOnto_plus`: the central cluster is cut by the blocks, the residue
classes mod `r + 1`), but the event `E_{r,1}` is replaced by a **block failure event for each
configuration** (`s166F147`, `s166F93`: some point has no successor in the central cluster inside
some block), which reads only arrows that the event of the configuration does not read. So it
is added to the failure event of the Lean proofs of Theorems 147 and 93, the second moments are
used unchanged, and in (b) the same `c_*` results. Two reasons: the Lean proof of Theorem 147
has no upper bound for the pool `B_ω` (the book's `G_ω`), so `|X| < 7L` is not available; and
Paley–Zygmund in Theorem 93 is applied to the configurations that do not fail. The partition
proofs of Theorems 147 and 93 are copied to obtain the map (`s166_partition147`,
`s166_partition93`, `Maths/Random/S166Part147.lean`, `S166Part93.lean`).

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Modal Filter Real Topology

/-- **Corollary 166 (a) for the eight classes of Theorem 147**: with `r` further complete
points they are almost absent (`π_n → 0` along a set of sizes of density `1`), `π_n > 1 - ε`
for infinitely many `n` and every `ε > 0`, and `π_n` has no limit. -/
theorem S166a_classes (r : ℕ) :
    ∀ code ∈ [3398903, 3407095, 3661047, 3669239, 7978223, 7994607, 8240507, 8369661],
      s071AlmostAbsent (1 / 2) (s081Plus (s017codeFrame 5 code) r) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n) ∧
      s071Oscillating (1 / 2) (s081Plus (s017codeFrame 5 code) r) := by
  intro code hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := S147_classes_hyp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨S166a_liminf h1 r, S166a_limsup h1 r, S166a_oscillating h1 r⟩
  · exact ⟨S166a_liminf h2 r, S166a_limsup h2 r, S166a_oscillating h2 r⟩
  · exact ⟨S166a_liminf h3 r, S166a_limsup h3 r, S166a_oscillating h3 r⟩
  · exact ⟨S166a_liminf h4 r, S166a_limsup h4 r, S166a_oscillating h4 r⟩
  · exact ⟨S166a_liminf h5 r, S166a_limsup h5 r, S166a_oscillating h5 r⟩
  · exact ⟨S166a_liminf h6 r, S166a_limsup h6 r, S166a_oscillating h6 r⟩
  · exact ⟨S166a_liminf h7 r, S166a_limsup h7 r, S166a_oscillating h7 r⟩
  · exact ⟨S166a_liminf h8 r, S166a_limsup h8 r, S166a_oscillating h8 r⟩

/-- **Corollary 166 for the six classes of Corollary 94**: with `r` further complete points
they are almost absent and oscillating, with lower limit `0` and
`c_* ≤ limsup ≤ λ* ≤ 0.0908`. -/
theorem S166c_six (r : ℕ) :
    ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
      s071AlmostAbsent (1 / 2) (s081Plus (s017codeFrame 5 code) r) ∧
      s071Oscillating (1 / 2) (s081Plus (s017codeFrame 5 code) r) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ᶠ n in atTop, s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n < ε) ∧
      (∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n ≤ s159lamStar + ε) ∧
      s159lamStar ≤ 0.0908 := by
  intro code hc
  have h92 := (S092_cor code hc).2.1
  have h159 := S159_six_part2 code hc
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n ≤ s159lamStar + ε := fun ε hε =>
    (h159 ε hε).mono fun n hn =>
      (s166_pi_le (by norm_num) (by norm_num) (s017codeFrame_central 5 code) r n).trans hn
  have key : ∀ {y r' q' t' : Option (Fin 5)},
      S093Hyp (s017codeFrame 5 code) none (some 0) y r' q' t' → _ := fun H =>
    S166b_oscillating H h92 r
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k1, k2, k3, k4⟩ := key a1; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key a2; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key a3; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key a4; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key a5; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key a6; exact ⟨k1, k2, k3, k4, hup, s159_lamStar_le⟩

end Modal.Random
