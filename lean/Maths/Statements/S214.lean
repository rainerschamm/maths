import Maths.Random.S214Lim
import Maths.Statements.S213
import Maths.Statements.S203
import Maths.Statements.S171.Main

/-!
# S214 (monograph chapter 12, `thm:frame-for-T2`): a frame with 16 points that realises `T₂` and
oscillates between probability 0 and 1

Source: `thesis/statements/214-an-oscillating-frame-for-the-critical-type.md` and the monograph,
chapter 12. `p = 1/2`.

`ℱ₂` is `R2` on the type `P2` (`Maths/Random/S214Frame.lean`; the book's points `w`, `j`, `q_a`,
`u_a`, `z_a^m` and arrows), and `R16` the same frame on `Fin 16`. `π_n = Pr(𝒢_n ↠ ℱ₂)` is
`s071pi (1/2) R2 n`. `T₂`, `φ_{T₂}` are those of S209; `n*_s` is `nstar` of S213; `Λ` is
`s203Lam` of S203.

## Statements

* **(a)** `S214a`: `w` has the type `T₂` under the valuation true at `w, j, u₁, u₀`
  (`tp3_w`, by evaluating the types); `S214_central`: `z₁^∅` is central.
* **(b)** `S214b`: `π_{n*_s} → 1`.
* **(c)** `S214c`: `π_n → 0` along the sizes outside `s071Exc` (density `0`), so `ℱ₂` is almost
  absent (`S214c_almostAbsent`). Proof as in the book: an `ℱ₂`-partition pulls back the valuation
  of (a), so the random frame realises `T₂` (`realises_of_mapsOnto`), and Theorem 209 (`S209c`).
* **Oscillation** (`S214_oscillating`, `S214_not_absent`, `S214_not_present`): `π_n` has no limit;
  `ℱ₂` is neither absent nor present (lower limit `0` along a set of density `1`, upper limit `1`
  along `n*_s`).
* **(d)** `S214d`: `φ_{T₂} ∉ Λ` (`ℱ₂` on `Fin 16` has a central point, is not absent and refutes
  `φ_{T₂}`); with S213, `φ_{T₂} ∉ ML^as` as well (`S214d_MLas`).

## Proof of (b), and how it differs from the book's

The pairs `τ = (D, r)` and the second moment of Theorem 213 (`s213_fixed`, `ratio_at`), with the
book's good event `H_τ` (`Hev`) instead of `G_τ`. **Lemma 2** (`lemma2`): on `E_τ ∩ H_τ` the book's
clusters are an `ℱ₂`-partition (Lemma 38, `s038_pmorphism_iff`, with the forth and back conditions
checked cluster by cluster). `P(¬H_τ | E_τ) → 0` (`pr_bad214`, `eps214_at`):

* the sizes of the four small blocks: each between `(s+L)/2` and `3s/4` (Chebyshev at deviation
  `δs/8`; the book: each between `0.4s` and `0.6s`, and two together at least `s + 2 log s`, by
  Chernoff). Two blocks together have at least `s + L` points, as in the book.
* `|R_a| ≥ n/8` for the points with `c = 1`, `a(v) = a` (Chebyshev), and then each of the ten
  big blocks has at least `s²/32` points with `c = 1` (Chebyshev for the patterns of arrows into
  the small blocks, conditionally on the blocks; the book: `N = n 2^{-0.6s}/20`).
* (h1), (h3) by conditioning on the arrows examined so far, as in the book; (h2) by a two-stage
  conditioning (`pr_condition2`): first on the arrows into `S` and from `r` (which fix the points
  with `c = 0`), then also on all arrows into those points (which fix the small blocks and the
  big blocks with `c = 1`); the arrows from `D` and from outside `S` into the points with `c = 1`
  are then fresh — the book's "fair coins given the sets and the values `c`".

Only the limit is verified, not the rate `1 - O(s^{-1/4})` (Chebyshev gives `O(1/log s)`).

## Not formalised

(c) along `n_k = ⌈2.8k2^k⌉` (Theorem 209's estimate (c) is not in Lean; the density-zero version
is); the comparison with Theorems 208 and 212 in (d); the remarks (partition refinement, no smaller
image realising `T₂`, the seven-point class, the rate).
-/

namespace Modal.S214

open Modal.Random Modal.S236 Modal.S209 Modal.S213 Filter Topology

/-- **S214(a)**. -/
theorem S214a : tp3 R2 V2 P2.w = typeT2 := tp3_w

theorem S214_central : IsCentral R2 (P2.z true none) := F2_central

lemma s214_pi_eq (n : ℕ) : s071pi (1 / 2) R2 n =
    1 - pr (1 / 2) (fun x : Modal.S207.St n => ¬ MapsOnto (Modal.S207.Rx x) R2) := by
  have h := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => MapsOnto (rel E) R2)
  have e : prob (1 / 2) (fun E : Config n => ¬ MapsOnto (rel E) R2) =
      pr (1 / 2) (fun x : Modal.S207.St n => ¬ MapsOnto (Modal.S207.Rx x) R2) := by
    rw [prob_eq_pr]; rfl
  unfold s071pi
  linarith

/-- **S214(b)**: `π_{n*_s} → 1`. -/
theorem S214b : Tendsto (fun s => s071pi (1 / 2) R2 (nstar s)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s214_tendsto
  simp only [sub_zero] at h
  exact h.congr fun s => (s214_pi_eq (nstar s)).symm

/-- `π_n ≤ P(𝒢_n realises T₂)`. -/
lemma pi_le_realises (n : ℕ) :
    s071pi (1 / 2) R2 n ≤ prob (1 / 2) (fun E : Config n => RealisesT2 E) :=
  prob_mono (by norm_num) (by norm_num) fun E h => realises_of_mapsOnto h

/-- **S214(c)**: `π_n → 0` outside the density-zero set `s071Exc`. -/
theorem S214c : DensityZero s071Exc ∧
    Tendsto (s071pi (1 / 2) R2) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) :=
  ⟨s071_Exc_density, squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    pi_le_realises S209c.2⟩

theorem S214c_almostAbsent : s071AlmostAbsent (1 / 2) R2 := by
  refine ⟨s071Excᶜ, ?_, S214c.2⟩
  unfold DensityOne
  rw [compl_compl]
  exact s071_Exc_density

/-- **Oscillation**: `π_n` has no limit. -/
theorem S214_oscillating : s071Oscillating (1 / 2) R2 := by
  rintro ⟨l, hl⟩
  have h1 := hl.comp nstar_tendsto
  have hl1 : l = 1 := tendsto_nhds_unique h1 S214b
  have := s071_neBot_of_density s071_Exc_density
  have h0 := hl.mono_left (inf_le_left : atTop ⊓ 𝓟 s071Excᶜ ≤ atTop)
  have hl0 : l = 0 := tendsto_nhds_unique h0 S214c.2
  rw [hl0] at hl1
  norm_num at hl1

theorem S214_not_absent : ¬ Absent (1 / 2) R2 := fun h =>
  S214_oscillating ⟨0, h⟩

theorem S214_not_present : ¬ Present (1 / 2) R2 := fun h =>
  S214_oscillating ⟨1, h⟩

/-- `ℱ₂` on `Fin 16` is not absent. -/
theorem R16_not_absent : ¬ Absent (1 / 2) R16 := by
  intro h
  refine S214_not_absent ?_
  refine h.congr fun n => ?_
  congr 1
  funext E
  exact propext (mapsOnto_iff (rel E))

/-- **S214(d)**: `φ_{T₂} ∉ Λ`. -/
theorem S214d : phiT2 ∉ s203Lam (1 / 2) ℕ := fun h =>
  R16_not_valid (h 16 R16 ⟨_, R16_central⟩ R16_not_absent)

/-- **S214(d)**, with S213: `φ_{T₂}` is outside both `ML^as` and `Λ`. -/
theorem S214d_MLas : phiT2 ∉ MLas (1 / 2) ℕ ∧ phiT2 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S213_notMem_MLas, S214d⟩

end Modal.S214
