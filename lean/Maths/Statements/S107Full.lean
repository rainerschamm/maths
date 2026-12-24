import Maths.Random.S107SMAsym
import Maths.Statements.S107

/-!
# S107 = Theorem 107 (an anchor with a seed and a source), monograph Theorem A.37: verified

Source: `thesis/statements/107-anchor-seed-source.md`, monograph appendix A1 (`\stno{107}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c, z` with
(I1)–(I3) of Theorem 64 (`h` a host for `y`; among `h, s, c` the only absent arrows `c → s` and
the loop at `s`; `y → s`, `y → c`) and (I4) (`z` has arrows to every point, `s ↛ z`, every point
other than `s` and `y` has an arrow to `z`; `y → z` free). Then `ℱ` is present. Corollary: the
eleven six-point classes 8370173, 4193527, 8370109, 3931383, 3931639, 8369917, 8369839,
8371901, 4062455, 3800311, 3800567 are present.

## What is verified

* `S107_count : S107Count`: the second moment of the book, `P(W = 0) → 0` for its extended
  configurations `(v, S, C, Q)` with `H⁺` = (h1)–(h8) and its sizes, for every value of the
  free arrows; with the pattern engine `Modal.PatSM` (`psm_ratio_half`, `psm_W0_tendsto`),
  whose outside requirement is an arbitrary pattern of arrows between an outside point and the
  support (this is what the last part of (h7) needs, see `Maths/Statements/S107.lean`);
* `S107_full`: every frame with (I1)–(I4) (`S107Hyp`) is present at `p = 1/2`; `S107_full_chi`;
* `S107_classes`, `S107_classes_chi`: the eleven classes of the corollary.

The parts (files `Maths/Random/S107SM*.lean`): the data and the first moment `Pr(H⁺_ω) ≥
2^{-α} ι e₀^{n-t}` (`S107SMDefs`); the far pairs `|S ∩ S'| < i₀ = ⌊7L/16⌋` (`S107SMLam`,
`2|A ∩ A'| ≤ (2|S ∩ S'| + k + 8)|U ∩ U'|`); the close pairs (`S107SMClose`); the exponent
(`S107SMExp`) and the first moment from below (`S107SMFirst`); the sizes and the estimates
(`S107SMAsym`).

## Differences from the book

* The book splits the pairs into four ranges with its `Λ` (cross terms
  `x_{CS'} x_{SQ'} + x_{SC'} x_{QS'}`), a crude range II through pairs of independent sets,
  ranges III and IV. Here there are two: *far* (`|S ∩ S'| < ⌊7L/16⌋`), handled by the engine's
  bound `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{(31/32)(L+1)}` (a cruder `Λ`: every shared
  prescribed arrow is charged to a shared point, at most `|S ∩ S'| + k/2 + 4` of them per point),
  and *close* (`|S ∩ S'| ≥ ⌊7L/16⌋`), bounded by `Pr(H⁺_ω) · Cl` with `Cl ≤ 126 L⁴`.
* Close pairs with the same seed: `(v, S)` determines `C` and `Q` (`s107sm_uniq`); a second
  anchor `v' ∉ U` is paid for by the `c` arrows `C' → v'` (a factor `2^{-c}/ι`, here
  `C' = C` is determined by `S`) instead of the book's `S → v'`. Close pairs with `S' ≠ S`: the
  seed `S'` is independent; each point of `S' \ S` pays `2^{-|S ∩ S'|}` inside `U`, and
  `2^{-(2|S ∩ S'| + |S' \ S|)} / e₀` outside (`s107ψ`), summed as `∑_m ρ_m^m`.
* The first moment from below: `E_low ≥ e^{L/10}` (the book: `E[W] ≥ c₂ L^{-4} e^{0.19 L}`),
  with the book's exponent `3 + 3 ln x - (2 + δ) ln 2 - (1 + 2^{-(1+δ)}) x ≥ 0.19` on
  `[√2, 2√2]` (`s107_phi`; by concavity of `log`, from the values at the end points) and a pool
  term `C(n,e) 2^{-ke} 2^{-δe} (1 - 2^{-e})^n (1 - 2^{-(k+1+δ)})^n` in place of the book's
  Poisson factor `(dU)^e e^{-dU}/e!`.
* Constants are cruder throughout; "eventually" means `L ≥ 10⁶` and `L⁷ 2^{-L/4} ≤ 10⁻⁶`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.PatSM

/-- No good extended configuration means `W = 0`. -/
lemma s107_W0_imp (b₁ b₂ ℓ η : Bool) {n k c e : ℕ} (x : Fin n × Fin n → Bool)
    (h : s107W0 b₁ b₂ ℓ true η k c e x) : psmW (s107smD n b₁ b₂ ℓ η k c e) x = 0 := by
  classical
  unfold psmW
  refine sum_eq_zero fun ω hω => ?_
  have hω' : ω ∈ s062Cfg n (s107smS k c e) := hω
  obtain ⟨h0, h1, h2, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω'
  have hng : ¬ (s107smD n b₁ b₂ ℓ η k c e).Good ω x := by
    intro hg
    have hg' : s107smGood b₁ b₂ ℓ η ω x := hg
    refine h ⟨v, ω 0, ω 1, ω 2, ?_, hg' v (by rw [hv]; exact mem_singleton_self v)⟩
    have hv3 : v ∈ ω 3 := by rw [hv]; exact mem_singleton_self v
    refine ⟨h0, h1, h2, ?_, ?_, ?_, d01, d02, d12⟩
    · exact fun hm => disjoint_left.1 d03 hm hv3
    · exact fun hm => disjoint_left.1 d13 hm hv3
    · exact fun hm => disjoint_left.1 d23 hm hv3
  simp [Modal.S045.ind, hng]

/-- **The second moment of Theorem 107** (the book's claim `P(W = 0) → 0`). -/
theorem S107_count : S107Count := by
  classical
  intro b₁ b₂ ℓ η
  set D : (n : ℕ) → PatData n 4 4 := fun n =>
    s107smD n b₁ b₂ ℓ η (s107k n) (s107c n) (s107e n) with hD
  set far : (n : ℕ) → (Fin 4 → Finset (Fin n)) → (Fin 4 → Finset (Fin n)) → Prop :=
    fun n ω ω' => (ω 0 ∩ ω' 0).card < s107i₀ n with hfar
  have hfacts := s107_facts
  obtain ⟨G, hG1, hpos, hG⟩ := psm_ratio_half D
    (fun n => s107smα η (s107k n) (s107c n) (s107e n))
    (fun n => s107smι (s107k n) (s107c n) (s107e n))
    (fun n => s107Cl η n (s107k n) (s107c n) (s107e n) (s107i₀ n)) far (K := 8)
    (by norm_num)
    (by filter_upwards [hfacts] with n hf
        exact s107sm_valid b₁ b₂ ℓ η hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1)
    (by filter_upwards [s107sm_e0_ge η] with n h
        have he : (D n).e0 = s107smE0 η (s107k n) (s107c n) (s107e n) := rfl
        rw [he]; push_cast; linarith)
    (by filter_upwards with n ω hω
        exact s107sm_card_A hω)
    (by filter_upwards [s107sm_ι_half] with n h
        linarith)
    s107sm_ι_tendsto
    (by filter_upwards with n ω hω
        exact s107sm_pr_good_ge hω)
    (by filter_upwards [hfacts] with n hf
        have hs : ((∑ a, (D n).s a : ℕ) : ℝ) = ((s107k n + s107c n + s107e n + 1 : ℕ) : ℝ) := by
          rw [hD]; exact_mod_cast s107sm_sum_s _ _ _
        rw [hs]
        linarith [hf.2.2.2.2.2.2.2.2.1])
    (s107sm_ε b₁ b₂ ℓ η)
    (by filter_upwards [s107_sizes'] with n hs ω hω ω' hω' hfar'
        obtain ⟨hn, hL, hk1, hkL, -⟩ := hs
        obtain ⟨hi, -, -⟩ := s107_i₀_facts hn (by linarith) hkL
        exact s107sm_far η hω hω' hfar' hi)
    (s107sm_Cl_nonneg η)
    (by filter_upwards [hfacts, s107sm_ι_half] with n hf hι ω hω
        have hfilt : (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω') =
            (s062Cfg n (s107smS (s107k n) (s107c n) (s107e n))).filter
              (fun ω' => s107i₀ n ≤ (ω 0 ∩ ω' 0).card) := by
          refine filter_congr fun ω' _ => ?_
          simp [hfar]
        rw [hfilt]
        exact s107sm_close hω (by linarith) hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 (s107i₀ n))
    (by filter_upwards [s107sm_Elow_ge b₁ b₂ ℓ η] with n h
        exact lt_of_lt_of_le (Real.exp_pos _) h)
    (s107sm_ClE b₁ b₂ ℓ η)
  have hW := psm_W0_tendsto (D := D) hG1 hpos hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards with n
  exact pr_mono (by norm_num) (by norm_num) fun x hx => s107_W0_imp b₁ b₂ ℓ η x hx

/-- **Theorem 107**: under (I1)–(I4), the frame is present at `p = 1/2`. -/
theorem S107_full {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S107Hyp RF x y h s c z) : Modal.Present (1 / 2) RF :=
  S107_of S107_count H

/-- The characteristic formula of a coded frame with (I1)–(I4) is not in `ML^as(1/2)`. -/
theorem S107_full_chi {code : ℕ} {y h s c z : Option (Fin 5)}
    (H : S107Hyp (s017codeFrame 5 code) none y h s c z) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S107_chi_of S107_count H

/-- **The eleven classes of the corollary are present.** -/
theorem S107_classes :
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
    Modal.Present (1 / 2) (s017codeFrame 5 3800567) :=
  S107_classes_of S107_count

/-- **Their characteristic formulae are not in `ML^as(1/2)`.** -/
theorem S107_classes_chi :
    Modal.chi (s017codeFrame 5 8370173) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4193527) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8370109) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3931383) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3931639) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8369917) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8369839) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8371901) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4062455) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3800311) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3800567) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := S107_hyp_classes
  exact ⟨S107_full_chi h1, S107_full_chi h2, S107_full_chi h3, S107_full_chi h4,
    S107_full_chi h5, S107_full_chi h6, S107_full_chi h7, S107_full_chi h8, S107_full_chi h9,
    S107_full_chi h10, S107_full_chi h11⟩

end Modal.Random
