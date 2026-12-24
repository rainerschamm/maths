import Maths.Random.S139SMClose
import Maths.Statements.S107Full
import Maths.Statements.S139

/-!
# S139 = Theorem 139 (an anchor with a seed and a source that need not send an arrow to the
anchor), monograph Theorem A.40: verified

Source: `thesis/statements/139-anchor-seed-source-without-arrow-to-anchor.md`, monograph
appendix A1 (`\stno{139}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c, z` with
(I1)–(I3) of Theorem 64 and (I4\*): `z` has arrows to every point except possibly `y`; `s ↛ z`;
every point other than `s` and `y` has an arrow to `z`. Then `ℱ` is present (`z → y`, `y → z`,
the loop at `y`, `s → y`, `c → y` free). Corollary: the fourteen six-point classes 4054519,
8248827, 3792119, 3792375, 3923191, 3923447, 4054263, 4062587, 7845551, 7847613, 8248699,
8252795, 8252923, 8256891 are present.

## What is verified

* `S139_count : S139Count`: the book's `P(W = 0) → 0` with (h7\*), for every value of the five
  free arrows, including `ζ = [z → y] = false`, with the pattern engine (`psm_ratio_half`,
  `psm_W0_tendsto`) and the data `s139smD` (`Maths/Random/S139SMDefs.lean`,
  `S139SMClose.lean`);
* `S139_full`: every frame with (I1)–(I3), (I4\*) (`S139Hyp`) is present at `p = 1/2`;
  `S139_full_chi`;
* `S139_classes`, `S139_classes_chi`: the fourteen classes of the corollary.

## How it follows the book

The book: "only the state prescribed for `Q × {v}` differs"; the set `F⁺_ω` of prescribed
arrows, the failure probability `d 2^{-k}` of the last part of (h7\*), and the fact that `Q` is
determined by `(v, S)` are as in Theorem 107. So is the Lean proof: the data `s139smD` have the
arrow sets, the sizes, the shadow requirements and `e₀` of `s107smD` (`ζ` enters only the values
`s139smVal`, `s139smPat`), so `|A|` (`s107sm_card_A`), the far pairs (`s107sm_far`), `ε`, `ι`,
`e₀`, the first moment from below and `Cl / E_low → 0` (`s107sm_Elow_ge`, `s107sm_ClE`, which
depend on the data only through `s` and `e₀`) are reused unchanged; the validity, the exact
first moment `Pr(H⁺_ω) ≥ 2^{-α} ι e₀^{n-t}` and the close pairs (`Cl ≤ 126 L⁴`) are reproved
with `ζ` (`s139sm_valid`, `s139sm_pr_good_ge`, `s139sm_close`). The margins are therefore those
of Theorem 107 (exponent `≥ 0.19` on `[√2, 2√2]`, `E_low ≥ e^{L/10}`), with the same
differences from the book as there (see `Maths/Statements/S107Full.lean`).

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.PatSM

/-- The first moment from below depends on the data only through the sizes and `e₀`. -/
lemma s139sm_Elow_eq (n : ℕ) (b₁ b₂ ℓ ζ η : Bool) (k c e α : ℕ) (ι : ℝ) :
    psmElow (1 / 2) (s139smD n b₁ b₂ ℓ ζ η k c e) α ι =
      psmElow (1 / 2) (s107smD n b₁ b₂ ℓ η k c e) α ι := rfl

/-- No good extended configuration means `W = 0`. -/
lemma s139_W0_imp (b₁ b₂ ℓ ζ η : Bool) {n k c e : ℕ} (x : Fin n × Fin n → Bool)
    (h : s107W0 b₁ b₂ ℓ ζ η k c e x) : psmW (s139smD n b₁ b₂ ℓ ζ η k c e) x = 0 := by
  classical
  unfold psmW
  refine sum_eq_zero fun ω hω => ?_
  have hω' : ω ∈ s062Cfg n (s107smS k c e) := hω
  obtain ⟨h0, h1, h2, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω'
  have hng : ¬ (s139smD n b₁ b₂ ℓ ζ η k c e).Good ω x := by
    intro hg
    have hg' : s139smGood b₁ b₂ ℓ ζ η ω x := hg
    refine h ⟨v, ω 0, ω 1, ω 2, ?_, hg' v (by rw [hv]; exact mem_singleton_self v)⟩
    have hv3 : v ∈ ω 3 := by rw [hv]; exact mem_singleton_self v
    refine ⟨h0, h1, h2, ?_, ?_, ?_, d01, d02, d12⟩
    · exact fun hm => disjoint_left.1 d03 hm hv3
    · exact fun hm => disjoint_left.1 d13 hm hv3
    · exact fun hm => disjoint_left.1 d23 hm hv3
  simp [Modal.S045.ind, hng]

/-- **The second moment of Theorem 139** (the book's claim `P(W = 0) → 0`, for every value of
the free arrows, `z → y` included). -/
theorem S139_count : S139Count := by
  classical
  intro b₁ b₂ ℓ ζ η
  set D : (n : ℕ) → PatData n 4 4 := fun n =>
    s139smD n b₁ b₂ ℓ ζ η (s107k n) (s107c n) (s107e n) with hD
  set far : (n : ℕ) → (Fin 4 → Finset (Fin n)) → (Fin 4 → Finset (Fin n)) → Prop :=
    fun n ω ω' => (ω 0 ∩ ω' 0).card < s107i₀ n with hfar
  have hfacts := s107_facts
  obtain ⟨G, hG1, hpos, hG⟩ := psm_ratio_half D
    (fun n => s107smα η (s107k n) (s107c n) (s107e n))
    (fun n => s107smι (s107k n) (s107c n) (s107e n))
    (fun n => s107Cl η n (s107k n) (s107c n) (s107e n) (s107i₀ n)) far (K := 8)
    (by norm_num)
    (by filter_upwards [hfacts] with n hf
        exact s139sm_valid b₁ b₂ ℓ ζ η hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1)
    (by filter_upwards [s107sm_e0_ge η] with n h
        have he : (D n).e0 = s107smE0 η (s107k n) (s107c n) (s107e n) := rfl
        rw [he]; push_cast; linarith)
    (by filter_upwards with n ω hω
        exact s107sm_card_A hω)
    (by filter_upwards [s107sm_ι_half] with n h
        linarith)
    s107sm_ι_tendsto
    (by filter_upwards with n ω hω
        exact s139sm_pr_good_ge hω)
    (by filter_upwards [hfacts] with n hf
        have hs : ((∑ a, (D n).s a : ℕ) : ℝ) = ((s107k n + s107c n + s107e n + 1 : ℕ) : ℝ) := by
          rw [hD]; exact_mod_cast s107sm_sum_s _ _ _
        rw [hs]
        linarith [hf.2.2.2.2.2.2.2.2.1])
    (by filter_upwards [s107sm_ε b₁ b₂ ℓ η] with n h
        exact h)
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
        exact s139sm_close hω (by linarith) hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 (s107i₀ n))
    (by filter_upwards [s107sm_Elow_ge b₁ b₂ ℓ η] with n h
        rw [hD, s139sm_Elow_eq]
        exact lt_of_lt_of_le (Real.exp_pos _) h)
    (by simp only [hD, s139sm_Elow_eq]; exact s107sm_ClE b₁ b₂ ℓ η)
  have hW := psm_W0_tendsto (D := D) hG1 hpos hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards with n
  exact pr_mono (by norm_num) (by norm_num) fun x hx => s139_W0_imp b₁ b₂ ℓ ζ η x hx

/-- **Theorem 139**: under (I1)–(I3), (I4\*), the frame is present at `p = 1/2`. -/
theorem S139_full {X : Type*} {RF : X → X → Prop} {x y h s c z : X}
    (H : S139Hyp RF x y h s c z) : Modal.Present (1 / 2) RF :=
  S139_of S139_count H

/-- The characteristic formula of a coded frame with (I1)–(I3), (I4\*) is not in `ML^as(1/2)`. -/
theorem S139_full_chi {code : ℕ} {y h s c z : Option (Fin 5)}
    (H : S139Hyp (s017codeFrame 5 code) none y h s c z) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S139_chi_of S139_count H

/-- **The fourteen classes of the corollary are present.** -/
theorem S139_classes :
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
    Modal.Present (1 / 2) (s017codeFrame 5 8256891) :=
  S139_classes_of S139_count

/-- **Their characteristic formulae are not in `ML^as(1/2)`.** -/
theorem S139_classes_chi :
    Modal.chi (s017codeFrame 5 4054519) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8248827) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3792119) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3792375) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3923191) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3923447) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4054263) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4062587) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7845551) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7847613) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8248699) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8252795) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8252923) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8256891) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, ⟨h5, -⟩, ⟨h6, -⟩, ⟨h7, -⟩, ⟨h8, -⟩, ⟨h9, -⟩,
    ⟨h10, -⟩, ⟨h11, -⟩, ⟨h12, -⟩, ⟨h13, -⟩, ⟨h14, -⟩, -⟩ := S139_hyp_classes
  exact ⟨S139_full_chi h1, S139_full_chi h2, S139_full_chi h3, S139_full_chi h4,
    S139_full_chi h5, S139_full_chi h6, S139_full_chi h7, S139_full_chi h8, S139_full_chi h9,
    S139_full_chi h10, S139_full_chi h11, S139_full_chi h12, S139_full_chi h13,
    S139_full_chi h14⟩

end Modal.Random
