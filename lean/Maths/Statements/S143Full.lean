import Maths.Statements.S143
import Maths.Random.S143Inst

/-!
# S143 = Theorem 143 (`\stno{143}`, appendix A1): frame 215 with a complete point and a thin
anchor (complete)

**Statement (book).** Let `p = 1/2`. Let `𝓕` have the central point `x` and the non-central
points `K, S, C, P, y` with (T1) among `K, S, C, P` exactly `S ↛ S`, `C ↛ S`, `C ↛ P` absent;
(T2) `K ↛ y`, `y → K`; (T3) exactly one of the six arrows between `y` and `{S, C, P}` absent
(the cases `Sy`, `Cy`, `Py`, `yS`, `yC`, `yP`); (T4) the loop at `y` free. Then `𝓕` is present.
Corollary 143: twelve six-point classes (table of the statement file) are present.

## What is verified

* `S143`: **every frame on `Option (Fin 5)` that satisfies `s143Hyp` (the central point,
  (T1)–(T3), any labelling) is present at `p = 1/2`.** This is the theorem of the book, in all
  six cases and with either loop at `y`.
* `S143_full`, `S143_full_chi`: **the twelve classes of Corollary 143 are present**, and their
  characteristic formulae are not in `ML^as(1/2)` (from `S143` and `s143_hyp_table` of
  `Maths/Statements/S143.lean`; five of them were already proved there by Theorems 184 and 187).

## Differences from the book

The proof follows the book's construction: the clusters of frame 215 from the scheme of
Theorem 184 (`S` the seed, `C` its Z-child, `P` the D-child of `C`; the windows, `Φ_min` and the
overlap certificate of the class 16976443359 in `Maths/Random/S187CClasses.lean`, re-checked by
`decide`), a cluster `P_y` of `j = s187bJ n ≈ 2 log₂ L` points (the thin anchor), with the
host `K` as the sink of the other points (Theorem 187's partition), and the second moment over
the configurations. The book handles close pairs by orderings that make a configuration
determined by its seed set; here instead:

* every good configuration with a given seed set `S` has `P_y` inside a set `Q(S, x)` read off
  from `S` (`D(S)`, `D(C)`, `D(P)`, `Z(S)`, `Z(C)`, `Z(P)` in the six cases, with `C = Z(S) \ S`
  and `P = D(C) \ S`), of at most `t + ⌈L²⌉` points; so at most `M = ⌊K L²⌋^j + 1 = e^{o(L)}`
  configurations share a seed set, and the second moment is run with `E/M` in place of `E`
  (`s143_present_half`);
* for this, the event has an extra part, the cap (`s143Cap`): for `S` and `P` (no D-child) at
  most `⌈L²⌉` outside points receive no arrow from the cluster (Markov, a loss
  `ι₀ (1 - O(1/L))`);
* the overlap of two configurations gets an extra `4j|U ∩ U'|`, absorbed since `j² ≤ L/4`.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Not reviewed by a person.
-/

namespace Modal.Random

/-- Exactly one of six bits is `false`. -/
lemma s143_one_false (b0 b1 b2 b3 b4 b5 : Bool)
    (h : [b0, b1, b2, b3, b4, b5].countP (fun b => !b) = 1) :
    ∃ cs : Fin 6, b0 = !decide (cs = 0) ∧ b1 = !decide (cs = 1) ∧ b2 = !decide (cs = 2) ∧
      b3 = !decide (cs = 3) ∧ b4 = !decide (cs = 4) ∧ b5 = !decide (cs = 5) := by
  revert h
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- **Theorem 143** (`p = 1/2`): a frame with the central point and the non-central points
`K, S, C, P, y` satisfying (T1)–(T3) is present. -/
theorem S143 (RF : Option (Fin 5) → Option (Fin 5) → Prop) [DecidableRel RF]
    (K S C P y : Fin 5) (hyp : s143Hyp RF K S C P y) : Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨hnd, hc, h1, hKy, hyK, hcnt⟩ := hyp
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at hnd'
  obtain ⟨⟨hKS, hKC, hKP, hKy', -⟩, ⟨hSC, hSP, hSy, -⟩, ⟨hCP, hCy, -⟩, ⟨hPy, -⟩, -⟩ := hnd'
  have hSK := Ne.symm hKS; have hCK := Ne.symm hKC; have hPK := Ne.symm hKP
  have hCS := Ne.symm hSC; have hPS := Ne.symm hSP; have hPC := Ne.symm hCP
  have hyS := Ne.symm hSy; have hyC := Ne.symm hCy; have hyP := Ne.symm hPy
  have hyK' := Ne.symm hKy'
  -- the arrows among `K, S, C, P`
  have pres : ∀ a ∈ [K, S, C, P], ∀ b ∈ [K, S, C, P], (a, b) ∉ [(S, S), (C, S), (C, P)] →
      RF (some a) (some b) := fun a ha b hb hn => by
    by_contra hh; exact hn ((h1 a ha b hb).1 hh)
  have abs : ∀ a ∈ [K, S, C, P], ∀ b ∈ [K, S, C, P], (a, b) ∈ [(S, S), (C, S), (C, P)] →
      ¬ RF (some a) (some b) := fun a ha b hb hn => (h1 a ha b hb).2 hn
  -- covering
  have hcov : ∀ u, u = y ∨ u = K ∨ ∃ i, ![P, S, C] i = u := by
    have hcard : [K, S, C, P, y].toFinset.card = 5 := List.toFinset_card_of_nodup hnd
    have huniv : [K, S, C, P, y].toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard]; simp)
    intro u
    have hu : u ∈ [K, S, C, P, y].toFinset := by rw [huniv]; exact Finset.mem_univ _
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exact Or.inl rfl
  -- the host
  have hhost : ¬ RF (some K) (some y) ∧ (∀ u, u ≠ y → RF (some K) (some u)) ∧
      ∀ u, RF (some u) (some K) := by
    refine ⟨hKy, fun u hu => ?_, fun u => ?_⟩
    · rcases hcov u with rfl | rfl | ⟨i, rfl⟩
      · exact absurd rfl hu
      · exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC, hKP])
      · fin_cases i <;> exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC])
    · rcases hcov u with rfl | rfl | ⟨i, rfl⟩
      · exact hyK
      · exact pres _ (by simp) _ (by simp) (by simp [hKS, hKC, hKP])
      · fin_cases i <;> exact pres _ (by simp) _ (by simp) (by simp [hKS, hKP])
  have he : ∀ i, ![P, S, C] i ≠ y := fun i => by
    fin_cases i
    · exact hPy
    · exact hSy
    · exact hCy
  -- the case
  have hcnt' : [decide (RF (some S) (some y)), decide (RF (some C) (some y)),
      decide (RF (some P) (some y)), decide (RF (some y) (some S)),
      decide (RF (some y) (some C)), decide (RF (some y) (some P))].countP (fun b => !b) = 1 :=
    hcnt
  obtain ⟨cs, g0, g1, g2, g3, g4, g5⟩ := s143_one_false _ _ _ _ _ _ hcnt'
  have hE : ∀ a : Fin 4, s187cE y ![P, S, C] a = ![P, S, C, y] a := fun a => by
    fin_cases a <;> rfl
  -- the old arrows
  have fPP := pres P (by simp) P (by simp) (by simp [hPS, hPC])
  have fPS := pres P (by simp) S (by simp) (by simp [hPS, hPC])
  have fPC := pres P (by simp) C (by simp) (by simp [hPS, hPC])
  have fSP := pres S (by simp) P (by simp) (by simp [hSC, hPS])
  have fSC := pres S (by simp) C (by simp) (by simp [hSC, hCS])
  have fCC := pres C (by simp) C (by simp) (by simp [hCS, hCP])
  have fSS := abs S (by simp) S (by simp) (by simp)
  have fCS := abs C (by simp) S (by simp) (by simp)
  have fCP := abs C (by simp) P (by simp) (by simp)
  have hRP : ∀ a b, s187bRed RF (s187cE y ![P, S, C]) a b ↔
      S143RP cs (decide (RF (some y) (some y))) a b := by
    intro a b
    rcases a with _ | a <;> rcases b with _ | b
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp [s187bRed, S143RP, s143bP, hc]
    · simp only [s187bRed, Option.map_some, hE, S143RP]
      fin_cases cs <;> simp at g0 g1 g2 g3 g4 g5 <;> fin_cases a <;> fin_cases b <;>
        simp [s143bP, s143Arr, g0, g1, g2, g3, g4, g5, fPP, fPS, fPC, fSP, fSC, fCC, fSS, fCS,
          fCP]
  exact s143_present_of RF y K ![P, S, C] cs _ hRP hc hcov hhost he

/-- **Corollary 143**: the twelve classes are present at `p = 1/2`. -/
theorem S143_full :
    Modal.Present (1 / 2) (s017codeFrame 5 8370167) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8108023) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16056315) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16052207) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119805) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119741) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121341) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8109791) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121597) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8187887) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121725) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8371934) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := s143_hyp_table
  exact ⟨S143 _ _ _ _ _ _ h1, S143 _ _ _ _ _ _ h2, S143 _ _ _ _ _ _ h3, S143 _ _ _ _ _ _ h4,
    S143 _ _ _ _ _ _ h5, S143 _ _ _ _ _ _ h6, S143 _ _ _ _ _ _ h7, S143 _ _ _ _ _ _ h8,
    S143 _ _ _ _ _ _ h9, S143 _ _ _ _ _ _ h10, S143 _ _ _ _ _ _ h11, S143 _ _ _ _ _ _ h12⟩

/-- Their characteristic formulae are not in `ML^as(1/2)`. -/
theorem S143_full_chi :
    Modal.chi (s017codeFrame 5 8370167) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8108023) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16056315) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16052207) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119805) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119741) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121341) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8109791) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121597) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8187887) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121725) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8371934) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := S143_full
  exact ⟨s112_chi_notMem h1, s112_chi_notMem h2, s112_chi_notMem h3, s112_chi_notMem h4,
    s112_chi_notMem h5, s112_chi_notMem h6, s112_chi_notMem h7, s112_chi_notMem h8,
    s112_chi_notMem h9, s112_chi_notMem h10, s112_chi_notMem h11, s112_chi_notMem h12⟩

end Modal.Random
