import Maths.Random.S224Gen
import Maths.Statements.S223

/-!
# S224 (monograph chapter 14, `\stno{224}`): the types of Theorem 223 are realised by frames that
are not absent

Source: `thesis/statements/224-frames-for-the-realisation-criterion.md` and the monograph,
chapter 14 (Theorem 14.9). `p = 1/2`.

## The statement

For a scheme `Σ` of Theorem 223 and `θ` satisfying (H1) to (H3), with `θ` *generic*
(`θ ω'(M) + j/q ≠ 1`), the frame `𝓕_{Σ,θ}` (points: the special points, the parts `j_I`, the
classes `e_π`, the bulk points `v_{K,b,A,M}` with `δ(K, M) < 1`):

(a) along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` has an `𝓕_{Σ,θ}`-partition tends to
`1`, so `𝓕_{Σ,θ}` and its p-morphic images are not absent;
(b) under the valuation `V` true at the parts, at `G` and at the special points of colour 1, the
point `r` has the type `τ`, so `¬τ̂ ∉ Λ`;
(c) for every type to which Theorem 223 applies there are such `Σ` and `θ` (genericity is a
finite condition).

## In Lean

* **For abstract data** `d : Dat ι` of Theorem 223 (`Maths/Random/S224*.lean`): the frame
  `RF d θ` on `FPt d θ` (`Maths/Random/S224Frame.lean`; labels `role j`, `part I`, `ecl o`,
  `blk K o M`; central point `central`), genericity `Generic d θ` (`δ(K, M) ≠ 1` for every
  non-empty set `K` of parts and set `M` of classes), and
  - `s224a`: `P(𝒢_{n_k} ↠ 𝓕_{Σ,θ}) → 1`; `s224_not_absent`, `s224_image_not_absent`;
  - `s224b`: `tp3 (RF d θ) (VF d θ) r = (col r, Tcomp small)`, `small = (θ m_e < 1)`;
  - `s224_notMem_Lam`: `¬τ̂ ∉ Λ` (`s203Lam`).
  Hypotheses: `d.WF`, `θ > 0`, (H3) `fH3 d θ > 0`, (H2) `θ m_e ≠ 1`, and `Generic d θ`.
* **For schemes**: `S224_scheme` (with (H1) as `σ.dat.Tcomp small = σ.T`).
* **Genericity** is decidable for rational `θ` through the sufficient condition
  `generic_of_nat` (`a m q ≠ j b 4^s` for `θ = a/b`, `1 ≤ j ≤ q`, `m ≤ 4^s`).
* **Examples** (all hypotheses by `decide` and bounds on `log`):
  - `t₀` at `θ = 5` (`S224_t0`): **re-derives Theorem 222(b)/(c)** for the type: a finite frame
    with a central point that is not absent realises `t₀` at `r`, so `¬t̂₀ ∉ Λ` (the book's
    11-point frame; Theorem 222's frame `𝓕₀` has 17 points and maps onto it by the book; that map
    is **not** formalised);
  - `exS` at `θ = 3/2` (regime `θ m_e < 1`), `exG` and `exW` at `θ = 9/2`.

## How the proof differs from the book's

* **The frame.** Every role (the book's special points and the points of `G`) is its own point;
  the book merges `G` into one point `g`. The profiles of the classes and the bulk labels record
  the arrows to every role (`o`), the book's only `b` (into `G`) and `A` (special points). So the
  frame refines the book's: for schemes with `h = 0` (as `t₀`, `exS`) it is the book's frame
  (for `t₀` at `θ = 5`: 11 points), for `h ≥ 1` the book's frame is a p-morphic image of it
  (identify the points of `G`, send `v_{K,o,M}` to `v_{K,b,A,M'}` with `M'` the profiles all of
  whose refinements lie in `M`; `δ` can only drop), so it is not absent either; this map is
  argued here, **not formalised**. Accordingly `Generic d θ` asks `δ(K, M) ≠ 1` for all sets
  `M` of refined classes, a (finite) condition at least as strong as the book's; it is the same
  for `h = 0`.
* **Lemma A** (`partition`) needs (g5) of Theorem 223 (every non-forbidden pattern occurs on an
  outside point without an arrow into `S`) for the arrows from a role into a class `e_π` and for
  the classes being non-empty; so the event is `D_Z ∧ Good ∧ H_Z`, which also gives (b) through
  the p-morphism (`IsPMorphism.sat_iff`) from the type computed in Theorem 223 (`tp3_r`): the
  book's first argument for (b). The book's "direct check" on the arrow table is not formalised.
* **Lemma B** (`lemmaB`) is proved by exact conditioning on the key `(N_π, S_I)` (`key`,
  `cond_iff`): given `D_Z` and the key the event is a product (`pr_prodC`) and the remaining
  arrows are fair coins (`pr_cnd_miss`); the sizes (P1), (P2) by Chebyshev (`cheb_S`, `cheb_N`;
  the book: Chernoff). (P5) and (P6) are combined: instead of "`|V| ≥ n^η`, then every point sees
  `V`", each point that is not a role sees some point of the label directly (`bnd6`), and all
  roles see a common one (`bnd5`); the labels with `δ ≥ 1` are empty by a first moment
  (`bnd7`). The book's "at most `2u` points without arrow into `S`" is replaced by
  `|Nb| ≤ Σ_π |N_π|`.
* **The second moment** (`pr_no_config_le`) is Theorem 223's with `Y** = #{Z : D ∧ Good ∧ H}`,
  `ε = ε_Good + ε_H`; only along `n_k` (`s224_config`).
* Only limits are verified; no rates.

## Not formalised

(c) as a statement about all types and the 12,227 normal forms of the search (computer search;
not by `native_decide`), the colour exchange, "whether `𝓕_{Σ,θ}` is present is open", the
remarks (sizes of the frames, the instance map from `𝓕₀`, other `p`), and the general identity of
the book's `T(Σ, θ)`, `λ`, `m_e`, `N₂` with the abstract ones (as for Theorem 223).
-/

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Modal.S209 Finset Real Filter Topology

/-- **Theorem 224 for a scheme.** -/
theorem S224_scheme (σ : Scheme) {θ : ℝ} (hθ : 0 < θ)
    (hH1 : σ.dat.Tcomp (decide (θ * σ.dat.me < 1)) = σ.T)
    (hH2 : (∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false) ∧ θ * σ.dat.me ≠ 1)
    (hH3 : 0 < fH3 σ.dat θ) (hgen : Generic σ.dat θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RF σ.dat θ)))
      atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RF σ.dat θ) ∧
    tp3 (RF σ.dat θ) (VF σ.dat θ) ⟨.role σ.dat.r, trivial⟩ = (σ.c, σ.T) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ s203Lam (1 / 2) ℕ := by
  have hwf := σ.dat_wf hH2.1
  have e : ((σ.dat.col σ.dat.r, σ.dat.Tcomp (decide (θ * σ.dat.me < 1))) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hH1]
  refine ⟨s224a hwf hθ hH3 hH2.2 hgen, s224_not_absent hwf hθ hH3 hH2.2 hgen, ?_, ?_⟩
  · rw [← e]; exact s224b hwf hθ hH3 hH2.2 hgen
  · rw [← e]; exact s224_notMem_Lam hwf hθ hH3 hH2.2 hgen

/-! ## The examples -/

/-- `t₀` at `θ = 5`: genericity. -/
lemma sT0_generic : Generic sT0.dat ((5 : ℕ) / (1 : ℕ) : ℝ) := by
  refine generic_of_nat (by norm_num) ?_
  have hq : (parts sT0.dat).card = 2 := by decide
  have hs : Fintype.card sT0.ι = 1 := by simp [sT0, Scheme.ι]
  rw [hq, hs]
  decide

/-- **Theorem 224 for `t₀`** (`θ = 5`): along `⌈5 k 2^k⌉` the frame `𝓕_{Σ,5}` of `t₀` is the
image of `𝒢_n` with probability tending to `1`; it is not absent; its point `r` has the type
`t₀`; so `¬t̂₀ ∉ Λ` (re-deriving Theorem 222(b), (c) for the type). -/
theorem S224_t0 :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk 5 k) => MapsOnto (rel E) (RF sT0.dat 5)))
      atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RF sT0.dat 5) ∧
    tp3 (RF sT0.dat 5) (VF sT0.dat 5) ⟨.role sT0.dat.r, trivial⟩ = Modal.S222.typeT0 ∧
    Modal.S222.phiT0 ∉ s203Lam (1 / 2) ℕ := by
  have hl := log_two_bounds
  have hf : 0 < fH3 sT0.dat 5 := by
    unfold fH3; rw [sT0_lam, sT0_N2]
    have h1 : log (5 : ℝ) = log 4 + log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 := log_ge (x := 5 / 4) (by norm_num)
    push_cast; nlinarith
  have hd : decide ((5 : ℝ) * sT0.dat.me < 1) = false := by rw [sT0_me]; norm_num
  have hgen : Generic sT0.dat 5 := by
    have := sT0_generic; norm_num at this; exact this
  have h := S224_scheme sT0 (θ := 5) (by norm_num) (by rw [hd]; exact sT0_book.2.1)
    ⟨by decide, by rw [sT0_me]; norm_num⟩ hf hgen
  exact h

/-- `exS` at `θ = 3/2`: genericity. -/
lemma exS_generic : Generic exS.dat ((3 : ℕ) / (2 : ℕ) : ℝ) := by
  refine generic_of_nat (by norm_num) ?_
  have hq : (parts exS.dat).card = 2 := by decide
  have hs : Fintype.card exS.ι = 1 := by simp [exS, Scheme.ι]
  rw [hq, hs]
  decide

/-- **Theorem 224 for `τ_S`** (`θ = 3/2`, regime `θ m_e < 1`). -/
theorem S224_exS :
    ¬ Absent (1 / 2) (RF exS.dat (3 / 2)) ∧
    tp3 (RF exS.dat (3 / 2)) (VF exS.dat (3 / 2)) ⟨.role exS.dat.r, trivial⟩ = (exS.c, exS.T) ∧
    Formula.neg (hat3 (exS.c, exS.T)) ∉ s203Lam (1 / 2) ℕ := by
  have hlam : exS.dat.lam = 1 / 2 := by
    rw [lam_val (by decide : exS.dat.nForb = 2)]; simp [exS, Scheme.ι]; norm_num
  have hme : exS.dat.me = 1 / 2 := by
    rw [me_val (by decide : exS.dat.nE = 2)]; simp [exS, Scheme.ι]; norm_num
  have hN2 : exS.dat.N2 = 0 := by decide
  have hf : 0 < fH3 exS.dat (3 / 2) := by
    unfold fH3; rw [hlam, hN2]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
    push_cast; nlinarith
  have hd : decide ((3 / 2 : ℝ) * exS.dat.me < 1) = true := by rw [hme]; norm_num
  have hgen : Generic exS.dat (3 / 2) := by
    have := exS_generic; norm_num at this; exact this
  have h := S224_scheme exS (θ := 3 / 2) (by norm_num) (by rw [hd]; exact exS_book.2.1)
    ⟨by decide, by rw [hme]; norm_num⟩ hf hgen
  exact h.2

/-- Genericity at `θ = 9/2` for the schemes with two roles of which one has colour 1. -/
lemma exG_generic : Generic exG.dat ((9 : ℕ) / (2 : ℕ) : ℝ) := by
  refine generic_of_nat (by norm_num) ?_
  have hq : (parts exG.dat).card = 2 := by decide
  have hs : Fintype.card exG.ι = 2 := by simp [exG, Scheme.ι]
  rw [hq, hs]
  decide

lemma exW_generic : Generic exW.dat ((9 : ℕ) / (2 : ℕ) : ℝ) := by
  refine generic_of_nat (by norm_num) ?_
  have hq : (parts exW.dat).card = 2 := by decide
  have hs : Fintype.card exW.ι = 2 := by simp [exW, Scheme.ι]
  rw [hq, hs]
  decide

/-- (a), (b) at `θ = 9/2` for a scheme with `λ = 1/2`, `m_e = 1/4`, `N₂ = 0`. -/
lemma at_nine_halves (σ : Scheme) (hT : σ.dat.Tcomp false = σ.T)
    (hme0 : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false)
    (hlam : σ.dat.lam = 1 / 2) (hme : σ.dat.me = 1 / 4) (hN2 : σ.dat.N2 = 0)
    (hgen : Generic σ.dat (9 / 2)) :
    ¬ Absent (1 / 2) (RF σ.dat (9 / 2)) ∧
    tp3 (RF σ.dat (9 / 2)) (VF σ.dat (9 / 2)) ⟨.role σ.dat.r, trivial⟩ = (σ.c, σ.T) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ s203Lam (1 / 2) ℕ := by
  have hl := log_two_bounds
  have hf : 0 < fH3 σ.dat (9 / 2) := by
    unfold fH3; rw [hlam, hN2]
    have h1 : log (4 : ℝ) ≤ log (9 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast; nlinarith
  have hd : decide ((9 / 2 : ℝ) * σ.dat.me < 1) = false := by rw [hme]; norm_num
  have h := S224_scheme σ (θ := 9 / 2) (by norm_num) (by rw [hd]; exact hT)
    ⟨hme0, by rw [hme]; norm_num⟩ hf hgen
  exact h.2

/-- **Theorem 224 for `τ_G`** (`θ = 9/2`). -/
theorem S224_exG :
    ¬ Absent (1 / 2) (RF exG.dat (9 / 2)) ∧
    tp3 (RF exG.dat (9 / 2)) (VF exG.dat (9 / 2)) ⟨.role exG.dat.r, trivial⟩ = (exG.c, exG.T) ∧
    Formula.neg (hat3 (exG.c, exG.T)) ∉ s203Lam (1 / 2) ℕ :=
  at_nine_halves exG exG_book.2.1 (by decide)
    (by rw [lam_val (by decide : exG.dat.nForb = 8)]; simp [exG, Scheme.ι]; norm_num)
    (by rw [me_val (by decide : exG.dat.nE = 4)]; simp [exG, Scheme.ι]; norm_num)
    (by decide) (by have := exG_generic; norm_num at this; exact this)

/-- **Theorem 224 for `τ_W`** (`θ = 9/2`). -/
theorem S224_exW :
    ¬ Absent (1 / 2) (RF exW.dat (9 / 2)) ∧
    tp3 (RF exW.dat (9 / 2)) (VF exW.dat (9 / 2)) ⟨.role exW.dat.r, trivial⟩ = (exW.c, exW.T) ∧
    Formula.neg (hat3 (exW.c, exW.T)) ∉ s203Lam (1 / 2) ℕ :=
  at_nine_halves exW exW_book.2.1 (by decide)
    (by rw [lam_val (by decide : exW.dat.nForb = 8)]; simp [exW, Scheme.ι]; norm_num)
    (by rw [me_val (by decide : exW.dat.nE = 4)]; simp [exW, Scheme.ι]; norm_num)
    (by decide) (by have := exW_generic; norm_num at this; exact this)

end Modal.S224
