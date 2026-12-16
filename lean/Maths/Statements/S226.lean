import Maths.Random.S226FrameMain

/-!
# S226 (monograph Theorem 14.14, `\stno{226}`): a realisation criterion with a near-dominating set

Source: `thesis/statements/226-a-realisation-criterion-with-a-near-dominating-set.md` and the
monograph, chapter 14. `p = 1/2`. Types with one variable: `Maths/Random/S236Types.lean`
(`T1`, `T2`, `T3`, `tp3`, `hat3`); `g₀, g₁, d₁` from `Maths/Statements/S209.lean`,
`e₀ = (0, {0})`.

## The statement

A *scheme* `Σ = (s, r_D, r_G, W)` for `τ = (c, T)` (`Scheme6`, with `τ` stored in it) describes
the configuration: a set `G` of `h` points of colour 1 that almost every point sees
(`n ≈ θ h 2^h`), a bounded independent set `D` of `s` points of type `d₁`, the point `r`, and a
witness for each `σ ∈ W`. Its numbers are `λ`, `m_e` and the set `T'(Σ, θ)`.

**Theorem 226.** If (H1') `T'(Σ, θ) = T` for some `θ` with `θ m_e ≠ 1` ((H2) `m_e > 0` always
holds), then
(a) `P(𝒢_n realises τ) → 1` along all `n`, so `¬τ̂` is in none of `ML^as`, `ML^d`, `ML^as_A`
(`A` infinite);
(b) for generic `θ` the frame `𝓕'_{Σ,θ}` has a partition with probability tending to 1 along
`n_h = ⌈θ h 2^h⌉`, so it is not absent; under the valuation true at `G`, `D`, `P_1` its point `r`
has the type `τ`; so `¬τ̂ ∉ Λ`;
(c) the same holds for the type with the colours exchanged.
There is no hypothesis like (H3) of Theorem 223.

## In Lean

* **General criterion** for abstract data `e : Dat6 ι` (`Maths/Random/S226Event.lean`: the data
  `Dat ι` of Theorem 223 and the values `cv` of the prescribed block `G → j`; the structural
  conditions `WF6`): `S226a` (any `small : Bool`, i.e. either side of `1/m_e`): `P(𝒢_n realises
  (col r, Tcomp small)) → 1` along all `n`, the three logics, and the same for the colours
  exchanged (`swap3`).
* **For schemes** (`Scheme6.dat6`, `Maths/Random/S226Scheme.lean`; `WF6` holds for every scheme,
  `Scheme6.dat6_wf'`, since (H2) always holds, `Scheme6.me_pos`): `S226a_scheme` with (H1') as
  `Σ.dat6.Tcomp small = T`, and in the book's form `S226a_book` (`small = decide (θ m_e < 1)`).
  The book's formulas `Tbook`, `meBook` (and `lamBook`, unused: `λ` plays no role without (H3))
  are written out literally (`Scheme6.Tbook` etc.); `T'` and `m_e` agree with the abstract ones
  on the examples (`exD_H1` etc., `decide`); the general identity is **not** proved in Lean (as
  for Theorem 223).
* **(b) for abstract data** (`Maths/Random/S226Frame.lean`, `S226FrameMain.lean`): the frame
  `RF6 e θ` on Theorem 224's points `FPt e.d θ` (Theorem 224's arrow table with two rows changed:
  the block sees itself and the roles with `cv`), central (`central6`); `s226b_partition`
  (`P(𝒢_{n_k} ↠ 𝓕'_{Σ,θ}) → 1`), `s226b_not_absent`, `s226b_image_not_absent`, `s226b_type`
  (under Theorem 224's `VF`, `r` has the type `(col r, Tcomp small)`), `s226b_notMem_Lam`.
  Hypotheses: `WF6`, `θ > 0`, `θ m_e ≠ 1`, `Generic e.d θ` (Theorem 224's genericity). For schemes:
  `S226b_scheme`; examples `exD_b` (`θ = 5/2`) and `exSmall_b` (`θ = 3/2`), genericity by
  `decide` (`generic_of_nat`).
* **Examples** (all hypotheses by `decide`), types found by `thesis/scripts/thm226_check.py`'s
  `criterion`:
  - `exD` (`|D| = 1`, no witness, `θ m_e > 1`),
    `τ = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,g₁,d₁,e₀}), (0,{g₀,e₀}), (0,{g₀,g₁,e₀})})`;
  - `exG` (`s = 0`, `r_G = 1`, `θ m_e > 1`),
    `τ = (1, {(0,{g₀,e₀}), (0,{g₀,g₁,e₀}), (1,{g₀,g₁,e₀})})`;
  - `exSmall` (`s = 0`, the side `θ m_e < 1`),
    `τ = (1, {(0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁}), (0,{g₀,g₁,e₀}), (0,{g₀,g₁})})`;
  - `exW` (`|D| = 1`, a witness `(1,{g₀,g₁,e₀})`),
    `τ = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,e₀}), (1,{g₀,g₁,e₀})})`.

## How the proof differs from the book's

* **The configuration** is Theorem 223's with the roles of the blocks exchanged: the large block
  (`S` in the code, `k` points; the book's `G`, `h` points) and the roles `ι` (the book's `D` and
  the special points). The book's (Y1)–(Y4) are Theorem 223's abstract data (`cout`, `A`, `forb`,
  `seesE`) plus the values `cv` of the block `G → j` (present for `D`, absent for `P`).
* **Lemma 2 by transfer** (`pr_D6_and`): `D6` differs from Theorem 223's `D` only on the arrows
  from the block into `Z`, which no good event of Theorem 223 looks at (`dep_good`); so
  `P(D6 ∧ ¬Good) = 2^{k²} P(D ∧ ¬Good)` and Theorem 223's failure bounds (`pr_bad_L`,
  `pr_bad_S`, its (S1)–(S5)) apply verbatim. (S6) (every point of `G` sees `G`) is added with
  failure `≤ k 2^{-k}` (`pr_D6_notSeesS`).
* **Lemma 1** (`ex_Y2_le6`): Theorem 223's pair bound without the term `i²` (`bhat6`); the terms
  `i = 0` and `2^i k² ≤ 2^k` are bounded by Theorem 223's, the others by the binomial factor
  `C(n,k-i)/C(n,k) ≤ (2·2^{-k}/θ₁)^i` alone (`Tm6_top_le`), where the book uses the size of
  `binom(n,h)`; the split is at `2^i k² = 2^k` instead of `i = h - 2 log h`.
* **The type of `r`** (`tp3_r6`) is computed in general for the abstract data.
* **(b).** As in Theorem 224's formalisation, every role is its own point of the frame (the book
  merges `D` into one point `δ`) and the classes and bulk labels record the arrows to every role
  (the book: `b` = an arrow into `D`, `A` = the special points seen); so the frame refines the
  book's `𝓕'_{Σ,θ}`, and `Generic` (`θ ω'(M) ≠ 1` for sets `M` of refined classes) is at least as
  strong as the book's. For `s ≤ 1` the profiles are the book's; for `s ≥ 2` the book's frame is
  a p-morphic image of this one (identify the points of `D`; argued as in Theorem 224, **not
  formalised**). Lemma B (the event `H_Z` of Theorem 224, `Hev`) is transferred from Theorem 224
  like Lemma 2 (`dep_hev`, `pr_D6_notHev`): it does not look at the arrows from the block into
  `Z`. The partition lemma is Theorem 224's with the two changed rows (`partition6`): the arrows
  inside the block use (S6), the arrows to `D` the prescribed `G → D`. The type of `r` in the frame
  comes from the type in `𝒢_n` through the p-morphism (the book's first argument).
* Only limits are verified; no rates.

## Not formalised

The count of the 32,816 normal forms of the remarks (a computer search, not by `native_decide`);
the general identity of the book's formulas with the abstract ones (checked on the examples); the
map from the frame here onto the book's `𝓕'_{Σ,θ}` for `s ≥ 2`; the colour exchange for (b)
(only for (a)); "the book's direct check on the arrow table"; rates.

## Referee remarks

* (H1') is used only through the side of `1/m_e`: the conclusion holds for `Tcomp false` and for
  `Tcomp true` (`S226a` for either `small`), as the book says ("either side contains an interval
  of ratio more than 2"; here `[2/m_e, 5/m_e]` and `[1/(10 m_e), 2/(5 m_e)]`, `s226_side`).
* As in Theorem 223, a witness's 2-type is `σ` only if `σ ⊆ {g₀, g₁, d₁, e₀}` and `d₁ ∈ σ → s ≥ 1`;
  with the abstract data this is automatic (`Tcomp` contains the actual 2-type).
-/

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι}

lemma prob_realises_eq6 (τ : T3) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => RealisesE τ E) =
      1 - pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX τ x) := by
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesE τ E)
  rw [prob_not_realisesE] at this; linarith

lemma Pn_tendsto {τ : T3}
    (h : Tendsto (fun n => pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX τ x)) atTop (𝓝 0)) :
    Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 τ))) atTop (𝓝 0) :=
  h.congr fun _ => (Pn_neg_hat3 _ _).symm

lemma conclusions {τ : T3}
    (h : Tendsto (fun n => pr (1 / 2) (fun x : Modal.S223.St n => ¬ RealisesX τ x)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ :=
  ⟨by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at this
    exact this.congr fun n => (prob_realises_eq6 τ n).symm,
    Modal.S211.notMem_MLas_of (Pn_tendsto h),
    Modal.S211.notMem_MLd_of (Pn_tendsto h), fun _ hA => Modal.S211.notMem_MLasA_of
      (Pn_tendsto h) hA⟩

/-- **Theorem 226(a) and (c), general criterion.** For abstract data with the structural
conditions and either side `small` of `1/m_e`: `P(𝒢_n realises τ) → 1` along all `n` for
`τ = (col r, Tcomp small)`, so `¬τ̂` is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite); and
the same for `τ` with the colours exchanged. -/
theorem S226a (hwf : e.WF6) (small : Bool) :
    let τ : T3 := (e.d.col e.d.r, e.Tcomp small)
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ) ∧
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (swap3 τ) E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 (swap3 τ)) ∉ MLas (1 / 2) ℕ ∧
      Formula.neg (hat3 (swap3 τ)) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (swap3 τ)) ∉ MLasA (1 / 2) A ℕ) := by
  intro τ
  have h := s226_side hwf small
  refine ⟨conclusions h, conclusions ?_⟩
  exact squeeze_zero (fun n => pr_nonneg (by norm_num) (by norm_num) _)
    (fun n => pr_not_realises_swap_le τ) h

/-! ## For schemes -/

namespace Scheme6

variable (σ : Scheme6)

/-- **(H2) always holds**: the pattern without arrows is `e₀`-like and not forbidden. -/
theorem me_pos : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false :=
  ⟨fun _ => false, fun _ => false, fun _ _ => rfl, by
    simp [dat, forb]⟩

theorem dat6_wf' : σ.dat6.WF6 := σ.dat6_wf σ.me_pos

end Scheme6

/-- **Theorem 226(a) and (c) for a scheme**: if `Σ.dat6.Tcomp small = T` ((H1') on the side
`small` of `1/m_e`), then `P(𝒢_n realises (c, T)) → 1` along all `n`, `¬τ̂` is in none of
`ML^as`, `ML^d`, `ML^as_A`, and the same for the colours exchanged. -/
theorem S226a_scheme (σ : Scheme6) (small : Bool) (hH1 : σ.dat6.Tcomp small = σ.T) :
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (σ.c, σ.T) E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ ∧
      Formula.neg (hat3 (σ.c, σ.T)) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (σ.c, σ.T)) ∉ MLasA (1 / 2) A ℕ) ∧
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (swap3 (σ.c, σ.T)) E)) atTop
        (𝓝 1) ∧
      Formula.neg (hat3 (swap3 (σ.c, σ.T))) ∉ MLas (1 / 2) ℕ ∧
      Formula.neg (hat3 (swap3 (σ.c, σ.T))) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (swap3 (σ.c, σ.T))) ∉ MLasA (1 / 2) A ℕ) := by
  have h := S226a σ.dat6_wf' small
  simp only at h
  rw [σ.col_r, hH1] at h
  exact h

/-- **Theorem 226(a), in the book's form**: (H1') `T'(Σ, θ) = T` for some `θ > 0`, with
`small = (θ m_e < 1)`. -/
theorem S226a_book (σ : Scheme6) {θ : ℝ}
    (hH1 : σ.dat6.Tcomp (decide (θ * σ.dat.me < 1)) = σ.T) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (σ.c, σ.T) E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ ∧
      Formula.neg (hat3 (σ.c, σ.T)) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (σ.c, σ.T)) ∉ MLasA (1 / 2) A ℕ :=
  (S226a_scheme σ _ hH1).1

/-- **Theorem 226(b) for a scheme**: for `θ > 0` with (H1') `Σ.dat6.Tcomp (θ m_e < 1) = T`,
`θ m_e ≠ 1` and `θ` generic, along `n_k = ⌈θ k 2^k⌉` the probability of an
`𝓕'_{Σ,θ}`-partition tends to `1`; `𝓕'_{Σ,θ}` is not absent, its point `r` has the type `τ`
under `VF`, and `¬τ̂ ∉ Λ`. -/
theorem S226b_scheme (σ : Scheme6) {θ : ℝ} (hθ : 0 < θ)
    (hH1 : σ.dat6.Tcomp (decide (θ * σ.dat.me < 1)) = σ.T) (hne : θ * σ.dat.me ≠ 1)
    (hgen : Modal.S224.Generic σ.dat θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (Modal.S224.nk θ k) =>
      MapsOnto (rel E) (RF6 σ.dat6 θ))) atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RF6 σ.dat6 θ) ∧
    tp3 (RF6 σ.dat6 θ) (Modal.S224.VF σ.dat θ) ⟨.role σ.dat.r, trivial⟩ = (σ.c, σ.T) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ Modal.s203Lam (1 / 2) ℕ := by
  have hwf := σ.dat6_wf'
  have e : ((σ.dat6.d.col σ.dat6.d.r, σ.dat6.Tcomp (decide (θ * σ.dat6.d.me < 1))) : T3) =
      (σ.c, σ.T) := by rw [σ.col_r]; exact congrArg _ hH1
  refine ⟨s226b_partition hwf hθ hne hgen, s226b_not_absent hwf hθ hne hgen, ?_, ?_⟩
  · rw [← e]; exact s226b_type hwf hθ hne hgen
  · rw [← e]; exact s226b_notMem_Lam hwf hθ hne hgen

end Modal.S226

/-! ## Examples -/

namespace Modal.S226.Ex

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S226 Filter Topology

/-- `|D| = 1`, no witness, the side `θ m_e > 1` (`m_e = 1/2`). -/
def exD : Scheme6 :=
  ⟨false, {(false, {d1, e0, g0}), (false, {d1, e0, g0, g1}), (false, {e0, g0}),
    (false, {e0, g0, g1})}, 1, false, false, []⟩

/-- `s = 0`, `r_G = 1`, the side `θ m_e > 1` (`m_e = 1/2`). -/
def exG : Scheme6 :=
  ⟨true, {(false, {e0, g0}), (false, {e0, g0, g1}), (true, {e0, g0, g1})}, 0, false, true, []⟩

/-- `s = 0`, the side `θ m_e < 1` (`m_e = 1/4`). -/
def exSmall : Scheme6 :=
  ⟨true, {(false, {d1, e0, g0, g1}), (false, {d1, g0, g1}), (false, {e0, g0, g1}),
    (false, {g0, g1})}, 0, false, false, []⟩

/-- `|D| = 1`, a witness `(1, {g₀, g₁, e₀})`, the side `θ m_e > 1` (`m_e = 1/8`). -/
def exW : Scheme6 :=
  ⟨false, {(false, {d1, e0, g0}), (false, {d1, e0, g0, g1}), (false, {e0, g0, g1}),
    (true, {e0, g0, g1})}, 1, false, false, [(true, {e0, g0, g1})]⟩

/-- (H1') for `exD`, with the book's `T'(Σ, θ)` and `m_e` and the abstract ones. -/
theorem exD_H1 : exD.dat6.Tcomp false = exD.T ∧ exD.Tbook false = exD.T ∧ exD.meBook = 1 / 2 ∧
    exD.dat.nE = 8 := by decide +kernel

/-- (H1') for `exG`. -/
theorem exG_H1 : exG.dat6.Tcomp false = exG.T ∧ exG.Tbook false = exG.T ∧ exG.meBook = 1 / 2 ∧
    exG.dat.nE = 2 := by decide +kernel

/-- (H1') for `exSmall`. -/
theorem exSmall_H1 : exSmall.dat6.Tcomp true = exSmall.T ∧ exSmall.Tbook true = exSmall.T ∧
    exSmall.meBook = 1 / 4 ∧ exSmall.dat.nE = 1 := by decide +kernel

/-- (H1') for `exW`. -/
theorem exW_H1 : exW.dat6.Tcomp false = exW.T ∧ exW.Tbook false = exW.T ∧ exW.meBook = 1 / 8 ∧
    exW.dat.nE = 8 := by decide +kernel

/-- **Theorem 226 for the examples**: each type is realised by `𝒢_n` with probability tending to
`1` along all `n`, so its formula `¬τ̂` is in none of `ML^as`, `ML^d`, `ML^as_A`. -/
theorem examples_main :
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (exD.c, exD.T) E)) atTop
        (𝓝 1) ∧ Formula.neg (hat3 (exD.c, exD.T)) ∉ MLd (1 / 2) ℕ) ∧
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (exG.c, exG.T) E)) atTop
        (𝓝 1) ∧ Formula.neg (hat3 (exG.c, exG.T)) ∉ MLd (1 / 2) ℕ) ∧
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (exSmall.c, exSmall.T) E))
        atTop (𝓝 1) ∧ Formula.neg (hat3 (exSmall.c, exSmall.T)) ∉ MLd (1 / 2) ℕ) ∧
    (Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE (exW.c, exW.T) E)) atTop
        (𝓝 1) ∧ Formula.neg (hat3 (exW.c, exW.T)) ∉ MLd (1 / 2) ℕ) := by
  have a1 := (S226a_scheme exD false exD_H1.1).1
  have a2 := (S226a_scheme exG false exG_H1.1).1
  have a3 := (S226a_scheme exSmall true exSmall_H1.1).1
  have a4 := (S226a_scheme exW false exW_H1.1).1
  exact ⟨⟨a1.1, a1.2.2.1⟩, ⟨a2.1, a2.2.2.1⟩, ⟨a3.1, a3.2.2.1⟩, ⟨a4.1, a4.2.2.1⟩⟩

/-- `exD` at `θ = 5/2`: genericity (`θ m_e = 5/4 > 1`). -/
lemma exD_generic : Modal.S224.Generic exD.dat ((5 : ℕ) / (2 : ℕ) : ℝ) := by
  refine Modal.S224.generic_of_nat (by norm_num) ?_
  have hq : (Modal.S224.parts exD.dat).card = 1 := by decide
  have hs : Fintype.card exD.ι = 2 := by simp [exD, Scheme6.ι]
  rw [hq, hs]
  decide

/-- **Theorem 226(b) for `exD`** (`θ = 5/2`): `𝓕'_{Σ,5/2}` is not absent, realises the type at
`r`, and `¬τ̂ ∉ Λ`. -/
theorem exD_b :
    ¬ Absent (1 / 2) (RF6 exD.dat6 (5 / 2)) ∧
    tp3 (RF6 exD.dat6 (5 / 2)) (Modal.S224.VF exD.dat (5 / 2)) ⟨.role exD.dat.r, trivial⟩ =
      (exD.c, exD.T) ∧
    Formula.neg (hat3 (exD.c, exD.T)) ∉ Modal.s203Lam (1 / 2) ℕ := by
  have hme : exD.dat.me = 1 / 2 := by
    rw [Modal.S223.me_val exD_H1.2.2.2]; simp [exD, Scheme6.ι]; norm_num
  have hd : decide ((5 / 2 : ℝ) * exD.dat.me < 1) = false := by rw [hme]; norm_num
  have hgen : Modal.S224.Generic exD.dat (5 / 2) := by
    have := exD_generic; norm_num at this; exact this
  have h := S226b_scheme exD (θ := 5 / 2) (by norm_num) (by rw [hd]; exact exD_H1.1)
    (by rw [hme]; norm_num) hgen
  exact h.2

/-- `exSmall` at `θ = 3/2`: genericity (`θ m_e = 3/8 < 1`). -/
lemma exSmall_generic : Modal.S224.Generic exSmall.dat ((3 : ℕ) / (2 : ℕ) : ℝ) := by
  refine Modal.S224.generic_of_nat (by norm_num) ?_
  have hq : (Modal.S224.parts exSmall.dat).card = 1 := by decide
  have hs : Fintype.card exSmall.ι = 1 := by simp [exSmall, Scheme6.ι]
  rw [hq, hs]
  decide

/-- **Theorem 226(b) for `exSmall`** (`θ = 3/2`, the side `θ m_e < 1`). -/
theorem exSmall_b :
    ¬ Absent (1 / 2) (RF6 exSmall.dat6 (3 / 2)) ∧
    tp3 (RF6 exSmall.dat6 (3 / 2)) (Modal.S224.VF exSmall.dat (3 / 2))
      ⟨.role exSmall.dat.r, trivial⟩ = (exSmall.c, exSmall.T) ∧
    Formula.neg (hat3 (exSmall.c, exSmall.T)) ∉ Modal.s203Lam (1 / 2) ℕ := by
  have hme : exSmall.dat.me = 1 / 4 := by
    rw [Modal.S223.me_val exSmall_H1.2.2.2]; simp [exSmall, Scheme6.ι]
  have hd : decide ((3 / 2 : ℝ) * exSmall.dat.me < 1) = true := by rw [hme]; norm_num
  have hgen : Modal.S224.Generic exSmall.dat (3 / 2) := by
    have := exSmall_generic; norm_num at this; exact this
  have h := S226b_scheme exSmall (θ := 3 / 2) (by norm_num) (by rw [hd]; exact exSmall_H1.1)
    (by rw [hme]; norm_num) hgen
  exact h.2

end Modal.S226.Ex
