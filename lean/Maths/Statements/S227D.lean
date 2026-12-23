import Maths.Random.S227DScheme
import Maths.Random.S227DCMain
import Maths.Statements.S227C

/-!
# S227D (monograph Theorem 14.20, `\stno{227}`), parts (a), (b), (c) for schemes with `δ = all`

Source: `thesis/statements/227-colouring-the-points-that-the-independent-set-misses.md` and the
monograph, chapter 14 (Definition 14.19, Theorem 14.20, Lemma 14.21). `p = 1/2`. The statement is
recalled in `Maths/Statements/S227.lean`; that file and `Maths/Statements/S227C.lean` prove (a),
(b), (c) for schemes with `δ ∈ {rand, none}`. Here: (a), (b) and (c) for **all three values of
`δ`**, in particular `δ = all` (the arrows from `S` to the designated points prescribed
*present*). Not reviewed by a person.

## In Lean

* **Abstract data** `f : Dat8 ι` (`Maths/Random/S227DFlip.lean`): Theorem 227's `Dat7` and a set
  `J` of roles whose block `S → ρ j` is present; the structural condition `WF8` (`WF7`, and a
  role of `J` has a prescribed block `cin` and the colour 0; decidable). The event is
  `DA = D_Z ∘ flp`, where `flp` flips the arrows of the blocks `S × ρ(J)`; the type is
  `(col r, Dat8.Tcomp)`, Theorem 227's `Tcomp` with the points of `S` seeing exactly the roles of
  `J` among those with a prescribed block. `S227Da`, `S227Db`: (a), (b) and the colour exchange,
  with the same hypotheses as Theorem 227's `S227a`, `S227b`.
* **For schemes** (`Scheme8`, `Maths/Random/S227DScheme.lean`, with `δ : Dl ∈ {rand, all,
  none}`): `S227Da_scheme`, `S227Db_scheme`, with (K1) as `σ.dat.Tcomp = σ.T`, `θ > 2^e`,
  `e = σ.dat.e.ne`, and (K2) with `λ = σ.dat.e.d.lam`, `N₂ = σ.dat.e.d.N2`. `WF8` holds for every
  scheme (`Scheme8.dat_wf`). For `δ ≠ all` the data are those of `Scheme7` (`Scheme8.Tcomp_eq`).
  The book's `T''(Σ)` for all three `δ` is written out literally (`Scheme8.Tbook`) and compared
  with the abstract one on the example (`decide`); as in Theorems 223, 226, 227 the general
  identity is not proved.
* **Example** `exAll` (`δ = all`): `r_S = 1`, `x_r = 0`, `z = 0`, one witness `(0,{g₀})`, which is
  designated, and
  `τ = (0, {(0,{g₀,g₁,d₁}), (0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,e₀}), (1,{g₀,g₁,d₁}),
  (1,{g₀,g₁,d₁,e₀}), (1,{g₀,e₀}), (0,{g₀})})`; the points of `S` see the designated witness, so
  their 2-type is `(1,{g₀,e₀})` (with `δ = none` it would be `(1,{g₀})`). `e = 1`, `N₂ = 1`,
  `λ = 1/4`; (b) on the window `[5/2, 9]`: `P(𝒢_n realises τ) → 1` along all `n`, `¬τ̂` in none of
  `ML^as`, `ML^d`, `ML^as_A`, also for the colours exchanged (`S227D_exAll`); (c) at the generic
  `θ = 11/4` (`S227Dc_exAll`).
* **(c)** (`Maths/Random/S227DC{Frame,Main}.lean`): `S227Dc`, `S227Dc_scheme`: for generic `θ`
  (Theorem 227(c)'s `GenericC`), `θ > 2^e`, (K2), the frame `RFD f θ` (Theorem 227(c)'s frame
  `RFC f.e θ` with the arrows from every class of `S` to every role of `J` added: the book's
  parts "restricted by `δ`") has a partition with probability tending to `1` along
  `⌈θ k 2^k⌉`, is not absent, has a central point, and `r` has the type `τ` on it; so
  `¬τ̂ ∉ Λ`.

## How the proof differs from the book's

The book: "Lemma 1 of Theorem 223 with `h = 0`" for every `δ`; a block prescribed present costs
`2^{-k}` like one prescribed absent. In Lean:

* **The first moment and Lemma 2 by a flip.** At `p = 1/2` flipping a fixed set of arrows
  preserves the law, so `P(DA) = P(D)`; the good events of Lemma 2 (`Good7`) and the outside
  patterns never read the arrows `S → ρ j` for `j ∈ J` (they read arrows into outside points,
  arrows from roles, and arrows `S → ρ j` only for roles without a prescribed block), so
  `P(DA ∧ ¬Good7) = P(D ∧ ¬Good7)` and Theorem 227's Lemma 2 (`pr_bad7`) applies unchanged.
* **The second moment** (Lemma 1): the flip depends on the configuration, so it does not transfer
  a pair `Z, Z'`. Instead the pair bound of Theorem 223 is re-proved for `DA`
  (`pr_pair_prod8`, `pr_pair_le8`, `ex_Y2_le8`): its proof uses only the *set* `PreSet` of
  prescribed arrows and that a state in both events has some fixed values on
  `PreSet ∪ PreSet'`; the values are never used (contradictory values give probability 0). The
  bound, and so Theorem 223's ratio `Rr` and all its limits, are unchanged. This confirms the book.
* **The type of `r`** (`tp3_r8`): Theorem 227's computation with the 2-types of the points of `S`
  changed as the book says.
* **(c) by the flip.** The events of (c) (`Good7`, Theorem 224's `H_Z`, `HevC`) do not read the
  flipped arrows either (Theorem 224's parts of `S` are read off the arrows to the roles without
  a prescribed block), so Theorem 227(c)'s bounds transfer (`pr_DA_badC`); the second moment is
  `pr_no_cfgD`. Theorem 227(c)'s partition lemma, applied to the flipped state, gives a
  p-morphism onto `RFC`; adding the arrows `S → ρ(J)` on the graph side and the arrows
  part `→` role `j ∈ J` on the frame side keeps it a p-morphism (`pmorph_add`), onto `RFD`.
* Constants and hypotheses as in Theorem 227's formalisation: (K1), `θ > 2^e`, (K2); `WF8` holds
  for every scheme; admissibility is not needed (the abstract `Tcomp` is the set of the 2-types
  that actually occur). The book's restriction "only `rand` if `r_S = 0`" is not needed either.

## Not formalised here

* The count of 12,849 normal forms; the general identity of `Scheme8.Tbook` with `Tcomp`.
* The colour-exchanged type in (c) (as in `S227C.lean`).
-/

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S224 Modal.S226 Modal.S227 Modal.S227C
  Finset Real Filter Topology
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Dat8 ι}

/-- **Theorem 227(a)** for abstract data with present blocks: along `n_k = ⌈θ k 2^k⌉`,
`P(𝒢_{n_k}` realises `τ = (col r, Tcomp)) → 1`, and `¬τ̂ ∉ ML^as`; the same for the colours
exchanged. -/
theorem S227Da (hwf : f.WF8) {θ : ℝ} (hθ : 0 < θ) (hW : 1 < θ * wsh f.e)
    (hf : 0 < fH3 f.e.d θ) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (f.e.d.col f.e.d.r, f.Tcomp) E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 (f.e.d.col f.e.d.r, f.Tcomp)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (swap3 (f.e.d.col f.e.d.r, f.Tcomp))) ∉ MLas (1 / 2) ℕ := by
  have h := s227da hwf hθ hf hW
  have hs : Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St ⌈θ * k * 2 ^ k⌉₊ =>
      ¬ RealisesX (swap3 (f.e.d.col f.e.d.r, f.Tcomp)) x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => pr_nonneg (by norm_num) (by norm_num) _)
      (fun _ => pr_not_realises_swap_le _) h
  exact ⟨tendsto_one_of h, notMem_MLas_of_sub _ (ceil_tendsto hθ)
    (h.congr fun k => (Pn_neg_hat3 _ _).symm), notMem_MLas_of_sub _ (ceil_tendsto hθ)
    (hs.congr fun k => (Pn_neg_hat3 _ _).symm)⟩

/-- **Theorem 227(b)** for abstract data with present blocks: on a window `[θ₁, θ₂]`,
`θ₂ > 2θ₁`, `θ₁ > 2^e`, with (K2) at both ends, `P(𝒢_n realises τ) → 1` along all `n`, and `¬τ̂`
is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite); the same for the colours exchanged. -/
theorem S227Db (hwf : f.WF8) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hW : 1 < θ₁ * wsh f.e) (hf1 : 0 < fH3 f.e.d θ₁) (hf2 : 0 < fH3 f.e.d θ₂) :
    ∀ τ ∈ ({(f.e.d.col f.e.d.r, f.Tcomp), swap3 (f.e.d.col f.e.d.r, f.Tcomp)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  have h := s227db hwf h0 h12 hf1 hf2 hW
  have hs : Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n =>
      ¬ RealisesX (swap3 (f.e.d.col f.e.d.r, f.Tcomp)) x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => pr_nonneg (by norm_num) (by norm_num) _)
      (fun _ => pr_not_realises_swap_le _) h
  have key : ∀ τ : T3, Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n => ¬ RealisesX τ x))
      atTop (𝓝 0) →
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := fun τ hτ => by
    have hP := hτ.congr fun n => (Pn_neg_hat3 τ n).symm
    exact ⟨tendsto_one_of (f := id) hτ, Modal.S211.notMem_MLas_of hP,
      Modal.S211.notMem_MLd_of hP, fun _ hA => Modal.S211.notMem_MLasA_of hP hA⟩
  rintro τ (rfl | rfl)
  · exact key _ h
  · exact key _ hs

/-! ## For schemes, `δ ∈ {rand, all, none}` -/

/-- **Theorem 227(a) for a scheme** (any `δ`): `θ > 2^e`, (K1), (K2). -/
theorem S227Da_scheme (σ : Scheme8) {θ : ℝ} (hθ : (2 : ℝ) ^ σ.dat.e.ne < θ)
    (hK1 : σ.dat.Tcomp = σ.T)
    (hK2 : (σ.dat.e.d.N2 : ℝ) < (1 + log θ - θ * σ.dat.e.d.lam) / log 2) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (σ.c, σ.T) E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (swap3 (σ.c, σ.T))) ∉ MLas (1 / 2) ℕ := by
  have e' : ((σ.dat.e.d.col σ.dat.e.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227Da σ.dat_wf (lt_trans (by positivity) hθ) ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2)

/-- **Theorem 227(b) for a scheme** (any `δ`): on a window `[θ₁, θ₂]` with `θ₂ > 2θ₁` and
`θ₁ > 2^e`. -/
theorem S227Db_scheme (σ : Scheme8) {θ₁ θ₂ : ℝ} (h12 : 2 * θ₁ < θ₂)
    (hθ : (2 : ℝ) ^ σ.dat.e.ne < θ₁) (hK1 : σ.dat.Tcomp = σ.T)
    (hK2₁ : (σ.dat.e.d.N2 : ℝ) < (1 + log θ₁ - θ₁ * σ.dat.e.d.lam) / log 2)
    (hK2₂ : (σ.dat.e.d.N2 : ℝ) < (1 + log θ₂ - θ₂ * σ.dat.e.d.lam) / log 2) :
    ∀ τ ∈ ({(σ.c, σ.T), swap3 (σ.c, σ.T)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  have e' : ((σ.dat.e.d.col σ.dat.e.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227Db σ.dat_wf (lt_trans (by positivity) hθ) h12 ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2₁) ((k2_iff _ _).1 hK2₂)

/-! ## An example with `δ = all` -/

/-- `δ = all`: `r_S = 1`, `x_r = 0`, `z = 0`, one designated witness `(0,{g₀})`;
`τ = (0, {(0,{g₀,g₁,d₁}), (0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,e₀}), (1,{g₀,g₁,d₁}), (1,{g₀,g₁,d₁,e₀}),
(1,{g₀,e₀}), (0,{g₀})})`. -/
def exAll : Scheme8 :=
  ⟨false, {(false, {g0, g1, d1}), (false, {g0, g1, d1, e0}), (false, {g0, g1, e0}),
    (true, {g0, g1, d1}), (true, {g0, g1, d1, e0}), (true, {g0, e0}), (false, {g0})},
    true, false, false, [(false, {g0})], Dl.all⟩

/-- The numbers of `exAll`: (K1), the book's `T''(Σ)`, the witness designated, `e = 1`,
`N₂ = 1`, `λ = 1/4` (4 forbidden patterns of 16; 2 sets `A` of 4 with `s(A) ∉ T`), in the
abstract and the book's form; the type differs from the one with `δ = none`. -/
theorem exAll_book : exAll.dat.Tcomp = exAll.T ∧ exAll.Tbook = exAll.T ∧
    exAll.s7.des ⟨1, by decide⟩ = true ∧
    exAll.dat.e.ne = 1 ∧ exAll.s7.eBook = 1 ∧ exAll.dat.e.d.N2 = 1 ∧ exAll.s7.N2book = 1 ∧
    exAll.dat.e.d.nForb = 4 ∧ exAll.s7.lamBookNum = 2 ∧
    ({ exAll with δ := Dl.none } : Scheme8).dat.Tcomp ≠ exAll.T := by decide +kernel

/-- **Theorem 227(b) for `exAll`** on the window `[5/2, 9]`: `P(𝒢_n realises τ) → 1` along all
`n`, and `¬τ̂` is in none of `ML^as`, `ML^d`, `ML^as_A`; the same for the colours exchanged. -/
theorem S227D_exAll :
    ∀ τ ∈ ({(exAll.c, exAll.T), swap3 (exAll.c, exAll.T)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  obtain ⟨hK1, -, -, hne, -, hN2, -, hF, -⟩ := exAll_book
  have hlam : exAll.dat.e.d.lam = 1 / 4 := by
    rw [lam_val hF]; simp [exAll, Scheme8.ι, Scheme8.s7, Scheme7.ι]; norm_num
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  refine S227Db_scheme exAll (θ₁ := 5 / 2) (θ₂ := 9) (by norm_num) (by rw [hne]; norm_num)
    hK1 ?_ ?_
  · rw [hN2, hlam, lt_div_iff₀ hl]
    have : log (2 : ℝ) < log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    push_cast; linarith
  · rw [hN2, hlam, lt_div_iff₀ hl]
    have h1 : log (9 : ℝ) = 2 * log 2 + 2 * log (3 / 2) := by
      rw [show (9 : ℝ) = 2 ^ 2 * (3 / 2) ^ 2 by norm_num, Real.log_mul (by norm_num)
        (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have h2 := log_ge' (x := 3 / 2) (by norm_num)
    have h3 := Real.log_two_gt_d9
    rw [h1]; norm_num at h2 ⊢; nlinarith

/-! ## Part (c) -/

/-- **Theorem 227(c)** for abstract data with present blocks. -/
theorem S227Dc (hwf : f.WF8) {θ : ℝ} (hθ : 0 < θ) (hW : 1 < θ * wsh f.e)
    (hf : 0 < fH3 f.e.d θ) (hg : GenericC f.e θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RFD f θ)))
      atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFD f θ) ∧
    IsCentral (RFD f θ) ⟨ctrC f.e, ctrC_valid f.e θ⟩ ∧
    tp3 (RFD f θ) (VFC f.e θ) ⟨.role f.e.d.r, trivial⟩ = (f.e.d.col f.e.d.r, f.Tcomp) ∧
    Formula.neg (hat3 (f.e.d.col f.e.d.r, f.Tcomp)) ∉ s203Lam (1 / 2) ℕ :=
  ⟨s227dc_maps hwf hθ hf hW hg, s227dc_not_absent hwf hθ hf hW hg, centralD θ,
    s227dc_type hwf hθ hf hW hg, s227dc_notMem_Lam hwf hθ hf hW hg⟩

/-- **Theorem 227(c) for a scheme** (any `δ`): `θ > 2^e`, (K1), (K2), `θ` generic. -/
theorem S227Dc_scheme (σ : Scheme8) {θ : ℝ} (hθ : (2 : ℝ) ^ σ.dat.e.ne < θ)
    (hK1 : σ.dat.Tcomp = σ.T)
    (hK2 : (σ.dat.e.d.N2 : ℝ) < (1 + log θ - θ * σ.dat.e.d.lam) / log 2)
    (hg : GenericC σ.dat.e θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) =>
      MapsOnto (rel E) (RFD σ.dat θ))) atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFD σ.dat θ) ∧
    IsCentral (RFD σ.dat θ) ⟨ctrC σ.dat.e, ctrC_valid σ.dat.e θ⟩ ∧
    tp3 (RFD σ.dat θ) (VFC σ.dat.e θ) ⟨.role σ.dat.e.d.r, trivial⟩ = (σ.c, σ.T) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ s203Lam (1 / 2) ℕ := by
  have e' : ((σ.dat.e.d.col σ.dat.e.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227Dc σ.dat_wf (lt_trans (by positivity) hθ) ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2) hg

lemma exAll_generic : GenericC exAll.dat.e ((11 : ℕ) / (4 : ℕ) : ℝ) := by
  have hs : Fintype.card exAll.ι = 2 := by simp [exAll, Scheme8.ι, Scheme8.s7, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for `exAll`** (`δ = all`, `θ = 11/4`): the frame `𝓕''` (with the arrows from
the classes of `S` to the designated witness) is the image of `𝒢_{n_k}` with probability tending
to `1` along `⌈(11/4) k 2^k⌉`; it is not absent; it has a central point; `r` has the type `τ`;
so `¬τ̂ ∉ Λ`. -/
theorem S227Dc_exAll :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk (11 / 4) k) =>
      MapsOnto (rel E) (RFD exAll.dat (11 / 4)))) atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFD exAll.dat (11 / 4)) ∧
    IsCentral (RFD exAll.dat (11 / 4)) ⟨ctrC exAll.dat.e, ctrC_valid exAll.dat.e (11 / 4)⟩ ∧
    tp3 (RFD exAll.dat (11 / 4)) (VFC exAll.dat.e (11 / 4)) ⟨.role exAll.dat.e.d.r, trivial⟩ =
      (exAll.c, exAll.T) ∧
    Formula.neg (hat3 (exAll.c, exAll.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, -, hne, -, hN2, -, hF, -⟩ := exAll_book
  have hlam : exAll.dat.e.d.lam = 1 / 4 := by
    rw [lam_val hF]; simp [exAll, Scheme8.ι, Scheme8.s7, Scheme7.ι]; norm_num
  have hgen : GenericC exAll.dat.e (11 / 4) := by
    have := exAll_generic; norm_num at this; exact this
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  refine S227Dc_scheme exAll (θ := 11 / 4) (by rw [hne]; norm_num) hK1 ?_ hgen
  rw [hN2, hlam, lt_div_iff₀ hl]
  have : log (2 : ℝ) < log (11 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  push_cast; linarith

end Modal.S227D
