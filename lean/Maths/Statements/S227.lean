import Maths.Random.S227Scheme
import Maths.Random.S226Swap
import Maths.Statements.S223

/-!
# S227 (monograph Theorem 14.20, `\stno{227}`): colouring the points that the independent set
misses

Source: `thesis/statements/227-colouring-the-points-that-the-independent-set-misses.md` and the
monograph, chapter 14 (Definition 14.19, Theorem 14.20, Lemma 14.21). `p = 1/2`. Types with one
variable: `Maths/Random/S236Types.lean` (`T1`, `T2`, `T3`, `tp3`, `hat3`); `g₀, g₁, d₁` from
`Maths/Statements/S209.lean`, `e₀ = (0, {0})`.

## The statement

A *scheme* `Σ = (r_S, x_r, z, W_Σ, δ)` for `τ = (c, T)` describes the configuration of Theorem 223
without `G`: an independent set `S` of `k` points of type `d₁`, the point `r`, an auxiliary point
`z`, and a witness for each `σ ∈ W_Σ`. The valuation is true on `S`, on the special points of
colour 1, and on the set `W` of the outside points that no point of `S` and no excluded special
point sees. Its numbers are `e` (excluded special points), `N₂`, `λ` and the set `T''(Σ)`.

**Theorem 227.** If `θ > 2^e`, (K1) `T''(Σ) = T` and (K2) `(1 + ln θ - θλ)/ln 2 > N₂`, then
(a) along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` realises `τ` tends to 1, so
`¬τ̂ ∉ ML^as`;
(b) if (K2) holds on an interval of `θ > 2^e` of ratio more than 2, this holds along all `n`, and
`¬τ̂` is in none of `ML^d`, `ML^as_A`;
(c) for generic `θ`, the frame `𝓕''_{Σ,θ}` has a partition with probability tending to 1 along
`n_k` and realises `τ` at `r`, so `¬τ̂ ∉ Λ`.
The same holds for the type with the colours exchanged.

## In Lean

* **General criterion** for abstract data `e : Dat7 ι` (`Maths/Random/S227Dat.lean`: Theorem
  223's abstract data `Dat ι` for the configuration, (X1)–(X5), plus the excluded roles `exc`;
  the structural condition `WF7`, decidable): `S227a`, `S227b`, for the type
  `τ = (col r, Tcomp)`, with `θ > 2^e` as `1 < θ · wsh e` (`wsh e = 2^{-e}`, `wsh_eq`), (K2) as
  `0 < fH3 e.d θ` (Theorem 223's function, `k2_iff`), and the colour exchange (`swap3`).
* **For schemes** (`Scheme7.dat`, `Maths/Random/S227Scheme.lean`, with `δ ∈ {rand, none}`):
  `S227a_scheme`, `S227b_scheme`, with (K1) as `Σ.dat.Tcomp = T`, `θ > 2^e` with
  `e = Σ.dat.ne`, (K2) literally with `λ = Σ.dat.d.lam`, `N₂ = Σ.dat.d.N2`. `WF7` holds for every
  scheme (`Scheme7.dat_wf`). The book's `T''(Σ)`, `e`, `N₂`, `λ` are written out literally
  (`Scheme7.Tbook`, `eBook`, `N2book`, `lamBook`) and agree with the abstract ones on the examples
  (`decide`); the general identity is **not** proved (as for Theorems 223 and 226).
* **Examples** (types and schemes from `thesis/scripts/thm227_check.py`'s `criterion`; all
  hypotheses by `decide` and elementary bounds on `ln`):
  - `exTau1`: the book's instance `τ₁ = (0, {(0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁})})`
    (`r_S = 0`, `x_r = 1`, no witnesses; `e = 1`, `λ = 1/2`, `N₂ = 0`), window `[5/2, 26/5]`:
    `S227_tau1`, (b): `P(𝒢_n realises τ₁) → 1` along all `n`, `¬τ̂₁` in none of `ML^as`, `ML^d`,
    `ML^as_A`; the same for the colours exchanged;
  - `exS` (`r_S = 1`, `x_r = 0`: 2-types of points of `S` and of `W`; an excluded witness), (b);
  - `exZ` (the point `z` and a witness with `e₀`; `e = 3`, `λ = 1/8`), (b) on `[9, 30]`;
  - `exN2` (a witness of colour 1 with `e₀`; `N₂ = 1`, `e = 3`), (a) at `θ = 9`;
  - `exC1` (`r` of colour 1, `e = 0`, so `W` = the points `S` misses), (b) on `[6/5, 26/5]`.
  `t₀` of Theorem 222 is **not** among the types of Theorem 227 (every bulk 2-type contains `g₁`).

## How the proof differs from the book's

* **The configuration and the second moment** are Theorem 223's with `h = 0` (`Dat`, `D`,
  `ex_Y2_le`, `Rr_le` reused unchanged): the event `D_Z` is the same; only the valuation (true
  also on `W`) and the good events differ. So Lemma 1 (Lemma 14.21) is Theorem 223's Lemma 1
  verbatim, as the book says.
* **Roles ordered**, as in Theorem 223's formalisation (`ρ : ι → Fin n` injective).
* **Lemma 2** (`Good7`, `pr_bad7`): all bounds are products over the outside points given `D_Z`
  (Theorem 223's `pr_prod`), now also with the *column* arrows `S → v` and `u → v` (`u` not a
  role), which are fair coins outside every pattern. (W1) for the outside points is proved by
  conditioning on `W = W₀` (`pr_w1_miss`: the arrows `u → W₀` are fair coins, so `u` misses `W₀`
  with probability `2^{-|W₀|}`), with `|W| ≥ k + ⌊k/q⌋` by Chebyshev (factorial moments
  `pr_D_inW`; the book: Chernoff). (W1) for the roles that are not excluded follows from (W2).
  "No point of `W` is small" (`pr_w0`) is a union bound `N · 2 · 4^{-k}`. (S6) for the points of
  `S` seen by `r` (`pr_h6S`) uses the arrows `r → a`, `a → p`, which `D_Z` does not see.
  Instead of the book's "classes of expected size `Θ(k)`", every pattern of arrows to and from the
  roles is required (as in Theorem 223's formalisation).
* **The type of `r`** (`tp3_r7`) is computed in general for the abstract data; the 2-type of a
  witness is the one it actually has (`t2role`), so the book's "its 2-type is `σ`" is the
  comparison `Tcomp = Tbook` (checked on the examples).
* **Uniformity.** Every bound is a function of `k` alone for all `n` in the window, which gives
  (a) and (b) at once. Only limits are verified; no rates.

## Not formalised

* **(c)**, the frame `𝓕''_{Σ,θ}` (Theorem 224's frame with the extra classes `W_A`): Theorem 224's
  formalisation builds its frame from classes of points that are determined by their *patterns*;
  the classes `W_A` are determined also by the arrows from `S` (column arrows), and the bulk must
  be sorted by the classes `W_A` it misses, which needs a new partition lemma with the conditioning
  on `W` used above. So `¬τ̂ ∉ Λ` is **not** verified here.
* `δ = all` (a block of *present* prescribed arrows `S → p`; Theorem 223's `D_Z` has only absent
  blocks inside `Z`); schemes with `δ = all` are not covered.
* The count of 12,849 normal forms (computer search, not by `native_decide`); the general identity
  of the book's formulas with the abstract ones; admissibility is not needed in the abstract
  criterion (the abstract `Tcomp` contains the 2-types that actually occur).
-/

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S226 Finset Real Filter Topology
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι}

/-- (K2) in the book's form is `fH3 > 0`. -/
lemma k2_iff (d : Dat ι) (θ : ℝ) :
    (d.N2 : ℝ) < (1 + log θ - θ * d.lam) / log 2 ↔ 0 < fH3 d θ := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hl, fH3]
  constructor <;> intro h <;> linarith

/-! ## The general criterion -/

/-- **Theorem 227(a)** for abstract data: along `n_k = ⌈θ k 2^k⌉`, `P(𝒢_{n_k}` realises
`τ = (col r, Tcomp)) → 1`, and `¬τ̂ ∉ ML^as`; the same for the colours exchanged. -/
theorem S227a (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hW : 1 < θ * wsh e) (hf : 0 < fH3 e.d θ) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (e.d.col e.d.r, e.Tcomp) E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 (e.d.col e.d.r, e.Tcomp)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (swap3 (e.d.col e.d.r, e.Tcomp))) ∉ MLas (1 / 2) ℕ := by
  have h := s227a hwf hθ hf hW
  have hs : Tendsto (fun k : ℕ => pr (1 / 2) (fun x : St ⌈θ * k * 2 ^ k⌉₊ =>
      ¬ RealisesX (swap3 (e.d.col e.d.r, e.Tcomp)) x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => pr_nonneg (by norm_num) (by norm_num) _)
      (fun _ => pr_not_realises_swap_le _) h
  exact ⟨tendsto_one_of h, notMem_MLas_of_sub _ (ceil_tendsto hθ)
    (h.congr fun k => (Pn_neg_hat3 _ _).symm), notMem_MLas_of_sub _ (ceil_tendsto hθ)
    (hs.congr fun k => (Pn_neg_hat3 _ _).symm)⟩

/-- **Theorem 227(b)** for abstract data: on a window `[θ₁, θ₂]`, `θ₂ > 2θ₁`, `θ₁ > 2^e`, with
(K2) at both ends, `P(𝒢_n realises τ) → 1` along all `n`, and `¬τ̂` is in none of `ML^as`,
`ML^d`, `ML^as_A` (`A` infinite); the same for the colours exchanged. -/
theorem S227b (hwf : e.WF7) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hW : 1 < θ₁ * wsh e) (hf1 : 0 < fH3 e.d θ₁) (hf2 : 0 < fH3 e.d θ₂) :
    ∀ τ ∈ ({(e.d.col e.d.r, e.Tcomp), swap3 (e.d.col e.d.r, e.Tcomp)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  have h := s227b hwf h0 h12 hf1 hf2 hW
  have hs : Tendsto (fun n : ℕ => pr (1 / 2) (fun x : St n =>
      ¬ RealisesX (swap3 (e.d.col e.d.r, e.Tcomp)) x)) atTop (𝓝 0) :=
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

/-! ## For schemes -/

namespace Scheme7

variable (σ : Scheme7)

lemma dat_wf : σ.dat.WF7 := ⟨fun j h => by simp only [dat, pre] at h ⊢; simp [h]⟩

lemma col_r : σ.dat.d.col σ.dat.d.r = σ.c := by simp [dat, pre, col, r]

end Scheme7

/-- **Theorem 227(a) for a scheme**: `θ > 2^e`, (K1), (K2). -/
theorem S227a_scheme (σ : Scheme7) {θ : ℝ} (hθ : (2 : ℝ) ^ σ.dat.ne < θ)
    (hK1 : σ.dat.Tcomp = σ.T) (hK2 : (σ.dat.d.N2 : ℝ) < (1 + log θ - θ * σ.dat.d.lam) / log 2) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (σ.c, σ.T) E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (swap3 (σ.c, σ.T))) ∉ MLas (1 / 2) ℕ := by
  have e' : ((σ.dat.d.col σ.dat.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227a σ.dat_wf (lt_trans (by positivity) hθ) ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2)

/-- **Theorem 227(b) for a scheme**: on a window `[θ₁, θ₂]` with `θ₂ > 2θ₁` and `θ₁ > 2^e`. -/
theorem S227b_scheme (σ : Scheme7) {θ₁ θ₂ : ℝ} (h12 : 2 * θ₁ < θ₂)
    (hθ : (2 : ℝ) ^ σ.dat.ne < θ₁) (hK1 : σ.dat.Tcomp = σ.T)
    (hK2₁ : (σ.dat.d.N2 : ℝ) < (1 + log θ₁ - θ₁ * σ.dat.d.lam) / log 2)
    (hK2₂ : (σ.dat.d.N2 : ℝ) < (1 + log θ₂ - θ₂ * σ.dat.d.lam) / log 2) :
    ∀ τ ∈ ({(σ.c, σ.T), swap3 (σ.c, σ.T)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  have e' : ((σ.dat.d.col σ.dat.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227b σ.dat_wf (lt_trans (by positivity) hθ) h12 ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2₁) ((k2_iff _ _).1 hK2₂)

/-! ## Examples -/

lemma log_ge' {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ log x := by
  have := Real.one_sub_inv_le_log_of_pos hx; rwa [one_div]

lemma log_four : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- `ln (26/5) > 8/5`. -/
lemma log_26_5 : (8 / 5 : ℝ) < log (26 / 5) := by
  have h1 : log (26 / 5 : ℝ) = log 4 + log (13 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := log_ge' (x := 13 / 10) (by norm_num)
  have h3 := Real.log_two_gt_d9
  rw [h1, log_four]; norm_num at h2 ⊢; linarith

/-- (K2) with `λ = 1/2`, `N₂ = 0` on `[5/2, 26/5]`. -/
lemma k2_half {θ : ℝ} (h : θ = 5 / 2 ∨ θ = 26 / 5) :
    ((0 : ℕ) : ℝ) < (1 + log θ - θ * (1 / 2)) / log 2 := by
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  push_cast
  refine div_pos ?_ hl
  rcases h with rfl | rfl
  · have := log_ge' (x := 5 / 2) (by norm_num); linarith
  · have := log_26_5; linarith

/-- The book's instance: `τ₁ = (0, {(0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁})})`, `r_S = 0`, `x_r = 1`,
`z = 0`, no witnesses. -/
def exTau1 : Scheme7 :=
  ⟨false, {(false, {g0, g1, d1, e0}), (false, {g0, g1, d1})}, false, true, false, [], false⟩

/-- The book's numbers of `τ₁`: (K1), `e = 1`, `N₂ = 0`, `λ = 1/2` (two forbidden patterns out
of four; two sets `A` out of two with `s(A) ∉ T`), in the abstract and the book's form. -/
theorem exTau1_book : exTau1.dat.Tcomp = exTau1.T ∧ exTau1.Tbook = exTau1.T ∧
    exTau1.dat.ne = 1 ∧ exTau1.eBook = 1 ∧ exTau1.dat.d.N2 = 0 ∧ exTau1.N2book = 0 ∧
    exTau1.dat.d.nForb = 2 ∧ exTau1.lamBookNum = 2 := by decide +kernel

/-- **The smallest type left open by Theorems 220–226 is realised** (Theorem 227(b) for `τ₁` on
the window `[5/2, 26/5]`): `P(𝒢_n realises τ₁) → 1` along all `n`, and `¬τ̂₁` is in none of
`ML^as`, `ML^d`, `ML^as_A`; the same for the colours exchanged. -/
theorem S227_tau1 :
    ∀ τ ∈ ({(exTau1.c, exTau1.T), swap3 (exTau1.c, exTau1.T)} : Set T3),
      Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesE τ E)) atTop (𝓝 1) ∧
      Formula.neg (hat3 τ) ∉ MLas (1 / 2) ℕ ∧ Formula.neg (hat3 τ) ∉ MLd (1 / 2) ℕ ∧
      ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 τ) ∉ MLasA (1 / 2) A ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := exTau1_book
  have hlam : exTau1.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [exTau1, Scheme7.ι]; norm_num
  refine S227b_scheme exTau1 (θ₁ := 5 / 2) (θ₂ := 26 / 5) (by norm_num) (by rw [hne]; norm_num)
    hK1 ?_ ?_
  · rw [hN2, hlam]; exact k2_half (Or.inl rfl)
  · rw [hN2, hlam]; exact k2_half (Or.inr rfl)

/-- `r_S = 1`, `x_r = 0`: `τ = (0, {(0,{g₀,d₁}), (0,{g₀,g₁,d₁}), (1,{g₀,g₁,d₁}), (1,{g₀})})` with
an excluded witness `(0,{g₀,d₁})`; the 2-types `(1,{g₀,g₁,d₁})` of `W` and `(1,{g₀})` of `S`. -/
def exS : Scheme7 :=
  ⟨false, {(false, {g0, d1}), (false, {g0, g1, d1}), (true, {g0, g1, d1}), (true, {g0})}, true,
    false, false, [(false, {g0, d1})], false⟩

theorem exS_book : exS.dat.Tcomp = exS.T ∧ exS.Tbook = exS.T ∧ exS.dat.ne = 1 ∧
    exS.eBook = 1 ∧ exS.dat.d.N2 = 0 ∧ exS.N2book = 0 ∧ exS.dat.d.nForb = 8 ∧
    exS.lamBookNum = 4 := by decide +kernel

theorem exS_main : Formula.neg (hat3 (exS.c, exS.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (exS.c, exS.T)) ∉ MLd (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := exS_book
  have hlam : exS.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [exS, Scheme7.ι]; norm_num
  have h := S227b_scheme exS (θ₁ := 5 / 2) (θ₂ := 26 / 5) (by norm_num) (by rw [hne]; norm_num)
    hK1 (by rw [hN2, hlam]; exact k2_half (Or.inl rfl))
    (by rw [hN2, hlam]; exact k2_half (Or.inr rfl)) _ (Or.inl rfl)
  exact ⟨h.2.1, h.2.2.1⟩

/-- The point `z` and a witness with `e₀`:
`τ = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁}), (0,{g₀,g₁,e₀})})`, `x_r = 1`,
`z = 1`, `W_Σ = [(0,{g₀,d₁,e₀})]`; `e = 3`, `λ = 1/8`, `N₂ = 0`. -/
def exZ : Scheme7 :=
  ⟨false, {(false, {g0, d1, e0}), (false, {g0, g1, d1, e0}), (false, {g0, g1, d1}),
    (false, {g0, g1, e0})}, false, true, true, [(false, {g0, d1, e0})], false⟩

theorem exZ_book : exZ.dat.Tcomp = exZ.T ∧ exZ.Tbook = exZ.T ∧ exZ.dat.ne = 3 ∧
    exZ.eBook = 3 ∧ exZ.dat.d.N2 = 0 ∧ exZ.N2book = 0 ∧ exZ.dat.d.nForb = 8 ∧
    exZ.lamBookNum = 2 := by decide +kernel

theorem exZ_main : Formula.neg (hat3 (exZ.c, exZ.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (exZ.c, exZ.T)) ∉ MLd (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := exZ_book
  have hlam : exZ.dat.d.lam = 1 / 8 := by
    rw [lam_val hF]; simp [exZ, Scheme7.ι]; norm_num
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := S227b_scheme exZ (θ₁ := 9) (θ₂ := 30) (by norm_num) (by rw [hne]; norm_num)
    hK1 (by
      rw [hN2, hlam]; push_cast; refine div_pos ?_ hl
      have := log_ge' (x := 9) (by norm_num); linarith) (by
      rw [hN2, hlam]; push_cast; refine div_pos ?_ hl
      have h1 : log (30 : ℝ) = 4 * log 2 + log (15 / 8) := by
        rw [show (30 : ℝ) = 2 ^ 4 * (15 / 8) by norm_num, Real.log_mul (by norm_num)
          (by norm_num), Real.log_pow]; norm_num
      have h2 := log_ge' (x := 15 / 8) (by norm_num)
      have h3 := Real.log_two_gt_d9
      rw [h1]; norm_num at h2 ⊢; linarith) _ (Or.inl rfl)
  exact ⟨h.2.1, h.2.2.1⟩

/-- `N₂ = 1`: a witness `(1,{g₀,e₀})` of colour 1 without arrows into `S`, and a designated witness
`(0,{g₀})`: `τ = (0, {(0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁}), (0,{g₀}), (1,{g₀,e₀})})`; `e = 3`,
`λ = 1/4`. (a) at `θ = 9`. -/
def exN2 : Scheme7 :=
  ⟨false, {(false, {g0, g1, d1, e0}), (false, {g0, g1, d1}), (false, {g0}), (true, {g0, e0})},
    false, true, false, [(false, {g0}), (true, {g0, e0})], false⟩

theorem exN2_book : exN2.dat.Tcomp = exN2.T ∧ exN2.Tbook = exN2.T ∧ exN2.dat.ne = 3 ∧
    exN2.eBook = 3 ∧ exN2.dat.d.N2 = 1 ∧ exN2.N2book = 1 ∧ exN2.dat.d.nForb = 16 ∧
    exN2.lamBookNum = 4 := by decide +kernel

theorem exN2_main : Formula.neg (hat3 (exN2.c, exN2.T)) ∉ MLas (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := exN2_book
  have hlam : exN2.dat.d.lam = 1 / 4 := by
    rw [lam_val hF]; simp [exN2, Scheme7.ι]; norm_num
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  refine (S227a_scheme exN2 (θ := 9) (by rw [hne]; norm_num) hK1 ?_).2.1
  rw [hN2, hlam, lt_div_iff₀ hl]
  have h1 : log (9 : ℝ) = 2 * log 2 + 2 * log (3 / 2) := by
    rw [show (9 : ℝ) = 2 ^ 2 * (3 / 2) ^ 2 by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log_ge' (x := 3 / 2) (by norm_num)
  have h3 := Real.log_two_gt_d9
  rw [h1]; norm_num at h2 ⊢; nlinarith

/-- `r` of colour 1 with arrows into `S` and no excluded point (`e = 0`, so `W` is the set of the
points that `S` misses): `τ = (1, {(0,{g₀,g₁,d₁}), (1,{g₀,g₁,d₁}), (1,{g₀})})`, `λ = 1/2`. -/
def exC1 : Scheme7 :=
  ⟨true, {(false, {g0, g1, d1}), (true, {g0, g1, d1}), (true, {g0})}, true, false, false, [],
    false⟩

theorem exC1_book : exC1.dat.Tcomp = exC1.T ∧ exC1.Tbook = exC1.T ∧ exC1.dat.ne = 0 ∧
    exC1.eBook = 0 ∧ exC1.dat.d.N2 = 0 ∧ exC1.N2book = 0 ∧ exC1.dat.d.nForb = 2 ∧
    exC1.lamBookNum = 2 := by decide +kernel

theorem exC1_main : Formula.neg (hat3 (exC1.c, exC1.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (exC1.c, exC1.T)) ∉ MLd (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := exC1_book
  have hlam : exC1.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [exC1, Scheme7.ι]; norm_num
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := S227b_scheme exC1 (θ₁ := 6 / 5) (θ₂ := 26 / 5) (by norm_num) (by rw [hne]; norm_num)
    hK1 (by
      rw [hN2, hlam]; push_cast; refine div_pos ?_ hl
      have := Real.log_pos (show (1 : ℝ) < 6 / 5 by norm_num); linarith)
    (by rw [hN2, hlam]; exact k2_half (Or.inr rfl)) _ (Or.inl rfl)
  exact ⟨h.2.1, h.2.2.1⟩

end Modal.S227
