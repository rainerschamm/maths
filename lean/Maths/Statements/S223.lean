import Maths.Random.S223Book
import Maths.Statements.S222

/-!
# S223 (monograph Theorem 14.4, `\stno{223}`): a realisation criterion for 3-types

Source: `thesis/statements/223-a-realisation-criterion.md` and the monograph, chapter 14.
`p = 1/2`. Types with one variable: `Maths/Random/S236Types.lean` (`T1`, `T2`, `T3`, `tp3`,
`hat3`); `g₀, g₁, d₁` from `Maths/Statements/S209.lean`, `e₀ = (0, {0})`.

## The statement

A *scheme* `Σ = (h, r_S, r_G, W)` for `τ = (c, T)` (`Scheme`, with `τ` stored in it) describes the
configuration: an independent set `S` of `k` points, `h` points `G` of colour 1, the point `r`,
and a witness for each `σ ∈ W`. Its numbers are `λ`, `m_e`, `N₂` and the set `T(Σ, θ)`.

**Theorem 223.** If (H1) `T(Σ, θ) = T`, (H2) `m_e > 0`, `θ m_e ≠ 1`, (H3)
`(1 + ln θ - θλ)/ln 2 > N₂`, then
(a) along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` realises `τ` tends to 1, so
`¬τ̂ ∉ ML^as`;
(b) if (H1) to (H3) hold on `[θ₁, θ₂]` with `θ₂ > 2θ₁`, the probability tends to 1 along all `n`,
so `¬τ̂` is in none of `ML^d`, `ML^as_A` (`A` infinite).

## In Lean

* **General criterion** for any abstract data `d : Dat ι` (`Maths/Random/S223Dat.lean`; the
  structural conditions `WF`, decidable): `S223_window`, `S223a`, `S223b` and the corollaries
  `S223a_notMem_MLas`, `S223b_notMem_MLas`, `S223b_notMem_MLd`, `S223b_notMem_MLasA`, for the
  type `τ = (col r, Tcomp small)`.
* **For schemes** (`Scheme.dat`, `Maths/Random/S223Scheme.lean`; `WF` holds for every scheme with
  `m_e > 0`, `Scheme.dat_wf`): `S223a_scheme`, `S223b_scheme`, with (H1) as
  `Σ.dat.Tcomp small = T`, `small = decide (θ m_e < 1)`, and `λ, m_e, N₂` as the probabilities
  `Σ.dat.lam`, `Σ.dat.me` and the count `Σ.dat.N2`. The book's formulas `Tbook`, `lamBook`,
  `meBook`, `N2book` (`Maths/Random/S223Book.lean`) are written out literally and agree with
  them on the examples below (`decide`); in general they agree by the computation in the book
  (`λ` and `m_e` are the probabilities of the same sets of patterns, by profiles); this general
  identity is **not** proved in Lean.
* **Examples** (all hypotheses by `decide` and elementary bounds on `ln`):
  - `t₀` of Theorem 222 (`h = 0`, `r_S = 0`, `W = ∅`; `λ = m_e = 1/2`, `N₂ = 0`) on
    `[5/2, 51/10]`: `S223_t0` re-derives **Theorem 222(a)** (`P(𝒢_n realises t₀) → 1` along all
    `n`), and `¬t̂₀ ∉ ML^d`;
  - `exS` (`r_S = 1`, regime `θ m_e < 1`, window `[1/2, 19/10]`): (b);
  - `exG` (`h = 1`, `r_G = 1`, `θ = 9/2`) and `exW` (a witness of colour 1, `θ = 9/2`): (a).

## How the proof differs from the book's

* **Roles ordered.** Configurations are `(S, ρ)` with `ρ : ι → Fin n` injective (the roles
  `G ∪ P` labelled), which multiplies `Y` by a constant and leaves `E[Y²]/E[Y]²` unchanged.
* **Lemma 1.** The overlap of prescribed arrows is bounded by `i² + ∑_{j ∈ Q} (ℓ_j i + s)`
  (`card_inter_PreSet_le`; the book: `i² + i c_Q + a₀`): the `a₀` arrows among roles are charged
  `s = |G ∪ P|` per role of `Z'` in `Z`, which factorises over the roles and is absorbed into the
  same factors `(k+s)/n` as the book's. The sum over `Z'` is bounded by summing over all maps
  `ρ'` (`sum_rho`) and the `k`-sets by `|S' ∩ Z|` (`sum_inter_le'`). The three ranges are the
  book's: `i = 0`, small overlaps `i ≤ k - L` (`L = 2 log₂ k + 2`) with a geometric bound, large
  overlaps with the first moment, where (H3) enters as `f(θ) ≥ 2δ` on the window (`Rest_le`; by
  concavity of `f`, (H3) at the two endpoints suffices: `f_lower`).
* **Lemma 2.** All "fair coin" and binomial arguments are products over the outside points
  (`pr_prod`): given `D_Z` the patterns are independent. (S3) is proved *annealed* (no
  concentration of `|E|` needed); (S4) uses Chebyshev for `|E|` (factorial moments `pr_D_inE`)
  and conditioning on `E = E₀` as a comparison of two products (`pr_bulk_miss`, `pr_pat_E`). In
  the regime `θ m_e < 1` the bound `M = k` for `|E|` suffices (the book: `(θ m_e + ε)k`); in the
  regime `θ m_e > 1`, `m = k + ⌊k/q⌋` with `qγ ≥ 4`. (S1) for the roles follows from (S2).
  Instead of the book's (S1) "every profile with an arrow from `r`", every pattern of arrows to and
  from the roles is required (`Good`).
* **The type of `r`** (`tp3_r`) is computed in general for the abstract data.
* **Uniformity.** Every bound is a function of `k` alone for all `n` in the window
  (`Rmaj`, `gL`, `gS`), which gives (a) and (b) at once.
* Only limits are verified; no rates.

## Not formalised

(c) (the computer search over the 65,761 normal forms; not by `native_decide`); the remark
"the same holds for the types obtained by exchanging the colours"; the general identity of the
book's formulas for `T(Σ, θ)`, `λ`, `m_e`, `N₂` with the abstract ones (checked on the examples).

## A referee remark

The book's scheme allows any 2-types `σ ∈ W` containing `g₀`; the proof's claim "its 2-type is
`σ`" needs `σ ⊆ {g₀, g₁, d₁, e₀}` (a witness sees only these 1-types). With the abstract data this
is automatic: `Tcomp` contains the 2-type the witness actually has, and (H1) compares with it.
-/

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-! ## Logic -/

lemma notMem_MLas_of_sub {φ : Formula ℕ} (nk : ℕ → ℕ) (hnk : Tendsto nk atTop atTop)
    (h : Tendsto (fun k => Pn (1 / 2) (nk k) φ) atTop (𝓝 0)) : φ ∉ MLas (1 / 2) ℕ := fun hφ =>
  absurd (tendsto_nhds_unique h (hφ.comp hnk)) (by norm_num)

lemma prob_realises_eq (τ : T3) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => RealisesE τ E) =
      1 - pr (1 / 2) (fun x : St n => ¬ RealisesX τ x) := by
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesE τ E)
  rw [prob_not_realisesE] at this; linarith

lemma tendsto_one_of {f : ℕ → ℕ} {τ : T3}
    (h : Tendsto (fun k => pr (1 / 2) (fun x : St (f k) => ¬ RealisesX τ x)) atTop (𝓝 0)) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (f k) => RealisesE τ E)) atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at this
  exact this.congr fun k => (prob_realises_eq τ (f k)).symm

lemma ceil_tendsto {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun k : ℕ => ⌈θ * k * 2 ^ k⌉₊) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨⌈b / θ⌉₊, fun k hk => ?_⟩
  have h1 : (b : ℝ) / θ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (b : ℝ) ≤ θ * k := by rwa [div_le_iff₀ hθ, mul_comm] at h1
  have h4 : (b : ℝ) ≤ θ * k * 2 ^ k := by
    have : (0 : ℝ) ≤ θ * k := by positivity
    nlinarith
  exact_mod_cast h4.trans (Nat.le_ceil _)

/-! ## The general criterion -/

/-- **Theorem 223, in a window** (the core): see `s223_window`. -/
theorem S223_window (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      θ₁ * k * 2 ^ k ≤ n → (n : ℝ) ≤ θ₂ * k * 2 ^ k →
        prob (1 / 2) (fun E : Config n => ¬ RealisesE (d.col d.r, d.Tcomp small) E) ≤ g k := by
  obtain ⟨g, hg, hev⟩ := s223_window hwf h0 h12 hf1 hf2 hreg
  exact ⟨g, hg, hev.mono fun k hk n h1 h2 => by rw [prob_not_realisesE]; exact hk n h1 h2⟩

/-- **Theorem 223(a)**: along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` realises
`τ = (col r, Tcomp small)`, `small = (θ m_e < 1)`, tends to `1`. -/
theorem S223a (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hne : θ * d.me ≠ 1) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (d.col d.r, d.Tcomp (decide (θ * d.me < 1))) E)) atTop (𝓝 1) :=
  tendsto_one_of (s223a hwf hθ hf hne)

/-- **Theorem 223(a)**: `¬τ̂ ∉ ML^as`. -/
theorem S223a_notMem_MLas (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ)
    (hne : θ * d.me ≠ 1) :
    Formula.neg (hat3 (d.col d.r, d.Tcomp (decide (θ * d.me < 1)))) ∉ MLas (1 / 2) ℕ :=
  notMem_MLas_of_sub _ (ceil_tendsto hθ)
    ((s223a hwf hθ hf hne).congr fun k => (Pn_neg_hat3 _ _).symm)

/-- **Theorem 223(b)**: on a window with `θ₂ > 2θ₁`, `P(𝒢_n realises τ) → 1`. -/
theorem S223b (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n =>
      RealisesE (d.col d.r, d.Tcomp small) E)) atTop (𝓝 1) :=
  tendsto_one_of (f := id) (s223b hwf h0 h12 hf1 hf2 hreg)

lemma S223b_Pn (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 (d.col d.r, d.Tcomp small)))) atTop
      (𝓝 0) :=
  (s223b hwf h0 h12 hf1 hf2 hreg).congr fun n => (Pn_neg_hat3 _ _).symm

/-- **Theorem 223(b)**: `¬τ̂` is in none of `ML^as`, `ML^d`, `ML^as_A` (`A` infinite). -/
theorem S223b_notMem (hwf : d.WF) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂)
    (hf1 : 0 < fH3 d θ₁) (hf2 : 0 < fH3 d θ₂) {small : Bool}
    (hreg : (small = false ∧ 1 < d.me * θ₁) ∨ (small = true ∧ θ₂ * d.me < 1)) :
    Formula.neg (hat3 (d.col d.r, d.Tcomp small)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (d.col d.r, d.Tcomp small)) ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (d.col d.r, d.Tcomp small)) ∉ MLasA (1 / 2) A ℕ :=
  have h := S223b_Pn hwf h0 h12 hf1 hf2 hreg
  ⟨Modal.S211.notMem_MLas_of h, Modal.S211.notMem_MLd_of h,
    fun _ hA => Modal.S211.notMem_MLasA_of h hA⟩

/-! ## For schemes -/

/-- **Theorem 223(a) for a scheme.** -/
theorem S223a_scheme (σ : Scheme) {θ : ℝ} (hθ : 0 < θ)
    (hH1 : σ.dat.Tcomp (decide (θ * σ.dat.me < 1)) = σ.T)
    (hH2 : (∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false) ∧ θ * σ.dat.me ≠ 1)
    (hH3 : 0 < fH3 σ.dat θ) :
    Tendsto (fun k : ℕ => prob (1 / 2) (fun E : Config ⌈θ * k * 2 ^ k⌉₊ =>
      RealisesE (σ.c, σ.T) E)) atTop (𝓝 1) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ := by
  have hwf := σ.dat_wf hH2.1
  have e : ((σ.dat.col σ.dat.r, σ.dat.Tcomp (decide (θ * σ.dat.me < 1))) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hH1]
  rw [← e]
  exact ⟨S223a hwf hθ hH3 hH2.2, S223a_notMem_MLas hwf hθ hH3 hH2.2⟩

/-- **Theorem 223(b) for a scheme.** -/
theorem S223b_scheme (σ : Scheme) {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (h12 : 2 * θ₁ < θ₂) {small : Bool}
    (hH1 : σ.dat.Tcomp small = σ.T) (hme : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false)
    (hreg : (small = false ∧ 1 < σ.dat.me * θ₁) ∨ (small = true ∧ θ₂ * σ.dat.me < 1))
    (hf1 : 0 < fH3 σ.dat θ₁) (hf2 : 0 < fH3 σ.dat θ₂) :
    Tendsto (fun n : ℕ => prob (1 / 2) (fun E : Config n => RealisesE (σ.c, σ.T) E)) atTop
      (𝓝 1) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → Formula.neg (hat3 (σ.c, σ.T)) ∉ MLasA (1 / 2) A ℕ := by
  have hwf := σ.dat_wf hme
  have e : ((σ.dat.col σ.dat.r, σ.dat.Tcomp small) : T3) = (σ.c, σ.T) := by rw [σ.col_r, hH1]
  rw [← e]
  exact ⟨S223b hwf h0 h12 hf1 hf2 hreg, S223b_notMem hwf h0 h12 hf1 hf2 hreg⟩

/-! ## Examples -/

lemma lam_val {a : ℕ} (h : d.nForb = a) : d.lam = a / 4 ^ Fintype.card ι := by rw [Dat.lam, h]
lemma me_val {a : ℕ} (h : d.nE = a) : d.me = a / 4 ^ Fintype.card ι := by rw [Dat.me, h]

lemma log_two_bounds : 0.6931471803 < log 2 ∧ log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- `log x ≥ 1 - 1/x`. -/
lemma log_ge {x : ℝ} (hx : 0 < x) : 1 - 1 / x ≤ log x := by
  have := Real.one_sub_inv_le_log_of_pos hx; rwa [one_div]

/-- The scheme of `t₀` (`h = 0`, `r_S = 0`, `r_G = 0`, `W = ∅`). -/
def sT0 : Scheme := ⟨false, {(false, {g0, d1, e0})}, 0, false, false, []⟩

/-- The book's numbers of `t₀`: `T(Σ, θ) = T` for `θ m_e > 1`, `λ = m_e = 1/2`, `N₂ = 0`. -/
theorem sT0_book : sT0.Tbook false = sT0.T ∧ sT0.dat.Tcomp false = sT0.T ∧
    sT0.lamBook = 1 / 2 ∧ sT0.meBook = 1 / 2 ∧ sT0.N2book = 0 := by decide +kernel

lemma sT0_lam : sT0.dat.lam = 1 / 2 := by
  rw [lam_val (by decide : sT0.dat.nForb = 2)]; simp [sT0, Scheme.ι]; norm_num

lemma sT0_me : sT0.dat.me = 1 / 2 := by
  rw [me_val (by decide : sT0.dat.nE = 2)]; simp [sT0, Scheme.ι]; norm_num

lemma sT0_N2 : sT0.dat.N2 = 0 := by decide

/-- **Theorem 223 re-derives Theorem 222(a)**: `P(𝒢_n realises t₀) → 1` along all `n` (on the
window `[5/2, 51/10]`, ratio `> 2`), and `¬t̂₀` is in none of `ML^as`, `ML^d`, `ML^as_A`. -/
theorem S223_t0 :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Modal.S222.RealisesT0E E)) atTop (𝓝 1) ∧
    phiT0 ∉ MLas (1 / 2) ℕ ∧ phiT0 ∉ MLd (1 / 2) ℕ ∧
    ∀ A : Set ℕ, A.Infinite → phiT0 ∉ MLasA (1 / 2) A ℕ := by
  have hl := log_two_bounds
  have hf1 : 0 < fH3 sT0.dat (5 / 2) := by
    unfold fH3; rw [sT0_lam, sT0_N2]
    have := log_ge (x := 5 / 2) (by norm_num)
    push_cast; nlinarith
  have hf2 : 0 < fH3 sT0.dat (51 / 10) := by
    unfold fH3; rw [sT0_lam, sT0_N2]
    have h1 : log (51 / 10 : ℝ) = log 4 + log (51 / 40) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 := log_ge (x := 51 / 40) (by norm_num)
    push_cast; nlinarith
  have h := S223b_scheme sT0 (θ₁ := 5 / 2) (θ₂ := 51 / 10) (by norm_num) (by norm_num)
    (small := false) sT0_book.2.1 (by decide) (Or.inl ⟨rfl, by rw [sT0_me]; norm_num⟩) hf1 hf2
  exact h

/-- Example (regime `θ m_e < 1`, (b)): `τ_S = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,d₁}), (1,{g₀,e₀})})`
with the scheme `h = 0`, `r_S = 1`, `W = ∅`. -/
def exS : Scheme :=
  ⟨false, {(false, {g0, d1, e0}), (false, {g0, d1}), (true, {g0, e0})}, 0, true, false, []⟩

theorem exS_book : exS.Tbook true = exS.T ∧ exS.dat.Tcomp true = exS.T ∧
    exS.lamBook = 1 / 2 ∧ exS.meBook = 1 / 2 ∧ exS.N2book = 0 := by decide +kernel

theorem exS_main :
    Formula.neg (hat3 (exS.c, exS.T)) ∉ MLas (1 / 2) ℕ ∧
    Formula.neg (hat3 (exS.c, exS.T)) ∉ MLd (1 / 2) ℕ := by
  have hl := log_two_bounds
  have hlam : exS.dat.lam = 1 / 2 := by
    rw [lam_val (by decide : exS.dat.nForb = 2)]; simp [exS, Scheme.ι]; norm_num
  have hme : exS.dat.me = 1 / 2 := by
    rw [me_val (by decide : exS.dat.nE = 2)]; simp [exS, Scheme.ι]; norm_num
  have hN2 : exS.dat.N2 = 0 := by decide
  have hf1 : 0 < fH3 exS.dat (1 / 2) := by
    unfold fH3; rw [hlam, hN2]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    push_cast; nlinarith
  have hf2 : 0 < fH3 exS.dat (19 / 10) := by
    unfold fH3; rw [hlam, hN2]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 19 / 10)
    push_cast; nlinarith
  have h := S223b_scheme exS (θ₁ := 1 / 2) (θ₂ := 19 / 10) (by norm_num) (by norm_num)
    (small := true) exS_book.2.1 (by decide) (Or.inr ⟨rfl, by rw [hme]; norm_num⟩) hf1 hf2
  exact ⟨h.2.1, h.2.2.1⟩

/-- Example with `G` (regime `θ m_e > 1`, (a)):
`τ_G = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,g₁,d₁,e₀}), (1,{g₀,g₁,d₁,e₀})})`, scheme `h = 1`, `r_G = 1`. -/
def exG : Scheme :=
  ⟨false, {(false, {g0, d1, e0}), (false, {g0, g1, d1, e0}), (true, {g0, g1, d1, e0})}, 1, false,
    true, []⟩

theorem exG_book : exG.Tbook false = exG.T ∧ exG.dat.Tcomp false = exG.T ∧
    exG.lamBook = 1 / 2 ∧ exG.meBook = 1 / 4 ∧ exG.N2book = 0 := by decide +kernel

/-- Example with a witness of colour 1 (regime `θ m_e > 1`, (a)):
`τ_W = (0, {(0,{g₀,d₁,e₀}), (0,{g₀,g₁,d₁,e₀}), (1,{g₀,d₁,e₀})})`, scheme `h = 0`,
`W = [(1, {g₀,d₁,e₀})]`. -/
def exW : Scheme :=
  ⟨false, {(false, {g0, d1, e0}), (false, {g0, g1, d1, e0}), (true, {g0, d1, e0})}, 0, false,
    false, [(true, {g0, d1, e0})]⟩

theorem exW_book : exW.Tbook false = exW.T ∧ exW.dat.Tcomp false = exW.T ∧
    exW.lamBook = 1 / 2 ∧ exW.meBook = 1 / 4 ∧ exW.N2book = 0 := by decide +kernel

/-- (a) at `θ = 9/2` for a scheme with `λ = 1/2`, `m_e = 1/4`, `N₂ = 0`. -/
lemma a_at_nine_halves (σ : Scheme) (hT : σ.dat.Tcomp false = σ.T)
    (hme0 : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false)
    (hlam : σ.dat.lam = 1 / 2) (hme : σ.dat.me = 1 / 4) (hN2 : σ.dat.N2 = 0) :
    Formula.neg (hat3 (σ.c, σ.T)) ∉ MLas (1 / 2) ℕ := by
  have hl := log_two_bounds
  have hf : 0 < fH3 σ.dat (9 / 2) := by
    unfold fH3; rw [hlam, hN2]
    have h1 : log (4 : ℝ) ≤ log (9 / 2) := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast; nlinarith
  have hd : decide ((9 / 2 : ℝ) * σ.dat.me < 1) = false := by rw [hme]; norm_num
  have hH1 : σ.dat.Tcomp (decide ((9 / 2 : ℝ) * σ.dat.me < 1)) = σ.T := by rw [hd]; exact hT
  exact (S223a_scheme σ (θ := 9 / 2) (by norm_num) hH1 ⟨hme0, by rw [hme]; norm_num⟩ hf).2

theorem exG_main : Formula.neg (hat3 (exG.c, exG.T)) ∉ MLas (1 / 2) ℕ :=
  a_at_nine_halves exG exG_book.2.1 (by decide)
    (by rw [lam_val (by decide : exG.dat.nForb = 8)]; simp [exG, Scheme.ι]; norm_num)
    (by rw [me_val (by decide : exG.dat.nE = 4)]; simp [exG, Scheme.ι]; norm_num)
    (by decide)

theorem exW_main : Formula.neg (hat3 (exW.c, exW.T)) ∉ MLas (1 / 2) ℕ :=
  a_at_nine_halves exW exW_book.2.1 (by decide)
    (by rw [lam_val (by decide : exW.dat.nForb = 8)]; simp [exW, Scheme.ι]; norm_num)
    (by rw [me_val (by decide : exW.dat.nE = 4)]; simp [exW, Scheme.ι]; norm_num)
    (by decide)

end Modal.S223
