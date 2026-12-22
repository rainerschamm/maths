import Maths.Random.S227CMain
import Maths.Random.S224Gen
import Maths.Statements.S227

/-!
# S227C — Theorem 227(c) (book: Theorem 14.20(c)), `p = 1/2`, schemes with `δ ∈ {rand, none}`

Not reviewed by a person. Parts (a), (b) are in `Maths/Statements/S227.lean`; this file adds
part (c) for the schemes that file covers.

## The statement (book)

(c) For generic `θ` in the range of (a) (`θ > 2^e`, (K2)) the frame `𝓕''_{Σ,θ}` (Theorem 224's
frame for the configuration of Theorem 227: the special points, the classes of `S`, the classes
`N_A` of the points without an arrow into `S`, the classes `W_A` of the points of `W`, and the
bulk sorted by the classes of `S` it hits and by the classes `N_A` and `W_A` it misses) is not
absent: along `n_k = ⌈θ k 2^k⌉` the random frame has an `𝓕''`-partition with probability tending
to `1`. It has a central point and realises `τ` at `r`, so `¬τ̂ ∉ Λ`.

## What is verified

* `S227c` (abstract data `e : Dat7 ι` as in `S227.lean`; hypotheses: `WF7`, `θ > 0`,
  `θ wsh > 1` (the book's `θ > 2^e`), `fH3 e.d θ > 0` (the book's (K2)), `GenericC e θ`):
  1. `P(𝒢_{n_k} ↠ 𝓕''_{Σ,θ}) → 1` along `n_k = ⌈θ k 2^k⌉` (`nk θ k`);
  2. `𝓕''_{Σ,θ}` (`RFC e θ`, a finite frame) is not absent at `p = 1/2`;
  3. it has a central point (`centralC`);
  4. under the valuation `VFC` (true at the classes of `S`, at the classes `W_o` and at the
     special points of colour 1) the point `r` has the type `τ = (col r, Tcomp)`;
  5. `¬τ̂ ∉ Λ` (`s203Lam (1/2) ℕ`, the logic of the finite frames with a central point that are
     not absent).
* `S227c_scheme`: the same for a book scheme `σ : Scheme7` (`δ ∈ {rand, none}`) with (K1)
  `Tcomp = T` and `θ > 2^e`, (K2) in the book's form.
* `genericC_of_nat`: for `θ = a/b` genericity follows from a decidable condition on natural
  numbers; with it the instances
  `S227c_tau1` (the book's `τ₁`, `θ = 11/4`), `S227c_exS` (`θ = 11/4`), `S227c_exZ` (`θ = 11`),
  `S227c_exN2` (`θ = 9`), `S227c_exC1` (`θ = 11/4`): for each of the five example schemes of
  `S227.lean` the frame is not absent, has the type at `r`, and `¬τ̂ ∉ Λ`.

## How the formalisation differs from the book

* **The frame** (`Maths/Random/S227CFrame.lean`). As in Theorem 224's formalisation every
  special point is its own point of the frame, the classes of `S` are indexed by the set of
  roles in `P₀` they see (all `2^{|P₀|}` of them), the classes `N_π` and the bulk carry the
  profile `o` (arrows to the roles). New: the classes `W_o` (points with an arrow into `S`, no
  arrow from `S` and none from an excluded role, with profile `o`; the book's `W_A`), and the
  bulk labels `(K, o, M, N)` with `N` the set of classes `W_o` missed. Arrows: Theorem 224's
  table, and `role j → W_o` iff `j` is not excluded; `S`-class `→ W_o` never; `N_π → W_o`
  always; `W_o →` role `j` iff `o j`; `W_o →` every class of `S`, `N_π`, `W_{o'}` and every bulk
  label; bulk `(K, o, M, N) → W_{o'}` iff `o' ∉ N`.
* **Genericity** (`GenericC`): `δ(K, M, N) = (q - |K|)/q + θ ω'(M) + θ ω_W(N) ≠ 1` for *all*
  nonempty `K ⊆` parts, `M ⊆ Π` and all `N` (with `ω_W(o) = 2^{-s} 2^{-s} 2^{s-e}`, the share of
  the patterns with profile `o` and no arrow from an excluded role; the book's
  `ω'(W_A) = 2^{-e-|P|}` per class). This excludes finitely many `θ`, as in the book. A bulk
  label is admissible iff `δ < 1`.
* **A single frame, limit 1.** No family of frames and no pigeonhole: for generic `θ` the one
  frame `𝓕''_{Σ,θ}` has a partition with probability tending to `1`.
* **Proof** (`S227CKey`, `S227CFail`, `S227CFail2`, `S227CSize`, `S227CLim`, `S227CMain`).
  The event of Theorem 227 (`D_Z ∧ Good7`), Theorem 224's event `H_Z` (`Modal.S224.Hev`, used as
  proved there: `lemmaB`) and a new event `HevC` together give the partition
  (`partitionC`, deterministic). `P(D_Z ∧ ¬ HevC) ≤ P(D_Z) · o(1)` is proved as Theorem 224's
  Lemma B, by conditioning on a key extended by the class `W_o` of every outside point
  (`keyC`): given the key the event is a product over the outside points of events on the
  pattern of the point and on the arrows from `S` to it (`cndC_iff`), all other arrows are fair
  coins. The sizes of the classes `W_o` are controlled by Chebyshev (factorial moments
  `pr_D_inWo`; the book: Chernoff). A free point (arrow into `S`, not in `W`) with a given label
  is produced with an arrow from `S` (probability `≥ 1/2`), which keeps it outside `W`.
  The second moment is Theorem 223's (`ex_Y2_le`), unchanged.
* Only limits are verified, no rates.

## Not verified

* `δ = all` (not in `Scheme7`; neither (a), (b) nor (c)).
* The count of 12,849 normal forms; the identity of the book's formulas with the abstract ones
  in general ((K1) is a hypothesis, checked by `decide` on the examples in `S227.lean`).
* The colour-exchanged type in (c) (it follows by exchanging the valuation; not stated here).
-/

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset Real Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι}

/-! ## The general theorem -/

/-- **Theorem 227(c)** for abstract data. -/
theorem S227c (hwf : e.WF7) {θ : ℝ} (hθ : 0 < θ) (hW : 1 < θ * wsh e) (hf : 0 < fH3 e.d θ)
    (hg : GenericC e θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RFC e θ)))
      atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFC e θ) ∧
    IsCentral (RFC e θ) ⟨ctrC e, ctrC_valid e θ⟩ ∧
    tp3 (RFC e θ) (VFC e θ) ⟨.role e.d.r, trivial⟩ = (e.d.col e.d.r, e.Tcomp) ∧
    Formula.neg (hat3 (e.d.col e.d.r, e.Tcomp)) ∉ s203Lam (1 / 2) ℕ :=
  ⟨s227c_maps hwf hθ hf hW hg, s227c_not_absent hwf hθ hf hW hg, centralC e θ,
    s227c_type hwf hθ hf hW hg, s227c_notMem_Lam hwf hθ hf hW hg⟩

/-- **Theorem 227(c) for a scheme** (`δ ∈ {rand, none}`): `θ > 2^e`, (K1), (K2), `θ` generic. -/
theorem S227c_scheme (σ : Scheme7) {θ : ℝ} (hθ : (2 : ℝ) ^ σ.dat.ne < θ)
    (hK1 : σ.dat.Tcomp = σ.T) (hK2 : (σ.dat.d.N2 : ℝ) < (1 + log θ - θ * σ.dat.d.lam) / log 2)
    (hg : GenericC σ.dat θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) =>
      MapsOnto (rel E) (RFC σ.dat θ))) atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFC σ.dat θ) ∧
    IsCentral (RFC σ.dat θ) ⟨ctrC σ.dat, ctrC_valid σ.dat θ⟩ ∧
    tp3 (RFC σ.dat θ) (VFC σ.dat θ) ⟨.role σ.dat.d.r, trivial⟩ = (σ.c, σ.T) ∧
    Formula.neg (hat3 (σ.c, σ.T)) ∉ s203Lam (1 / 2) ℕ := by
  have e' : ((σ.dat.d.col σ.dat.d.r, σ.dat.Tcomp) : T3) = (σ.c, σ.T) := by
    rw [σ.col_r, hK1]
  rw [← e']
  exact S227c σ.dat_wf (lt_trans (by positivity) hθ) ((one_lt_wsh_iff _ _).2 hθ)
    ((k2_iff _ _).1 hK2) hg

/-! ## A decidable sufficient condition for genericity -/

variable (e) in
/-- The number of patterns `(o, i)` with `o ∈ N` and no arrow from an excluded role. -/
def nW (N : Finset (ι → Bool)) : ℕ :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
    fun z => z.1 ∈ N ∧ ∀ j, e.exc j = true → z.2 j = false).card

lemma wW_eq (N : Finset (ι → Bool)) : wW e N = nW e N / 4 ^ Fintype.card ι := by
  classical
  unfold wW ww shareP nW
  rw [← Finset.sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := N) (fun z hz => (mem_filter.1 hz).2.1)]
  push_cast
  refine Finset.sum_congr rfl fun o ho => ?_
  congr 1
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e', h⟩; exact ⟨⟨by rw [e']; exact ho, h⟩, e'⟩
  · rintro ⟨⟨-, h⟩, e'⟩; exact ⟨e', h⟩

lemma nW_le (N : Finset (ι → Bool)) : nW e N ≤ 4 ^ Fintype.card ι := by
  unfold nW
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ← mul_pow]
  norm_num

/-- **A decidable sufficient condition for genericity**, for `θ = a/b`. -/
theorem genericC_of_nat {a b : ℕ} (hb : 0 < b)
    (h : ∀ j, j < (parts e.d).card + 1 → ∀ m, m < 2 * 4 ^ Fintype.card ι + 1 → 1 ≤ j →
      a * m * (parts e.d).card ≠ j * b * 4 ^ Fintype.card ι) :
    GenericC e ((a : ℝ) / b) := by
  intro K M N hK hKp _ heq
  have hq := parts_card_pos e.d
  have hj : 1 ≤ K.card := Finset.card_pos.2 hK
  have hjq : K.card ≤ (parts e.d).card := card_le_card hKp
  refine h K.card (by omega) (nM e.d M + nW e N)
    (by have := nM_le (d := e.d) M; have := nW_le (e := e) N; omega) hj ?_
  unfold delC del at heq
  rw [wM_eq, wW_eq] at heq
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h4 : (0 : ℝ) < 4 ^ Fintype.card ι := by positivity
  have e1 : (a : ℝ) / b * ((nM e.d M + nW e N : ℕ) / 4 ^ Fintype.card ι) =
      K.card / (parts e.d).card := by
    push_cast
    have : (a : ℝ) / b * ((nM e.d M + nW e N) / 4 ^ Fintype.card ι) =
        (a : ℝ) / b * (nM e.d M / 4 ^ Fintype.card ι) +
        (a : ℝ) / b * (nW e N / 4 ^ Fintype.card ι) := by ring
    rw [this]; linarith
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)] at e1
  have e2 : ((a * (nM e.d M + nW e N) * (parts e.d).card : ℕ) : ℝ) =
      ((K.card * b * 4 ^ Fintype.card ι : ℕ) : ℝ) := by
    push_cast; push_cast at e1; linarith
  exact_mod_cast e2

/-- At most `2^s` parts. -/
lemma parts_le8 (hs : Fintype.card ι ≤ 3) : (parts e.d).card ≤ 8 := by
  rw [card_parts]
  have h1 : (P0 e.d).card ≤ Fintype.card ι := card_le_univ _
  calc 2 ^ (P0 e.d).card ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 8 := by norm_num

/-- Genericity for `θ = a/b` when `a` divides none of the numbers `j b 4^s`, `1 ≤ j ≤ 8`
(at most three special points). -/
theorem genericC_of_dvd {a b : ℕ} (hb : 0 < b) (hs : Fintype.card ι ≤ 3)
    (h : ∀ j, j < 9 → 1 ≤ j → ¬ a ∣ j * b * 4 ^ Fintype.card ι) :
    GenericC e ((a : ℝ) / b) :=
  genericC_of_nat hb fun j hj m _ hj1 heq =>
    h j (by have := parts_le8 (e := e) hs; omega) hj1
      ⟨m * (parts e.d).card, by rw [← heq]; ring⟩

/-! ## The examples of `S227.lean` -/

/-- (K2) with `λ = 1/2`, `N₂ = 0` at `θ = 11/4`. -/
lemma k2_half_c : ((0 : ℕ) : ℝ) < (1 + log (11 / 4 : ℝ) - 11 / 4 * (1 / 2)) / log 2 := by
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  push_cast
  refine div_pos ?_ hl
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 4 by norm_num)
  norm_num at this ⊢
  linarith

lemma exTau1_generic : GenericC Modal.S227.exTau1.dat ((11 : ℕ) / (4 : ℕ) : ℝ) := by
  have hs : Fintype.card Modal.S227.exTau1.ι = 1 := by simp [Modal.S227.exTau1, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for `τ₁`** (`θ = 11/4`): the frame `𝓕''` of `τ₁` is the image of
`𝒢_{n_k}` with probability tending to `1` along `⌈(11/4) k 2^k⌉`; it is not absent; it has a
central point; `r` has the type `τ₁`; so `¬τ̂₁ ∉ Λ`. -/
theorem S227c_tau1 :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk (11 / 4) k) =>
      MapsOnto (rel E) (RFC Modal.S227.exTau1.dat (11 / 4)))) atTop (𝓝 1) ∧
    ¬ Absent (1 / 2) (RFC Modal.S227.exTau1.dat (11 / 4)) ∧
    IsCentral (RFC Modal.S227.exTau1.dat (11 / 4))
      ⟨ctrC Modal.S227.exTau1.dat, ctrC_valid Modal.S227.exTau1.dat (11 / 4)⟩ ∧
    tp3 (RFC Modal.S227.exTau1.dat (11 / 4)) (VFC Modal.S227.exTau1.dat (11 / 4))
      ⟨.role Modal.S227.exTau1.dat.d.r, trivial⟩ =
      (Modal.S227.exTau1.c, Modal.S227.exTau1.T) ∧
    Formula.neg (hat3 (Modal.S227.exTau1.c, Modal.S227.exTau1.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := Modal.S227.exTau1_book
  have hlam : Modal.S227.exTau1.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [Modal.S227.exTau1, Scheme7.ι]; norm_num
  have hgen : GenericC Modal.S227.exTau1.dat (11 / 4) := by
    have := exTau1_generic; norm_num at this; exact this
  exact S227c_scheme Modal.S227.exTau1 (θ := 11 / 4) (by rw [hne]; norm_num) hK1
    (by rw [hN2, hlam]; exact k2_half_c) hgen

lemma exS_generic : GenericC Modal.S227.exS.dat ((11 : ℕ) / (4 : ℕ) : ℝ) := by
  have hs : Fintype.card Modal.S227.exS.ι = 2 := by simp [Modal.S227.exS, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for the scheme `exS`** (`θ = 11/4`). -/
theorem S227c_exS :
    ¬ Absent (1 / 2) (RFC Modal.S227.exS.dat (11 / 4)) ∧
    tp3 (RFC Modal.S227.exS.dat (11 / 4)) (VFC Modal.S227.exS.dat (11 / 4))
      ⟨.role Modal.S227.exS.dat.d.r, trivial⟩ = (Modal.S227.exS.c, Modal.S227.exS.T) ∧
    Formula.neg (hat3 (Modal.S227.exS.c, Modal.S227.exS.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := Modal.S227.exS_book
  have hlam : Modal.S227.exS.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [Modal.S227.exS, Scheme7.ι]; norm_num
  have hgen : GenericC Modal.S227.exS.dat (11 / 4) := by
    have := exS_generic; norm_num at this; exact this
  have h := S227c_scheme Modal.S227.exS (θ := 11 / 4) (by rw [hne]; norm_num) hK1
    (by rw [hN2, hlam]; exact k2_half_c) hgen
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma exZ_generic : GenericC Modal.S227.exZ.dat ((11 : ℕ) / (1 : ℕ) : ℝ) := by
  have hs : Fintype.card Modal.S227.exZ.ι = 3 := by simp [Modal.S227.exZ, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for the scheme `exZ`** (`θ = 11`). -/
theorem S227c_exZ :
    ¬ Absent (1 / 2) (RFC Modal.S227.exZ.dat 11) ∧
    tp3 (RFC Modal.S227.exZ.dat 11) (VFC Modal.S227.exZ.dat 11)
      ⟨.role Modal.S227.exZ.dat.d.r, trivial⟩ = (Modal.S227.exZ.c, Modal.S227.exZ.T) ∧
    Formula.neg (hat3 (Modal.S227.exZ.c, Modal.S227.exZ.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := Modal.S227.exZ_book
  have hlam : Modal.S227.exZ.dat.d.lam = 1 / 8 := by
    rw [lam_val hF]; simp [Modal.S227.exZ, Scheme7.ι]; norm_num
  have hgen : GenericC Modal.S227.exZ.dat 11 := by
    have := exZ_generic; norm_num at this; exact this
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := S227c_scheme Modal.S227.exZ (θ := 11) (by rw [hne]; norm_num) hK1 (by
    rw [hN2, hlam]; push_cast; refine div_pos ?_ hl
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 by norm_num)
    norm_num at this ⊢; linarith) hgen
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma exN2_generic : GenericC Modal.S227.exN2.dat ((9 : ℕ) / (1 : ℕ) : ℝ) := by
  have hs : Fintype.card Modal.S227.exN2.ι = 3 := by simp [Modal.S227.exN2, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for the scheme `exN2`** (`θ = 9`). -/
theorem S227c_exN2 :
    ¬ Absent (1 / 2) (RFC Modal.S227.exN2.dat 9) ∧
    tp3 (RFC Modal.S227.exN2.dat 9) (VFC Modal.S227.exN2.dat 9)
      ⟨.role Modal.S227.exN2.dat.d.r, trivial⟩ = (Modal.S227.exN2.c, Modal.S227.exN2.T) ∧
    Formula.neg (hat3 (Modal.S227.exN2.c, Modal.S227.exN2.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := Modal.S227.exN2_book
  have hlam : Modal.S227.exN2.dat.d.lam = 1 / 4 := by
    rw [lam_val hF]; simp [Modal.S227.exN2, Scheme7.ι]; norm_num
  have hgen : GenericC Modal.S227.exN2.dat 9 := by
    have := exN2_generic; norm_num at this; exact this
  have hl : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := S227c_scheme Modal.S227.exN2 (θ := 9) (by rw [hne]; norm_num) hK1 (by
    rw [hN2, hlam, lt_div_iff₀ hl]
    have h1 : log (9 : ℝ) = 2 * log 2 + 2 * log (3 / 2) := by
      rw [show (9 : ℝ) = 2 ^ 2 * (3 / 2) ^ 2 by norm_num, Real.log_mul (by norm_num)
        (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have h3 := Real.log_two_gt_d9
    rw [h1]; norm_num at h2 ⊢; nlinarith) hgen
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

lemma exC1_generic : GenericC Modal.S227.exC1.dat ((11 : ℕ) / (4 : ℕ) : ℝ) := by
  have hs : Fintype.card Modal.S227.exC1.ι = 1 := by simp [Modal.S227.exC1, Scheme7.ι]
  refine genericC_of_dvd (by norm_num) (by omega) ?_
  rw [hs]
  decide

/-- **Theorem 227(c) for the scheme `exC1`** (`θ = 11/4`). -/
theorem S227c_exC1 :
    ¬ Absent (1 / 2) (RFC Modal.S227.exC1.dat (11 / 4)) ∧
    tp3 (RFC Modal.S227.exC1.dat (11 / 4)) (VFC Modal.S227.exC1.dat (11 / 4))
      ⟨.role Modal.S227.exC1.dat.d.r, trivial⟩ = (Modal.S227.exC1.c, Modal.S227.exC1.T) ∧
    Formula.neg (hat3 (Modal.S227.exC1.c, Modal.S227.exC1.T)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨hK1, -, hne, -, hN2, -, hF, -⟩ := Modal.S227.exC1_book
  have hlam : Modal.S227.exC1.dat.d.lam = 1 / 2 := by
    rw [lam_val hF]; simp [Modal.S227.exC1, Scheme7.ι]; norm_num
  have hgen : GenericC Modal.S227.exC1.dat (11 / 4) := by
    have := exC1_generic; norm_num at this; exact this
  have h := S227c_scheme Modal.S227.exC1 (θ := 11 / 4) (by rw [hne]; norm_num) hK1
    (by rw [hN2, hlam]; exact k2_half_c) hgen
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Modal.S227C
