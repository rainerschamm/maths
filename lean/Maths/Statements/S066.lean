import Maths.Random.S066Sum
import Maths.Random.S069Main
import Maths.Random.S067Sum
import Maths.Random.S068Lim

/-!
# S65–S70 (monograph chapter 4, section `sec:sub-configurations`): the cut-off theorems

Sources: `thesis/statements/065-weighted-independent-sets.md` to `070-cut-off-chain.md` and the
monograph, chapter 4, Lemma `lem:weighted-sums` and Theorems `thm:cut-off-piece`,
`thm:cut-off-cluster`, `thm:two-seeds`, `thm:isolated-pair`, `thm:cut-off-chain`.

Frames are finite (`Fintype`), with a central point `x` (`IsCentral RF x`); "non-central" means
`≠ x`. An `ℱ`-partition of `𝒢_n` is a surjective p-morphism (`MapsOnto (rel E) RF`); "almost
surely no `ℱ`-partition" is `Absent p RF`. The frames of the source's tables are
`s017codeFrame 4 code` (`some i` is `y_{i+1}`, `none` is `x`).

## S65 = Lemma 65 (`lem:weighted-sums`), `Maths/Random/S065Sum.lean` — verified, every `p`

* `s065_general`: the book's statement. For `0 < q < 1`, `ψ` with
  `ψ(γ) ≤ A + B ln⁺ γ - θγ` (`A, B ≥ 0`, `θ > 0`) and any `M` with `1 + ln γ + ψ(γ) ≤ M` for all
  `γ > 0` (so `M = sup` gives the book), and every integer `r ≥ 0`: there is `C` such that for
  all large `n`, `∑_{k=1}^{n} a_k (1+U_k)^r e^{L ψ(U_k/L)} ≤ exp(L M + C (log(L+2))²)`.
  (`r` is an integer; the book allows real `r ≥ 0`, never used with a non-integer `r`.)
* `s065_sum_le`: the "in particular" form with an explicit bound for every `n`:
  `∑_{k=1}^{n} a_k (1+U_k)^r e^{-θU_k} ≤ 2^r (L (L+r)^r e^{(L+r) ln(1/θ)} + e)` (error `O(log L)`).
  This is the form the theorems below use.
* The binomial facts (`E[ρ^X]`, `E[X^r ρ^X]`) are used through `s066_pgf`, `s066_pgf_le` and
  `s066_zpow_le` (`Maths/Random/S066Tools.lean`).

## S66 = Theorem 66 (`thm:cut-off-piece`) — verified at `p = 1/2`

`S066`: if `s, c, t` are distinct non-central points with `N_s = {s, c, t}` (so `s` has no loop),
`c` without a host and `t ↛ c` (`S066Hyp`), then `ℱ` is absent at `p = 1/2`, for every number
`m ≥ 3` of non-central points (`λ = (2m+1)/(2m+2) ≥ 7/8`; the book writes the proof for
`m ≥ 4` and covers `m = 3` in a remark). `S066_frames`: the seven frames 4919, 5591, 7095,
13627, 13691, 30011, 30075 satisfy the hypotheses (`decide`) and are absent. Limit only.
Route: the book's three cases `t = 1, 2, ≥ 3` (`Maths/Random/S066Sum.lean`); the binomial
moments by a generating function with `ρ = 17/32` instead of `(1+U)^r e^{-U/2}`.

## S67 = Theorem 67 (`thm:cut-off-cluster`) — verified at `p = 1/2`

`S067`: distinct non-central `s, t, w` with `N_s = {s, t}`, `w` without a host, `s ↛ w`, and
`t ↛ w` or `w ↛ t` (`S067Hyp`): absent at `p = 1/2`, every `m ≥ 3`. `S067_frames`: 15677, 15741,
16189. Limit only. **Different route** for `|T| ≥ 3`: a first moment over subsets `Q₀` of
exactly `k₀` points of the cluster of `w` replaces the book's Chernoff bound, and for `|T| = 2`
the pattern of the arrows from `S` into `T` (factor `(3/4)^k ≤ (1+U) n^{-1/4}`) replaces the
Chernoff factor `R(k, 2)`; so the book's suprema `-0.0799, -0.357, -0.297` are not used.

## S68 = Theorem 68 (`thm:two-seeds`) — verified for every `0 < p < 1`

`S068`: distinct `s, s', t` with `N_s = {s, t}`, `N_{s'} = {s', t}` (`S068Hyp`): absent for every
`0 < p < 1` (any frame; no central point used). `S068_frame`: 30171. **Limit only**; the book
claims `n^{-1+o(1)}`, the proof here gives `O(n^{-3/4} (log n)^4)` plus an exponentially small
term (not stated as a theorem). Route: exact probability for a pair `(S, S')` by rows, a cut at
`K = ⌈L⌉ + 1` through the independent `K`-sets, and a fixed `θ = (1 - q^{k₁})β` close to `1`.

## S69 = Theorem 69 (`thm:isolated-pair`) — verified for every `0 < p < 1`

`S069` (`Maths/Random/S069Main.lean`) and `S069_frames`: the four frames 7607, 40375, 15671,
38845. Limit only (rate not verified). The book's proof: the expected number of triples is at
most `(1 + q^{2k₀}/p²)^n` times the expected number of pairs of type 2 of S22.

## S70 = Theorem 70 (`thm:cut-off-chain`) — **not formalised**

Not attempted beyond planning: its bound `(3+o(1))/L` (even the limit) needs the
Stirling-type main-range analysis of the book (`a_k P(X=c) 2^{-k-c} ≤ C(k+c,k) 2^{-(k+c)}
Pois(k+c; U_k)`, a peak bound `1/√(k+c)`, and the `y = 2` term with the factor `(3/4)^{m'}`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-! ## The number of non-central points -/

lemma s066_m_ge {X : Type*} [Fintype X] [DecidableEq X] {x a b c : X} (ha : a ≠ x)
    (hb : b ≠ x) (hc : c ≠ x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ (univ.filter fun y => y ≠ x).card := by
  have hsub : ({a, b, c} : Finset X) ⊆ univ.filter fun y => y ≠ x := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    simp only [mem_filter, mem_univ, true_and]
    rcases hy with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]),
    card_singleton] at this
  exact this

/-- `k₀ = s017k0 (1/2) m n` tends to infinity. -/
lemma s066_k0_ev (m : ℕ) (K : ℕ) : ∀ᶠ n : ℕ in atTop, K ≤ s017k0 (1 / 2) m n := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl2 : 0 < -Real.log (1 - 1 / 2 : ℝ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, Real.log_inv, neg_neg]
    exact Real.log_pos (by norm_num)
  have hlam := s017_lam_pos m
  have h : Tendsto (fun n : ℕ => s017lam m * Real.log n / (-Real.log (1 - 1 / 2 : ℝ))) atTop
      atTop := by
    refine Tendsto.atTop_div_const hl2 ?_
    exact hlog.const_mul_atTop hlam
  filter_upwards [h.eventually_ge_atTop (K : ℝ)] with n hn
  have := s017_k0_lo (1 / 2) m n
  exact_mod_cast hn.trans this

/-! ## Theorem 66 -/

/-- **Theorem 66** (`thm:cut-off-piece`): at `p = 1/2`, `ℱ` is absent. -/
theorem S066 {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s c t : X}
    (hx : IsCentral RF x) (H : S066Hyp RF x s c t) : Absent (1 / 2 : ℝ) RF := by
  set m := (univ.filter fun y => y ≠ x).card with hmdef
  have hm : 3 ≤ m := s066_m_ge H.hsx H.hcx H.htx H.hsc H.hst H.hct
  have hA := s066_EA_tendsto (p := 1 / 2) (by norm_num) (by norm_num) m (by omega)
  have hB := s066_B_tendsto hm
  have hc := hA.add hB
  rw [add_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun n => prob_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [eventually_ge_atTop 1, s066_k0_ev m 20] with n hn hk
  refine (s066_prob_le hx H (s017k0 (1 / 2) m n) n).trans (add_le_add le_rfl ?_)
  exact s066_triple_le hk hn

/-- **Theorem 66**, logic form: `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`. -/
theorem S066_chi {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s c t : X}
    (hx : IsCentral RF x) (H : S066Hyp RF x s c t) :
    chi RF ∈ MLas (1 / 2 : ℝ) X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S066 hx H),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-- The seven frames of Theorem 66 satisfy its hypotheses (`(s, c, t)` from the source's table). -/
theorem S066_frames_hyp :
    S066Hyp (s017codeFrame 4 4919) none (some 2) (some 1) (some 3) ∧
    S066Hyp (s017codeFrame 4 5591) none (some 1) (some 2) (some 3) ∧
    S066Hyp (s017codeFrame 4 7095) none (some 2) (some 1) (some 3) ∧
    S066Hyp (s017codeFrame 4 13627) none (some 3) (some 1) (some 2) ∧
    S066Hyp (s017codeFrame 4 13691) none (some 3) (some 1) (some 2) ∧
    S066Hyp (s017codeFrame 4 30011) none (some 3) (some 1) (some 2) ∧
    S066Hyp (s017codeFrame 4 30075) none (some 3) (some 1) (some 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold s017IsHost; decide, by decide⟩

/-- **Corollary**: the seven frames are absent at `p = 1/2`. -/
theorem S066_frames : ∀ code ∈ ({4919, 5591, 7095, 13627, 13691, 30011, 30075} : Finset ℕ),
    Absent (1 / 2 : ℝ) (s017codeFrame 4 code) := by
  intro code hcode
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := S066_frames_hyp
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S066 (s017codeFrame_central 4 _) h1
  · exact S066 (s017codeFrame_central 4 _) h2
  · exact S066 (s017codeFrame_central 4 _) h3
  · exact S066 (s017codeFrame_central 4 _) h4
  · exact S066 (s017codeFrame_central 4 _) h5
  · exact S066 (s017codeFrame_central 4 _) h6
  · exact S066 (s017codeFrame_central 4 _) h7

/-! ## Theorem 67 -/

/-- **Theorem 67** (`thm:cut-off-cluster`): at `p = 1/2`, `ℱ` is absent. -/
theorem S067 {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s t w : X}
    (hx : IsCentral RF x) (H : S067Hyp RF x s t w) : Absent (1 / 2 : ℝ) RF := by
  set m := (univ.filter fun y => y ≠ x).card with hmdef
  have hm : 3 ≤ m := s066_m_ge H.hsx H.htx H.hwx H.hst H.hsw H.htw
  have hA := s066_EA_tendsto (p := 1 / 2) (by norm_num) (by norm_num) m (by omega)
  have hc := (hA.add s067_A_tendsto).add (s067_BB_tendsto hm)
  rw [add_zero, add_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun n => prob_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [eventually_ge_atTop 1, s066_k0_ev m 4] with n hn hk
  refine (s067_prob_le hx H (s017k0 (1 / 2) m n) n).trans ?_
  have := s067_B_le hk hn
  linarith

/-- **Theorem 67**, logic form: `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`. -/
theorem S067_chi {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s t w : X}
    (hx : IsCentral RF x) (H : S067Hyp RF x s t w) :
    chi RF ∈ MLas (1 / 2 : ℝ) X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S067 hx H),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-- The three frames of Theorem 67 satisfy its hypotheses (`s = y₄`, `t = y₂`, `w = y₃`). -/
theorem S067_frames_hyp :
    S067Hyp (s017codeFrame 4 15677) none (some 3) (some 1) (some 2) ∧
    S067Hyp (s017codeFrame 4 15741) none (some 3) (some 1) (some 2) ∧
    S067Hyp (s017codeFrame 4 16189) none (some 3) (some 1) (some 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by unfold s017IsHost; decide, by decide, by decide⟩

/-- **Corollary**: the three frames are absent at `p = 1/2`. -/
theorem S067_frames : ∀ code ∈ ({15677, 15741, 16189} : Finset ℕ),
    Absent (1 / 2 : ℝ) (s017codeFrame 4 code) := by
  intro code hcode
  obtain ⟨h1, h2, h3⟩ := S067_frames_hyp
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl
  · exact S067 (s017codeFrame_central 4 _) h1
  · exact S067 (s017codeFrame_central 4 _) h2
  · exact S067 (s017codeFrame_central 4 _) h3

/-! ## Theorem 68 -/

/-- **Theorem 68** (`thm:two-seeds`): for every `0 < p < 1`, `ℱ` is absent (any frame; no
central point is needed). -/
theorem S068 {X : Type*} {RF : X → X → Prop} {s s' t : X} (H : S068Hyp RF s s' t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : Absent p RF := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (s068_tendsto hp0 hp1)
    (fun n => prob_nonneg hp0.le hp1.le _) fun n => ?_
  exact s068_prob_le H hp0.le hp1.le (s068K p n) n

/-- Frame 30171 satisfies the hypotheses of Theorem 68 (`s = y₂`, `s' = y₄`, `t = y₃`). -/
theorem S068_frame_hyp : S068Hyp (s017codeFrame 4 30171) (some 1) (some 3) (some 2) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Corollary**: frame 30171 is absent for every `0 < p < 1`. -/
theorem S068_frame {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Absent p (s017codeFrame 4 30171) :=
  S068 S068_frame_hyp hp0 hp1

/-! ## Theorem 69: the frames -/

/-- The four frames of Theorem 69 satisfy its hypotheses (`(r, q', t)` from the source's
table). -/
theorem S069_frames_hyp :
    S069Hyp (s017codeFrame 4 7607) none (some 1) (some 2) (some 3) ∧
    S069Hyp (s017codeFrame 4 40375) none (some 1) (some 2) (some 3) ∧
    S069Hyp (s017codeFrame 4 15671) none (some 1) (some 2) (some 3) ∧
    S069Hyp (s017codeFrame 4 38845) none (some 2) (some 3) (some 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by unfold s017IsHost; decide,
      by unfold s017IsHost; decide, by decide, by decide, by decide⟩

/-- **Corollary**: the four frames are absent for every `0 < p < 1`. -/
theorem S069_frames {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ code ∈ ({7607, 40375, 15671, 38845} : Finset ℕ), Absent p (s017codeFrame 4 code) := by
  intro code hcode
  obtain ⟨h1, h2, h3, h4⟩ := S069_frames_hyp
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl | rfl
  · exact S069 (s017codeFrame_central 4 _) h1 hp0 hp1
  · exact S069 (s017codeFrame_central 4 _) h2 hp0 hp1
  · exact S069 (s017codeFrame_central 4 _) h3 hp0 hp1
  · exact S069 (s017codeFrame_central 4 _) h4 hp0 hp1

end Modal.Random
