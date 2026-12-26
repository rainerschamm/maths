import Maths.Random.S231SigmaLim
import Maths.Random.S231First

/-!
# S231σ (monograph chapter 14, `\stno{231}`, Theorem 14.40): the book's frames `𝓗^τ_σ`

Source: `thesis/statements/231-the-siblings-of-the-bounded-type.md` and the monograph, chapter 14
(Theorem 14.40(b)). `p = 1/2`. This file closes the gap of `Maths/Statements/S231.lean`, where
part (b) is proved for frames `s231_H f fC fB fr S` built on Theorem 238's labels and "some
admissible set `S`": here it is proved for the book's own frames
`𝓗^τ_σ = s231sg_RF f fy (s231sg_bookS σ)` of `Maths/Random/S231SigmaFrame.lean` (points `ô`, `d̂`,
`D̂_i`, `Ê_i` and the labels `(c, α, β; M_D, M_E, M_K)`; `σ` a sign pattern on the triples
`(M_D, M_E, M_K)`, only its values on the `26` keys matter).

## Statements

* `S231sg_card`: `𝓗^τ_σ` has `82 + 8 N_σ` points (`N_σ ≤ 26` the number of keys with `σ = 1`),
  between `82` and `290`; there are `26` keys.
* `S231sg_b`: for all large `k`, at `n = ⌈2 k 2^k⌉` (`s229b_nstar`), the probability that `𝒢_n`
  maps onto `𝓗^τ_σ` for some `σ` is at least `e^{-36}/1024`, for both types (`f = true`: `τ₂''`,
  any `fy`; `f = false`: `τ₂'`, `fy = false`).
* `S231sg_c`: for some `σ` the frame is not absent (pigeonhole over the finitely many sets
  `s231sg_bookS σ`).
* `S231sg_tau2''`: for some `σ` and every `fy` the frame `s231sg_RF true fy (s231sg_bookS σ)` has a
  central point, realises `τ₂''` at `d̂` (the book's `r̂ = d*`), is not absent and not present,
  has `82 + 8 N_σ` points (between `82` and `290`); and `¬τ̂₂'' ∉ Λ`.
* `S231sg_tau2'`: for some `σ` the frame `s231sg_RF false false (s231sg_bookS σ)` has a central
  point, realises `τ₂'` at `ô` (the book's `r̂ = o*`), is not absent and not present, has
  `82 + 8 N_σ` points; and `¬τ̂₂' ∉ Λ`.

## The proof, and how it differs from the book's

The configurations of Theorem 231 (`D = D₀ ∪ {d*}`, `E = E⁻ ∪ {o*}`, the event `F_ω`), the
second moment of `Y` (`s231_window`), and Paley–Zygmund for the count `W ≤ Y` of good
configurations. No marked point is needed: `r̂` is `d*` or `o*`. The good event
(`Maths/Random/S231SigmaGood.lean`): the prescriptions of `F_ω`; every point outside `U` is a
`K`-point (`→ d*`, no arrow into `D₀`) or has an arrow into `D₀` and one into `E⁻`; the number
of `K`-points between `⌊17k/10⌋` and `⌊23k/10⌋` (Chebyshev); every `D`-, `E`- and `K`-class within
`k/48` of half (`D`, `E`) or a quarter (`K`) of its set (Chebyshev, given `K`); no bulk triple
with `s₀ < s(t) < s₁` (`s₀ = k - 18`, `s₁ = k + l + 30`; anticoncentration); and
* N2: every point of `D₀ ∪ E⁻ ∪ K` has an arrow into both `E`-classes, and every point of
  `(U \ {r̂}) ∪ K` has an arrow into each `K`-class;
* N3: every bulk label has `s(t) ≤ s₀`; N4: every point other than `r̂` has an arrow to a point
  of every bulk label with `s(t) ≤ s₀`.

On that event (`s231sg_maps`) the frame maps onto `𝓗^τ_σ` with `σ_x(t) = [s(t) ≤ s₀]`: the
book's "`σ` is the sign of `s - log n`" with the threshold `s₀` in place of `log n`
(`s231sg_SL_eq`). The constant is `e^{-36}/1024`.

**Findings (for the referee).** (1) The book's frame for `τ₂'` needs the free arrow `ŷ → r̂`
absent (`fy = false`): the configurations of Theorem 231 for `τ₂'` force `d* ↛ o*` (it is a
prescribed absent arrow of `F_ω`), as already in `Maths/Statements/S231.lean`. (2) The book's
`K`-classes are the points with an arrow to `d*`, none into `D \ {d*}` and an arrow into both
`E`-classes. "Every point outside `U` has an arrow into `D`" (part of `F_ω`) is split here into
"`K`-point or an arrow into `D \ {d*}` and one into `E⁻`" (`RowOK`), and the arrows of the
`K`-points into both `E`-classes, and of `D ∪ E⁻ ∪ K` and `U \ {r̂}` into the `K`-classes, are
conditions of the good event (N2). The book states them in (S6) and in its paragraph "Sizes"; so
they are not a gap. (3) The book's (S4), `|s - log n| ≥ 2 log k` on the borderline keys, is
replaced by a gap `(s₀, s₁)` with a fixed threshold `s₀ = k - 18`, so `σ` is the witness of a
pigeonhole rather than the sign of `s - log n`.

## Not formalised

The book's constants `0.0402` and `0.0213`; that `σ` is determined by `n` as the book's sign
pattern (here `σ` is the existential witness of the pigeonhole); the corollary's table counts.
-/

namespace Modal.S231

open Modal.S228 Modal.S229 Modal.S229B Modal.S232 Modal.S235 Modal.Random Modal.S236
  Modal.GenSM Modal.S224 Modal.S238
open Filter Topology Real Finset

/-- **The count of points**: `𝓗^τ_σ` has `82 + 8 N_σ` points, between `82` and `290`, and there
are `26` keys. -/
theorem S231sg_card (σ : s231sg_Tri → Bool) :
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) = 82 + 8 * s231sg_nkey σ ∧
      82 ≤ Fintype.card (s231sg_Pt (s231sg_bookS σ)) ∧
      Fintype.card (s231sg_Pt (s231sg_bookS σ)) ≤ 290 ∧
      (univ.filter s231sg_key).card = 26 :=
  ⟨s231sg_card_points σ, (s231sg_points_range σ).1, (s231sg_points_range σ).2,
    s231sg_card_key⟩

/-- For `τ₂''` the flag `fy` does not change the frame. -/
lemma s231sg_RF_true (fy : Bool) (S : Finset s231sg_Lab) :
    s231sg_RF true fy S = s231sg_RF true false S := by
  have hA : s231sg_A true fy = s231sg_A true false := by
    funext i j
    cases i <;> cases j <;> simp [s231sg_A]
  funext p q
  rcases p with i | l <;> rcases q with j | l' <;> simp only [s231sg_RF, hA]

/-! ## (b) -/

/-- **Theorem 231(b)** for the book's frames, with the constant `e^{-36}/1024`: for all large
`k`, the random frame with `n = ⌈2 k 2^k⌉` points has an `𝓗^τ_σ`-partition for some `σ` with
probability at least `e^{-36}/1024`. -/
theorem S231sg_b (f : Bool) {fy : Bool} (hfy : f = false → fy = false) : ∀ᶠ k : ℕ in atTop,
    exp (-36) / 1024 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        ∃ σ : s231sg_Tri → Bool, MapsOnto (rel E) (s231sg_RF f fy (s231sg_bookS σ))) := by
  filter_upwards [eventually_ge_atTop (2 ^ 60), s229b_eventually_big] with k hk hbig
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have h60 : 60 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  have hkl : 60 * Nat.log 2 k + 1000 ≤ k := by
    have hl := s238_log_big _ h60
    have hsq : Nat.log 2 k + 49 ≤ (Nat.log 2 k + 49) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have hW := s231sg_W_pos (n := s229b_nstar (a + 1)) f hk64 hbig h1 h2 h3 h60 rfl
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, -, hω, hG⟩ := gsm_W_ne_zero hx
  exact s231sg_Good_maps hω hkl hfy hG

/-! ## (c) -/

/-- **Theorem 231(b)** for the book's frames: for some `σ` the frame `𝓗^τ_σ` is not absent. -/
theorem S231sg_c (f : Bool) {fy : Bool} (hfy : f = false → fy = false) :
    ∃ σ : s231sg_Tri → Bool, ¬ Absent (1 / 2) (s231sg_RF f fy (s231sg_bookS σ)) := by
  suffices h : ∃ S : Finset s231sg_Lab, (∃ σ, S = s231sg_bookS σ) ∧
      ¬ Absent (1 / 2) (s231sg_RF f fy S) by
    obtain ⟨S, ⟨σ, rfl⟩, h⟩ := h
    exact ⟨σ, h⟩
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (univ : Finset (Finset s231sg_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 1024 / (M + 1) := by positivity
  have hev : ∀ S : Finset s231sg_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) => (∃ σ, S = s231sg_bookS σ) ∧
        MapsOnto (rel E) (s231sg_RF f fy S)) < exp (-36) / 1024 / (M + 1) := by
    intro S
    by_cases hS : ∃ σ, S = s231sg_bookS σ
    · have := ((hno S hS).comp s229b_nstar_tendsto).eventually (gt_mem_nhds hc)
      filter_upwards [this] with k hk
      exact lt_of_le_of_lt (prob_mono hp hp1 fun E h => h.2) hk
    · refine Eventually.of_forall fun k => ?_
      have h0 : prob (1 / 2) (fun _ : Config (s229b_nstar k) => ¬ True) = 0 := by
        have := prob_add_not (p := (1 / 2 : ℝ)) (fun _ : Config (s229b_nstar k) => True)
        rw [prob_true] at this
        linarith
      exact lt_of_le_of_lt ((prob_mono hp hp1 fun E h => absurd h.1 hS).trans h0.le) hc
  obtain ⟨k, hk1, hk2⟩ := ((S231sg_b f hfy).and (eventually_all.2 hev)).exists
  replace hk1 : exp (-36) / 1024 ≤ prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ S : Finset s231sg_Lab, (∃ σ, S = s231sg_bookS σ) ∧
        MapsOnto (rel E) (s231sg_RF f fy S)) :=
    hk1.trans (prob_mono hp hp1 fun E ⟨σ, hM⟩ => ⟨_, ⟨σ, rfl⟩, hM⟩)
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ S : Finset s231sg_Lab, (∃ σ, S = s231sg_bookS σ) ∧
        MapsOnto (rel E) (s231sg_RF f fy S)) ≤ M * (exp (-36) / 1024 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1 (univ : Finset (Finset s231sg_Lab))
      (fun S (E : Config (s229b_nstar k)) => (∃ σ, S = s231sg_bookS σ) ∧
        MapsOnto (rel E) (s231sg_RF f fy S))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨S, hS⟩ =>
      ⟨S, mem_univ _, hS⟩) h) ?_
    refine (Finset.sum_le_sum fun i _ => (hk2 i).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 1024) (by positivity)
  linarith

/-! ## The two types -/

/-- **Theorem 231 for `τ₂''`, for the book's frames**: for some `σ` and every `fy` the frame
`𝓗^{τ₂''}_σ = s231sg_RF true fy (s231sg_bookS σ)` has a central point, realises `τ₂''` at `d̂`,
is not absent and not present, has `82 + 8 N_σ` points (between `82` and `290`); and
`¬τ̂₂'' ∉ Λ`. -/
theorem S231sg_tau2'' : ∃ σ : s231sg_Tri → Bool, ∀ fy : Bool,
    (∃ x, IsCentral (s231sg_RF true fy (s231sg_bookS σ)) x) ∧
    tp3 (s231sg_RF true fy (s231sg_bookS σ)) (s231sg_VF (s231sg_bookS σ)) (.inl .d) =
      tau2'' ∧
    ¬ Absent (1 / 2) (s231sg_RF true fy (s231sg_bookS σ)) ∧
    ¬ Present (1 / 2) (s231sg_RF true fy (s231sg_bookS σ)) ∧
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) = 82 + 8 * s231sg_nkey σ ∧
    82 ≤ Fintype.card (s231sg_Pt (s231sg_bookS σ)) ∧
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) ≤ 290 ∧
    phiTau2'' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨σ, hA⟩ := S231sg_c true (fy := false) (fun h => absurd h (by decide))
  refine ⟨σ, fun fy => ?_⟩
  rw [s231sg_RF_true fy]
  have hadm := s231sg_bookS_adm σ
  have hc : ∃ x, IsCentral (s231sg_RF true false (s231sg_bookS σ)) x := ⟨_, s231sg_central hadm⟩
  have ht := s231sg_type'' (fy := false) hadm
  obtain ⟨c1, c2, c3, -⟩ := S231sg_card σ
  exact ⟨hc, ht, hA, (S231_cor'' ⟨_, _, ht⟩).2.2, c1, c2, c3, notMem_Lam_of hc hA ht⟩

/-- **Theorem 231 for `τ₂'`, for the book's frames**: for some `σ` the frame
`𝓗^{τ₂'}_σ = s231sg_RF false false (s231sg_bookS σ)` has a central point, realises `τ₂'` at `ô`,
is not absent and not present, has `82 + 8 N_σ` points (between `82` and `290`); and
`¬τ̂₂' ∉ Λ`. -/
theorem S231sg_tau2' : ∃ σ : s231sg_Tri → Bool,
    (∃ x, IsCentral (s231sg_RF false false (s231sg_bookS σ)) x) ∧
    tp3 (s231sg_RF false false (s231sg_bookS σ)) (s231sg_VF (s231sg_bookS σ)) (.inl .o) =
      tau2' ∧
    ¬ Absent (1 / 2) (s231sg_RF false false (s231sg_bookS σ)) ∧
    ¬ Present (1 / 2) (s231sg_RF false false (s231sg_bookS σ)) ∧
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) = 82 + 8 * s231sg_nkey σ ∧
    82 ≤ Fintype.card (s231sg_Pt (s231sg_bookS σ)) ∧
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) ≤ 290 ∧
    phiTau2' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨σ, hA⟩ := S231sg_c false (fy := false) (fun _ => rfl)
  have hadm := s231sg_bookS_adm σ
  have hc : ∃ x, IsCentral (s231sg_RF false false (s231sg_bookS σ)) x :=
    ⟨_, s231sg_central hadm⟩
  have ht := s231sg_type' (fy := false) hadm
  obtain ⟨c1, c2, c3, -⟩ := S231sg_card σ
  exact ⟨σ, hc, ht, hA, (S231_cor' ⟨_, _, ht⟩).2.2, c1, c2, c3, notMem_Lam_of hc hA ht⟩

end Modal.S231
