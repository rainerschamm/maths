import Maths.Random.S231First
import Maths.Random.S231Second
import Maths.Random.S231FLim
import Maths.Statements.S238

/-!
# S231 (monograph chapter 14, `\stno{231}`, Theorem 14.40): the two siblings `τ₂'`, `τ₂''` of
`τ₂`: realised with positive probability in the window, and by frames that are not absent

Source: `thesis/statements/231-the-siblings-of-the-bounded-type.md` (with
`228-three-types-with-a-bounded-first-moment.md` for the structure lemma and the first moment)
and the monograph, chapter 14. `p = 1/2`. Types as in `Maths/Random/S228Prob.lean`:
`A = (0,{g₀,d₁,e₀})`,

  `τ₂' = (0,{A,(1,{g₀})})` (`tau2'`),  `τ₂'' = (1,{A,(0,{g₀})})` (`tau2''`)

(checked against the source). `¬τ̂` is `phiTau2'`, `phiTau2''`.

## The theorem (book)

For `τ ∈ {τ₂', τ₂''}`: (a) `liminf_k p_{n*_k}(τ) ≥ 0.0725…` along `n*_k = ⌈2 k 2^k⌉`, so
`¬τ̂ ∈ ML^d \ ML^as` and `P_n(¬τ̂)` has no limit. (b) There are finite frames `𝓗^τ_σ` (82 to 290
points) with a central point on which `r̂` has the type `τ`; along `n*_k` some `𝓗^τ_σ` has a
partition with probability at least `0.0402` (`τ₂'`), `0.0213` (`τ₂''`) in the limit; so some
`𝓗^τ_σ` is not absent, it is not present, and `¬τ̂ ∉ Λ`.

## What is verified, in three parts

**(1) Theorem 228 for the siblings** (`Maths/Random/S231Prob.lean`, `S231Sum.lean`,
`S231First.lean`): the structure lemma `S231_228a'`, `S231_228a''` (exactly the book's lists of
Theorem 228(a)); the union bound `S231_228b'`, `S231_228b''` with the book's exact summands
`e^{τ₂'}_{k,m}` (`s231_e'`) and `e^{τ₂''}_{k,m}` (`s231_e''`, at `m = j + 1`), each the exact
probability of the book's event for fixed `(D, r, y)` and `E` (both formulae of the book are
confirmed); `S231_228c'`, `S231_228c''`: the sums and `p_n(τ)` tend to `0` along the sizes
outside `s228Exc` (density `0`; the wider exceptional set of Theorem 228 in Lean);
`S231_MLd'`, `S231_MLd''`: `¬τ̂ ∈ ML^d`; `S231_cor'`, `S231_cor''`: a finite frame that realises
the type is not present. The sums are bounded through exact identities with the summands of
Theorem 232 (`m e^{τ₂'}_{k,m} = e^{υ₂}_{k,m}`, and a similar one for `τ₂''` and `υ₃`), not by
the book's steps 1–4. **Not verified**: `sup_n S^τ(n) < ∞`, the bound along `⌈2√2 k 2^k⌉`, the
estimate (E), `¬τ̂ ∉ ML^r ⊕ κ`.

**(2) Theorem 231(a)** (`Maths/Random/S231Defs.lean`, `S231Pair.lean`, `S231Moment.lean`,
`S231Lim.lean`, `S231Second.lean`): `S231_229'`, `S231_229''`: for all large `k`,
`p_{n*_k}(τ) ≥ e^{-28}/448` (`n*_k = k 2^{k+1}`, `s229b_nstar`); `S231_notMem'`,
`S231_notMem''`: `¬τ̂ ∉ ML^as`; `S231_no_limit'`, `S231_no_limit''`: `P_n(¬τ̂)` has no limit.
**The constant `0.0725` is not verified**, only this positive constant. The configurations are
those of Theorem 235 in Lean, `(D₀, E₀, {p}, {q})` with `|D| = k` and one size
`m = k + ⌊log₂ k⌋ + 1` (not a window of sizes of `E`), with the event of Theorem 235 and one
arrow present instead of absent (`p → q` for `τ₂''`: `p = r`, `q = y`; `q → p` for `τ₂'`:
`p = y`, `q = r`). This is stronger than the book's (C1)–(C4): `r` sees no other point of `E`
(`τ₂''`), resp. of `D` (`τ₂'`), and for `τ₂'` the book's free arrow `y → r` is absent. The
second moment is bounded by a constant factor (`E[Y²] ≤ 27 E[Y] + 24 E[Y]²`), not `1 + o(1)`;
in the middle range for `τ₂'` the `n` choices of `r'` are paid by the `k - 1` absent arrows
from `r'` into `D'`, not by the book's fresh arrows into `E' \ (D ∪ E)`, so the book's cases
(i)–(iii) of Lemma 3 for the siblings are not checked as written.

**(3) Theorem 231(b)** (`Maths/Random/S231Frame.lean`, `S231Mark.lean`, `S231FLim.lean`, and
this file), **for a different family of frames and with the constant `e^{-36}/245760`**:

* `s231_H f fC fB fr S` (`f = true`: `τ₂''`; `f = false`: `τ₂'`): the frames. They are **not**
  the book's `𝓗^τ_σ` (points `ô`, `d̂`, two `D`-, two `E`-classes, four `K`-classes `K_{c,α}`
  and bulk labels `(c, α, β, M_D, M_E, M_K)`). They are built with the classes, labels and
  frame construction of Theorem 238 in Lean (`s238_C`, `s238_RF`): the single points `ĉ` (the
  special point in `D`: `r̂` for `τ₂''`, `ŷ` for `τ₂'`), `b̂` (the other special point: `ŷ` for
  `τ₂''`, `r̂` for `τ₂'`) and an **auxiliary marked point** (the class `.r`: a point outside
  `D ∪ E` that sees `ĉ`, `b̂`, every `E`-class and no `D`-class), four `D`-, `E`- and
  `K`-classes each (the points of `D₀`, `E₀`, and of `K`, the points that see `D` only through
  `ĉ`, split by their arrows to the marked point and to `b̂`), and one point `T̂_ℓ` for each
  label `ℓ` (the set of the classes that a bulk point has no arrow into) of a set `S` of
  labels. The table `s231_A f fC fB fr` is that of Theorem 238 for `υ₂` with one more arrow
  (`ĉ → b̂` for `τ₂''`, `b̂ → ĉ` for `τ₂'`); `fC`, `fB`, `fr` are the arrows from `ĉ`, `b̂` and the
  marked point to the marked point. The book's sorting by `c = [r → v]` is not used (every
  point, also `r̂`, sees every bulk class), and for `τ₂'` the free arrow `ŷ → r̂` is absent.
* **(a)** `S231a''`, `S231a'`: for every admissible set `S` of labels (`s238_Adm`: it contains
  the empty label and no label misses all `D`-classes or all `E`-classes) and all `fC fB fr`,
  the frame has a central point, and under the valuation true at `ĉ` and the `D`-classes the
  point `ĉ` has the type `τ₂''`, resp. `b̂` has the type `τ₂'`.
* **(b)** `S231b`: for all large `k`, with probability at least `e^{-36}/245760` the random
  frame with `n*_k` points has an `s231_H f fC fB fr S`-partition for some admissible `S` and
  some `fC fB fr`. (The book: `0.0402`, `0.0213` for its frames; **not verified**.)
* **(c)** `S231c`: some such frame is not absent (pigeonhole over the finitely many `(f, S)`).
  `S231_tau2'`, `S231_tau2''`: it has a central point, realises the type, is not absent and
  not present; `S231_notMem_Lam'`, `S231_notMem_Lam''`: `¬τ̂ ∉ Λ`; `S231_agree'`,
  `S231_agree''`: `¬τ̂` lies in neither `ML^as` nor `Λ` (and in `ML^d`).

The proof of (b) follows Theorem 238 in Lean: a configuration of part (2) with a marked point
`r` outside it (prescribed `m + 2` arrows, chosen by Bonferroni's inequality; `s231_AR`), every
point of `T` a `K`-point or with an arrow into `D₀` and into `E₀` (this is the book's (S3)),
and the shape conditions `s238_ConcF`, `s238_GoodF` of Theorem 238, which hold with
conditional probability near `1` by `s238_shape_fail` (used unchanged: it is general in the
prescribed arrows). Lemma 1 is `s231_good_maps`. `P(Good ω) ≥ π e^{-16}/32`, and Paley–Zygmund
with the second moment of part (2).

## Not formalised

The constants `0.0725`, `0.0402`, `0.0213` and the functions `S₀`, `S₁`, `N_τ`; the book's
frames `𝓗^τ_σ` themselves (the 26 borderline keys, the sign patterns `σ`, the counts 82 to 290
of points), and that the labels that occur are those of a sign pattern; the window of sizes of
`E`; the remarks. No error was found in the source.
-/

namespace Modal.S231

open Modal.S228 Modal.S229 Modal.S229B Modal.S232 Modal.S235 Modal.Random Modal.S236
  Modal.GenSM Modal.S224 Modal.S238
open Filter Topology Real Finset

/-! ## (a) -/

/-- **Theorem 231(b), the frames for `τ₂''`**: for every admissible set `S` of labels the frame
has a central point and `ĉ` has the type `τ₂''`. -/
theorem S231a'' {S : Finset s238_Lab} (hS : s238_Adm S) (fC fB fr : Bool) :
    (∃ x, IsCentral (s231_H true fC fB fr S) x) ∧
      tp3 (s231_H true fC fB fr S) (s238_VF S) (.inl .c) = tau2'' :=
  ⟨⟨_, s231_central hS⟩, s231_type'' hS⟩

/-- **Theorem 231(b), the frames for `τ₂'`**: for every admissible set `S` of labels the frame
has a central point and `b̂` has the type `τ₂'`. -/
theorem S231a' {S : Finset s238_Lab} (hS : s238_Adm S) (fC fB fr : Bool) :
    (∃ x, IsCentral (s231_H false fC fB fr S) x) ∧
      tp3 (s231_H false fC fB fr S) (s238_VF S) (.inl .b) = tau2' :=
  ⟨⟨_, s231_central hS⟩, s231_type' hS⟩

/-! ## (b) -/

/-- **Theorem 231(b)**, with the constant `e^{-36}/245760`: for all large `k`, the random frame
with `n = ⌈2 k 2^k⌉` points has an `s231_H f fC fB fr S`-partition for some admissible `S` and
some `fC fB fr` with probability at least `e^{-36}/245760`. -/
theorem S231b (f : Bool) : ∀ᶠ k : ℕ in atTop,
    exp (-36) / 245760 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
          MapsOnto (rel E) (s231_H f fC fB fr S)) := by
  filter_upwards [eventually_ge_atTop (2 ^ 60), s229b_eventually_big] with k hk hbig
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have h60 : 60 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have hW := s231_W_pos (n := s229b_nstar (a + 1)) f hk64 hbig h1 h2 h3 h60 rfl
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, -, hG⟩ := gsm_W_ne_zero hx
  exact s231_Good_maps hG.1 hG.2

/-! ## (c) -/

/-- **Theorem 231(b)**: for some admissible `S` and some `fC fB fr` the frame is not absent. -/
theorem S231c (f : Bool) :
    ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
      ¬ Absent (1 / 2) (s231_H f fC fB fr S) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ,
    M = (univ : Finset (Bool × Bool × Bool × Finset s238_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 245760 / (M + 1) := by positivity
  have hev : ∀ i : Bool × Bool × Bool × Finset s238_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) => s238_Adm i.2.2.2 ∧
        MapsOnto (rel E) (s231_H f i.1 i.2.1 i.2.2.1 i.2.2.2)) <
          exp (-36) / 245760 / (M + 1) := by
    rintro ⟨fC, fB, fr, S⟩
    by_cases hS : s238_Adm S
    · have := ((hno fC fB fr S hS).comp s229b_nstar_tendsto).eventually (gt_mem_nhds hc)
      filter_upwards [this] with k hk
      exact lt_of_le_of_lt (prob_mono hp hp1 fun E h => h.2) hk
    · refine Eventually.of_forall fun k => ?_
      have h0 : prob (1 / 2) (fun _ : Config (s229b_nstar k) => ¬ True) = 0 := by
        have := prob_add_not (p := (1 / 2 : ℝ)) (fun _ : Config (s229b_nstar k) => True)
        rw [prob_true] at this
        linarith
      exact lt_of_le_of_lt ((prob_mono hp hp1 fun E h => absurd h.1 hS).trans h0.le) hc
  obtain ⟨k, hk1, hk2⟩ := ((S231b f).and (eventually_all.2 hev)).exists
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
        MapsOnto (rel E) (s231_H f fC fB fr S)) ≤
      M * (exp (-36) / 245760 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1
      (univ : Finset (Bool × Bool × Bool × Finset s238_Lab))
      (fun i (E : Config (s229b_nstar k)) => s238_Adm i.2.2.2 ∧
        MapsOnto (rel E) (s231_H f i.1 i.2.1 i.2.2.1 i.2.2.2))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨fC, fB, fr, S, hS⟩ =>
      ⟨(fC, fB, fr, S), mem_univ _, hS⟩) h) ?_
    refine (Finset.sum_le_sum fun i _ => (hk2 i).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 245760) (by positivity)
  linarith

/-- **Theorem 231(b) for `τ₂''`**: some frame `s231_H true fC fB fr S` with `S` admissible has a
central point, realises `τ₂''` at `ĉ`, is not absent and not present; and `¬τ̂₂'' ∉ Λ`. -/
theorem S231_tau2'' : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
    (∃ x, IsCentral (s231_H true fC fB fr S) x) ∧
    tp3 (s231_H true fC fB fr S) (s238_VF S) (.inl .c) = tau2'' ∧
    ¬ Absent (1 / 2) (s231_H true fC fB fr S) ∧
    ¬ Present (1 / 2) (s231_H true fC fB fr S) ∧
    phiTau2'' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨fC, fB, fr, S, hS, hA⟩ := S231c true
  obtain ⟨hc, ht⟩ := S231a'' hS fC fB fr
  exact ⟨fC, fB, fr, S, hS, hc, ht, hA, (S231_cor'' ⟨_, _, ht⟩).2.2,
    notMem_Lam_of hc hA ht⟩

/-- **Theorem 231(b) for `τ₂'`**: some frame `s231_H false fC fB fr S` with `S` admissible has a
central point, realises `τ₂'` at `b̂`, is not absent and not present; and `¬τ̂₂' ∉ Λ`. -/
theorem S231_tau2' : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
    (∃ x, IsCentral (s231_H false fC fB fr S) x) ∧
    tp3 (s231_H false fC fB fr S) (s238_VF S) (.inl .b) = tau2' ∧
    ¬ Absent (1 / 2) (s231_H false fC fB fr S) ∧
    ¬ Present (1 / 2) (s231_H false fC fB fr S) ∧
    phiTau2' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨fC, fB, fr, S, hS, hA⟩ := S231c false
  obtain ⟨hc, ht⟩ := S231a' hS fC fB fr
  exact ⟨fC, fB, fr, S, hS, hc, ht, hA, (S231_cor' ⟨_, _, ht⟩).2.2,
    notMem_Lam_of hc hA ht⟩

/-- **`¬τ̂₂' ∉ Λ`**: `τ₂'` is not a counterexample to the finite frame property. -/
theorem S231_notMem_Lam' : phiTau2' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := S231_tau2'
  exact h

/-- **`¬τ̂₂'' ∉ Λ`**. -/
theorem S231_notMem_Lam'' : phiTau2'' ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := S231_tau2''
  exact h

/-- For the formula `¬τ̂₂'` the logics `ML^as` and `Λ` agree: it lies in neither (and it lies in
`ML^d`). -/
theorem S231_agree' : phiTau2' ∈ MLd (1 / 2) ℕ ∧ phiTau2' ∉ MLas (1 / 2) ℕ ∧
    phiTau2' ∉ s203Lam (1 / 2) ℕ :=
  ⟨S231_MLd', S231_notMem', S231_notMem_Lam'⟩

/-- For the formula `¬τ̂₂''` the logics `ML^as` and `Λ` agree: it lies in neither (and it lies
in `ML^d`). -/
theorem S231_agree'' : phiTau2'' ∈ MLd (1 / 2) ℕ ∧ phiTau2'' ∉ MLas (1 / 2) ℕ ∧
    phiTau2'' ∉ s203Lam (1 / 2) ℕ :=
  ⟨S231_MLd'', S231_notMem'', S231_notMem_Lam''⟩

end Modal.S231
