import Maths.Random.S238Lim
import Maths.Statements.S235
import Maths.Random.S224Thm

/-!
# S238 (monograph chapter 14, `\stno{238}`, Theorem 14.65): frames for `υ₂`, `υ₃`, `ψ₃` that are
not absent; every type without `g₁` is classified

Source: `thesis/statements/238-frames-for-the-last-three-types-without-g1.md` and the monograph,
chapter 14. `p = 1/2`. Types as in Theorem 235 (`Maths/Statements/S235.lean`): `ups2`, `ups3`,
`psi3`, by the flags `fD` ("`r` sees no point of `D` but `y_C`") and `fE` ("`r` sees no point of
`E` but `y_B`"): `s235_type fD fE` is `υ₂` (`fD`), `υ₃` (`fE`), `ψ₃` (neither). `¬τ̂` is
`phiUps2`, `phiUps3` (S232), `phiPsi3` (S235).

## The frames

The *classes* (`s238_C`, `Maths/Random/S238Frame.lean`) are `r̂`, `ŷ_C`, `ŷ_B` and the four
`D`-, `E`- and `K`-classes. A *label* (`s238_Lab`) is the set of the classes a bulk point has no
arrow into. For a set `S` of labels and `f = (fC, fB, fr)`, the frame
`s238_H fD fE fC fB fr S` has the fifteen classes and the points `T̂_ℓ` (`ℓ ∈ S`) with the
book's arrows. `S` is admissible (`s238_Adm`) if it contains the empty label and none of its
labels contains all `D`-classes or all `E`-classes.

**Relation to the book.** The book's label `(α, β_C, β_B, M_D, M_E, M_K)` is the label with the
values `¬α`, `¬β_C`, `¬β_B` at `r̂`, `ŷ_C`, `ŷ_B` and `M_D`, `M_E`, `M_K` on the classes; its
`K`-classes are the classes `K̂_i` here. The book's `𝓗^τ_{σ,f}` is `s238_H … (s238_bookS σ)`
(`|M_D|, |M_E| ≤ 3` and weight `w = |M_D| + |M_E| + 2 |M_K| ≤ 3`, or `w = 4` and `σ = 1`),
which is admissible (`s238_bookS_adm`). The family `{𝓗_S : S admissible}` is larger (finite: at
most `8 · 2^32768` frames with at most `15 + 32768` points), and **it is not verified that the
set of the labels that occur is of the form `s238_bookS σ`**. So (b), (c) are proved for "some
admissible `S`", not for "some sign pattern `σ`"; the counts 186 (keys) and 1,047 to 2,535
(points) are not verified.

## Statements

* **(a)** `S238a`: for every admissible `S` and every `f` the frame has a central point and `r̂`
  has the type `s235_type fD fE` under the valuation true exactly at `ŷ_C` and the `D`-classes;
  `S238a_ups2`, `S238a_ups3`, `S238a_psi3`; for the book's frames `S238a_book`.
* **(b)** `S238b`: for all large `k`, at `n*_k = ⌈2 k 2^k⌉` (`s229b_nstar`), the probability
  that `𝒢_n` maps onto `𝓗^τ_{S,f}` for some admissible `S` and some `f` is at least
  `e^{-36}/32768` (about `7 · 10^{-21}`), for each of the three types. **The book's constants
  `0.0213` and `0.00060` are not verified**, only this positive constant.
* **(c)** `S238c`: some `𝓗^τ_{S,f}` with `S` admissible is not absent (pigeonhole);
  `S238_ups2`, `S238_ups3`, `S238_psi3`: that frame has a central point, realises `τ` at `r̂`,
  is not absent and not present, and `¬τ̂ ∉ Λ`; `S238_notMem_Lam₂`, `S238_notMem_Lam₃`,
  `S238_notMem_Lam_psi3`; with Theorem 235, `¬τ̂` lies in neither `ML^as` nor `Λ`
  (`S238_agree₂`, `S238_agree₃`, `S238_agree_psi3`).

## The proof, and how it differs from the book's

* **Cores**: those of Theorem 235 in Lean (`(D₀, E₀, {y_C}, {y_B})`, `|D| = k`,
  `|E| = m = k + ⌊log₂ k⌋ + 1` exactly; so `a = n 2^{-m} ∈ [1, 2)`, not the book's window
  `(a°, 2a°]`), with the second moment `E[Y²] ≤ 3 E[Y] + 24 E[Y]²` of Theorem 235.
* **The point `r`** (`Maths/Random/S238Moment.lean`). The book takes the first candidate (for
  `υ₂`, `ψ₃`) or the only point without an arrow into `E⁻` (for `υ₃`). Here a point `r` outside
  the core is *marked* by `m + 2` prescribed arrows into the core: `r → y_C`, `r → y_B` and, for
  `υ₂`, no arrow into `D₀` and arrows to `l + 2` fixed points of `E₀`; for `ψ₃`, arrows to all
  points of `D₀` and to those points of `E₀`; for `υ₃`, no arrow into `E₀` and a loop at `r`.
  The expected number of marked points is below `1/2` (and at least `1/8`), and Bonferroni's
  inequality over `r` (`s238_bonferroni`) gives `P(Good ω) ≥ π e^{-16}/32` for every core `ω`
  (`s238_good_ge`). For `υ₃` the configurations used have a loop at `r` (so `f_r = 1` there);
  this is not part of the statements.
* **(S3)**: every point of `T⁻` is a `K`-point or has an arrow into `D₀` and into `E₀`
  (`s238_RowOK`); the factor is `≥ e^{-16}` (the book: `e^{-2a}`, resp. `(a/2) e^{-2a}`).
* **Lemma 1** (`s238_partition`, `s238_good_maps`): in general form, for any classes `π` on a
  set `Q`: every class is non-empty, the arrows among the classes are as the table says, and
  every point has an arrow into the class of every bulk point. `f = ([y_C → r], [y_B → r],
  [r → r])` and `S` is the set of the labels that occur.
* **(S4)** (`Maths/Random/S238Key.lean`): instead of the local limit theorem, the binomial
  anticoncentration of Theorem 230 in Lean, for the three kinds of classes (the patterns
  `([u → r], [u → y_B])` of the points of `D₀ ∪ E₀ ∪ K` are fair coins given the set `K`): no
  `s(M)` of an admissible `M` lies strictly between `s₀ = k - 18` and `s₁ = k + l + 30`, and
  all classes have at least `2 l + 16` points. The number of `K`-points is between `3k/2` and
  `3k` by Chebyshev.
* **(S5), (S6)** (`Maths/Random/S238Gen.lean`, `S238Cond.lean`): no class sizes of the bulk and
  no Chernoff bound. For a fixed set `Ks` of `K`-points, conditioning on the prescribed arrows,
  the patterns of `D₀ ∪ E₀ ∪ Ks` and the rows of `Ks` into `D`, the labels of the bulk points
  are independent; a label with `s(M) ≥ s₁` occurs with probability at most `|B| 2^{-s₁}/g`,
  and for a label with `s(M) ≤ s₀` every point has an arrow into its class with probability
  `≥ 1 - (1 - 2^{-s₀-16}/g)^{|B|}`. The event is summed over the sets `Ks`. So which classes
  are non-empty is determined by the classes, as in the book, but the classification by the
  weight `w` (`≤ 3` present, `≥ 5` absent, `w = 4` by the sign of `s - log n`) is **not**
  formalised: this is why the family is indexed by `S`.
* **(c)**: the pigeonhole is over all `(f, S)`; only "not absent" is stated. "Not present" is
  from Theorem 232(d) (`υ₂`, `υ₃`) and Theorem 235(a) (`ψ₃`).

## Not formalised

The constants `0.0213`, `0.00060` and the functions `N_τ`, `S₀`; that the labels that occur are
those of a sign pattern, hence the counts of points and of keys and the factor `2^189`; the
corollary's table counts (34,926 and 19,759); the remarks.
-/

namespace Modal.S238

open Modal.S228 Modal.S229 Modal.S229B Modal.S232 Modal.S235 Modal.Random Modal.S236
  Modal.GenSM Modal.S224
open Filter Topology Real Finset

/-! ## (a) -/

/-- **Theorem 238(a)**: for every admissible set `S` of labels and every `f`, the frame has a
central point and `r̂` has the type of the flags. -/
theorem S238a {S : Finset s238_Lab} (hS : s238_Adm S) (fD fE fC fB fr : Bool) :
    (∃ x, IsCentral (s238_H fD fE fC fB fr S) x) ∧
      tp3 (s238_H fD fE fC fB fr S) (s238_VF S) (.inl .r) = s235_type fD fE :=
  ⟨⟨_, s238_central hS⟩, s238_type hS⟩

/-- **Theorem 238(a)** for `υ₂`. -/
theorem S238a_ups2 {S : Finset s238_Lab} (hS : s238_Adm S) (fC fB fr : Bool) :
    (∃ x, IsCentral (s238_H true false fC fB fr S) x) ∧
      tp3 (s238_H true false fC fB fr S) (s238_VF S) (.inl .r) = ups2 := by
  have h := S238a hS true false fC fB fr
  rwa [s235_type_ups2] at h

/-- **Theorem 238(a)** for `υ₃`. -/
theorem S238a_ups3 {S : Finset s238_Lab} (hS : s238_Adm S) (fC fB fr : Bool) :
    (∃ x, IsCentral (s238_H false true fC fB fr S) x) ∧
      tp3 (s238_H false true fC fB fr S) (s238_VF S) (.inl .r) = ups3 := by
  have h := S238a hS false true fC fB fr
  rwa [s235_type_ups3] at h

/-- **Theorem 238(a)** for `ψ₃`. -/
theorem S238a_psi3 {S : Finset s238_Lab} (hS : s238_Adm S) (fC fB fr : Bool) :
    (∃ x, IsCentral (s238_H false false fC fB fr S) x) ∧
      tp3 (s238_H false false fC fB fr S) (s238_VF S) (.inl .r) = psi3 := by
  have h := S238a hS false false fC fB fr
  rwa [s235_type_psi3] at h

/-- The number of classes of one kind in a label. -/
def s238_cnt (M : Bool × Bool → Bool) : ℕ := (univ.filter fun i => M i = true).card

/-- The book's weight `w = |M_D| + |M_E| + 2 |M_K|`. -/
def s238_wt (l : s238_Lab) : ℕ :=
  s238_cnt (fun i => l (.d i)) + s238_cnt (fun i => l (.e i)) + 2 * s238_cnt (fun i => l (.k i))

/-- The labels of the book's frame `𝓗^τ_{σ,f}`: `|M_D|, |M_E| ≤ 3` and either `w ≤ 3`, or
`w = 4` and `σ(M_D, M_E, M_K) = 1`. -/
def s238_bookS (σ : (Bool × Bool → Bool) × (Bool × Bool → Bool) × (Bool × Bool → Bool) → Bool) :
    Finset s238_Lab :=
  univ.filter fun l => s238_cnt (fun i => l (.d i)) ≤ 3 ∧ s238_cnt (fun i => l (.e i)) ≤ 3 ∧
    (s238_wt l ≤ 3 ∨ (s238_wt l = 4 ∧
      σ (fun i => l (.d i), fun i => l (.e i), fun i => l (.k i)) = true))

lemma s238_exists_false {M : Bool × Bool → Bool} (h : s238_cnt M ≤ 3) : ∃ i, M i = false := by
  by_contra hno
  push Not at hno
  have : s238_cnt M = 4 := by
    unfold s238_cnt
    rw [filter_true_of_mem fun i _ => by simpa using hno i]
    simp [Finset.card_univ]
  omega

/-- The book's sets of labels are admissible. -/
lemma s238_bookS_adm
    (σ : (Bool × Bool → Bool) × (Bool × Bool → Bool) × (Bool × Bool → Bool) → Bool) :
    s238_Adm (s238_bookS σ) := by
  refine ⟨?_, fun l hl => ?_⟩
  · simp [s238_bookS, s238_ctr, s238_cnt, s238_wt]
  · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hl
    exact ⟨s238_exists_false h1, s238_exists_false h2⟩

/-- **Theorem 238(a)** for the book's frames `𝓗^τ_{σ,f}` (any assignment `σ`). -/
theorem S238a_book
    (σ : (Bool × Bool → Bool) × (Bool × Bool → Bool) × (Bool × Bool → Bool) → Bool)
    (fD fE fC fB fr : Bool) :
    (∃ x, IsCentral (s238_H fD fE fC fB fr (s238_bookS σ)) x) ∧
      tp3 (s238_H fD fE fC fB fr (s238_bookS σ)) (s238_VF (s238_bookS σ)) (.inl .r) =
        s235_type fD fE :=
  S238a (s238_bookS_adm σ) fD fE fC fB fr

/-! ## (b) -/

/-- **Theorem 238(b)**, with the constant `e^{-36}/32768`: for all large `k`, the random frame
with `n = ⌈2 k 2^k⌉` points has an `𝓗^τ_{S,f}`-partition for some admissible `S` and some `f`
with probability at least `e^{-36}/32768`. -/
theorem S238b {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) : ∀ᶠ k : ℕ in atTop,
    exp (-36) / 32768 ≤
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
          MapsOnto (rel E) (s238_H fD fE fC fB fr S)) := by
  filter_upwards [eventually_ge_atTop (2 ^ 60), s229b_eventually_big] with k hk hbig
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have h60 : 60 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have hW := s238_W_pos (n := s229b_nstar (a + 1)) hk64 hbig h1 h2 h3 h60 rfl hf
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s238_Good_maps hω hf hG

/-! ## (c) -/

/-- **Theorem 238(c)**: for some admissible `S` and some `f` the frame `𝓗^τ_{S,f}` is not
absent. -/
theorem S238c {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true)) :
    ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
      ¬ Absent (1 / 2) (s238_H fD fE fC fB fr S) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ,
    M = (univ : Finset (Bool × Bool × Bool × Finset s238_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 32768 / (M + 1) := by positivity
  have hev : ∀ i : Bool × Bool × Bool × Finset s238_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) => s238_Adm i.2.2.2 ∧
        MapsOnto (rel E) (s238_H fD fE i.1 i.2.1 i.2.2.1 i.2.2.2)) <
          exp (-36) / 32768 / (M + 1) := by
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
  obtain ⟨k, hk1, hk2⟩ := ((S238b hf).and (eventually_all.2 hev)).exists
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
        MapsOnto (rel E) (s238_H fD fE fC fB fr S)) ≤
      M * (exp (-36) / 32768 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1
      (univ : Finset (Bool × Bool × Bool × Finset s238_Lab))
      (fun i (E : Config (s229b_nstar k)) => s238_Adm i.2.2.2 ∧
        MapsOnto (rel E) (s238_H fD fE i.1 i.2.1 i.2.2.1 i.2.2.2))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨fC, fB, fr, S, hS⟩ =>
      ⟨(fC, fB, fr, S), mem_univ _, hS⟩) h) ?_
    refine (Finset.sum_le_sum fun i _ => (hk2 i).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 32768) (by positivity)
  linarith

/-- **Theorem 238**, for the type of the flags: some frame `𝓗^τ_{S,f}` with `S` admissible has a
central point, realises `τ` at `r̂`, is not absent and (if `p_n(τ) → 0` outside the exceptional
sizes) not present; and `¬τ̂ ∉ Λ`. -/
theorem S238_flags {fD fE : Bool} (hf : ¬ (fD = true ∧ fE = true))
    (h0 : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises (s235_type fD fE) E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) :
    ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
      (∃ x, IsCentral (s238_H fD fE fC fB fr S) x) ∧
      tp3 (s238_H fD fE fC fB fr S) (s238_VF S) (.inl .r) = s235_type fD fE ∧
      ¬ Absent (1 / 2) (s238_H fD fE fC fB fr S) ∧
      ¬ Present (1 / 2) (s238_H fD fE fC fB fr S) ∧
      Formula.neg (hat3 (s235_type fD fE)) ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨fC, fB, fr, S, hS, hA⟩ := S238c hf
  obtain ⟨hc, ht⟩ := S238a hS fD fE fC fB fr
  exact ⟨fC, fB, fr, S, hS, hc, ht, hA, (s232_not_present h0 ⟨_, _, ht⟩).2,
    notMem_Lam_of hc hA ht⟩

/-- **Theorem 238 for `υ₂`**: some frame `𝓗^{υ₂}_{S,f}` has a central point, realises `υ₂` at
`r̂`, is not absent and not present; and `¬υ̂₂ ∉ Λ`. -/
theorem S238_ups2 : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
    (∃ x, IsCentral (s238_H true false fC fB fr S) x) ∧
    tp3 (s238_H true false fC fB fr S) (s238_VF S) (.inl .r) = ups2 ∧
    ¬ Absent (1 / 2) (s238_H true false fC fB fr S) ∧
    ¬ Present (1 / 2) (s238_H true false fC fB fr S) ∧
    phiUps2 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238_flags (fD := true) (fE := false) (by decide)
    (by rw [s235_type_ups2]; exact S232d₂.2.2)
  rwa [s235_type_ups2] at h

/-- **Theorem 238 for `υ₃`**. -/
theorem S238_ups3 : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
    (∃ x, IsCentral (s238_H false true fC fB fr S) x) ∧
    tp3 (s238_H false true fC fB fr S) (s238_VF S) (.inl .r) = ups3 ∧
    ¬ Absent (1 / 2) (s238_H false true fC fB fr S) ∧
    ¬ Present (1 / 2) (s238_H false true fC fB fr S) ∧
    phiUps3 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238_flags (fD := false) (fE := true) (by decide)
    (by rw [s235_type_ups3]; exact S232d₃.2.2)
  rwa [s235_type_ups3] at h

/-- **Theorem 238 for `ψ₃`**. -/
theorem S238_psi3 : ∃ (fC fB fr : Bool) (S : Finset s238_Lab), s238_Adm S ∧
    (∃ x, IsCentral (s238_H false false fC fB fr S) x) ∧
    tp3 (s238_H false false fC fB fr S) (s238_VF S) (.inl .r) = psi3 ∧
    ¬ Absent (1 / 2) (s238_H false false fC fB fr S) ∧
    ¬ Present (1 / 2) (s238_H false false fC fB fr S) ∧
    phiPsi3 ∉ s203Lam (1 / 2) ℕ := by
  have h := S238_flags (fD := false) (fE := false) (by decide)
    (by rw [s235_type_psi3]; exact S235a.2.2)
  rwa [s235_type_psi3] at h

/-- **`¬υ̂₂ ∉ Λ`**: `υ₂` is not a counterexample to the finite frame property. -/
theorem S238_notMem_Lam₂ : phiUps2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨_, _, _, _, -, -, -, -, -, h⟩ := S238_ups2
  exact h

/-- **`¬υ̂₃ ∉ Λ`**. -/
theorem S238_notMem_Lam₃ : phiUps3 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨_, _, _, _, -, -, -, -, -, h⟩ := S238_ups3
  exact h

/-- **`¬ψ̂₃ ∉ Λ`**. -/
theorem S238_notMem_Lam_psi3 : phiPsi3 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨_, _, _, _, -, -, -, -, -, h⟩ := S238_psi3
  exact h

/-- For the formula `¬υ̂₂` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S238_agree₂ : phiUps2 ∉ MLas (1 / 2) ℕ ∧ phiUps2 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S235_notMem₂, S238_notMem_Lam₂⟩

/-- For the formula `¬υ̂₃` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S238_agree₃ : phiUps3 ∉ MLas (1 / 2) ℕ ∧ phiUps3 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S235_notMem₃, S238_notMem_Lam₃⟩

/-- For the formula `¬ψ̂₃` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S238_agree_psi3 : phiPsi3 ∉ MLas (1 / 2) ℕ ∧ phiPsi3 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S235_notMem_psi3, S238_notMem_Lam_psi3⟩

end Modal.S238
