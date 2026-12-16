import Maths.Random.Indep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The second-moment cover lemma

Lemma `cover` of the note `ml-as-not-finitely-axiomatisable.tex` (section "Frames whose missing
arrows form a path are present"). The arrows from the points of `S` into the points of a set `D`
of `ℓ` points are present independently with probability `p`; write `q = 1 - p` and
`L = log_{1/q} n` (`coverL`). Let `X` be the number of `ρ`-subsets `Q ⊆ D` such that every point
of `S` has an arrow into `Q` (`coverCount`). If `κ > e^{(γ+1)/q}`, `κ L ≤ ℓ ≤ L²`, `|S| ≤ n` and
`γ L < n q^ρ ≤ γ L / q`, then `Pr(X = 0) → 0`, uniformly in `|S|`, `ℓ` and `ρ` (`cover`).

Coordinates are `S × D` (here `Fin |S| × Fin ℓ`), with the probability `pr` of
`Maths.Random.Indep`.

## Proof

* `pr_eq_zero_le`: the second-moment inequality `Pr(f = 0) ≤ E[f²]/E[f]² - 1`, for any real
  function `f` of the state with `E[f] > 0` (`ex` is the expectation).
* `ex_coverCount`, `pr_hits`: `E[X] = C(ℓ,ρ) (1 - q^ρ)^{|S|}` (rows are independent,
  `pr_forall_rows`).
* `ex_coverCount_sq`, `pr_hits_both`: `E[X²] = ∑_{Q,Q'} (1 - 2q^ρ + q^{|Q ∪ Q'|})^{|S|}`.
* `pr_pair_le`, `pr_noCover_le`: with `t = q^ρ ≤ 1/2`, `h = |Q' \ Q|` and a cut-off `H`, each
  term is `(1-t)^{|S|}` if `Q' = Q`, at most `(1-t)^{2|S|} e^{n t q/(1-t)²}` if `1 ≤ h < H`, and
  at most `(1-t)^{2|S|} e^{n t q^H/(1-t)²}` if `h ≥ H` (`pair_term_le`); at most
  `(H (ℓ+1)^H)²` sets `Q'` have `h < H` (`card_near_le`). Hence
  `Pr(X = 0) ≤ 1/E[X] + (H (ℓ+1)^H)² e^{ntq/(1-t)²}/C(ℓ,ρ) + e^{n t q^H/(1-t)²} - 1`,
  a bound without asymptotics.
* `cover_step`: with `C(ℓ,ρ) ≥ κ^ρ` (`exp_le_choose`, from `ℓ^ρ ≤ C(ℓ,ρ) ρ^ρ`),
  `ρ ≥ L - log_{1/q}(γL/q)`, `(1-t)^{|S|} ≥ e^{-nt/(1-t)}` and `H = ⌈2 log_{1/q} L⌉`
  (`coverH`, so `q^H ≤ L^{-2}`), the three terms are at most `coverF p γ κ L`, a function of
  `L` alone; this is where `log κ > (γ+1)/q` enters (with room to spare).
* `tendsto_coverF`: `coverF → 0`, since `(log L)² = o(L)` (`eventually_log_sq_le`).

The three ranges of `h` are those of the note (there `h ≥ 3 log_{1/q} L`; here `2` suffices).
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## The second-moment inequality -/

section SecondMoment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The expectation of a real function of the state. -/
noncomputable def ex (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ x, wt p x * f x

omit [DecidableEq ι] in
lemma wt_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) : 0 ≤ wt p x :=
  Finset.prod_nonneg fun _ _ => af_nonneg hp hp1 _

lemma sum_wt : ∑ x : ι → Bool, wt p x = 1 := by
  have := pr_true (p := p) (ι := ι)
  simpa [pr] using this

/-- **Second moment.** `Pr(f = 0) ≤ E[f²]/E[f]² - 1` when `E[f] > 0`. -/
theorem pr_eq_zero_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → ℝ) (hμ : 0 < ex p f) :
    pr p (fun x => f x = 0) ≤ ex p (fun x => f x ^ 2) / ex p f ^ 2 - 1 := by
  set μ := ex p f with hμdef
  have h1 : ∑ x, wt p x * (f x - μ) ^ 2 = ex p (fun x => f x ^ 2) - μ ^ 2 := by
    have e : ∑ x, wt p x * (f x - μ) ^ 2 =
        ex p (fun x => f x ^ 2) - 2 * μ * μ + μ ^ 2 * ∑ x : ι → Bool, wt p x := by
      have e2 : 2 * μ * μ = 2 * μ * ∑ x, wt p x * f x := rfl
      rw [e2, ex, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, sum_wt]; ring
  have key : μ ^ 2 * pr p (fun x => f x = 0) ≤ ex p (fun x => f x ^ 2) - μ ^ 2 := by
    rw [← h1, pr, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hw := wt_nonneg hp hp1 x
    split_ifs with h
    · rw [h]; nlinarith
    · simp only [mul_zero]; exact mul_nonneg hw (sq_nonneg _)
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith

lemma pr_and_add_or (A B : (ι → Bool) → Prop) :
    pr p (fun x => A x ∧ B x) + pr p (fun x => A x ∨ B x) = pr p A + pr p B := by
  classical
  unfold pr
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

end SecondMoment

/-! ## Rows of arrows from `S` into `D` -/

section Rows

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] {p : ℝ}

/-- Every point of `S` has a present arrow into `Q`. -/
def Hits (Q : Finset D) (x : S × D → Bool) : Prop := ∀ s, ∃ d ∈ Q, x (s, d) = true

open Classical in
/-- The number of `ρ`-subsets `Q ⊆ D` that every point of `S` hits. -/
noncomputable def coverCount (ρ : ℕ) (x : S × D → Bool) : ℝ :=
  ∑ Q ∈ (univ : Finset D).powersetCard ρ, if Hits Q x then 1 else 0

omit [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] in
lemma dependsOn_row (s : S) (Q : Finset D) :
    DependsOn (fun x : S × D → Bool => ∃ d ∈ Q, x (s, d) = true) {i | i.1 = s} :=
  fun x y h => by
    dsimp only
    have : ∀ d, x (s, d) = y (s, d) := fun d => h (s, d) rfl
    simp only [this]

lemma pr_forall_rows (C : S → (S × D → Bool) → Prop) (hC : ∀ s, DependsOn (C s) {i | i.1 = s}) :
    pr p (fun x => ∀ s, C s x) = ∏ s, pr p (C s) := by
  rw [← pr_forall_finset univ C (fun s => {i | i.1 = s}) (fun s _ => hC s) ?_]
  · exact pr_congr fun x => by simp
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun i ha hb => hab ((Set.mem_ofPred.1 ha).symm.trans hb)

lemma pr_row_some (s : S) (Q : Finset D) :
    pr p (fun x : S × D → Bool => ∃ d ∈ Q, x (s, d) = true) = 1 - (1 - p) ^ Q.card := by
  let e : D ↪ S × D := ⟨fun d => (s, d), fun a b h => by simpa using h⟩
  rw [← card_map e, ← pr_someTrue]
  exact pr_congr fun x => by simp only [Finset.mem_map, exists_exists_and_eq_and]; exact Iff.rfl

lemma pr_row_both (s : S) (Q Q' : Finset D) :
    pr p (fun x : S × D → Bool => (∃ d ∈ Q, x (s, d) = true) ∧ ∃ d ∈ Q', x (s, d) = true) =
      1 - (1 - p) ^ Q.card - (1 - p) ^ Q'.card + (1 - p) ^ (Q ∪ Q').card := by
  have h := pr_and_add_or (p := p) (fun x : S × D → Bool => ∃ d ∈ Q, x (s, d) = true)
    (fun x => ∃ d ∈ Q', x (s, d) = true)
  have hu : pr p (fun x : S × D → Bool =>
      (∃ d ∈ Q, x (s, d) = true) ∨ ∃ d ∈ Q', x (s, d) = true) = 1 - (1 - p) ^ (Q ∪ Q').card := by
    rw [← pr_row_some s (Q ∪ Q')]
    exact pr_congr fun x => by simp only [mem_union, or_and_right, exists_or]
  rw [hu, pr_row_some, pr_row_some] at h
  linarith

lemma pr_hits (Q : Finset D) :
    pr p (Hits (S := S) Q) = (1 - (1 - p) ^ Q.card) ^ Fintype.card S := by
  rw [show Hits (S := S) Q = fun x => ∀ s, ∃ d ∈ Q, x (s, d) = true from rfl,
    pr_forall_rows _ fun s => dependsOn_row s Q]
  simp [pr_row_some]

lemma pr_hits_both (Q Q' : Finset D) :
    pr p (fun x => Hits (S := S) Q x ∧ Hits Q' x) =
      (1 - (1 - p) ^ Q.card - (1 - p) ^ Q'.card + (1 - p) ^ (Q ∪ Q').card) ^ Fintype.card S := by
  have hC : ∀ s : S, DependsOn (fun x : S × D → Bool =>
      (∃ d ∈ Q, x (s, d) = true) ∧ ∃ d ∈ Q', x (s, d) = true) {i | i.1 = s} := fun s =>
    ((dependsOn_row s Q).and (dependsOn_row s Q')).mono (by simp)
  rw [pr_congr (B := fun x => ∀ s, (∃ d ∈ Q, x (s, d) = true) ∧ ∃ d ∈ Q', x (s, d) = true)
    (fun x => by simp only [Hits, forall_and]), pr_forall_rows _ hC]
  simp [pr_row_both]

lemma ex_coverCount (ρ : ℕ) :
    ex p (coverCount (S := S) (D := D) ρ) =
      ∑ Q ∈ (univ : Finset D).powersetCard ρ, pr p (Hits (S := S) Q) := by
  classical
  unfold ex coverCount pr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma ex_coverCount_sq (ρ : ℕ) :
    ex p (fun x => coverCount (S := S) (D := D) ρ x ^ 2) =
      ∑ Q ∈ (univ : Finset D).powersetCard ρ, ∑ Q' ∈ (univ : Finset D).powersetCard ρ,
        pr p (fun x => Hits (S := S) Q x ∧ Hits Q' x) := by
  classical
  unfold ex coverCount pr
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q' _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

omit [Fintype S] [DecidableEq S] [DecidableEq D] in
lemma coverCount_eq_zero_iff (ρ : ℕ) (x : S × D → Bool) :
    coverCount ρ x = 0 ↔ ¬ ∃ Q : Finset D, Q.card = ρ ∧ Hits Q x := by
  classical
  unfold coverCount
  rw [Finset.sum_eq_zero_iff_of_nonneg fun Q _ => by split_ifs <;> norm_num]
  simp

/-! ## Counting the pairs `Q, Q'` that are close -/

omit [Fintype S] [DecidableEq S] [Fintype D] in
lemma card_small_le (U : Finset D) (H : ℕ) :
    (U.powerset.filter (fun A => A.card < H)).card ≤ H * (U.card + 1) ^ H := by
  calc _ ≤ ((range H).biUnion fun j => U.powersetCard j).card := card_le_card (by
          intro A hA
          simp only [mem_filter, mem_powerset] at hA
          simp [mem_powersetCard, hA])
    _ ≤ ∑ j ∈ range H, (U.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range H, (U.card + 1) ^ H := sum_le_sum fun j hj => by
          rw [card_powersetCard]
          exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) (mem_range.1 hj).le))
    _ = _ := by simp

omit [Fintype S] [DecidableEq S] in
/-- The `ρ`-sets `Q'` with fewer than `H` points outside `Q`. -/
lemma card_near_le {ρ : ℕ} (Q : Finset D) (hQ : Q.card = ρ) (H : ℕ) :
    (((univ : Finset D).powersetCard ρ).filter (fun Q' => (Q' \ Q).card < H)).card ≤
      (H * (Fintype.card D + 1) ^ H) ^ 2 := by
  have hρ : Q.card ≤ (univ : Finset D).card := card_le_univ Q
  let small := fun U : Finset D => U.powerset.filter (fun A => A.card < H)
  calc _ ≤ ((small univ ×ˢ small Q).image fun AB => (Q \ AB.2) ∪ AB.1).card := card_le_card ?_
    _ ≤ (small univ ×ˢ small Q).card := card_image_le
    _ = (small univ).card * (small Q).card := card_product _ _
    _ ≤ (H * (Fintype.card D + 1) ^ H) * (H * (Fintype.card D + 1) ^ H) :=
        Nat.mul_le_mul (card_small_le _ _) ((card_small_le _ _).trans (by
          rw [card_univ] at hρ; gcongr))
    _ = _ := (sq _).symm
  intro Q' hQ'
  simp only [mem_filter, mem_powersetCard] at hQ'
  rw [mem_image]
  refine ⟨(Q' \ Q, Q \ Q'), ?_, ?_⟩
  · have hc : (Q \ Q').card = (Q' \ Q).card := card_sdiff_comm (by rw [hQ, hQ'.1.2])
    simp only [small, mem_product, mem_filter, mem_powerset, subset_univ, true_and,
      sdiff_subset, hc]
    exact ⟨hQ'.2, hQ'.2⟩
  · ext d
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-! ## The bound for one pair -/

/-- `(1 - 2t + t u)^s ≤ (1-t)^{2s} e^{n t u/(1-t)²}` for `t ≤ 1/2`, `0 ≤ u`, `s ≤ n`. -/
lemma pair_term_le {t u n : ℝ} (s : ℕ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (hu : 0 ≤ u)
    (hs : (s : ℝ) ≤ n) :
    (1 - 2 * t + t * u) ^ s ≤ (1 - t) ^ (2 * s) * Real.exp (n * t * u / (1 - t) ^ 2) := by
  have h1t : 0 < (1 - t) ^ 2 := by nlinarith
  have hy : 0 ≤ t * u / (1 - t) ^ 2 := by positivity
  have hb : 1 - 2 * t + t * u ≤ (1 - t) ^ 2 * Real.exp (t * u / (1 - t) ^ 2) := by
    have := Real.add_one_le_exp (t * u / (1 - t) ^ 2)
    have e : (1 - t) ^ 2 * (t * u / (1 - t) ^ 2 + 1) = (1 - t) ^ 2 + t * u := by
      rw [mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ h1t.ne']
      ring
    nlinarith
  calc (1 - 2 * t + t * u) ^ s ≤ ((1 - t) ^ 2 * Real.exp (t * u / (1 - t) ^ 2)) ^ s :=
        pow_le_pow_left₀ (by nlinarith) hb s
    _ = (1 - t) ^ (2 * s) * Real.exp (s * (t * u / (1 - t) ^ 2)) := by
        rw [mul_pow, ← pow_mul, Real.exp_natCast_mul]
    _ ≤ (1 - t) ^ (2 * s) * Real.exp (n * t * u / (1 - t) ^ 2) := by
        gcongr
        · exact pow_nonneg (by linarith) _
        · rw [mul_div_assoc', mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
            h1t.le

omit [Fintype S] [DecidableEq S] [Fintype D] in
lemma card_union_eq (Q Q' : Finset D) : (Q ∪ Q').card = Q.card + (Q' \ Q).card := by
  rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]

/-- The probability that two `ρ`-sets are both hit, split by `Q' = Q`, `|Q' \ Q| < H`, rest. -/
lemma pr_pair_le (hp : 0 < p) (hp1 : p < 1) {ρ : ℕ} (H : ℕ) {n : ℝ} (Q Q' : Finset D)
    (hQ : Q.card = ρ) (hQ' : Q'.card = ρ) (ht : (1 - p) ^ ρ ≤ 1 / 2)
    (hs : (Fintype.card S : ℝ) ≤ n) :
    pr p (fun x => Hits (S := S) Q x ∧ Hits Q' x) ≤
      (if Q' = Q then (1 - (1 - p) ^ ρ) ^ Fintype.card S else 0) +
      (if (Q' \ Q).card < H then (1 - (1 - p) ^ ρ) ^ (2 * Fintype.card S) *
          Real.exp (n * (1 - p) ^ ρ * (1 - p) / (1 - (1 - p) ^ ρ) ^ 2) else 0) +
      (1 - (1 - p) ^ ρ) ^ (2 * Fintype.card S) *
          Real.exp (n * (1 - p) ^ ρ * (1 - p) ^ H / (1 - (1 - p) ^ ρ) ^ 2) := by
  set t := (1 - p) ^ ρ with htdef
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have ht0 : 0 ≤ t := by positivity
  have hn : 0 ≤ n := le_trans (Nat.cast_nonneg _) hs
  have hB : ∀ u, 0 ≤ (1 - t) ^ (2 * Fintype.card S) * Real.exp (n * t * u / (1 - t) ^ 2) :=
    fun u =>
    mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  by_cases hQQ : Q' = Q
  · subst hQQ
    rw [pr_congr (B := Hits Q') (fun x => and_self_iff), pr_hits, hQ']
    simp only [↓reduceIte]
    have := hB ((1 - p) ^ H)
    split_ifs <;> linarith [hB (1 - p)]
  · simp only [hQQ, ↓reduceIte, zero_add]
    have hh : 1 ≤ (Q' \ Q).card := by
      rcases Nat.eq_zero_or_pos (Q' \ Q).card with h0 | h0
      · exact absurd (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0))
          (by rw [hQ, hQ'])) hQQ
      · exact h0
    have hpr : pr p (fun x => Hits (S := S) Q x ∧ Hits Q' x) =
        (1 - 2 * t + t * (1 - p) ^ (Q' \ Q).card) ^ Fintype.card S := by
      rw [pr_hits_both, hQ, hQ', card_union_eq, hQ, pow_add]
      ring
    have key : ∀ u, (1 - p) ^ (Q' \ Q).card ≤ u →
        pr p (fun x => Hits (S := S) Q x ∧ Hits Q' x) ≤
          (1 - t) ^ (2 * Fintype.card S) * Real.exp (n * t * u / (1 - t) ^ 2) := fun u hu => by
      rw [hpr]
      refine (pair_term_le _ ht0 ht (by positivity) hs).trans ?_
      gcongr
      exact pow_nonneg (by linarith) _
    split_ifs with hH
    · have := key (1 - p) (pow_le_of_le_one hq0.le hq1 (by omega))
      linarith [hB ((1 - p) ^ H)]
    · have := key ((1 - p) ^ H) (pow_le_pow_of_le_one hq0.le hq1 (by omega))
      linarith

/-- **The second-moment bound**, before any asymptotics. -/
theorem pr_noCover_le (hp : 0 < p) (hp1 : p < 1) {ρ : ℕ} (H : ℕ) {n : ℝ}
    (hρ : ρ ≤ Fintype.card D) (ht : (1 - p) ^ ρ ≤ 1 / 2) (hs : (Fintype.card S : ℝ) ≤ n) :
    pr p (fun x : S × D → Bool => ¬ ∃ Q : Finset D, Q.card = ρ ∧ Hits Q x) ≤
      1 / ((((Fintype.card D).choose ρ : ℕ) : ℝ) * (1 - (1 - p) ^ ρ) ^ Fintype.card S) +
      ((H * (Fintype.card D + 1) ^ H) ^ 2 : ℕ) *
          Real.exp (n * (1 - p) ^ ρ * (1 - p) / (1 - (1 - p) ^ ρ) ^ 2) /
          (((Fintype.card D).choose ρ : ℕ) : ℝ) +
      Real.exp (n * (1 - p) ^ ρ * (1 - p) ^ H / (1 - (1 - p) ^ ρ) ^ 2) - 1 := by
  classical
  set t := (1 - p) ^ ρ with htdef
  set s := Fintype.card S
  set M : ℝ := (((Fintype.card D).choose ρ : ℕ) : ℝ)
  set CB : ℝ := (((H * (Fintype.card D + 1) ^ H) ^ 2 : ℕ) : ℝ)
  set e1 := Real.exp (n * t * (1 - p) / (1 - t) ^ 2)
  set e2 := Real.exp (n * t * (1 - p) ^ H / (1 - t) ^ 2)
  set P := (univ : Finset D).powersetCard ρ
  have hq0 : 0 < 1 - p := by linarith
  have ht0 : 0 ≤ t := by positivity
  have h1t : 0 < 1 - t := by linarith
  have hM : 0 < M := Nat.cast_pos.2 (Nat.choose_pos hρ)
  have hPc : (P.card : ℝ) = M := by simp [P, M, card_powersetCard]
  have hμ : ex p (coverCount (S := S) (D := D) ρ) = M * (1 - t) ^ s := by
    rw [ex_coverCount, Finset.sum_congr rfl fun Q hQ => by
      rw [pr_hits, (mem_powersetCard.1 hQ).2], sum_const, nsmul_eq_mul, hPc]
  have h2 : ex p (fun x => coverCount (S := S) (D := D) ρ x ^ 2) ≤
      M * (1 - t) ^ s + M * CB * ((1 - t) ^ (2 * s) * e1) + M ^ 2 * ((1 - t) ^ (2 * s) * e2) := by
    rw [ex_coverCount_sq]
    calc _ ≤ ∑ Q ∈ P, ∑ Q' ∈ P, ((if Q' = Q then (1 - t) ^ s else 0) +
          (if (Q' \ Q).card < H then (1 - t) ^ (2 * s) * e1 else 0) +
          (1 - t) ^ (2 * s) * e2) :=
          sum_le_sum fun Q hQ => sum_le_sum fun Q' hQ' =>
            pr_pair_le hp hp1 H Q Q' (mem_powersetCard.1 hQ).2 (mem_powersetCard.1 hQ').2 ht hs
      _ = ∑ Q ∈ P, ((1 - t) ^ s +
            ((P.filter fun Q' => (Q' \ Q).card < H).card : ℝ) * ((1 - t) ^ (2 * s) * e1) +
            M * ((1 - t) ^ (2 * s) * e2)) := by
          refine sum_congr rfl fun Q hQ => ?_
          rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' P Q]
          simp only [hQ, ↓reduceIte]
          rw [← sum_filter,
            sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hPc]
      _ ≤ ∑ Q ∈ P, ((1 - t) ^ s + CB * ((1 - t) ^ (2 * s) * e1) +
            M * ((1 - t) ^ (2 * s) * e2)) := by
          refine sum_le_sum fun Q hQ => ?_
          gcongr
          exact Nat.cast_le.2 (card_near_le Q (mem_powersetCard.1 hQ).2 H)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hPc]; ring
  rw [pr_congr (B := fun x => coverCount (S := S) (D := D) ρ x = 0)
    (fun x => (coverCount_eq_zero_iff ρ x).symm)]
  have hμ0 : 0 < ex p (coverCount (S := S) (D := D) ρ) := by rw [hμ]; positivity
  refine (pr_eq_zero_le hp.le hp1.le _ hμ0).trans ?_
  rw [hμ]
  have hpos : 0 < (M * (1 - t) ^ s) ^ 2 := by positivity
  have hid : (1 / (M * (1 - t) ^ s) + CB * e1 / M + e2) * (M * (1 - t) ^ s) ^ 2 =
      M * (1 - t) ^ s + M * CB * ((1 - t) ^ (2 * s) * e1) + M ^ 2 * ((1 - t) ^ (2 * s) * e2) := by
    field_simp
    ring
  have : ex p (fun x => coverCount (S := S) (D := D) ρ x ^ 2) / (M * (1 - t) ^ s) ^ 2 ≤
      1 / (M * (1 - t) ^ s) + CB * e1 / M + e2 := by
    rw [div_le_iff₀ hpos, hid]; exact h2
  linarith

end Rows

/-! ## Binomial coefficients from below -/

lemma pow_le_choose_mul_pow (m r : ℕ) (h : r ≤ m) : m ^ r ≤ m.choose r * r ^ r := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hrm : r ≤ m := by omega
    have key := Nat.add_one_mul_choose_eq m r
    have h2 : (m + 1) ^ r ≤ m.choose r * (r + 1) ^ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · have h3 : (m + 1) ^ r * r ^ r ≤ m.choose r * (r + 1) ^ r * r ^ r := by
          calc (m + 1) ^ r * r ^ r = ((m + 1) * r) ^ r := (mul_pow _ _ _).symm
            _ ≤ (m * (r + 1)) ^ r := Nat.pow_le_pow_left (by nlinarith) r
            _ = m ^ r * (r + 1) ^ r := mul_pow _ _ _
            _ ≤ m.choose r * r ^ r * (r + 1) ^ r := Nat.mul_le_mul_right _ (ih m hrm)
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_right h3 (pow_pos hr r)
    calc (m + 1) ^ (r + 1) = (m + 1) * (m + 1) ^ r := by ring
      _ ≤ (m + 1) * (m.choose r * (r + 1) ^ r) := Nat.mul_le_mul_left _ h2
      _ = ((m + 1) * m.choose r) * (r + 1) ^ r := by ring
      _ = (m + 1).choose (r + 1) * (r + 1) ^ (r + 1) := by rw [key]; ring

/-- `κ^r ≤ C(m, r)` when `κ r ≤ m`, written as `e^{r log κ} ≤ C(m, r)`. -/
lemma exp_le_choose {κ : ℝ} (hκ : 1 ≤ κ) {m r : ℕ} (h : κ * r ≤ m) :
    Real.exp (r * Real.log κ) ≤ (m.choose r : ℝ) := by
  rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hrm : r ≤ m := by
      have : (r : ℝ) ≤ m := by nlinarith
      exact_mod_cast this
    have hn : ((m : ℝ)) ^ r ≤ (m.choose r : ℝ) * (r : ℝ) ^ r := by
      exact_mod_cast pow_le_choose_mul_pow m r hrm
    have h1 : κ ^ r * (r : ℝ) ^ r ≤ (m.choose r : ℝ) * (r : ℝ) ^ r := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) h r).trans hn
    exact le_of_mul_le_mul_right h1 (by positivity)

/-! ## The bound as a function of `L` -/

/-- The third term: `q^H ≤ L^{-2}` makes the pairs with `h ≥ H` negligible. -/
lemma term3_le {q β L γ t m : ℝ} {H : ℕ} (hq0 : 0 < q) (hlogq : Real.log q = -β) (hL : 0 < L)
    (hγ : 0 < γ) (h1t : 0 < 1 - t) (hnt : m ≤ γ * L / q) (hA2 : γ / (1 - t) ^ 2 ≤ γ + 1 / 2)
    (hH : 2 * Real.log L ≤ H * β) :
    Real.exp (m * q ^ H / (1 - t) ^ 2) ≤ Real.exp ((γ + 1 / 2) / (q * L)) := by
  have hqH : q ^ H ≤ 1 / L ^ 2 := by
    calc q ^ H = Real.exp (H * Real.log q) := by
          rw [Real.exp_natCast_mul, Real.exp_log hq0]
      _ ≤ Real.exp (Real.log (1 / L ^ 2)) := by
          apply Real.exp_le_exp.2
          rw [one_div, Real.log_inv, Real.log_pow, hlogq]; push_cast; linarith
      _ = 1 / L ^ 2 := Real.exp_log (by positivity)
  apply Real.exp_le_exp.2
  have h1 : m * q ^ H ≤ γ * L / q * (1 / L ^ 2) :=
    mul_le_mul hnt hqH (by positivity) (by positivity)
  have e : γ * L / q * (1 / L ^ 2) = γ / (q * L) := by field_simp
  rw [e] at h1
  calc m * q ^ H / (1 - t) ^ 2 ≤ γ / (q * L) / (1 - t) ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = γ / (1 - t) ^ 2 / (q * L) := by ring
    _ ≤ (γ + 1 / 2) / (q * L) := div_le_div_of_nonneg_right hA2 (by positivity)

/-- The second term, from the bounds on its three factors. -/
lemma term2_le {CB M x A B T R : ℝ} (hCB : CB ≤ Real.exp A) (he1 : x ≤ B)
    (hM : Real.exp R ≤ M) (hMpos : 0 < M) (hx : A + B ≤ T + R) :
    CB * Real.exp x / M ≤ Real.exp T := by
  rw [div_le_iff₀ hMpos]
  calc CB * Real.exp x ≤ Real.exp A * Real.exp B :=
        mul_le_mul hCB (Real.exp_le_exp.2 he1) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (A + B) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (T + R) := Real.exp_le_exp.2 hx
    _ = Real.exp T * Real.exp R := Real.exp_add _ _
    _ ≤ Real.exp T * M := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le

lemma exp_mul_exp_le {a b c d : ℝ} (h : a + b ≤ c + d) :
    Real.exp a * Real.exp b ≤ Real.exp c * Real.exp d := by
  rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 h

/-- `L = log_{1/q} n`, where `q = 1 - p`. -/
noncomputable def coverL (p : ℝ) (n : ℕ) : ℝ := Real.logb (1 / (1 - p)) n

/-- The cut-off `H = ⌈2 log L / log(1/q)⌉`, so that `q^H ≤ L^{-2}`. -/
noncomputable def coverH (p L : ℝ) : ℕ := ⌈2 * Real.log L / Real.log (1 / (1 - p))⌉₊

/-- The bound on `Pr(X = 0)` as a function of `L`: the terms `h = 0`, `1 ≤ h < H`, `h ≥ H`. -/
noncomputable def coverF (p γ κ L : ℝ) : ℝ :=
  Real.exp (Real.log κ / Real.log (1 / (1 - p)) * Real.log (γ * L / (1 - p)) -
      L / (2 * (1 - p))) +
    Real.exp (2 * coverH p L + 2 * coverH p L * Real.log (L ^ 2 + 1) +
      Real.log κ / Real.log (1 / (1 - p)) * Real.log (γ * L / (1 - p)) - L / 2) +
    (Real.exp ((γ + 1 / 2) / ((1 - p) * L)) - 1)

lemma cover_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {γ κ : ℝ} (hγ : 0 < γ)
    (hκ : Real.exp ((γ + 1) / (1 - p)) < κ) {n sS ℓ ρ : ℕ}
    (hL1 : 1 ≤ coverL p n) (hγL : 1 ≤ γ * coverL p n)
    (htn : γ * coverL p n / ((1 - p) * n) ≤ 1 / (4 * γ + 2))
    (hsS : sS ≤ n) (hℓ1 : κ * coverL p n ≤ ℓ) (hℓ2 : (ℓ : ℝ) ≤ coverL p n ^ 2)
    (hρ1 : γ * coverL p n < n * (1 - p) ^ ρ)
    (hρ2 : (n : ℝ) * (1 - p) ^ ρ ≤ γ * coverL p n / (1 - p)) :
    pr p (fun x : Fin sS × Fin ℓ → Bool =>
        ¬ ∃ Q : Finset (Fin ℓ), Q.card = ρ ∧ ∀ s, ∃ d ∈ Q, x (s, d) = true) ≤
      coverF p γ κ (coverL p n) := by
  have hLβ' : coverL p n * Real.log (1 / (1 - p)) = Real.log n := by
    have : Real.log (1 / (1 - p)) ≠ 0 := by
      rw [one_div, Real.log_inv, neg_ne_zero]
      exact (Real.log_neg (by linarith) (by linarith)).ne
    rw [coverL, Real.logb, div_mul_cancel₀ _ this]
  unfold coverF
  set L := coverL p n with hLdef
  set q := 1 - p with hqdef
  set β := Real.log (1 / q) with hβdef
  set Λ := Real.log κ with hΛdef
  set t := q ^ ρ with htdef
  set H := coverH p L with hHdef
  set c := Λ / β with hcdef
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hlogq : Real.log q = -β := by rw [hβdef, one_div, Real.log_inv]; ring
  have hβ : 0 < β := by have := Real.log_neg hq0 hq1; linarith
  have hLβ : L * β = Real.log n := hLβ'
  have hL0 : 0 < L := by linarith
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; rw [h0, Nat.cast_zero, Real.log_zero] at hLβ; nlinarith
    · exact_mod_cast h0
  have hκpos : 0 < κ := lt_trans (Real.exp_pos _) hκ
  have hκ1 : (γ + 1) / q < Λ := (Real.lt_log_iff_exp_lt hκpos).2 hκ
  have hγq : 0 < (γ + 1) / q := by positivity
  have hΛ : 0 < Λ := by linarith
  have hκ1' : 1 ≤ κ := by
    have := Real.add_one_le_exp ((γ + 1) / q); linarith
  have ht0 : 0 < t := by positivity
  -- logarithms of `n t`
  have hlognt : Real.log (n * t) = L * β - ρ * β := by
    rw [Real.log_mul hn.ne' ht0.ne', htdef, Real.log_pow, hlogq, ← hLβ]; ring
  have hγLq : 0 < γ * L / q := by positivity
  have hρβ : L * β - Real.log (γ * L / q) ≤ ρ * β := by
    have := Real.log_le_log (by positivity) hρ2
    linarith
  have hρL : (ρ : ℝ) < L := by
    have h1 : 1 < (n : ℝ) * t := by linarith
    have := Real.log_pos h1
    rw [hlognt] at this
    nlinarith
  have hκρ : κ * ρ ≤ ℓ := le_trans (by nlinarith) hℓ1
  have hρℓ : ρ ≤ ℓ := by
    have : (ρ : ℝ) ≤ ℓ := le_trans (by nlinarith) hκρ
    exact_mod_cast this
  have hnt : (n : ℝ) * t ≤ γ * L / q := hρ2
  have hntq : (n : ℝ) * t * q ≤ γ * L := by
    have := mul_le_mul_of_nonneg_right hnt hq0.le
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  have htt : t ≤ 1 / (4 * γ + 2) := by
    refine le_trans ?_ htn
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hthalf : t ≤ 1 / 2 := htt.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h1t : 0 < 1 - t := by linarith
  have h4 : 0 < 4 * γ + 2 := by linarith
  have htt' : t * (4 * γ + 2) ≤ 1 := by rwa [le_div_iff₀ h4] at htt
  have hA2 : γ / (1 - t) ^ 2 ≤ γ + 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hA1 : γ / (1 - t) ≤ γ + 1 / 2 := by
    rw [div_le_iff₀ h1t]; nlinarith
  -- the second-moment bound
  have hmain := pr_noCover_le (S := Fin sS) (D := Fin ℓ) hp0 hp1 H (n := (n : ℝ))
    (by simpa using hρℓ) hthalf (by simpa using hsS)
  simp only [Fintype.card_fin] at hmain
  rw [← hqdef, ← htdef] at hmain
  refine hmain.trans ?_
  clear hmain
  have hHge : 2 * Real.log L / β ≤ H := Nat.le_ceil _
  clear_value H c t Λ β q L
  -- the three terms
  have hM := exp_le_choose hκ1' hκρ
  rw [← hΛdef] at hM
  have hc : 0 ≤ c := by rw [hcdef]; exact div_nonneg hΛ.le hβ.le
  have hMpos : (0 : ℝ) < (ℓ.choose ρ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM
  have hρΛ : L * Λ - c * Real.log (γ * L / q) ≤ ρ * Λ := by
    have e : ρ * Λ = (ρ * β) * c := by rw [hcdef]; field_simp
    have e2 : L * Λ - c * Real.log (γ * L / q) = (L * β - Real.log (γ * L / q)) * c := by
      rw [hcdef]; field_simp
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right hρβ hc
  have hLΛ : (γ + 1) * (L / q) ≤ L * Λ := by
    have := mul_le_mul_of_nonneg_left hκ1.le hL0.le
    calc (γ + 1) * (L / q) = L * ((γ + 1) / q) := by ring
      _ ≤ L * Λ := this
  have hLq : L ≤ L / q := by rw [le_div_iff₀ hq0]; exact mul_le_of_le_one_right hL0.le hq1.le
  -- term 1
  have hpow : Real.exp (-(n * t / (1 - t))) ≤ (1 - t) ^ sS := by
    have hb : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
      have := Real.add_one_le_exp (t / (1 - t))
      have e : t / (1 - t) + 1 = 1 / (1 - t) := by
        rw [div_add_one h1t.ne']; congr 1; ring
      rw [e] at this
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1t, ← one_div]
      exact this
    calc Real.exp (-(n * t / (1 - t))) ≤ Real.exp (sS * (-(t / (1 - t)))) := by
          apply Real.exp_le_exp.2
          have : (sS : ℝ) * (t / (1 - t)) ≤ n * (t / (1 - t)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsS) (by positivity)
          rw [mul_div_assoc]; linarith
      _ = Real.exp (-(t / (1 - t))) ^ sS := Real.exp_natCast_mul _ _
      _ ≤ (1 - t) ^ sS := pow_le_pow_left₀ (Real.exp_pos _).le hb sS
  have hT1 : 1 / ((ℓ.choose ρ : ℝ) * (1 - t) ^ sS) ≤
      Real.exp (c * Real.log (γ * L / q) - L / (2 * q)) := by
    calc 1 / ((ℓ.choose ρ : ℝ) * (1 - t) ^ sS)
        ≤ 1 / (Real.exp (ρ * Λ) * Real.exp (-(n * t / (1 - t)))) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul hM hpow (by positivity)
            hMpos.le)
      _ = Real.exp (n * t / (1 - t) - ρ * Λ) := by
          rw [← Real.exp_add, one_div, ← Real.exp_neg]
          congr 1
          linarith
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h1 : (n : ℝ) * t / (1 - t) ≤ (γ + 1 / 2) * (L / q) := by
            calc (n : ℝ) * t / (1 - t) ≤ γ * L / q / (1 - t) :=
                  div_le_div_of_nonneg_right hnt h1t.le
              _ = γ / (1 - t) * (L / q) := by ring
              _ ≤ (γ + 1 / 2) * (L / q) := mul_le_mul_of_nonneg_right hA1 (by positivity)
          have e : L / (2 * q) = (1 / 2) * (L / q) := by ring
          rw [e]
          linarith
  -- term 2
  have hCB : (((H * (ℓ + 1) ^ H) ^ 2 : ℕ) : ℝ) ≤
      Real.exp (2 * H + 2 * H * Real.log (L ^ 2 + 1)) := by
    push_cast
    have hH : (H : ℝ) ≤ Real.exp H := by have := Real.add_one_le_exp (H : ℝ); linarith
    have hl : ((ℓ : ℝ) + 1) ^ H = Real.exp (H * Real.log (ℓ + 1)) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
    have hlog : Real.log ((ℓ : ℝ) + 1) ≤ Real.log (L ^ 2 + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    calc ((H : ℝ) * ((ℓ : ℝ) + 1) ^ H) ^ 2 = ((H : ℝ) * Real.exp (H * Real.log (ℓ + 1))) ^ 2 := by
          rw [hl]
      _ ≤ (Real.exp H * Real.exp (H * Real.log (ℓ + 1))) ^ 2 := by gcongr
      _ = Real.exp (2 * H + 2 * H * Real.log (ℓ + 1)) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : (H : ℝ) * Real.log (ℓ + 1) ≤ H * Real.log (L ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
          linarith
  have he1 : n * t * q / (1 - t) ^ 2 ≤ (γ + 1 / 2) * L := by
    calc (n : ℝ) * t * q / (1 - t) ^ 2 ≤ γ * L / (1 - t) ^ 2 :=
          div_le_div_of_nonneg_right hntq (by positivity)
      _ = γ / (1 - t) ^ 2 * L := by ring
      _ ≤ (γ + 1 / 2) * L := mul_le_mul_of_nonneg_right hA2 hL0.le
  have e : (γ + 1) * (L / q) ≥ (γ + 1) * L := mul_le_mul_of_nonneg_left hLq (by linarith)
  have hx2 : 2 * (H : ℝ) + 2 * H * Real.log (L ^ 2 + 1) + (γ + 1 / 2) * L ≤
      2 * H + 2 * H * Real.log (L ^ 2 + 1) + c * Real.log (γ * L / q) - L / 2 + ρ * Λ := by
    linarith only [hρΛ, hLΛ, e]
  have hT2 := term2_le hCB he1 hM hMpos hx2
  -- term 3
  have hHβ : 2 * Real.log L ≤ H * β := (div_le_iff₀ hβ).1 hHge
  have hT3 := term3_le (H := H) hq0 hlogq hL0 hγ h1t hnt hA2 hHβ
  linarith only [hT1, hT2, hT3]

/-! ## The bound tends to zero -/

/-- `K (1 + log L)² ≤ A L` for large `L`. -/
lemma eventually_log_sq_le (K A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, K * (1 + Real.log L) ^ 2 ≤ A * L := by
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  filter_upwards [eventually_ge_atTop (max 1 ((25 * K' / A) ^ 2))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  set v := Real.sqrt L
  set u := Real.sqrt v
  have hv : v ^ 2 = L := Real.sq_sqrt (by linarith)
  have hv1 : 1 ≤ v := Real.one_le_sqrt.2 hL1
  have hu : u ^ 2 = v := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 hv1
  have hlog : Real.log L = 4 * Real.log u := by
    rw [← hv, ← hu, ← pow_mul, Real.log_pow]; norm_num
  have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h1 : (1 + Real.log L) ^ 2 ≤ 25 * v := by
    have : 1 + Real.log L ≤ 5 * u := by linarith
    calc (1 + Real.log L) ^ 2 ≤ (5 * u) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      _ = 25 * v := by rw [← hu]; ring
  have hK : K * (1 + Real.log L) ^ 2 ≤ K' * (25 * v) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h1 hK')
  have hv2 : 25 * K' / A ≤ v := by
    have := le_trans (le_max_right _ _) hL
    calc 25 * K' / A = Real.sqrt ((25 * K' / A) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt this
  calc K * (1 + Real.log L) ^ 2 ≤ K' * (25 * v) := hK
    _ = (25 * K' / A) * A * v := by field_simp
    _ ≤ v * A * v := by gcongr
    _ = A * L := by rw [← hv]; ring

/-- A function below `K (1 + log L)² - A L` tends to `-∞`. -/
lemma tendsto_atBot_of_le_log_sq {g : ℝ → ℝ} (K A : ℝ) (hA : 0 < A)
    (hg : ∀ᶠ L : ℝ in atTop, g L ≤ K * (1 + Real.log L) ^ 2 - A * L) :
    Tendsto g atTop atBot := by
  have hlim : Tendsto (fun L : ℝ => -(A / 2 * L)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (half_pos hA))
  refine tendsto_atBot_mono' atTop ?_ hlim
  filter_upwards [hg, eventually_log_sq_le K (A / 2) (half_pos hA)] with L h1 h2
  linarith

lemma log_mul_le {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) :
    Real.log (a * L) ≤ (1 + |Real.log a|) * (1 + Real.log L) ^ 2 := by
  have h0 : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.log_mul ha.ne' (by linarith)]
  have h1 : Real.log a ≤ |Real.log a| := le_abs_self _
  have h2 : 0 ≤ |Real.log a| := abs_nonneg _
  have h3 : 1 + Real.log L ≤ (1 + Real.log L) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + |Real.log a|), mul_nonneg h2 h0]

theorem tendsto_coverF {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {γ κ : ℝ} (hγ : 0 < γ)
    (hκ : Real.exp ((γ + 1) / (1 - p)) < κ) :
    Tendsto (coverF p γ κ) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := by
    rw [one_div, Real.log_inv]; have := Real.log_neg hq0 (by linarith); linarith
  have hκ1 : 0 < Real.log κ := by
    have h1 : 1 < Real.exp ((γ + 1) / (1 - p)) := by
      have := Real.add_one_le_exp ((γ + 1) / (1 - p))
      have : 0 < (γ + 1) / (1 - p) := by positivity
      linarith
    exact Real.log_pos (by linarith)
  set c := Real.log κ / Real.log (1 / (1 - p)) with hc
  have hc0 : 0 ≤ c := by positivity
  set lg := |Real.log (γ / (1 - p))|
  have hlog : ∀ L : ℝ, 1 ≤ L →
      c * Real.log (γ * L / (1 - p)) ≤ c * (1 + lg) * (1 + Real.log L) ^ 2 := by
    intro L hL
    have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_mul_le (by positivity) hL) hc0
  -- the first term
  have hA : Tendsto (fun L : ℝ => Real.exp (c * Real.log (γ * L / (1 - p)) -
      L / (2 * (1 - p)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_of_le_log_sq (c * (1 + lg))
      (1 / (2 * (1 - p))) (by positivity) ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have := hlog L hL
    have e : L / (2 * (1 - p)) = 1 / (2 * (1 - p)) * L := by ring
    rw [e]; linarith
  -- the second term
  have hB : Tendsto (fun L : ℝ => Real.exp (2 * coverH p L + 2 * coverH p L *
      Real.log (L ^ 2 + 1) + c * Real.log (γ * L / (1 - p)) - L / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot_of_le_log_sq
      (4 * (2 / Real.log (1 / (1 - p)) + 1) + c * (1 + lg)) (1 / 2) (by norm_num) ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL
    have hH : (coverH p L : ℝ) ≤ (2 / Real.log (1 / (1 - p)) + 1) * (1 + Real.log L) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log L / Real.log (1 / (1 - p)) by
        positivity)
      have e : 2 * Real.log L / Real.log (1 / (1 - p)) =
          2 / Real.log (1 / (1 - p)) * Real.log L := by ring
      rw [e] at this
      have h2 : 0 ≤ 2 / Real.log (1 / (1 - p)) := by positivity
      unfold coverH
      rw [e]
      nlinarith
    have hl2 : Real.log (L ^ 2 + 1) ≤ 1 + 2 * Real.log L := by
      have h1 : L ^ 2 + 1 ≤ 2 * L ^ 2 := by nlinarith
      calc Real.log (L ^ 2 + 1) ≤ Real.log (2 * L ^ 2) := Real.log_le_log (by positivity) h1
        _ = Real.log 2 + 2 * Real.log L := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 2 * Real.log L := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hH0 : (0 : ℝ) ≤ coverH p L := Nat.cast_nonneg _
    have h3 : 2 * (coverH p L : ℝ) + 2 * coverH p L * Real.log (L ^ 2 + 1) ≤
        4 * (2 / Real.log (1 / (1 - p)) + 1) * (1 + Real.log L) ^ 2 := by
      have h4 : 2 * (coverH p L : ℝ) + 2 * coverH p L * Real.log (L ^ 2 + 1) ≤
          4 * coverH p L * (1 + Real.log L) := by nlinarith
      have h5 : 4 * (coverH p L : ℝ) * (1 + Real.log L) ≤
          4 * ((2 / Real.log (1 / (1 - p)) + 1) * (1 + Real.log L)) * (1 + Real.log L) := by
        gcongr
      linarith
    have := hlog L hL
    have e : L / 2 = 1 / 2 * L := by ring
    rw [e]
    nlinarith
  -- the third term
  have hC : Tendsto (fun L : ℝ => Real.exp ((γ + 1 / 2) / ((1 - p) * L)) - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => (γ + 1 / 2) / ((1 - p) * L)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hq0)
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
    simpa using h2
  have h := (hA.add hB).add hC
  rw [add_zero, add_zero] at h
  exact h

/-! ## The lemma -/

/-- **Lemma `cover`** of the note: with `L = log_{1/q} n`, `κ L ≤ ℓ ≤ L²`, `|S| ≤ n` and `ρ` the
integer with `γ L < n q^ρ ≤ γ L / q`, the probability that no `ρ`-subset of `D` is hit by every
point of `S` is at most `ε` for all large `n`, uniformly in `|S|`, `ℓ` and `ρ`. -/
theorem cover {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (γ κ : ℝ) (hγ : 0 < γ)
    (hκ : Real.exp ((γ + 1) / (1 - p)) < κ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (sS ℓ ρ : ℕ), sS ≤ n → κ * coverL p n ≤ ℓ →
      (ℓ : ℝ) ≤ coverL p n ^ 2 → γ * coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ γ * coverL p n / (1 - p) →
      pr p (fun x : Fin sS × Fin ℓ → Bool =>
        ¬ ∃ Q : Finset (Fin ℓ), Q.card = ρ ∧ ∀ s, ∃ d ∈ Q, x (s, d) = true) ≤ ε := by
  intro ε hε
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb
  have hLt : Tendsto (fun n : ℕ => coverL p n) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in atTop, coverF p γ κ (coverL p n) < ε :=
    (tendsto_order.1 ((tendsto_coverF hp0 hp1 hγ hκ).comp hLt)).2 ε hε
  have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ coverL p n := hLt.eventually_ge_atTop 1
  have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ γ * coverL p n :=
    (hLt.eventually_ge_atTop (1 / γ)).mono fun n h => by
      rwa [div_le_iff₀ hγ, mul_comm] at h
  have h4 : ∀ᶠ n : ℕ in atTop, γ * coverL p n / ((1 - p) * n) ≤ 1 / (4 * γ + 2) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ht : Tendsto (fun n : ℕ => γ / ((1 - p) * Real.log (1 / (1 - p))) *
        (Real.log n / n)) atTop (𝓝 (γ / ((1 - p) * Real.log (1 / (1 - p))) * 0)) :=
      (hlog.comp tendsto_natCast_atTop_atTop).const_mul _
    rw [mul_zero] at ht
    have hpos : (0 : ℝ) < 1 / (4 * γ + 2) := by positivity
    filter_upwards [(tendsto_order.1 ht).2 _ hpos] with n hn
    have e : γ * coverL p n / ((1 - p) * n) =
        γ / ((1 - p) * Real.log (1 / (1 - p))) * (Real.log n / n) := by
      rw [coverL, Real.logb]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [e]; exact hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and h4)))
  refine ⟨N, fun n hn sS ℓ ρ hs hl1 hl2 hr1 hr2 => ?_⟩
  obtain ⟨ha, hb2, hc, hd⟩ := hN n hn
  exact (cover_step hp0 hp1 hγ hκ hb2 hc hd hs hl1 hl2 hr1 hr2).trans ha.le

end Modal.Random
