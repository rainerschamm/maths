import Maths.Random.S021NestedSum
import Maths.Random.S005Sum
import Maths.Random.TraceSum
import Maths.Random.Indep

/-!
# S21–S24: merged clusters, three kinds of pairs of sets, nested kernels

Monograph chapter 4, section "Merged hosts and critical cycles", up to the nested kernels:
Lemma 4.21 (S21, `lem:merging`), Lemma S24 (`lem:inner-sum`), Theorem S23
(`thm:nested-kernels`) and Proposition S22 (`prop:pairs-of-sets`).

## Statements

* **S21** (`S021_one`, `S021_two`), combinatorial, any frames. An `ℱ`-partition of `𝒢` is the
  family of fibres `P_t = f⁻¹(t)` of a p-morphism `f : 𝒢 → ℱ` (surjectivity is not needed);
  `P_S = f⁻¹(S)`. (1) no arrow of `ℱ` from `S` to `T` ⟹ no arrow of `𝒢` from `P_S` to `P_T`;
  (2) every point of `S` has an arrow into `T` ⟹ every point of `P_S` has a successor in `P_T`.
* **S24** (`S024`, in `Maths/Random/S021InnerSum.lean`): verified as stated, with the book's
  constants `δ`, `C₁` (pure analysis).
* **S23** (`S023`, `S023_bigO`, `S023_tendsto`, `S023_as`): for `0 < p < 1`, `q = 1 - p`, the
  expected number `E N_n` of nested kernels (`expectedPairs p NestedKernel`, a true expectation:
  `∑_E weight(E) · #{(U,W) : …}`) equals `∑_{k,w} X(k,w)` exactly (`S023_exact`), and for every
  `ε > 0`, for all large `n`, `E N_n ≤ (1+ε) · 2√e(2C₁+1)/√(πL)`, `L = log n / log(1/q)` — the
  book's `(1 + o(1))` form with its constant. Hence `E N_n = O(1/√log n)`, `E N_n → 0`, and
  `Pr(𝒢_n has a nested kernel) → 0`.
* **S22** (`S022`): for each of the three types, the expected number of pairs tends to `0`, and
  the probability that such a pair exists tends to `0`. Type 3 is S23 (with its rate). Types 1
  and 2: **limit only**; the rates `O((log n)³/n)` and `O(1/log n)` are not verified. Type 1 is
  bounded by the `K_5` sum (`k5Sum`, binomial theorem over `|T|`), type 2 by
  `exp(2q/p²) · tr(Π²)` with `Π` the matrix of S173 (`trace_tendsto_zero` with `k = 2`), as the
  book says ("what the proofs for `K_5` and `K_9` really show"); the book's own case analysis for
  `K_9` is not used.

Pairs are ordered pairs of `Finset`s of points of `𝒢_n = Fin n`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-! ## S21: merging clusters -/

section S21

variable {G F : Type*} {RG : G → G → Prop} {RF : F → F → Prop} {f : G → F}

/-- **S21 (1).** If `ℱ` has no arrow from `S` to `T`, then `𝒢` has no arrow from `P_S` to
`P_T`. -/
theorem S021_one (hf : IsPMorphism RG RF f) {S T : Set F}
    (h : ∀ s ∈ S, ∀ t ∈ T, ¬ RF s t) :
    ∀ u ∈ f ⁻¹' S, ∀ v ∈ f ⁻¹' T, ¬ RG u v := fun u hu v hv huv =>
  h (f u) hu (f v) hv (hf.forth u v huv)

/-- **S21 (2).** If every point of `S` has an arrow into `T`, then every point of `P_S` has a
successor in `P_T`. -/
theorem S021_two (hf : IsPMorphism RG RF f) {S T : Set F}
    (h : ∀ s ∈ S, ∃ t ∈ T, RF s t) :
    ∀ u ∈ f ⁻¹' S, ∃ v ∈ f ⁻¹' T, RG u v := by
  intro u hu
  obtain ⟨t, ht, hst⟩ := h (f u) hu
  obtain ⟨v, huv, hvt⟩ := hf.back u t hst
  exact ⟨v, by simp [Set.mem_preimage, hvt, ht], huv⟩

end S21

/-! ## Pairs of sets in a frame on `Fin n` -/

section Pairs

variable {n : ℕ}

/-- `S` is independent. -/
def SIndep (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ R u v

/-- No arrow from `S` to `T`. -/
def NoArr (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) : Prop := ∀ u ∈ S, ∀ v ∈ T, ¬ R u v

/-- `u` has a successor in `T`. -/
def Sees (R : Fin n → Fin n → Prop) (u : Fin n) (T : Finset (Fin n)) : Prop := ∃ v ∈ T, R u v

/-- Type 1 of S22. -/
def PairType1 (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) : Prop :=
  Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ SIndep R S ∧ NoArr R S T ∧ NoArr R T S ∧
    ∀ x, x ∉ S → x ∉ T → Sees R x S

/-- Type 2 of S22. -/
def PairType2 (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) : Prop :=
  Disjoint S T ∧ S.Nonempty ∧ T.Nonempty ∧ NoArr R S T ∧ NoArr R T S ∧
    ∀ x, x ∉ S → x ∉ T → Sees R x S ∧ Sees R x T

/-- Type 3 of S22 = the nested kernels of S23: (i) `U` independent, (ii) `W` independent,
(iii) no arrow from `W` to `U`, (iv) every point of `U` sees `W`, (v) every point outside
`U ∪ W` sees `U`. -/
def NestedKernel (R : Fin n → Fin n → Prop) (U W : Finset (Fin n)) : Prop :=
  Disjoint U W ∧ U.Nonempty ∧ W.Nonempty ∧ SIndep R U ∧ SIndep R W ∧ NoArr R W U ∧
    (∀ u ∈ U, Sees R u W) ∧ ∀ x, x ∉ U → x ∉ W → Sees R x U

open Classical in
/-- The expected number of pairs `(S, T)` with property `A` in `𝒢_n`:
`∑_E weight(E) · #{(S,T) : A (rel E) S T}`. -/
noncomputable def expectedPairs (p : ℝ)
    (A : (Fin n → Fin n → Prop) → Finset (Fin n) → Finset (Fin n) → Prop) : ℝ :=
  ∑ E : Config n, weight p E *
    ((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      (fun ST => A (rel E) ST.1 ST.2)).card

/-- Linearity of expectation. -/
lemma expectedPairs_eq (p : ℝ)
    (A : (Fin n → Fin n → Prop) → Finset (Fin n) → Finset (Fin n) → Prop) :
    expectedPairs p A = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      prob p (fun E => A (rel E) S T) := by
  classical
  unfold expectedPairs prob
  calc ∑ E : Config n, weight p E *
        ((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
          (fun ST => A (rel E) ST.1 ST.2)).card
      = ∑ E : Config n, ∑ ST : Finset (Fin n) × Finset (Fin n),
          (if A (rel E) ST.1 ST.2 then weight p E else 0) := by
        refine sum_congr rfl fun E _ => ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun ST _ => ?_
        split_ifs <;> simp
    _ = ∑ ST : Finset (Fin n) × Finset (Fin n), ∑ E : Config n,
          (if A (rel E) ST.1 ST.2 then weight p E else 0) := sum_comm
    _ = _ := Fintype.sum_prod_type' (fun S T => ∑ E : Config n,
          (if A (rel E) S T then weight p E else 0))

/-- Markov: `Pr(∃ (S,T) with A) ≤ E[#pairs]`. -/
lemma prob_exists_pair_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : (Fin n → Fin n → Prop) → Finset (Fin n) → Finset (Fin n) → Prop) :
    prob p (fun E => ∃ S T, A (rel E) S T) ≤ expectedPairs p A := by
  classical
  rw [expectedPairs_eq]
  calc prob p (fun E => ∃ S T, A (rel E) S T)
      ≤ prob p (fun E => ∃ ST ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))),
          A (rel E) ST.1 ST.2) :=
        prob_mono hp hp1 fun E h => by
          obtain ⟨S, T, h⟩ := h
          exact ⟨(S, T), mem_univ _, h⟩
    _ ≤ ∑ ST ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))),
          prob p (fun E => A (rel E) ST.1 ST.2) :=
        prob_exists_le hp hp1 (univ : Finset (Finset (Fin n) × Finset (Fin n)))
          (fun ST E => A (rel E) ST.1 ST.2)
    _ = _ := Fintype.sum_prod_type' (fun S T => prob p (fun E => A (rel E) S T))

end Pairs

/-! ## Row probabilities and the exact first moments -/

section Rows

variable {p : ℝ} {n : ℕ}

lemma s021_rowProb_eq_pr (B : (Fin n → Bool) → Prop) : rowProb p B = pr p B := rfl

lemma s021_dep_none (A : Finset (Fin n)) :
    DependsOn (fun r : Fin n → Bool => ∀ v ∈ A, r v = false) (A : Set (Fin n)) :=
  fun x y hxy => forall₂_congr fun v hv => by rw [hxy v (mem_coe.2 hv)]

lemma s021_dep_some (A : Finset (Fin n)) :
    DependsOn (fun r : Fin n → Bool => ∃ v ∈ A, r v = true) (A : Set (Fin n)) :=
  fun x y hxy => by
    show (∃ v ∈ A, x v = true) ↔ ∃ v ∈ A, y v = true
    exact exists_congr fun v => and_congr_right fun hv => by rw [hxy v (mem_coe.2 hv)]

lemma s021_row_none (A : Finset (Fin n)) :
    rowProb p (fun r : Fin n → Bool => ∀ v ∈ A, r v = false) = (1 - p) ^ A.card :=
  pr_allFalse A

lemma s021_row_some (A : Finset (Fin n)) :
    rowProb p (fun r : Fin n → Bool => ∃ v ∈ A, r v = true) = 1 - (1 - p) ^ A.card :=
  pr_someTrue A

lemma s021_row_none_some {A B : Finset (Fin n)} (h : Disjoint A B) :
    rowProb p (fun r : Fin n → Bool => (∀ v ∈ A, r v = false) ∧ ∃ v ∈ B, r v = true) =
      (1 - p) ^ A.card * (1 - (1 - p) ^ B.card) := by
  rw [s021_rowProb_eq_pr, pr_and (s021_dep_none A) (s021_dep_some B) (disjoint_coe.2 h)]
  exact congrArg₂ _ (pr_allFalse A) (pr_someTrue B)

lemma s021_row_some_some {A B : Finset (Fin n)} (h : Disjoint A B) :
    rowProb p (fun r : Fin n → Bool => (∃ v ∈ A, r v = true) ∧ ∃ v ∈ B, r v = true) =
      (1 - (1 - p) ^ A.card) * (1 - (1 - p) ^ B.card) := by
  rw [s021_rowProb_eq_pr, pr_and (s021_dep_some A) (s021_dep_some B) (disjoint_coe.2 h)]
  exact congrArg₂ _ (pr_someTrue A) (pr_someTrue B)

open Classical in
lemma s021_prod_three {S T : Finset (Fin n)} (h : Disjoint S T) (a b c : ℝ) :
    ∏ u : Fin n, (if u ∈ S then a else if u ∈ T then b else c) =
      a ^ S.card * b ^ T.card * c ^ (n - S.card - T.card) := by
  rw [prod_ite, prod_const, prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  have hT : ((univ : Finset (Fin n)).filter (fun u => u ∉ S)).filter (fun u => u ∈ T) = T := by
    ext u; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun hu => ⟨fun hS => disjoint_left.1 h hS hu, hu⟩
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ S)
  have h2 := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n)).filter (fun u => u ∉ S)) (· ∈ T)
  rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at h1
  rw [hT] at h2 ⊢
  rw [mul_assoc]
  congr 3
  omega

lemma s021_prob_false : prob p (fun _ : Config n => False) = 0 := by
  unfold prob; simp

end Rows

section Count

variable {n : ℕ}

open Classical in
/-- Counting the pairs by their sizes. -/
lemma s021_pair_sum (F : ℕ → ℕ → ℝ) :
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (if Disjoint S T ∧ S.Nonempty ∧ T.Nonempty then F S.card T.card else 0) =
      ∑ k ∈ Icc 1 n, ∑ w ∈ Icc 1 (n - k),
        ((n.choose k : ℝ) * ((n - k).choose w : ℝ)) * F k w := by
  have hrange : ∀ (N : ℕ) (g : ℕ → ℝ), ∑ m ∈ range (N + 1),
      (N.choose m : ℝ) * (if 1 ≤ m then g m else 0) = ∑ m ∈ Icc 1 N, (N.choose m : ℝ) * g m := by
    intro N g
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    ext m; simp only [mem_filter, mem_range, mem_Icc]; omega
  have hinner : ∀ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (if Disjoint S T ∧ S.Nonempty ∧ T.Nonempty then F S.card T.card else 0) =
      if S.Nonempty then ∑ w ∈ Icc 1 (n - S.card),
        ((n - S.card).choose w : ℝ) * F S.card w else 0 := by
    intro S
    by_cases hS : S.Nonempty
    · simp only [hS, true_and, ite_true]
      have hf : (univ : Finset (Finset (Fin n))).filter (fun T => Disjoint S T) =
          (Sᶜ).powerset := by
        ext T
        simp only [mem_filter, mem_univ, true_and, mem_powerset]
        rw [subset_compl_iff_disjoint_left, disjoint_comm]
      have : ∑ T : Finset (Fin n), (if Disjoint S T ∧ T.Nonempty then F S.card T.card else 0) =
          ∑ T ∈ (Sᶜ).powerset, (fun m => if 1 ≤ m then F S.card m else 0) T.card := by
        rw [← hf, sum_filter]
        refine sum_congr rfl fun T _ => ?_
        by_cases hd : Disjoint S T
        · simp only [hd, true_and, ite_true]
          by_cases hT : T.Nonempty
          · simp [hT, Nat.one_le_iff_ne_zero, card_ne_zero.2 hT]
          · rw [not_nonempty_iff_eq_empty] at hT
            simp [hT]
        · simp [hd]
      rw [this, sum_powerset_apply_card (fun m => if 1 ≤ m then F S.card m else 0),
        card_compl, Fintype.card_fin]
      simp_rw [nsmul_eq_mul]
      exact hrange _ _
    · simp [hS]
  simp_rw [hinner]
  have hout : ∑ S : Finset (Fin n), (if S.Nonempty then ∑ w ∈ Icc 1 (n - S.card),
        ((n - S.card).choose w : ℝ) * F S.card w else 0) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset, (fun m => if 1 ≤ m then ∑ w ∈ Icc 1 (n - m),
        ((n - m).choose w : ℝ) * F m w else 0) S.card := by
    rw [powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S.Nonempty
    · simp [hS, Nat.one_le_iff_ne_zero, card_ne_zero.2 hS]
    · rw [not_nonempty_iff_eq_empty] at hS
      simp [hS]
  rw [hout, sum_powerset_apply_card (fun m => if 1 ≤ m then ∑ w ∈ Icc 1 (n - m),
        ((n - m).choose w : ℝ) * F m w else 0), card_univ, Fintype.card_fin]
  simp_rw [nsmul_eq_mul]
  rw [hrange]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => by ring

end Count

/-! ## The probabilities of the three types for a fixed pair -/

section Types

variable {p : ℝ} {n : ℕ}

open Classical in
lemma s021_prob_rows3 {S T : Finset (Fin n)} (hd : Disjoint S T)
    (A B C : (Fin n → Bool) → Prop) :
    prob p (fun E : Config n => ∀ u, if u ∈ S then A (E u) else if u ∈ T then B (E u)
      else C (E u)) =
      rowProb p A ^ S.card * rowProb p B ^ T.card * rowProb p C ^ (n - S.card - T.card) := by
  rw [prob_rows (p := p) (fun u r => if u ∈ S then A r else if u ∈ T then B r else C r)]
  rw [← s021_prod_three hd]
  refine prod_congr rfl fun u _ => ?_
  split_ifs <;> rfl

lemma s021_event_false {P : Prop} {A : Config n → Prop} (h : ∀ E, A E → P) (hP : ¬ P) :
    prob p A = 0 := by
  have : A = fun _ => False := funext fun E => propext ⟨fun hA => hP (h E hA), False.elim⟩
  rw [this]; exact s021_prob_false

lemma s021_not_rel {E : Config n} {u v : Fin n} : ¬ rel E u v ↔ E u v = false := by
  simp [rel]

/-- The first moment of type 3 (nested kernels) for a fixed pair. -/
noncomputable def s021F3 (p : ℝ) (n k w : ℕ) : ℝ :=
  ((1 - p) ^ k * (1 - (1 - p) ^ w)) ^ k * ((1 - p) ^ (w + k)) ^ w *
    (1 - (1 - p) ^ k) ^ (n - k - w)

/-- The first moment of type 1 for a fixed pair. -/
noncomputable def s021F1 (p : ℝ) (n k w : ℕ) : ℝ :=
  ((1 - p) ^ (k + w)) ^ k * ((1 - p) ^ k) ^ w * (1 - (1 - p) ^ k) ^ (n - k - w)

/-- The first moment of type 2 for a fixed pair. -/
noncomputable def s021F2 (p : ℝ) (n k w : ℕ) : ℝ :=
  ((1 - p) ^ w) ^ k * ((1 - p) ^ k) ^ w *
    ((1 - (1 - p) ^ k) * (1 - (1 - p) ^ w)) ^ (n - k - w)

open Classical in
lemma s021_prob_nested (U W : Finset (Fin n)) :
    prob p (fun E => NestedKernel (rel E) U W) =
      if Disjoint U W ∧ U.Nonempty ∧ W.Nonempty then s021F3 p n U.card W.card else 0 := by
  split_ifs with hc
  · obtain ⟨hd, hU, hW⟩ := hc
    have hev : (fun E : Config n => NestedKernel (rel E) U W) = fun E => ∀ u,
        if u ∈ U then ((∀ v ∈ U, E u v = false) ∧ ∃ v ∈ W, E u v = true)
        else if u ∈ W then (∀ v ∈ W ∪ U, E u v = false) else (∃ v ∈ U, E u v = true) := by
      funext E
      apply propext
      constructor
      · rintro ⟨-, -, -, hiU, hiW, hWU, hsee, hout⟩ u
        by_cases hu : u ∈ U
        · rw [if_pos hu]
          exact ⟨fun v hv => s021_not_rel.1 (hiU u hu v hv), hsee u hu⟩
        · rw [if_neg hu]
          by_cases hw : u ∈ W
          · rw [if_pos hw]
            intro v hv
            rcases mem_union.1 hv with hv | hv
            · exact s021_not_rel.1 (hiW u hw v hv)
            · exact s021_not_rel.1 (hWU u hw v hv)
          · rw [if_neg hw]; exact hout u hu hw
      · intro h
        have hW' : ∀ u ∈ W, ∀ v ∈ W ∪ U, E u v = false := fun u hu => by
          have := h u
          rwa [if_neg (disjoint_right.1 hd hu), if_pos hu] at this
        refine ⟨hd, hU, hW, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu v hv
          have := h u; rw [if_pos hu] at this
          exact s021_not_rel.2 (this.1 v hv)
        · intro u hu v hv
          exact s021_not_rel.2 (hW' u hu v (mem_union_left _ hv))
        · intro u hu v hv
          exact s021_not_rel.2 (hW' u hu v (mem_union_right _ hv))
        · intro u hu
          have := h u; rw [if_pos hu] at this
          exact this.2
        · intro x hx hx'
          have := h x; rwa [if_neg hx, if_neg hx'] at this
    rw [hev]
    refine (s021_prob_rows3 (p := p) hd
      (fun r => (∀ v ∈ U, r v = false) ∧ ∃ v ∈ W, r v = true)
      (fun r => ∀ v ∈ W ∪ U, r v = false) (fun r => ∃ v ∈ U, r v = true)).trans ?_
    rw [s021_row_none_some hd, s021_row_none, s021_row_some,
      card_union_of_disjoint (disjoint_comm.1 hd)]
    rfl
  · exact s021_event_false (fun E (h : NestedKernel (rel E) U W) => ⟨h.1, h.2.1, h.2.2.1⟩) hc

open Classical in
lemma s021_prob_type1 (S T : Finset (Fin n)) :
    prob p (fun E => PairType1 (rel E) S T) =
      if Disjoint S T ∧ S.Nonempty ∧ T.Nonempty then s021F1 p n S.card T.card else 0 := by
  split_ifs with hc
  · obtain ⟨hd, hS, hT⟩ := hc
    have hev : (fun E : Config n => PairType1 (rel E) S T) = fun E => ∀ u,
        if u ∈ S then (∀ v ∈ S ∪ T, E u v = false)
        else if u ∈ T then (∀ v ∈ S, E u v = false) else (∃ v ∈ S, E u v = true) := by
      funext E
      apply propext
      constructor
      · rintro ⟨-, -, -, hiS, hST, hTS, hout⟩ u
        by_cases hu : u ∈ S
        · rw [if_pos hu]
          intro v hv
          rcases mem_union.1 hv with hv | hv
          · exact s021_not_rel.1 (hiS u hu v hv)
          · exact s021_not_rel.1 (hST u hu v hv)
        · rw [if_neg hu]
          by_cases hw : u ∈ T
          · rw [if_pos hw]
            exact fun v hv => s021_not_rel.1 (hTS u hw v hv)
          · rw [if_neg hw]; exact hout u hu hw
      · intro h
        have hS' : ∀ u ∈ S, ∀ v ∈ S ∪ T, E u v = false := fun u hu => by
          have := h u; rwa [if_pos hu] at this
        refine ⟨hd, hS, hT, ?_, ?_, ?_, ?_⟩
        · exact fun u hu v hv => s021_not_rel.2 (hS' u hu v (mem_union_left _ hv))
        · exact fun u hu v hv => s021_not_rel.2 (hS' u hu v (mem_union_right _ hv))
        · intro u hu v hv
          have := h u
          rw [if_neg (disjoint_right.1 hd hu), if_pos hu] at this
          exact s021_not_rel.2 (this v hv)
        · intro x hx hx'
          have := h x; rwa [if_neg hx, if_neg hx'] at this
    rw [hev]
    refine (s021_prob_rows3 (p := p) hd (fun r => ∀ v ∈ S ∪ T, r v = false)
      (fun r => ∀ v ∈ S, r v = false) (fun r => ∃ v ∈ S, r v = true)).trans ?_
    rw [s021_row_none, s021_row_none, s021_row_some, card_union_of_disjoint hd]
    rfl
  · exact s021_event_false (fun E (h : PairType1 (rel E) S T) => ⟨h.1, h.2.1, h.2.2.1⟩) hc

open Classical in
lemma s021_prob_type2 (S T : Finset (Fin n)) :
    prob p (fun E => PairType2 (rel E) S T) =
      if Disjoint S T ∧ S.Nonempty ∧ T.Nonempty then s021F2 p n S.card T.card else 0 := by
  split_ifs with hc
  · obtain ⟨hd, hS, hT⟩ := hc
    have hev : (fun E : Config n => PairType2 (rel E) S T) = fun E => ∀ u,
        if u ∈ S then (∀ v ∈ T, E u v = false)
        else if u ∈ T then (∀ v ∈ S, E u v = false)
        else ((∃ v ∈ S, E u v = true) ∧ ∃ v ∈ T, E u v = true) := by
      funext E
      apply propext
      constructor
      · rintro ⟨-, -, -, hST, hTS, hout⟩ u
        by_cases hu : u ∈ S
        · rw [if_pos hu]; exact fun v hv => s021_not_rel.1 (hST u hu v hv)
        · rw [if_neg hu]
          by_cases hw : u ∈ T
          · rw [if_pos hw]; exact fun v hv => s021_not_rel.1 (hTS u hw v hv)
          · rw [if_neg hw]; exact hout u hu hw
      · intro h
        refine ⟨hd, hS, hT, ?_, ?_, ?_⟩
        · intro u hu v hv
          have := h u; rw [if_pos hu] at this
          exact s021_not_rel.2 (this v hv)
        · intro u hu v hv
          have := h u
          rw [if_neg (disjoint_right.1 hd hu), if_pos hu] at this
          exact s021_not_rel.2 (this v hv)
        · intro x hx hx'
          have := h x; rwa [if_neg hx, if_neg hx'] at this
    rw [hev]
    refine (s021_prob_rows3 (p := p) hd (fun r => ∀ v ∈ T, r v = false)
      (fun r => ∀ v ∈ S, r v = false)
      (fun r => (∃ v ∈ S, r v = true) ∧ ∃ v ∈ T, r v = true)).trans ?_
    rw [s021_row_none, s021_row_none, s021_row_some_some hd]
    rfl
  · exact s021_event_false (fun E (h : PairType2 (rel E) S T) => ⟨h.1, h.2.1, h.2.2.1⟩) hc

end Types

/-! ## S23: nested kernels -/

section S23

variable {p : ℝ}

/-- The exact first moment: `E N_n = ∑_{k=1}^{n} ∑_{w=1}^{n-k} X(k,w)` with `q = 1 - p`. -/
theorem S023_exact (p : ℝ) (n : ℕ) :
    expectedPairs (n := n) p NestedKernel = s023Sum (1 - p) n := by
  classical
  rw [expectedPairs_eq]
  simp_rw [s021_prob_nested]
  rw [s021_pair_sum (s021F3 p n)]
  unfold s023Sum s023X s021F3
  refine sum_congr rfl fun k _ => sum_congr rfl fun w _ => by
    simp only [mul_pow, ← pow_mul]; ring

lemma expectedPairs_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (A : (Fin n → Fin n → Prop) → Finset (Fin n) → Finset (Fin n) → Prop) :
    0 ≤ expectedPairs p A := by
  rw [expectedPairs_eq]
  exact sum_nonneg fun S _ => sum_nonneg fun T _ => prob_nonneg hp0 hp1 _

/-- **Theorem S23** (monograph Theorem `thm:nested-kernels`). For `0 < p < 1`, `q = 1 - p`,
`L = log n / log(1/q)` and every `ε > 0`, for all large `n`:
`E N_n ≤ (1 + ε) · 2√e (2C₁+1) / √(πL)`. -/
theorem S023 (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, expectedPairs (n := n) p NestedKernel ≤
      (1 + ε) * (2 * √(Real.exp 1) * (2 * s024C1 (1 - p) + 1) /
        √(π * s023L (1 - p) n)) := by
  filter_upwards [s023_sum_le (q := 1 - p) (by linarith) (by linarith) hε] with n hn
  rw [S023_exact]; exact hn

/-- `E N_n = O(1/√log n)`. -/
theorem S023_bigO (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, expectedPairs (n := n) p NestedKernel ≤ c / √(Real.log n) := by
  obtain ⟨c, hc⟩ := s023_sum_isBigO (q := 1 - p) (by linarith) (by linarith)
  exact ⟨c, by filter_upwards [hc] with n hn; rw [S023_exact]; exact hn⟩

/-- `E N_n → 0`. -/
theorem S023_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => expectedPairs (n := n) p NestedKernel) atTop (𝓝 0) := by
  simp_rw [S023_exact]
  exact s023_sum_tendsto_zero (by linarith) (by linarith)

/-- Almost surely there is no nested kernel. -/
theorem S023_as (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => prob p (fun E : Config n => ∃ U W, NestedKernel (rel E) U W))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (S023_tendsto hp0 hp1)
    (fun n => prob_nonneg hp0.le hp1.le _)
    (fun n => prob_exists_pair_le hp0.le hp1.le _)

end S23

/-! ## S22, types 1 and 2 -/

section S22

variable {p : ℝ}

/-- Type 1 is bounded by the `K_5` sum of S5. -/
lemma s022_type1_le (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    expectedPairs (n := n) p PairType1 ≤ k5Sum p n := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  rw [expectedPairs_eq]
  simp_rw [s021_prob_type1]
  rw [s021_pair_sum (s021F1 p n)]
  unfold k5Sum
  refine sum_le_sum fun k hk => ?_
  have hk1 : 0 ≤ 1 - q ^ k := by linarith [pow_le_one₀ (n := k) hq0 (by linarith : q ≤ 1)]
  have hterm : ∀ w ∈ Icc 1 (n - k), ((n.choose k : ℝ) * ((n - k).choose w : ℝ)) *
      s021F1 p n k w = (n.choose k : ℝ) * q ^ (k ^ 2) *
        ((q ^ k * q ^ k) ^ w * (1 - q ^ k) ^ (n - k - w) * ((n - k).choose w : ℝ)) := by
    intro w _
    unfold s021F1; rw [← hq]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbin := add_pow (q ^ k * q ^ k) (1 - q ^ k) (n - k)
  have hsub : Icc 1 (n - k) ⊆ range (n - k + 1) := by
    intro w hw; rw [mem_Icc] at hw; rw [mem_range]; omega
  calc ∑ w ∈ Icc 1 (n - k), (q ^ k * q ^ k) ^ w * (1 - q ^ k) ^ (n - k - w) *
        ((n - k).choose w : ℝ)
      ≤ ∑ w ∈ range (n - k + 1), (q ^ k * q ^ k) ^ w * (1 - q ^ k) ^ (n - k - w) *
        ((n - k).choose w : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by positivity
    _ = (q ^ k * q ^ k + (1 - q ^ k)) ^ (n - k) := hbin.symm
    _ = (1 - q ^ k * (1 - q ^ k)) ^ (n - k) := by ring_nf

/-- `(1 - q^k)^k ≥ e^{-q/p²}`. -/
lemma s022_pow_ge (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    1 ≤ Real.exp ((1 - p) / p ^ 2) * (1 - (1 - p) ^ k) ^ k := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.one_le_exp (by positivity : 0 ≤ q / p ^ 2)]
  set x := q ^ k
  have hx0 : 0 ≤ x := by positivity
  have hxq : x ≤ q := by simpa [x] using pow_le_pow_of_le_one hq0.le hq1.le hk
  have h1x : p ≤ 1 - x := by linarith
  -- 1 - x ≥ e^{-x/(1-x)}
  have hlow : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
    have h := Real.add_one_le_exp (x / (1 - x))
    have hne : 1 - x ≠ 0 := by linarith
    have he : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
    rw [he] at h
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    calc (1 - x)⁻¹ = 1 / (1 - x) := (one_div _).symm
      _ ≤ _ := h
  have hkx : (k : ℝ) * x ≤ q / p := by
    have := mul_pow_le hq0 hq1 k
    rwa [show 1 - q = p by rw [hq]; ring] at this
  have hpow : Real.exp (-(q / p ^ 2)) ≤ (1 - x) ^ k := by
    calc Real.exp (-(q / p ^ 2)) ≤ Real.exp (-(k * (x / (1 - x)))) := by
          refine Real.exp_le_exp.2 ?_
          have : (k : ℝ) * (x / (1 - x)) ≤ q / p ^ 2 := by
            calc (k : ℝ) * (x / (1 - x)) = (k * x) / (1 - x) := by ring
              _ ≤ (q / p) / p := by
                  gcongr
              _ = q / p ^ 2 := by ring
          linarith
      _ = Real.exp (-(x / (1 - x))) ^ k := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ (1 - x) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hlow k
  calc (1 : ℝ) = Real.exp (q / p ^ 2) * Real.exp (-(q / p ^ 2)) := by
        rw [← Real.exp_add]; simp
    _ ≤ Real.exp (q / p ^ 2) * (1 - x) ^ k := by gcongr

/-- The `K_9` cycle sum `tr(Π²)` written as a double sum. -/
lemma s022_trace_two (q : ℝ) (n : ℕ) :
    ∑ t : Fin 2 → Finset.Icc 1 n, ∏ j : Fin 2,
      PiMat q n (t j) (t ⟨(j.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) =
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, PiMat q n a b * PiMat q n b a := by
  rw [← (piFinTwoEquiv fun _ => (Finset.Icc 1 n)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, piFinTwoEquiv, Equiv.coe_fn_symm_mk]
  rw [← sum_coe_sort (Icc 1 n)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_coe_sort (Icc 1 n)]
  rfl

/-- Type 2 is bounded by `e^{2q/p²} tr(Π²)`. -/
lemma s022_type2_le (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    expectedPairs (n := n) p PairType2 ≤ Real.exp ((1 - p) / p ^ 2) ^ 2 *
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, PiMat (1 - p) n a b * PiMat (1 - p) n b a := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set c := Real.exp (q / p ^ 2)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hpi : ∀ a b, 0 ≤ PiMat q n a b := fun a b => piMat_nonneg hq0 hq1 n a b
  rw [expectedPairs_eq]
  simp_rw [s021_prob_type2]
  rw [s021_pair_sum (s021F2 p n), mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_sum]
  have hsub : Icc 1 (n - k) ⊆ Icc 1 n := by
    intro w hw; simp only [mem_Icc] at hw ⊢; omega
  refine le_trans (sum_le_sum fun w hw => ?_) (sum_le_sum_of_subset_of_nonneg hsub
    fun w _ _ => mul_nonneg (pow_nonneg hc 2) (mul_nonneg (hpi _ _) (hpi _ _)))
  rw [mem_Icc] at hk hw
  have hkw : k + w ≤ n := by omega
  have hk' : 0 ≤ 1 - q ^ k := by linarith [pow_le_one₀ (n := k) hq0 hq1]
  have hw' : 0 ≤ 1 - q ^ w := by linarith [pow_le_one₀ (n := w) hq0 hq1]
  have hck : ((n - k).choose w : ℝ) ≤ (n.choose w : ℝ) := by
    exact_mod_cast Nat.choose_le_choose w (Nat.sub_le n k)
  have e1 : (1 - q ^ k) ^ (n - w) = (1 - q ^ k) ^ (n - k - w) * (1 - q ^ k) ^ k := by
    rw [← pow_add]; congr 1; omega
  have e2 : (1 - q ^ w) ^ (n - k) = (1 - q ^ w) ^ (n - k - w) * (1 - q ^ w) ^ w := by
    rw [← pow_add]; congr 1; omega
  have hck1 := s022_pow_ge hp0 hp1 k
  have hcw1 := s022_pow_ge hp0 hp1 w
  rw [← hq] at hck1 hcw1
  have hA : (1 - q ^ k) ^ (n - k - w) ≤ c * (1 - q ^ k) ^ (n - w) := by
    rw [e1]
    have h0 : 0 ≤ (1 - q ^ k) ^ (n - k - w) := pow_nonneg hk' _
    nlinarith
  have hB : (1 - q ^ w) ^ (n - k - w) ≤ c * (1 - q ^ w) ^ (n - k) := by
    rw [e2]
    have h0 : 0 ≤ (1 - q ^ w) ^ (n - k - w) := pow_nonneg hw' _
    nlinarith
  unfold s021F2 PiMat
  rw [← hq, mul_pow]
  have hq2 : 0 ≤ (q ^ w) ^ k * (q ^ k) ^ w := by positivity
  calc (n.choose k : ℝ) * ((n - k).choose w : ℝ) *
        ((q ^ w) ^ k * (q ^ k) ^ w * ((1 - q ^ k) ^ (n - k - w) * (1 - q ^ w) ^ (n - k - w)))
      ≤ (n.choose k : ℝ) * (n.choose w : ℝ) *
        ((q ^ w) ^ k * (q ^ k) ^ w * ((c * (1 - q ^ k) ^ (n - w)) *
          (c * (1 - q ^ w) ^ (n - k)))) := by
        gcongr
    _ = c ^ 2 * ((n.choose w : ℝ) * q ^ (k * w) * (1 - q ^ k) ^ (n - w) *
          ((n.choose k : ℝ) * q ^ (w * k) * (1 - q ^ w) ^ (n - k))) := by ring

/-- **Proposition S22** (monograph Proposition `prop:pairs-of-sets`). For `0 < p < 1` the
expected numbers of pairs of types 1, 2 and 3 tend to `0`, and so do the probabilities that
such a pair exists. (Type 3 with the rate of S23; types 1 and 2 limit only.) -/
theorem S022 (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => expectedPairs (n := n) p PairType1) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => expectedPairs (n := n) p PairType2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => expectedPairs (n := n) p NestedKernel) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => prob p (fun E : Config n => ∃ S T, PairType1 (rel E) S T))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => prob p (fun E : Config n => ∃ S T, PairType2 (rel E) S T))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => prob p (fun E : Config n => ∃ U W, NestedKernel (rel E) U W))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => expectedPairs (n := n) p PairType1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (k5_sum_tendsto_zero hp0 hp1)
      (fun n => expectedPairs_nonneg hp0.le hp1.le _) (fun n => s022_type1_le hp0 hp1 n)
  have htr := trace_tendsto_zero (q := 1 - p) (by linarith) (by linarith) 2 (by norm_num)
  simp_rw [s022_trace_two] at htr
  have h2 : Tendsto (fun n : ℕ => expectedPairs (n := n) p PairType2) atTop (𝓝 0) := by
    have := htr.const_mul (Real.exp ((1 - p) / p ^ 2) ^ 2)
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
      (fun n => expectedPairs_nonneg hp0.le hp1.le _) (fun n => s022_type2_le hp0 hp1 n)
  have hprob : ∀ (A : ∀ {n : ℕ}, (Fin n → Fin n → Prop) → Finset (Fin n) →
      Finset (Fin n) → Prop),
      Tendsto (fun n : ℕ => expectedPairs (n := n) p A) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => prob p (fun E : Config n => ∃ S T, A (rel E) S T)) atTop (𝓝 0) :=
    fun A hA => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
      (fun n => prob_nonneg hp0.le hp1.le _) (fun n => prob_exists_pair_le hp0.le hp1.le _)
  exact ⟨h1, h2, S023_tendsto hp0 hp1, hprob PairType1 h1, hprob PairType2 h2,
    S023_as hp0 hp1⟩

end S22





end Modal.Random
