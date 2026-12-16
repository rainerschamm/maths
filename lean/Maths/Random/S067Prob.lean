import Maths.Random.S066Prob

/-!
# S67, part 1: the structure of a partition and the union bound

Monograph, chapter 4, Theorem `thm:cut-off-cluster` (statement file `067-cut-off-cluster.md`),
at `p = 1/2`.

`ℱ` has a central point `x` and distinct non-central points `s, t, w` with `N_s = {s, t}` (so
`s` has no loop), `w` without a host and `s ↛ w`, and `t ↛ w` or `w ↛ t` (`S067Hyp`). In an
`ℱ`-partition with fibres `S, T, Q` of `s, t, w`: `S` is independent with class `Z(S) \ S = T`,
the arrows from `S` into `T` follow the pattern of `s → t`, `Q` is disjoint from `S ∪ T`,
receives no arrow from `S`, and receives none from `T` (or sends none into `T`); outside `E_A`
also `|Q| ≥ k₀` (Lemma 18).

The union bound (`s067_prob_le`) splits by `|T|`:

* `|T| ∈ {1, 2}`: only `S`, `T` and the pattern are used (the event `s067EvA`); probability at
  most `2^{-k²} 2^{-kz} (1-2^{-k})^{n-k-z} (1-2^{-z})^k`.
* `|T| ≥ 3`: a subset `Q₀ ⊆ Q` of exactly `k₀` points (the event `s067EvB`), probability
  `2^{-k²} 2^{-kz} (1-2^{-k})^{n-k-z} 2^{-k k₀} 2^{-z k₀}`. This first moment over `Q₀` replaces
  the book's Chernoff bound over the number of eligible points (`C(N,k₀) π^{k₀}` in place of
  `e^{-μ}(eμ/k₀)^{k₀}`); for `|T| ≤ 2` it would not suffice, and there the pattern of the
  arrows from `S` into `T` is used instead (the book uses it only for `|T| = 1`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset

/-! ## Counting pairs by their sizes -/

section Count

variable {n : ℕ}

/-- The pairs `(S, Z)` with `Z ⊆ Sᶜ`, counted by their sizes. -/
lemma s067_sum_pairs (g : ℕ → ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
      (if T.2 ⊆ T.1ᶜ then g T.1.card T.2.card else 0) =
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1),
      ((n - k).choose z : ℝ) * g k z := by
  classical
  rw [Finset.sum_product]
  have hinner : ∀ S : Finset (Fin n),
      ∑ Z ∈ (univ : Finset (Fin n)).powerset, (if Z ⊆ Sᶜ then g S.card Z.card else 0) =
      ∑ z ∈ range (n - S.card + 1), ((n - S.card).choose z : ℝ) * g S.card z := by
    intro S
    rw [← Finset.sum_filter]
    have e2 : (univ : Finset (Fin n)).powerset.filter (fun Z => Z ⊆ Sᶜ) = Sᶜ.powerset := by
      ext Z; simp
    rw [e2, Finset.sum_powerset_apply_card (fun z => g S.card z), card_compl,
      Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => hinner S]
  rw [Finset.sum_powerset_apply_card (fun k => ∑ z ∈ range (n - k + 1),
      ((n - k).choose z : ℝ) * g k z) (x := (univ : Finset (Fin n)))]
  rw [card_univ, Fintype.card_fin]
  simp [nsmul_eq_mul]

end Count

/-! ## The hypotheses and the structure of a partition -/

/-- The hypotheses of Theorem 67: distinct non-central points `s, t, w` (`x` central) with
`N_s = {s, t}` (so `s` has no loop), `w` without a host, `s ↛ w`, and `t ↛ w` or `w ↛ t`. -/
structure S067Hyp {X : Type*} (RF : X → X → Prop) (x s t w : X) : Prop where
  hsx : s ≠ x
  htx : t ≠ x
  hwx : w ≠ x
  hst : s ≠ t
  hsw : s ≠ w
  htw : t ≠ w
  hN : ∀ u, ¬ RF u s ↔ (u = s ∨ u = t)
  hw : ∀ d, ¬ s017IsHost RF x d w
  hsw' : ¬ RF s w
  hcut : ¬ RF t w ∨ ¬ RF w t

section Structure

variable {n : ℕ}

/-- The event for `|T| ≤ 2`: `S` independent with class `Z`, `1 ≤ |Z| ≤ 2`, the pattern. -/
def s067EvA (P : Prop) (S Z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  S.Nonempty ∧ 1 ≤ Z.card ∧ Z.card ≤ 2 ∧ (s055Ind S x ∧ s055cls x S = Z) ∧ s071Pat P S Z x

/-- The event for `|T| ≥ 3`: `S` independent with class `Z`, `|Z| ≥ 3`, and `k₀` points `Q₀`
outside `S ∪ Z` with no arrow from `S` and none from `Z` (if `b`) or none into `Z` (if `¬ b`). -/
def s067EvB (b : Bool) (k0 : ℕ) (S Z Q : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  S.Nonempty ∧ 3 ≤ Z.card ∧ Q.card = k0 ∧ Disjoint Q S ∧ Disjoint Q Z ∧
    (s055Ind S x ∧ s055cls x S = Z) ∧ s071No S Q x ∧
    (if b then s071No Z Q x else s071No Q Z x)

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s t w : X}

open Classical in
/-- **The structure of a partition** outside `E_A`. -/
theorem s067_structure (hx : IsCentral RF x) (H : S067Hyp RF x s t w) {E : Config n}
    {f : Fin n → X} (hsurj : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (k0 : ℕ)
    (hEA : ¬ s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) :
    s067EvA (RF s t) (univ.filter fun u => f u = s) (univ.filter fun u => f u = t)
        (fun i => E i.1 i.2) ∨
      ∃ Q, s067EvB (decide (¬ RF t w)) k0 (univ.filter fun u => f u = s)
        (univ.filter fun u => f u = t) Q (fun i => E i.1 i.2) := by
  set y : Fin n × Fin n → Bool := fun i => E i.1 i.2 with hy
  have hno : ∀ u v, ¬ RF (f u) (f v) → y (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel, hy] using h'))
  have hyes : ∀ u w', RF (f u) w' → ∃ v, f v = w' ∧ y (u, v) = true := fun u w' h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w' h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s with hSdef
  set T := univ.filter fun u => f u = t with hTdef
  set Q := univ.filter fun u => f u = w with hQdef
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mT : ∀ u, u ∈ T ↔ f u = t := fun u => by simp [T]
  have mQ : ∀ u, u ∈ Q ↔ f u = w := fun u => by simp [Q]
  have hcls : s055cls y S = T := by
    ext u
    rw [s055_mem_cls, s055_mem_Z, mS, mT]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      have hR : RF (f u) s := by
        by_contra hR
        rcases (H.hN (f u)).1 hR with h | h
        · exact h2 h
        · exact h3 h
      obtain ⟨v, hv, hx⟩ := hyes u s hR
      rw [h1 v ((mS v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro h
      have hR : ¬ RF (f u) s := (H.hN (f u)).2 (Or.inr h)
      refine ⟨fun v hv => hno u v (by rw [(mS v).1 hv]; exact hR), ?_⟩
      rw [h]; exact H.hst.symm
  have hSne : S.Nonempty := by obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  have hT1 : 1 ≤ T.card := by
    obtain ⟨u, hu⟩ := hsurj t; exact card_pos.2 ⟨u, (mT u).2 hu⟩
  have hInd : s055Ind S y := by
    intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hN s).2 (Or.inl rfl))
  by_cases hT2 : T.card ≤ 2
  · refine Or.inl ⟨hSne, hT1, hT2, ⟨hInd, hcls⟩, ?_, ?_⟩
    · intro hP u hu
      obtain ⟨v, hv, hx⟩ := hyes u t (by rw [(mS u).1 hu]; exact hP)
      exact ⟨v, (mT v).2 hv, hx⟩
    · intro hP u hu v hv
      exact hno u v (by rw [(mS u).1 hu, (mT v).1 hv]; exact hP)
  · refine Or.inr ?_
    have hQ : k0 ≤ Q.card := s018_cluster hx hsurj hf k0 hEA H.hwx H.hw
    obtain ⟨Q0, hQ0, hQ0c⟩ := Finset.exists_subset_card_eq hQ
    have m0 : ∀ u ∈ Q0, f u = w := fun u hu => (mQ u).1 (hQ0 hu)
    refine ⟨Q0, hSne, by omega, hQ0c, ?_, ?_, ⟨hInd, hcls⟩, ?_, ?_⟩
    · exact disjoint_left.2 fun u hu hS => H.hsw (((mS u).1 hS).symm.trans (m0 u hu))
    · exact disjoint_left.2 fun u hu hT => H.htw (((mT u).1 hT).symm.trans (m0 u hu))
    · intro u hu v hv
      exact hno u v (by rw [(mS u).1 hu, m0 v hv]; exact H.hsw')
    · by_cases htw : RF t w
      · have hwt : ¬ RF w t := H.hcut.resolve_left (not_not.2 htw)
        simp only [htw, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        intro u hu v hv
        exact hno u v (by rw [m0 u hu, (mT v).1 hv]; exact hwt)
      · simp only [htw, not_false_eq_true, decide_true, ↓reduceIte]
        intro u hu v hv
        exact hno u v (by rw [(mT u).1 hu, m0 v hv]; exact htw)

end Structure

/-! ## The probabilities -/

section Prob

variable {n : ℕ}

/-- The bound for the event `A`, by the sizes `k = |S|`, `z = |Z|`. -/
noncomputable def s067gA (n k z : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ z ∧ z ≤ 2 then
    (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
      (1 - (1 / 2 : ℝ) ^ z) ^ k
  else 0

/-- The bound for the event `B`, by the sizes. -/
noncomputable def s067gB (n k0 k z : ℕ) : ℝ :=
  if 1 ≤ k ∧ 3 ≤ z then
    (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
      ((1 / 2 : ℝ) ^ (k * k0) * (1 / 2 : ℝ) ^ (z * k0))
  else 0

lemma s067_pr_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : (ι → Bool) → Prop) :
    0 ≤ pr (1 / 2 : ℝ) A := by
  unfold pr
  exact Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact Finset.prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
    · exact le_rfl

lemma s067_IC_nonneg (k z : ℕ) : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) := by
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

lemma s067_pr_evA (P : Prop) (S Z : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s067EvA P S Z) ≤ if Z ⊆ Sᶜ then s067gA n S.card Z.card else 0 := by
  classical
  by_cases hZ : Z ⊆ Sᶜ
  · simp only [hZ, ↓reduceIte]
    unfold s067gA
    by_cases hc : 1 ≤ S.card ∧ 1 ≤ Z.card ∧ Z.card ≤ 2
    · simp only [hc, and_self, ↓reduceIte]
      have hZS : Disjoint Z S := Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (hZ hu) hS
      have hd : Disjoint {i : Fin n × Fin n | i.2 ∈ S} {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Z} := by
        rw [Set.disjoint_left]
        intro i h1 h2
        exact Finset.disjoint_left.1 hZS h2.2 h1
      calc pr (1 / 2 : ℝ) (s067EvA P S Z)
          ≤ pr (1 / 2 : ℝ) (fun x => (s055Ind S x ∧ s055cls x S = Z) ∧ s071Pat P S Z x) :=
            pr_mono (by norm_num) (by norm_num) fun x h => h.2.2.2
        _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = Z) *
            pr (1 / 2 : ℝ) (s071Pat P S Z) := pr_and (s071_dep_IC S Z) (s066_dep_Pat P S Z) hd
        _ ≤ _ := by
            rw [s200_pr_one (p := (1 / 2 : ℝ)) (rfl : S.card = S.card) hZS]
            have hp := s071_pr_Pat_le P S Z hc.2.1
            have h0 := s067_IC_nonneg (n := n) S.card Z.card
            norm_num at h0 ⊢
            exact mul_le_mul_of_nonneg_left (by simpa using hp) h0
    · simp only [hc, ↓reduceIte]
      refine le_of_eq (s071_pr_false fun x h => hc ⟨card_pos.2 h.1, h.2.1, h.2.2.1⟩)
  · simp only [hZ, ↓reduceIte]
    refine le_of_eq (s071_pr_false fun x h => hZ ?_)
    rw [← h.2.2.2.1.2]
    exact s200_cls_sub x S

lemma s067_pr_evB (b : Bool) (k0 : ℕ) (S Z Q : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s067EvB b k0 S Z Q) ≤
      if Z ⊆ Sᶜ ∧ Q.card = k0 then s067gB n k0 S.card Z.card else 0 := by
  classical
  by_cases hZ : Z ⊆ Sᶜ ∧ Q.card = k0
  · simp only [hZ, and_self, ↓reduceIte]
    unfold s067gB
    by_cases hc : 1 ≤ S.card ∧ 3 ≤ Z.card
    · simp only [hc, and_self, ↓reduceIte]
      by_cases hdd : Disjoint Q S ∧ Disjoint Q Z
      swap
      · refine le_of_eq_of_le (s071_pr_false fun x h => hdd ⟨h.2.2.2.1, h.2.2.2.2.1⟩) ?_
        exact mul_nonneg (s067_IC_nonneg _ _) (by positivity)
      obtain ⟨hQS, hQZ⟩ := hdd
      have hZS : Disjoint Z S := Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (hZ.1 hu) hS
      have hCut : DependsOn (fun x => if b then s071No Z Q x else s071No Q Z x)
          ({i : Fin n × Fin n | i.1 ∈ Z ∧ i.2 ∈ Q} ∪ {i | i.1 ∈ Q ∧ i.2 ∈ Z}) := by
        intro x x' h
        cases b
        · exact (s066_dep_No Q Z).mono Set.subset_union_right x x' h
        · exact (s066_dep_No Z Q).mono Set.subset_union_left x x' h
      have hd1 : Disjoint {i : Fin n × Fin n | i.2 ∈ S}
          ({i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Q} ∪
            ({i : Fin n × Fin n | i.1 ∈ Z ∧ i.2 ∈ Q} ∪ {i | i.1 ∈ Q ∧ i.2 ∈ Z})) := by
        rw [Set.disjoint_left]
        rintro i h1 (h2 | h2 | h2)
        · exact Finset.disjoint_left.1 hQS h2.2 h1
        · exact Finset.disjoint_left.1 hQS h2.2 h1
        · exact Finset.disjoint_left.1 hZS h2.2 h1
      have hd2 : Disjoint {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Q}
          ({i : Fin n × Fin n | i.1 ∈ Z ∧ i.2 ∈ Q} ∪ {i | i.1 ∈ Q ∧ i.2 ∈ Z}) := by
        rw [Set.disjoint_left]
        rintro i h1 (h2 | h2)
        · exact Finset.disjoint_left.1 hZS h2.1 h1.1
        · exact Finset.disjoint_left.1 hQZ h1.2 h2.2
      have hcutpr : pr (1 / 2 : ℝ) (fun x => if b then s071No Z Q x else s071No Q Z x) =
          (1 / 2 : ℝ) ^ (Z.card * k0) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [s071_pr_No, hZ.2, mul_comm]
        · simp only [↓reduceIte]
          rw [s071_pr_No, hZ.2]
      calc pr (1 / 2 : ℝ) (s067EvB b k0 S Z Q)
          ≤ pr (1 / 2 : ℝ) (fun x => (s055Ind S x ∧ s055cls x S = Z) ∧ (s071No S Q x ∧
              (if b then s071No Z Q x else s071No Q Z x))) :=
            pr_mono (by norm_num) (by norm_num) fun x h => ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = Z) *
            (pr (1 / 2 : ℝ) (s071No S Q) *
              pr (1 / 2 : ℝ) (fun x => if b then s071No Z Q x else s071No Q Z x)) := by
            rw [pr_and (s071_dep_IC S Z) ((s066_dep_No S Q).and hCut) hd1,
              pr_and (s066_dep_No S Q) hCut hd2]
        _ = _ := by
            rw [s200_pr_one (p := (1 / 2 : ℝ)) (rfl : S.card = S.card) hZS, s071_pr_No,
              hcutpr, hZ.2]
            norm_num
    · simp only [hc, ↓reduceIte]
      refine le_of_eq (s071_pr_false fun x h => hc ⟨card_pos.2 h.1, h.2.1⟩)
  · simp only [hZ, ↓reduceIte]
    refine le_of_eq (s071_pr_false fun x h => hZ ⟨?_, h.2.2.1⟩)
    rw [← h.2.2.2.2.2.1.2]
    exact s200_cls_sub x S

/-- The sum for `A`. -/
noncomputable def s067SumA (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1),
    ((n - k).choose z : ℝ) * s067gA n k z

/-- The sum for `B`. -/
noncomputable def s067SumB (n k0 : ℕ) : ℝ :=
  (n.choose k0 : ℝ) * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1),
    ((n - k).choose z : ℝ) * s067gB n k0 k z

lemma s067gB_nonneg (n k0 k z : ℕ) : 0 ≤ s067gB n k0 k z := by
  unfold s067gB
  split_ifs
  · exact mul_nonneg (s067_IC_nonneg k z) (by positivity)
  · exact le_rfl

/-- **The union bound of Theorem 67**: `Pr(𝒢_n ↠ ℱ) ≤ Pr(E_A) + ∑_A + ∑_B`. -/
theorem s067_prob_le {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} {x s t w : X}
    (hx : IsCentral RF x) (H : S067Hyp RF x s t w) (k0 n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2 : ℝ)
        (fun E : Config n => s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E) +
        (s067SumA n + s067SumB n k0) := by
  classical
  set b := decide (¬ RF t w)
  set Pairs := (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset with hP
  set Trip := ((univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset) ×ˢ
    (univ : Finset (Finset (Fin n))) with hTrip
  have hsub : ∀ E : Config n, MapsOnto (rel E) RF →
      s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E ∨
        (fun x' : Fin n × Fin n → Bool => (∃ T ∈ Pairs, s067EvA (RF s t) T.1 T.2 x') ∨
          ∃ T ∈ Trip, s067EvB b k0 T.1.1 T.1.2 T.2 x') (fun i => E i.1 i.2) := by
    intro E ⟨f, hsurj, hf⟩
    by_cases hEA : s017EA (Fin ((univ.filter fun y => y ≠ x).card - 1)) k0 E
    · exact Or.inl hEA
    · refine Or.inr ?_
      rcases s067_structure hx H hsurj hf k0 hEA with h | ⟨Q, h⟩
      · exact Or.inl ⟨((univ.filter fun u => f u = s), (univ.filter fun u => f u = t)),
          by simp [hP], h⟩
      · exact Or.inr ⟨(((univ.filter fun u => f u = s), (univ.filter fun u => f u = t)), Q),
          by simp [hTrip], h⟩
  refine (prob_mono (by norm_num) (by norm_num) hsub).trans
    ((prob_or_le (by norm_num) (by norm_num) _ _).trans (add_le_add le_rfl ?_))
  rw [prob_eq_pr]
  have hsplit := pr_or_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x' : Fin n × Fin n → Bool => ∃ T ∈ Pairs, s067EvA (RF s t) T.1 T.2 x')
    (fun x' => ∃ T ∈ Trip, s067EvB b k0 T.1.1 T.1.2 T.2 x')
  refine hsplit.trans (add_le_add ?_ ?_)
  · refine (s071_pr_exists_le Pairs _).trans ?_
    refine (sum_le_sum fun T _ => s067_pr_evA (RF s t) T.1 T.2).trans (le_of_eq ?_)
    rw [hP, s067_sum_pairs (fun k z => s067gA n k z)]
    rfl
  · refine (s071_pr_exists_le Trip _).trans ?_
    refine (sum_le_sum fun T _ => s067_pr_evB b k0 T.1.1 T.1.2 T.2).trans (le_of_eq ?_)
    unfold s067SumB
    rw [← s067_sum_pairs (fun k z => s067gB n k0 k z), mul_sum, hTrip, sum_product]
    refine sum_congr rfl fun T _ => ?_
    have hcount : ∑ Q : Finset (Fin n), (if T.2 ⊆ T.1ᶜ ∧ Q.card = k0 then
        s067gB n k0 T.1.card T.2.card else 0) =
        (n.choose k0 : ℝ) * (if T.2 ⊆ T.1ᶜ then s067gB n k0 T.1.card T.2.card else 0) := by
      by_cases h : T.2 ⊆ T.1ᶜ
      · simp only [h, true_and, ↓reduceIte]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have : (univ : Finset (Finset (Fin n))).filter (fun Q => Q.card = k0) =
            powersetCard k0 univ := by
          ext Q; simp [mem_powersetCard]
        rw [this, card_powersetCard, card_univ, Fintype.card_fin]
      · simp [h]
    exact hcount

end Prob

end Modal.Random
