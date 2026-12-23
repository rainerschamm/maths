import Maths.Random.S129Prob

/-!
# S129, part 3: the close pairs

As for Theorem 128, for `ω` and the `ω'` with `|S ∩ S'| > i₂`:

`∑_{ω'} Pr(good ω ∧ good ω') ≤ 2^{-α} e₀^{n-t-(k+y)} · Close · (t + k + n 2^{-k})^y`.

Here `J`: no arrow from `T' \ (U ∪ S')` into `S'` (`T'` sends no arrow into `S'`, the book's
cost arrows `z → S'` of the new points `z` of kind a). These arrows end in `S'`, so they are not
independent of the event `H(X')` that fixes the class of `S'`; instead the events `H(X')`
(`cls(S') = X' ∪ T'`, so `X'` is determined by `S'` and `T'`) exclude each other inside the event
`K ∧ J`, which does not depend on `X'`, and `K` and `J` are independent.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The event `K`. -/
def s129K (ω : Fin 3 → Finset (Fin n)) (S' T' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∀ i ∈ s129A ω ∪ S' ×ˢ S', x i = false) ∧ ∀ v ∈ s126Vc ω S' T', s055Sees x v (ω 0)

/-- **Two good configurations**: `(K ∧ J) ∧ H(X')`. -/
lemma s129_pair_imp {k c y : ℕ} {ω ω' : Fin 3 → Finset (Fin n)}
    (hω' : ω' ∈ s062Cfg n (s129D n k c y).s) {x : Fin n × Fin n → Bool}
    (h : s129Good ω x) (h' : s129Good ω' x) :
    (s129K ω (ω' 0) (ω' 2) x ∧
      ∀ i ∈ s126Ta ω (ω' 0) (ω' 2) ×ˢ ω' 0, x i = false) ∧
      s055cls x (ω' 0) = ω' 1 ∪ ω' 2 := by
  obtain ⟨-, -, -, d01', d02', -⟩ := s129_cfg hω'
  obtain ⟨⟨hA, hO, -, -⟩, -⟩ := h
  obtain ⟨⟨hA', hO', -, -⟩, -⟩ := h'
  have inA' : ∀ u v, u ∈ s062U ω' → v ∈ ω' 0 → x (u, v) = false := fun u v hu hv =>
    hA' _ (by simp only [s129A, mem_union, mem_product]; exact Or.inl ⟨hu, hv⟩)
  refine ⟨⟨⟨fun i hi => ?_, fun v hv => ?_⟩, fun i hi => ?_⟩, ?_⟩
  · rcases mem_union.1 hi with hi | hi
    · exact hA i hi
    · exact inA' i.1 i.2 (s062_sub_U ω' 0 (mem_product.1 hi).1) (mem_product.1 hi).2
  · refine hO v fun hU => ?_
    simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
    exact hv.1.1 hU
  · simp only [mem_product, s126Ta, mem_sdiff] at hi
    exact inA' i.1 i.2 (s062_sub_U ω' 2 hi.1.1) hi.2
  · ext v
    rw [s055_mem_cls, s055_mem_Z, mem_union]
    constructor
    · rintro ⟨hno, hvS⟩
      by_contra hvC
      rw [not_or] at hvC
      have seen : s055Sees x v (ω' 0) := hO' v fun hU => by
        rcases s062_mem_U3.1 hU with h | h | h
        · exact hvS h
        · exact hvC.1 h
        · exact hvC.2 h
      obtain ⟨w, hw, hx⟩ := seen
      rw [hno w hw] at hx; exact Bool.false_ne_true hx
    · intro hvC
      refine ⟨fun w hw => inA' v w ?_ hw, fun hvS => ?_⟩
      · rcases hvC with h | h
        · exact s062_sub_U ω' 1 h
        · exact s062_sub_U ω' 2 h
      · rcases hvC with h | h
        · exact Finset.disjoint_left.1 d01' hvS h
        · exact Finset.disjoint_left.1 d02' hvS h

/-- `Pr(K ∧ J) = 2^{-|A ∪ S'×S'|} e₀^{|outside|} 2^{-k |T' \ (U ∪ S')|}`. -/
lemma s129_pr_KJ {k : ℕ} {ω : Fin 3 → Finset (Fin n)} (S' T' : Finset (Fin n))
    (hA : s129A ω ⊆ s062U ω ×ˢ s062U ω) (hk : (ω 0).card = k) (hk' : S'.card = k) :
    pr (1 / 2) (fun x => s129K ω S' T' x ∧ ∀ i ∈ s126Ta ω S' T' ×ˢ S', x i = false) =
      (1 / 2 : ℝ) ^ (s129A ω ∪ S' ×ˢ S').card *
        (1 - (1 / 2 : ℝ) ^ k) ^ (s126Vc ω S' T').card *
        (1 / 2 : ℝ) ^ (k * (s126Ta ω S' T').card) := by
  have hdV := DependsOn.forall_finset (s126Vc ω S' T') (fun v x => s055Sees x v (ω 0))
    (fun v => ↑({v} ×ˢ ω 0)) fun v _ => s126_dep_row_sees v (ω 0)
  have hdK : DependsOn (s129K ω S' T') (↑(s129A ω ∪ S' ×ˢ S') ∪
      ⋃ v ∈ s126Vc ω S' T', ↑({v} ×ˢ ω 0)) := (dep_allFalse _).and hdV
  have hK : pr (1 / 2) (s129K ω S' T') = (1 / 2 : ℝ) ^ (s129A ω ∪ S' ×ˢ S').card *
      (1 - (1 / 2 : ℝ) ^ k) ^ (s126Vc ω S' T').card := by
    unfold s129K
    rw [pr_and (dep_allFalse _) hdV, pr_allFalse, pr_forall_finset (s126Vc ω S' T')
      (fun v x => s055Sees x v (ω 0)) (fun v => ↑({v} ×ˢ ω 0))
      (fun v _ => s126_dep_row_sees v (ω 0))
      (fun v _ w _ hvw => s126_rows_disj hvw _ _)]
    · rw [Finset.prod_congr rfl fun v _ => s126_pr_sees v (ω 0), prod_const, hk]
      norm_num
    · refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h2
      obtain ⟨rfl, -⟩ := h2
      simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
      rcases mem_union.1 h1 with h1 | h1
      · exact hv.1.1 (mem_product.1 (hA h1)).1
      · exact hv.1.2 (mem_product.1 h1).1
  rw [pr_and hdK (dep_allFalse _), hK, pr_allFalse, card_product, hk', mul_comm k]
  · norm_num
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, s126Ta, mem_sdiff,
      mem_union, not_or] at h2
    obtain ⟨⟨haT, haU, haS⟩, -⟩ := h2
    simp only [Set.mem_union, Finset.mem_coe, mem_union, mem_product, Set.mem_iUnion,
      mem_singleton] at h1
    rcases h1 with (h1 | h1) | ⟨v, hv, rfl, -⟩
    · exact haU (mem_product.1 (hA h1)).1
    · exact haS h1.1
    · simp only [s126Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or] at hv
      exact hv.2 haT

/-- **The close pairs** at a fixed `n`. -/
theorem s129_close_sum {k c y i₂ : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s129D n k c y).s) :
    ∑ ω' ∈ (s062Cfg n (s129D n k c y).s).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ i₂),
        pr (1 / 2) (fun x => s129Good ω x ∧ s129Good ω' x) ≤
      (1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * (k + y)) *
        (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + c + y) - (k + y)) *
        s062Close (1 / 2) n k (k + c + y) i₂ 1 *
        ((k + c + y + k : ℕ) + n * (1 / 2 : ℝ) ^ k) ^ y := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s129_cfg hω
  have hA : s129A ω ⊆ s062U ω ×ˢ s062U ω := s129_A_sub ω
  set S := ω 0
  set U := s062U ω
  set t := k + c + y
  have hUc : U.card = t := by rw [s062_card_U (s129_cfg126 hω), s126_t]
  set e0 : ℝ := 1 - (1 / 2 : ℝ) ^ k
  have he0 : 0 ≤ e0 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); simp only [e0]; linarith
  have he1 : e0 ≤ 1 := by have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
                          simp only [e0]; linarith
  set α := k ^ 2 + c * k + y * (k + y)
  have hα : (s129A ω).card = α := s129_card_A hω
  set w : Finset (Fin n) → Fin n → ℝ := fun S' u =>
    if u ∈ U then (1 / 2 : ℝ) ^ (S ∩ S').card else (1 / 2 : ℝ) ^ (2 * (S ∩ S').card)
  have hw : ∀ S' u, 0 ≤ w S' u := fun S' u => by simp only [w]; split_ifs <;> positivity
  set Sset := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => i₂ < (S ∩ S').card)
  set Tset := powersetCard y (univ : Finset (Fin n))
  -- the bound for one key `(S', T')`
  have hkey : ∀ S' ∈ Sset, ∀ T' ∈ Tset,
      ∑ ω' ∈ ((s062Cfg n (s129D n k c y).s).filter
          (fun ω' => ¬ (S ∩ ω' 0).card ≤ i₂)).filter (fun ω' => (ω' 0, ω' 2) = (S', T')),
        pr (1 / 2) (fun x => s129Good ω x ∧ s129Good ω' x) ≤
      (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * (∏ u ∈ S' \ S, w S' u) *
        (1 / 2 : ℝ) ^ (k * (T' \ (U ∪ S')).card) := by
    intro S' hS' T' hT'
    have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
    have hT'y : T'.card = y := (mem_powersetCard.1 hT').2
    set F := ((s062Cfg n (s129D n k c y).s).filter
          (fun ω' => ¬ (S ∩ ω' 0).card ≤ i₂)).filter (fun ω' => (ω' 0, ω' 2) = (S', T'))
    have hmemF : ∀ ω' ∈ F, ω' ∈ s062Cfg n (s129D n k c y).s ∧ ω' 0 = S' ∧ ω' 2 = T' :=
      fun ω' h => by
        obtain ⟨h1, h2⟩ := mem_filter.1 h
        simp only [Prod.mk.injEq] at h2
        exact ⟨(mem_filter.1 h1).1, h2.1, h2.2⟩
    set KJ : (Fin n × Fin n → Bool) → Prop := fun x =>
      s129K ω S' T' x ∧ ∀ i ∈ s126Ta ω S' T' ×ˢ S', x i = false
    -- step 1: `(K ∧ J) ∧ H`
    have step1 : ∀ ω' ∈ F, pr (1 / 2) (fun x => s129Good ω x ∧ s129Good ω' x) ≤
        pr (1 / 2) (fun x => KJ x ∧ s055cls x S' = ω' 1 ∪ T') := by
      intro ω' hω'F
      obtain ⟨hω', e0', e2'⟩ := hmemF ω' hω'F
      refine pr_mono (by norm_num) (by norm_num) fun x ⟨g, g'⟩ => ?_
      obtain ⟨a, b⟩ := s129_pair_imp hω' g g'
      rw [e0', e2'] at a b
      exact ⟨a, b⟩
    -- step 2: the events `H(X')` exclude each other
    have step2 : ∑ ω' ∈ F, pr (1 / 2) (fun x => KJ x ∧ s055cls x S' = ω' 1 ∪ T') ≤
        pr (1 / 2) (fun x => KJ x ∧ True) := by
      refine s062_sum_uniq (by norm_num) (by norm_num) F KJ (fun _ => True)
        (fun ω' x => s055cls x S' = ω' 1 ∪ T') (fun x ω1 h1 ω2 h2 g1 g2 => ?_)
        fun _ _ _ _ => trivial
      obtain ⟨m1, a1, b1⟩ := hmemF ω1 h1
      obtain ⟨m2, a2, b2⟩ := hmemF ω2 h2
      obtain ⟨-, -, -, -, -, e1⟩ := s129_cfg m1
      obtain ⟨-, -, -, -, -, e2⟩ := s129_cfg m2
      rw [b1] at e1
      rw [b2] at e2
      have hx : ω1 1 ∪ T' = ω2 1 ∪ T' := g1.symm.trans g2
      have hC : ω1 1 = ω2 1 := by
        rw [← Finset.union_sdiff_cancel_right e1, ← Finset.union_sdiff_cancel_right e2, hx]
      funext j
      fin_cases j
      · exact a1.trans a2.symm
      · exact hC
      · exact b1.trans b2.symm
    -- step 3: `Pr(K ∧ J)` and the cost arrows of `S'`
    have step3 : pr (1 / 2) (fun x => KJ x ∧ True) ≤
        (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * (∏ u ∈ S' \ S, w S' u) *
          (1 / 2 : ℝ) ^ (k * (T' \ (U ∪ S')).card) := by
      rw [show (fun x => KJ x ∧ True) = KJ from funext fun x => by simp,
        s129_pr_KJ S' T' hA c0 hS'k]
      have hcl := s062_card_close (A := s129A ω) (S := S) (U := U) (S' := S')
        (s129_close ω d02)
      rw [hα] at hcl
      have hV : n - t - (k + y) ≤ (s126Vc ω S' T').card := by
        unfold s126Vc
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        have : (s062U ω ∪ S' ∪ T').card ≤ t + k + y := by
          calc (s062U ω ∪ S' ∪ T').card ≤ (U ∪ S').card + T'.card := card_union_le _ _
            _ ≤ U.card + S'.card + T'.card := by gcongr; exact card_union_le _ _
            _ = t + k + y := by rw [hUc, hS'k, hT'y]
        omega
      have h1 : (1 / 2 : ℝ) ^ (s129A ω ∪ S' ×ˢ S').card ≤
          (1 / 2 : ℝ) ^ α * ∏ u ∈ S' \ S, w S' u := by
        calc (1 / 2 : ℝ) ^ (s129A ω ∪ S' ×ˢ S').card
            ≤ (1 / 2 : ℝ) ^ (α + ∑ u ∈ S' \ S,
                (if u ∈ U then (S ∩ S').card else 2 * (S ∩ S').card)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hcl
          _ = _ := by
              rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
              congr 1
              exact Finset.prod_congr rfl fun u _ => by simp only [w]; split_ifs <;> rfl
      have h2 : e0 ^ (s126Vc ω S' T').card ≤ e0 ^ (n - t - (k + y)) :=
        pow_le_pow_of_le_one he0 he1 hV
      have hTa : s126Ta ω S' T' = T' \ (U ∪ S') := rfl
      rw [hTa]
      calc (1 / 2 : ℝ) ^ (s129A ω ∪ S' ×ˢ S').card * e0 ^ (s126Vc ω S' T').card *
            (1 / 2 : ℝ) ^ (k * (T' \ (U ∪ S')).card)
          ≤ ((1 / 2 : ℝ) ^ α * ∏ u ∈ S' \ S, w S' u) * e0 ^ (n - t - (k + y)) *
            (1 / 2 : ℝ) ^ (k * (T' \ (U ∪ S')).card) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (mul_nonneg
              (by positivity) (Finset.prod_nonneg fun u _ => hw S' u))) (by positivity)
        _ = _ := by ring
    calc ∑ ω' ∈ F, pr (1 / 2) (fun x => s129Good ω x ∧ s129Good ω' x)
        ≤ ∑ ω' ∈ F, pr (1 / 2) (fun x => KJ x ∧ s055cls x S' = ω' 1 ∪ T') :=
          Finset.sum_le_sum step1
      _ ≤ _ := step2.trans step3
  -- group by the key
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin 3 → Finset (Fin n) => (ω' 0, ω' 2))
    (t := Sset ×ˢ Tset)]
  · refine (Finset.sum_le_sum fun ST hST => hkey ST.1 (mem_product.1 hST).1 ST.2
      (mem_product.1 hST).2).trans ?_
    rw [Finset.sum_product]
    have hT : ∀ S' ∈ Sset, ∑ T' ∈ Tset, (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) *
        (∏ u ∈ S' \ S, w S' u) * (1 / 2 : ℝ) ^ (k * (T' \ (U ∪ S')).card) ≤
        (1 / 2 : ℝ) ^ α * e0 ^ (n - t - (k + y)) * (∏ u ∈ S' \ S, w S' u) *
          ((t + k : ℕ) + n * (1 / 2 : ℝ) ^ k) ^ y := by
      intro S' hS'
      have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((s126_sum_T (U ∪ S') k y).trans ?_)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun u _ => hw S' u))
      have : ((U ∪ S').card : ℝ) ≤ ((t + k : ℕ) : ℝ) := by
        have := card_union_le U S'
        rw [hUc, hS'k] at this
        exact_mod_cast this
      exact pow_le_pow_left₀ (by positivity) (by linarith) y
    refine (Finset.sum_le_sum hT).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact s126_sum_S S U c0 hUc
  · intro ω' hω'
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    obtain ⟨c0', -, c2', -, -, -⟩ := s129_cfg h1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, c0'⟩, ?_⟩,
      mem_powersetCard.2 ⟨subset_univ _, c2'⟩⟩
    exact Nat.lt_of_not_le h2

end Modal.Random
