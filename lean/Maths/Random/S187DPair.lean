import Maths.Random.S187DDet

/-!
# S187D, part 3: one configuration and pairs of configurations, with the tiny cluster

* `s187d_card_A`: `|A⁺| = α⁺ = α(k_old) + j k_Y + [t without loop] j²` (`j = |P_t|`);
* `s187d_pr_le`, `s187d_pr_ge`: `q^{α⁺} e₀^{n-T⁺} (1 - T⁺(2m ε + ε_j)) ≤ Pr(G⁺_ω) ≤
  q^{α⁺} e₀^{n-T⁺}`, with `e₀` of the old sizes (the outside points have the old requirements)
  and `ε_j ≥ q^j` (the requirement of `t` at the points of the clusters);
* `s187dPB`, `s187d_pair_le`: the pair bound of the framework;
* `s187d_PB_same`: for two configurations with the same `P_t` and `P_Y` the pair bound is at most
  `q^{|E|} e₀^{-2j}` times the old one of the old clusters (the extra forbidden arrows are
  common, and the points of `P_t` are outside the old clusters);
* `s187d_far_pair`, `s187d_far_part`: far pairs as `s186g_far_pair` with `A⁺`, `U⁺`;
* `s187d_card_AA_le`: Lemma C with the tiny cluster, `|A⁺ ∩ A'⁺| ≤ |A ∩ A'| + 2j|U⁺ ∩ U'⁺|`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

/-- The old sizes. -/
abbrev s187dKo (k : Fin (m + 1 + 1) → ℕ) : Fin (m + 1) → ℕ := fun a => k a.castSucc

/-- The number of extra forbidden arrows `j k_Y + [¬ lp] j²`. -/
def s187dEn (Y : Fin m) (lp : Bool) (k : Fin (m + 1 + 1) → ℕ) : ℕ :=
  k (Fin.last (m + 1)) * k Y.castSucc.castSucc +
    (if lp then 0 else k (Fin.last (m + 1)) * k (Fin.last (m + 1)))

/-- `α⁺`. -/
noncomputable def s187dAl (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (k : Fin (m + 1 + 1) → ℕ) : ℕ :=
  s186gAl RF ch (s187dKo k) + s187dEn Y lp k

/-- `e₀` of the old sizes. -/
noncomputable abbrev s187dE0 (ch : S186gScheme m) (k : Fin (m + 1 + 1) → ℕ) : ℝ :=
  s186gE ch (1 - 1 / 2) (s187dKo k)

lemma s187d_A_old_sub (ω : Fin (m + 1 + 1) → Finset (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ s186gA RF ch (s187cRes ω)) :
    i.1 ∈ s062U (s187cRes ω) ∧ i.2 ∈ s062U (s187cRes ω) := by
  obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A _ (s187cRes ω) from hi)
  exact ⟨s062_sub_U _ a ha, s062_sub_U _ b hb⟩

lemma s187d_E_fst (ω : Fin (m + 1 + 1) → Finset (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ s187dE Y lp ω) : i.1 ∈ s187dP ω := by
  unfold s187dE at hi
  rcases mem_union.1 hi with h | h
  · exact (mem_product.1 h).1
  · split_ifs at h
    · exact absurd h (notMem_empty _)
    · exact (mem_product.1 h).1

lemma s187d_disj_AE {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : Disjoint (s186gA RF ch (s187cRes ω)) (s187dE Y lp ω) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact Finset.disjoint_left.1 (s187d_P_disj hω) (s187d_A_old_sub ω h1).1 (s187d_E_fst ω h2)

/-- `|E| = j k_Y + [¬ lp] j²`. -/
lemma s187d_card_E {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : (s187dE Y lp ω).card = s187dEn Y lp k := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  unfold s187dE s187dEn
  have hPY : Disjoint (s187dP ω) (ω Y.castSucc.castSucc) :=
    hd _ _ (Fin.castSucc_ne_last _).symm
  cases lp
  · simp only [Bool.false_eq_true, ite_false]
    rw [card_union_of_disjoint (by rw [disjoint_product]; right; exact hPY.symm)]
    simp only [card_product, s187dP, hc]
  · simp [card_product, hc]

/-- **`|A⁺| = α⁺`.** -/
lemma s187d_card_A {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : (s187dA RF ch Y lp ω).card = s187dAl RF ch Y lp k := by
  unfold s187dA s187dAl
  rw [card_union_of_disjoint (s187d_disj_AE hω), s186g_card_A (s187c_res_mem hω),
    s187d_card_E hω]

/-- The requirements never use a forbidden arrow where they apply. -/
lemma s187d_H_A {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (v : Fin n) (r : Fin (m + m + 1))
    (hr : v ∉ ((s187dSpec RF ch Y lp ω).req r).O) :
    Disjoint (((s187dSpec RF ch Y lp ω).req r).H v) (s187dA RF ch Y lp ω) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hPU := s187d_P_disj hω
  rw [Finset.disjoint_left]
  rintro ⟨u, w⟩ hH hA
  induction r using Fin.lastCases with
  | last =>
    simp only [s187d_req_last, s187dTr, Req.H, ite_true, mem_product,
      mem_singleton] at hH hr
    obtain ⟨rfl, hw⟩ := hH
    rcases mem_union.1 hA with h | h
    · exact Finset.disjoint_left.1 hPU (s187d_A_old_sub ω h).2 hw
    · unfold s187dE at h
      rcases mem_union.1 h with h | h
      · have hwY := (mem_product.1 h).2
        exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last _)) hwY hw
      · cases hl : lp
        · rw [hl] at h hr
          simp only [mem_sdiff, mem_univ, true_and, not_not, Bool.false_eq_true,
            ite_false] at hr h
          exact Finset.disjoint_left.1 hPU hr (mem_product.1 h).1
        · rw [hl] at h; simp at h
  | cast r =>
    simp only [s187d_req_cs] at hH hr
    rw [s187d_old_H] at hH
    have hr' : v ∉ ((s186gSpec RF ch (s187cRes ω)).req r).O := fun h => hr (mem_union_left _ h)
    rcases mem_union.1 hA with h | h
    · exact Finset.disjoint_left.1 (s186g_H_A (s187c_res_mem hω) v r hr') hH h
    · have hu := s187d_E_fst ω h
      have hX := s186g_X (RF := RF) (ch := ch) (s187cRes ω) r
      have ho := s186g_out (RF := RF) (ch := ch) (s187cRes ω) r
      unfold Req.H at hH
      split_ifs at hH with hout
      · obtain ⟨hu', hw⟩ := mem_product.1 hH
        rw [mem_singleton] at hu'
        simp only at hu'
        subst hu'
        rw [hX] at hw
        unfold s187dE at h
        rcases mem_union.1 h with h | h
        · have hwY := (mem_product.1 h).2
          have e : (s186gCl (finSumFinEquiv.symm r)).castSucc.castSucc =
              Y.castSucc.castSucc := by
            by_contra hne; exact Finset.disjoint_left.1 (hd _ _ hne) hw hwY
          have e' : s186gCl (finSumFinEquiv.symm r) = Y :=
            Fin.castSucc_injective _ (Fin.castSucc_injective _ e)
          rw [ho] at hout
          have hl : finSumFinEquiv.symm r = .inl Y := by
            rcases hs : finSumFinEquiv.symm r with t | t
            · rw [hs] at e'; simp only [s186gCl] at e'; rw [e']
            · rw [hs] at hout; simp at hout
          apply hr
          refine mem_union_right _ ?_
          simp only [s187dXO, hl, ite_true]
          exact hu
        · split_ifs at h
          · exact absurd h (notMem_empty _)
          · exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last _)) hw
              (mem_product.1 h).2
      · obtain ⟨hu', -⟩ := mem_product.1 hH
        rw [hX] at hu'
        exact Finset.disjoint_left.1 (hd _ _ (Fin.castSucc_ne_last _)) hu' hu

/-- **Upper bound for one configuration.** -/
theorem s187d_pr_le {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) :
    pr (1 / 2) (s187dG RF ch Y lp ω) ≤
      (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * s187dE0 ch k ^ (n - ∑ a, k a) := by
  have h1 : pr (1 / 2) (s187dG RF ch Y lp ω) ≤ pr (1 / 2) (s187dSpec RF ch Y lp ω).Core :=
    pr_mono (by norm_num) (by norm_num) fun x hx => Spec.holds_core hx
  refine h1.trans (le_of_eq ?_)
  rw [gsm_pr_core _ (s187d_valid RF ch Y lp ω), show (s187dSpec RF ch Y lp ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv => s187d_pr_E (p := 1 / 2) hω (mem_sdiff.1 hv).2,
    Finset.prod_const]
  simp only [s187dSpec, card_empty, pow_zero, one_mul]
  rw [s187d_card_A hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]

/-- **Lower bound for one configuration.** -/
theorem s187d_pr_ge {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {ε εj : ℝ} (hε0 : 0 ≤ ε) (hεj0 : 0 ≤ εj)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ ε)
    (hεj : (1 - 1 / 2 : ℝ) ^ k (Fin.last (m + 1)) ≤ εj) :
    (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * s187dE0 ch k ^ (n - ∑ a, k a) *
      (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj)) ≤ pr (1 / 2) (s187dG RF ch Y lp ω) := by
  have h := gsm_pr_holds_ge (p := 1 / 2) (by norm_num) (by norm_num) (s187dSpec RF ch Y lp ω)
    (s187d_valid RF ch Y lp ω)
  rw [gsm_pr_core _ (s187d_valid RF ch Y lp ω),
    show (s187dSpec RF ch Y lp ω).U = s062U ω from rfl, Finset.prod_congr rfl fun v hv =>
    s187d_pr_E (p := 1 / 2) hω (mem_sdiff.1 hv).2, Finset.prod_const] at h
  have hPos : (s187dSpec RF ch Y lp ω).Pos = ∅ := rfl
  have hNeg : (s187dSpec RF ch Y lp ω).Neg = s187dA RF ch Y lp ω := rfl
  rw [hPos, hNeg, card_empty, pow_zero, one_mul, empty_union, s187d_card_A hω, card_sdiff,
    inter_univ, card_univ, Fintype.card_fin, s062_card_U hω] at h
  refine le_trans ?_ h
  have he := (s186g_E_bounds ch (s187dKo k)).1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set B : Fin (m + m + 1) → ℝ := fun r => if r = Fin.last (m + m) then εj else ε with hB
  have hB0 : ∀ r, 0 ≤ B r := fun r => by simp only [hB]; split_ifs <;> assumption
  have hBsum : ∑ r, B r = ((m + m : ℕ) : ℝ) * ε + εj := by
    rw [Fin.sum_univ_castSucc]
    simp only [hB, Fin.castSucc_ne_last, ite_false, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ v ∈ s062U ω, ∑ r ∈ (s187dSpec RF ch Y lp ω).act v,
      (1 - 1 / 2 : ℝ) ^ (((s187dSpec RF ch Y lp ω).req r).H v \ s187dA RF ch Y lp ω).card ≤
      ∑ v ∈ s062U ω, (((m + m : ℕ) : ℝ) * ε + εj) := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ r ∈ (s187dSpec RF ch Y lp ω).act v,
          (1 - 1 / 2 : ℝ) ^ (((s187dSpec RF ch Y lp ω).req r).H v \ s187dA RF ch Y lp ω).card
        ≤ ∑ r ∈ (s187dSpec RF ch Y lp ω).act v, B r := by
          refine Finset.sum_le_sum fun (r : Fin (m + m + 1)) hr => ?_
          have hr' : v ∉ ((s187dSpec RF ch Y lp ω).req r).O := (mem_filter.1 hr).2
          rw [sdiff_eq_self_of_disjoint (s187d_H_A hω v r hr'), Req.card_H]
          induction r using Fin.lastCases with
          | last =>
            simp only [hB, ite_true, s187dSpec, s187d_req_last, s187dTr]
            rw [(s062_mem_cfg.1 hω).1]; exact hεj
          | cast r =>
            simp only [hB, Fin.castSucc_ne_last, ite_false, s187dSpec, s187d_req_cs]
            rw [s187d_old_X, s186g_X]
            show (1 - 1 / 2 : ℝ) ^ (ω _).card ≤ ε
            rw [(s062_mem_cfg.1 hω).1]
            exact hε _
      _ ≤ ∑ r, B r := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun r _ _ => hB0 r
      _ = _ := hBsum
  rw [Finset.sum_const, nsmul_eq_mul, s062_card_U hω] at hsum
  push_cast at hsum ⊢
  linarith

/-! ## Two configurations -/

/-- The pair bound of the framework for two configurations. -/
noncomputable def s187dPB (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (k : Fin (m + 1 + 1) → ℕ)
    (ω ω' : Fin (m + 1 + 1) → Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card *
    ∏ v ∈ univ \ (s062U ω ∪ s062U ω'), (s187dE0 ch k ^ 2 +
      ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
        (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch (s187cRes ω)).req r).H v ∪
          ((s186gSpec RF ch (s187cRes ω')).req r').H v).card)

lemma s187d_pair_le {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) ≤
      s187dPB RF ch Y lp k ω ω' := by
  refine (gsm_pr_pair_le (by norm_num) (by norm_num) _ _ (s187d_valid RF ch Y lp ω)
    (s187d_valid RF ch Y lp ω')).trans (le_of_eq ?_)
  rw [gsm_pr_pre_pair _ _ (by simp [s187dSpec])]
  unfold s187dPB
  simp only [s187dSpec, union_empty, card_empty, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hvU' : v ∉ s062U ω' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
  have e1 := s187d_pr_E (RF := RF) (ch := ch) (Y := Y) (lp := lp) (p := 1 / 2) hω hvU
  have e2 := s187d_pr_E (RF := RF) (ch := ch) (Y := Y) (lp := lp) (p := 1 / 2) hω' hvU'
  have hd := s187d_delta_out (RF := RF) (ch := ch) (Y := Y) (lp := lp) hvU hvU'
    (fun H => (1 - 1 / 2 : ℝ) ^ H.card)
  simp only [s187dSpec] at e1 e2 hd
  rw [e1, e2, sq, hd]

/-- **Two configurations with the same `P_t` and `P_Y`**: the pair bound is at most
`q^{|E|} e₀^{-2j}` times the old one. -/
lemma s187d_PB_same {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) (hP : s187dP ω = s187dP ω')
    (hY : ω Y.castSucc.castSucc = ω' Y.castSucc.castSucc) (he0 : 0 < s187dE0 ch k) :
    s187dPB RF ch Y lp k ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ s187dEn Y lp k / s187dE0 ch k ^ (2 * k (Fin.last (m + 1))) *
        s186gPB RF ch (s187dKo k) (s187cRes ω) (s187cRes ω') := by
  classical
  set e0 := s187dE0 ch k
  set q : ℝ := 1 - 1 / 2
  set A := s186gA RF ch (s187cRes ω)
  set A' := s186gA RF ch (s187cRes ω')
  set E := s187dE Y lp ω
  have hE : s187dE Y lp ω' = E := by
    simp only [E, s187dE]; rw [hP, hY]
  have hPU := s187d_P_disj hω
  have hPU' := s187d_P_disj hω'
  rw [← hP] at hPU'
  -- the forbidden arrows
  have hdisj : Disjoint (A ∪ A') E := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hi := s187d_E_fst ω h2
    rcases mem_union.1 h1 with h | h
    · exact Finset.disjoint_left.1 hPU (s187d_A_old_sub ω h).1 hi
    · exact Finset.disjoint_left.1 hPU' (s187d_A_old_sub ω' h).1 hi
  have hAA : s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω' = (A ∪ A') ∪ E := by
    unfold s187dA; rw [hE]; ext i; simp only [mem_union]; tauto
  have hcardA : (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card =
      (A ∪ A').card + s187dEn Y lp k := by
    rw [hAA, card_union_of_disjoint hdisj, s187d_card_E hω]
  -- the outside points
  set f : Fin n → ℝ := fun v => e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
    q ^ (((s186gSpec RF ch (s187cRes ω)).req r).H v ∪
      ((s186gSpec RF ch (s187cRes ω')).req r').H v).card with hf
  have hf0 : ∀ v, e0 ^ 2 ≤ f v := fun v => by
    simp only [hf]
    have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
      Finset.sum_nonneg fun r' (_ : r' ∈ s186gAct ch) =>
      (by positivity : (0 : ℝ) ≤ q ^ (((s186gSpec RF ch (s187cRes ω)).req r).H v ∪
        ((s186gSpec RF ch (s187cRes ω')).req r').H v).card)
    linarith
  set Vc := univ \ (s062U (s187cRes ω) ∪ s062U (s187cRes ω'))
  set Vp := univ \ (s062U ω ∪ s062U ω')
  have hVp : Vp = Vc \ s187dP ω := by
    ext v
    simp only [Vp, Vc, mem_sdiff, mem_univ, true_and, mem_union, s187d_U_eq ω,
      s187d_U_eq ω', ← hP]
    tauto
  have hPV : s187dP ω ⊆ Vc := by
    intro v hv
    simp only [Vc, mem_sdiff, mem_univ, true_and, mem_union, not_or]
    exact ⟨fun h => Finset.disjoint_left.1 hPU h hv, fun h => Finset.disjoint_left.1 hPU' h hv⟩
  have hprod : ∏ v ∈ Vc, f v = (∏ v ∈ Vp, f v) * ∏ v ∈ s187dP ω, f v := by
    rw [hVp, Finset.prod_sdiff hPV]
  have hPj : (s187dP ω).card = k (Fin.last (m + 1)) := (s062_mem_cfg.1 hω).1 _
  have hlow : e0 ^ (2 * k (Fin.last (m + 1))) ≤ ∏ v ∈ s187dP ω, f v := by
    rw [pow_mul, ← hPj, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => hf0 v
  have he2 : 0 < e0 ^ (2 * k (Fin.last (m + 1))) := pow_pos he0 _
  have hVp0 : 0 ≤ ∏ v ∈ Vp, f v := Finset.prod_nonneg fun v _ => le_trans (by positivity) (hf0 v)
  have hmain : ∏ v ∈ Vp, f v ≤ (∏ v ∈ Vc, f v) / e0 ^ (2 * k (Fin.last (m + 1))) := by
    rw [le_div_iff₀ he2, hprod]
    exact mul_le_mul_of_nonneg_left hlow hVp0
  unfold s187dPB s186gPB
  rw [hcardA, pow_add]
  change q ^ (A ∪ A').card * q ^ s187dEn Y lp k * ∏ v ∈ Vp, f v ≤
    q ^ s187dEn Y lp k / e0 ^ (2 * k (Fin.last (m + 1))) * (q ^ (A ∪ A').card * ∏ v ∈ Vc, f v)
  calc q ^ (A ∪ A').card * q ^ s187dEn Y lp k * ∏ v ∈ Vp, f v
      ≤ q ^ (A ∪ A').card * q ^ s187dEn Y lp k *
          ((∏ v ∈ Vc, f v) / e0 ^ (2 * k (Fin.last (m + 1)))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

end Modal.GenSM
