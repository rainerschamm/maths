import Maths.Random.S187DFar

/-!
# S187D, part 5: close pairs with the tiny cluster (Lemma D)

The proofs of `s186g_close_le`, `s186g_CB_le`, `s186g_close_sum`, `s186g_close_part` with `A⁺`,
`U⁺`, `T⁺ = T + j` and the multiplicity bound `s187d_mult`. The one new step is
`s187d_card_AS`: an extra forbidden arrow inside a second seed `S'` starts at a point of
`P_t ∩ (S' \ S)`, charged `k_s` like a point of a `Z`-child, so the bound of `s186g_card_AS`
holds with `U⁺` for `U`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

/-- **The forbidden arrows inside a second seed, with the tiny cluster.** -/
lemma s187d_card_AS (hsc : S186gIs RF ch) {k : Fin (m + 1 + 1) → ℕ}
    {ω : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {S' : Finset (Fin n)}
    (hS' : S'.card = k ch.sc.s.castSucc.castSucc) :
    (s187dA RF ch Y lp ω ∩ S' ×ˢ S').card ≤
      (ω ch.sc.s.castSucc.castSucc ∩ S').card * (ω ch.sc.s.castSucc.castSucc ∩ S').card +
        k ch.sc.s.castSucc.castSucc *
          ((S' \ ω ch.sc.s.castSucc.castSucc) ∩ s062U ω).card := by
  classical
  have hold := s186g_card_AS (RF := RF) hsc (s187c_res_mem hω) hS'
  set S := ω ch.sc.s.castSucc.castSucc
  set T := S' \ S
  set ks := k ch.sc.s.castSucc.castSucc
  have hsub : s187dA RF ch Y lp ω ∩ S' ×ˢ S' ⊆
      (s186gA RF ch (s187cRes ω) ∩ S' ×ˢ S') ∪ (T ∩ s187dP ω) ×ˢ S' := by
    intro i hi
    obtain ⟨hA, hS⟩ := mem_inter.1 hi
    rcases mem_union.1 hA with h | h
    · exact mem_union_left _ (mem_inter.2 ⟨h, hS⟩)
    · refine mem_union_right _ (mem_product.2 ⟨mem_inter.2 ⟨mem_sdiff.2
        ⟨(mem_product.1 hS).1, fun hs => ?_⟩, s187d_E_fst ω h⟩, (mem_product.1 hS).2⟩)
      exact Finset.disjoint_left.1 (s187d_P_disj hω) (s062_sub_U (s187cRes ω) _ hs)
        (s187d_E_fst ω h)
  have hTU : (T ∩ s062U (s187cRes ω)).card + (T ∩ s187dP ω).card ≤ (T ∩ s062U ω).card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (s187d_P_disj hω)))]
    refine card_le_card fun v hv => ?_
    rcases mem_union.1 hv with h | h
    · exact mem_inter.2 ⟨(mem_inter.1 h).1, s187d_U_res ω (mem_inter.1 h).2⟩
    · exact mem_inter.2 ⟨(mem_inter.1 h).1, s187d_P_U ω (mem_inter.1 h).2⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, hS'] at h1
  have h2 : ks * (T ∩ s062U (s187cRes ω)).card + (T ∩ s187dP ω).card * ks ≤
      ks * (T ∩ s062U ω).card := by
    rw [mul_comm ((T ∩ s187dP ω).card), ← mul_add]; exact Nat.mul_le_mul_left _ hTU
  have hold' : (s186gA RF ch (s187cRes ω) ∩ S' ×ˢ S').card ≤
      (S ∩ S').card * (S ∩ S').card + ks * (T ∩ s062U (s187cRes ω)).card := hold
  omega

/-- The close bound: one configuration and an independent set `S'`. -/
noncomputable def s187dCB (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (Y : Fin m) (lp : Bool) (k : Fin (m + 1 + 1) → ℕ)
    (ω : Fin (m + 1 + 1) → Finset (Fin n))
    (S' : Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s187dA RF ch Y lp ω ∪ S' ×ˢ S').card *
    s187dE0 ch k ^ (univ \ (s062U ω ∪ S')).card

lemma s187d_close_le {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (S' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ Ind S' x) ≤ s187dCB RF ch Y lp k ω S' := by
  let σ' : Spec n := ⟨S', ∅, S' ×ˢ S', 0, Fin.elim0⟩
  have hv' : σ'.Valid := ⟨empty_subset _, subset_rfl, fun r => r.elim0, disjoint_empty_left _⟩
  have h1 := gsm_pr_holds_pre_le (p := 1 / 2) (by norm_num) (by norm_num) (s187dSpec RF ch Y lp ω)
      σ'
    (s187d_valid RF ch Y lp ω) hv'
  rw [gsm_pr_pre_pair _ _ (by simp [σ', s187dSpec])] at h1
  refine (pr_mono (by norm_num) (by norm_num) fun x ⟨h, h'⟩ => ⟨h, fun i hi =>
    absurd hi (notMem_empty i), h'⟩).trans (h1.trans (le_of_eq ?_))
  rw [show (s187dSpec RF ch Y lp ω).U = s062U ω from rfl, Finset.prod_congr rfl fun v hv =>
    s187d_pr_E (p := 1 / 2) hω (fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)),
    Finset.prod_const]
  simp [σ', s187dSpec, s187dCB, s187dE0]

/-- **One configuration and a close `k`-set.** -/
theorem s187d_CB_le (hsc : S186gIs RF ch) {k : Fin (m + 1 + 1) → ℕ}
    {ω : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {S' : Finset (Fin n)}
    (hS' : S'.card = k ch.sc.s.castSucc.castSucc) :
    s187dCB RF ch Y lp k ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * (1 - 1 / 2) ^ (k ch.sc.s.castSucc.castSucc * k
          ch.sc.s.castSucc.castSucc) *
        s187dE0 ch k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc.castSucc) *
        2 ^ ((ω ch.sc.s.castSucc.castSucc ∩ S').card * (ω ch.sc.s.castSucc.castSucc ∩ S').card) *
        ∏ v ∈ S' \ ω ch.sc.s.castSucc.castSucc,
          (if v ∈ s062U ω then (2 : ℝ) ^ k ch.sc.s.castSucc.castSucc else 1) := by
  set i := (ω ch.sc.s.castSucc.castSucc ∩ S').card
  set ks := k ch.sc.s.castSucc.castSucc
  set T := S' \ ω ch.sc.s.castSucc.castSucc
  obtain ⟨he0, he1⟩ := s186g_E_bounds ch (s187dKo k)
  have hAS := s187d_card_AS (Y := Y) (lp := lp) hsc hω hS'
  have e := card_union_add_card_inter (s187dA RF ch Y lp ω) (S' ×ˢ S')
  rw [s187d_card_A (RF := RF) hω, card_product, hS'] at e
  have hq := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s187dA RF ch Y lp ω ∪ S' ×ˢ S').card) (b := s187dAl RF ch Y lp k + ks * ks)
    (d := (s187dA RF ch Y lp ω ∩ S' ×ˢ S').card) (by omega)
  rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, pow_add] at hq
  have h2 : (2 : ℝ) ^ (s187dA RF ch Y lp ω ∩ S' ×ˢ S').card ≤ 2 ^ (i * i) *
      ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1) := by
    rw [s077b_prod_ite, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) (hAS.trans (le_of_eq ?_))
    rw [mul_comm ks]
  have hout : n - (∑ a, k a) - ks ≤ (univ \ (s062U ω ∪ S')).card := by
    have h := card_union_le (s062U ω) S'
    rw [s062_card_U hω, hS'] at h
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hpe : s187dE0 ch k ^ (univ \ (s062U ω ∪ S')).card ≤
      s187dE0 ch k ^ (n - (∑ a, k a) - ks) := pow_le_pow_of_le_one he0 he1 hout
  unfold s187dCB
  have hP : 0 ≤ ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1) :=
    Finset.prod_nonneg fun v _ => by split_ifs <;> positivity
  calc (1 - 1 / 2 : ℝ) ^ (s187dA RF ch Y lp ω ∪ S' ×ˢ S').card *
        s187dE0 ch k ^ (univ \ (s062U ω ∪ S')).card
      ≤ ((1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * (1 - 1 / 2) ^ (ks * ks) *
          (2 ^ (i * i) * ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1))) *
          s187dE0 ch k ^ (n - (∑ a, k a) - ks) := by
        refine mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hpe
          (pow_nonneg he0 _) (by positivity)
    _ = _ := by ring

/-- **The close pairs, summed over the `k`-sets** (Lemma D). -/
theorem s187d_close_sum (hsc : S186gIs RF ch) {k : Fin (m + 1 + 1) → ℕ}
    {ω : Fin (m + 1 + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (i₁ : ℕ) :
    ∑ S' ∈ powersetCard (k ch.sc.s.castSucc.castSucc) univ with i₁ < (ω ch.sc.s.castSucc.castSucc ∩
        S').card ∧
        ω ch.sc.s.castSucc.castSucc ≠ S', s187dCB RF ch Y lp k ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * (1 - 1 / 2) ^ (k ch.sc.s.castSucc.castSucc * k
          ch.sc.s.castSucc.castSucc) *
        s187dE0 ch k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc.castSucc) *
        s186gSigC n (k ch.sc.s.castSucc.castSucc) (∑ a, k a) i₁ := by
  classical
  set ks := k ch.sc.s.castSucc.castSucc
  set K0 := (1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k * (1 - 1 / 2) ^ (ks * ks) *
    s187dE0 ch k ^ (n - (∑ a, k a) - ks)
  have hK0 : 0 ≤ K0 := by
    have := (s186g_E_bounds ch (s187dKo k)).1
    have := pow_nonneg this (n - (∑ a, k a) - ks)
    positivity
  have hS0 : (ω ch.sc.s.castSucc.castSucc).card = ks := (s062_mem_cfg.1 hω).1 _
  set w : Fin n → ℝ := fun v => if v ∈ s062U ω then (2 : ℝ) ^ ks else 1 with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => by simp only [hw]; split_ifs <;> positivity
  have hsumw : ∑ v ∈ univ \ ω ch.sc.s.castSucc.castSucc, w v ≤ (n : ℝ) + (∑ a, k a : ℕ) * 2 ^ ks :=
      by
    calc ∑ v ∈ univ \ ω ch.sc.s.castSucc.castSucc, w v ≤ ∑ v, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw0 v
      _ ≤ ∑ v, (1 + (if v ∈ s062U ω then (2 : ℝ) ^ ks else 0)) :=
          Finset.sum_le_sum fun v _ => by simp only [hw]; split_ifs <;> simp
      _ = (n : ℝ) + (∑ a, k a : ℕ) * 2 ^ ks := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, sum_const, sum_const,
            card_univ, Fintype.card_fin, s062_card_U hω]
          simp only [nsmul_eq_mul, mul_one]
  unfold s186gSigC
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card)
    (t := Ioo i₁ ks)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : ∀ S' ∈ ((powersetCard ks univ).filter (fun S' =>
        i₁ < (ω ch.sc.s.castSucc.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc.castSucc ≠ S')).filter
        (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i),
        s187dCB RF ch Y lp k ω S' ≤ K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc.castSucc, w
            v) := by
      intro S' hS'
      obtain ⟨hS'1, hS'i⟩ := mem_filter.1 hS'
      have hS'k : S'.card = ks := (mem_powersetCard.1 (mem_filter.1 hS'1).1).2
      have := s187d_CB_le (Y := Y) (lp := lp) hsc hω hS'k
      rw [hS'i] at this
      refine this.trans (le_of_eq ?_)
      simp only [K0, hw]; ring
    have hmeet := s062_sum_meet_le (i := i) (ω ch.sc.s.castSucc.castSucc) hS0 w hw0
    have hsub : ((powersetCard ks univ).filter (fun S' =>
        i₁ < (ω ch.sc.s.castSucc.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc.castSucc ≠ S')).filter
        (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i) ⊆
        (powersetCard ks (univ : Finset (Fin n))).filter
          (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i) := by
      intro S' h
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
    calc _ ≤ ∑ S' ∈ ((powersetCard ks univ).filter (fun S' =>
          i₁ < (ω ch.sc.s.castSucc.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc.castSucc ≠ S')).filter
          (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc.castSucc, w v) := Finset.sum_le_sum
                hterm
      _ ≤ ∑ S' ∈ (powersetCard ks (univ : Finset (Fin n))).filter
            (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc.castSucc, w v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ =>
            mul_nonneg hK0 (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => hw0 v))
      _ = K0 * (2 ^ (i * i) * ∑ S' ∈ (powersetCard ks (univ : Finset (Fin n))).filter
            (fun S' => (ω ch.sc.s.castSucc.castSucc ∩ S').card = i),
            ∏ v ∈ S' \ ω ch.sc.s.castSucc.castSucc, w v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ K0 * (2 ^ (i * i) * ((ks.choose i : ℝ) *
            (((n : ℝ) + (∑ a, k a : ℕ) * 2 ^ ks) ^ (ks - i) / (ks - i).factorial))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmeet.trans ?_)
            (by positivity)) hK0
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hw0 v) hsumw _) (by positivity))
            (by positivity)
  · intro S' hS'
    obtain ⟨hS'1, hlt, hne⟩ := mem_filter.1 hS'
    have hS'k : S'.card = ks := (mem_powersetCard.1 hS'1).2
    refine mem_Ioo.2 ⟨hlt, lt_of_le_of_ne ((card_le_card inter_subset_left).trans hS0.le) ?_⟩
    intro heq
    apply hne
    have h1 : ω ch.sc.s.castSucc.castSucc ∩ S' = ω ch.sc.s.castSucc.castSucc :=
      eq_of_subset_of_card_le inter_subset_left (by rw [heq, hS0])
    exact eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by rw [hS'k, hS0])

/-- **Close pairs** (`S' ≠ S`, `|S ∩ S'| > i₁`), with the multiplicity bound (1). -/
theorem s187d_close_part (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y)
    (hYZ : ¬ ch.sc.HasZ Y) {k : Fin (m + 1 + 1) → ℕ}
    (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0) {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (i₁ : ℕ) :
    ∑ ω' ∈ s062Cfg n k with ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
        i₁ < (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card,
        pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) ≤
      ((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose (k ch.c.castSucc.castSucc) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k *
          (1 - 1 / 2) ^ (k ch.sc.s.castSucc.castSucc * k ch.sc.s.castSucc.castSucc) *
          s187dE0 ch k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc.castSucc) *
          s186gSigC n (k ch.sc.s.castSucc.castSucc) (∑ a, k a) i₁) := by
  classical
  set Cf := s062Cfg n k
  set N := (powersetCard (k ch.sc.s.castSucc.castSucc) (univ : Finset (Fin n))).filter fun S' =>
    i₁ < (ω ch.sc.s.castSucc.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc.castSucc ≠ S'
  have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) Cf (fun _ => (1 : ℝ))
    (s187dG RF ch Y lp) (fun ω' => ω' ch.sc.s.castSucc.castSucc) N
    (fun _ => (((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose (k
        ch.c.castSucc.castSucc) : ℕ) : ℝ))
    (fun S' => Ind S') (s187dG RF ch Y lp ω)
    (Cf.filter fun ω' => ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
      i₁ < (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card) (filter_subset _ _)
    (fun ω' hω' => by
      obtain ⟨hc, hne, hlt⟩ := mem_filter.1 hω'
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hc).1 _⟩, hlt,
        fun h => hne h.symm⟩)
    (fun _ _ => zero_le_one)
    (fun S' _ x => gsm_mult_of_card Cf (s187dG RF ch Y lp) (fun ω => ω ch.sc.s.castSucc.castSucc)
        S' (Ind S')
      ((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose (k ch.c.castSucc.castSucc))
      (fun ω _ x h0 hg i hi => by
        rw [← h0] at hi
        obtain ⟨a, b⟩ := i
        simp only [mem_product] at hi
        exact s187d_negA hg (s184_mem_A.2 ⟨ch.sc.s.castSucc, ch.sc.s.castSucc,
          by simpa using hsc.seed, hi.1, hi.2⟩))
      (fun x _ T hT hTS => s187d_mult hsc hYn hYZ hQ S' x T hT hTS) x)
  simp only [one_mul] at h
  refine h.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum fun S' _ => s187d_close_le (RF := RF) (Y := Y) (lp := lp) hω S').trans
      (s187d_close_sum (Y := Y) (lp := lp) hsc hω i₁)

end Modal.GenSM
