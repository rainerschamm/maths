import Maths.Random.S186Same

/-!
# S186 (general), part 5: close pairs (Lemma D) and the second moment at a fixed `n`

* `s186g_close_sum`: one configuration and the `k`-sets `S'` meeting its seed in `i₁ < i < k`
  points: `∑ Pr(G_ω ∧ S' independent) ≤ q^α q^{k²} e₀^{n-T-k} ∑_i 2^{i²} C(k,i)
  (n + T 2^k)^{k-i}/(k-i)!` (the forbidden arrows inside `S'` other than `S ∩ S'` are charged to
  the points of `S' \ S` in the configuration, at most `k` each: an absent arrow other than the
  loop of the seed is the own pair of a child, charged to the child);
* `s186g_close_part`: with the multiplicity bound `C(b, k_c)` (`s186g_mult`, `gsm_close_le`);
* **`s186g_ratio_le`**: `E[W²]/E[W]² ≤ FarB + CloseB + NclB + SameB`, explicit, at a fixed `n`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-- The close bound: one configuration and an independent set `S'`. -/
noncomputable def s186gCB (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) (ω : Fin (m + 1) → Finset (Fin n))
    (S' : Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s186gA RF ch ω ∪ S' ×ˢ S').card *
    s186gE ch (1 - 1 / 2) k ^ (univ \ (s062U ω ∪ S')).card

lemma s186g_close_le {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (S' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s186gG RF ch ω x ∧ Ind S' x) ≤ s186gCB RF ch k ω S' := by
  let σ' : Spec n := ⟨S', ∅, S' ×ˢ S', 0, Fin.elim0⟩
  have hv' : σ'.Valid := ⟨empty_subset _, subset_rfl, fun r => r.elim0, disjoint_empty_left _⟩
  have h1 := gsm_pr_holds_pre_le (p := 1 / 2) (by norm_num) (by norm_num) (s186gSpec RF ch ω) σ'
    (s186g_valid RF ch ω) hv'
  rw [gsm_pr_pre_pair _ _ (by simp [σ', s186gSpec])] at h1
  refine (pr_mono (by norm_num) (by norm_num) fun x ⟨h, h'⟩ => ⟨h, fun i hi =>
    absurd hi (notMem_empty i), h'⟩).trans (h1.trans (le_of_eq ?_))
  rw [show (s186gSpec RF ch ω).U = s062U ω from rfl, Finset.prod_congr rfl fun v hv =>
    s186g_pr_E (p := 1 / 2) hω (fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)),
    Finset.prod_const]
  simp [σ', s186gSpec, s186gCB]

/-- **The forbidden arrows inside a second seed.** -/
lemma s186g_card_AS (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {S' : Finset (Fin n)}
    (hS' : S'.card = k ch.sc.s.castSucc) :
    (s186gA RF ch ω ∩ S' ×ˢ S').card ≤
      (ω ch.sc.s.castSucc ∩ S').card * (ω ch.sc.s.castSucc ∩ S').card +
        k ch.sc.s.castSucc * ((S' \ ω ch.sc.s.castSucc) ∩ s062U ω).card := by
  classical
  have hd := (s062_mem_cfg.1 hω).2
  set S := ω ch.sc.s.castSucc
  set I := S ∩ S'
  set T := S' \ S
  set ZV := (univ.filter fun a : Fin (m + 1) => ∃ w, w ≠ ch.sc.s ∧ ch.sc.zk w = true ∧
    a = w.castSucc).biUnion ω
  set DV := (univ.filter fun a : Fin (m + 1) => ¬ ∃ w, w ≠ ch.sc.s ∧ ch.sc.zk w = true ∧
    a = w.castSucc).biUnion ω
  have hZD : Disjoint ZV DV := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, hva⟩ := mem_biUnion.1 hv
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.1 hv'
    rw [s186g_eq_of_mem hω hva hvb] at ha
    exact (mem_filter.1 hb).2 (mem_filter.1 ha).2
  have hsub : s186gA RF ch ω ∩ S' ×ˢ S' ⊆ I ×ˢ I ∪ (T ∩ ZV) ×ˢ S' ∪ S' ×ˢ (T ∩ DV) := by
    rintro ⟨u, w⟩ h
    obtain ⟨hA, hS'⟩ := mem_inter.1 h
    obtain ⟨hu, hw⟩ := mem_product.1 hS'
    obtain ⟨a, b, hab, hua, hwb⟩ := s184_mem_A.1 hA
    simp only [I, T, S, mem_union, mem_product, mem_inter, mem_sdiff]
    rcases s186g_absent_cases hsc hab with ⟨rfl, rfl⟩ | ⟨w', hw', hz, rfl, -⟩ |
        ⟨w', hw', hz, rfl, -⟩ | ⟨-, -, rfl⟩
    · exact Or.inl (Or.inl ⟨⟨hua, hu⟩, hwb, hw⟩)
    · refine Or.inr ⟨hu, ⟨hw, fun hS => ?_⟩, ?_⟩
      · exact hw' (s186g_cs_inj (s186g_eq_of_mem hω hwb hS))
      · refine mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, hwb⟩
        rintro ⟨w'', -, hz'', e⟩
        rw [s186g_cs_inj e] at hz; rw [hz] at hz''; exact Bool.noConfusion hz''
    · refine Or.inl (Or.inr ⟨⟨⟨hu, fun hS => ?_⟩, ?_⟩, hw⟩)
      · exact hw' (s186g_cs_inj (s186g_eq_of_mem hω hua hS))
      · exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, ⟨w', hw', hz, rfl⟩⟩, hua⟩
    · refine Or.inr ⟨hu, ⟨hw, fun hS => ?_⟩, ?_⟩
      · exact s186g_cs_ne_last _ (s186g_eq_of_mem hω hS hwb)
      · refine mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, hwb⟩
        rintro ⟨w'', -, -, e⟩; exact s186g_cs_ne_last _ e.symm
  have hZDU : (T ∩ ZV).card + (T ∩ DV).card ≤ (T ∩ s062U ω).card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hZD))]
    refine card_le_card fun v hv => ?_
    rcases mem_union.1 hv with h | h
    · obtain ⟨a, -, hva⟩ := mem_biUnion.1 (mem_inter.1 h).2
      exact mem_inter.2 ⟨(mem_inter.1 h).1, s062_sub_U ω a hva⟩
    · obtain ⟨a, -, hva⟩ := mem_biUnion.1 (mem_inter.1 h).2
      exact mem_inter.2 ⟨(mem_inter.1 h).1, s062_sub_U ω a hva⟩
  calc (s186gA RF ch ω ∩ S' ×ˢ S').card
      ≤ (I ×ˢ I ∪ (T ∩ ZV) ×ˢ S' ∪ S' ×ˢ (T ∩ DV)).card := card_le_card hsub
    _ ≤ (I ×ˢ I).card + ((T ∩ ZV) ×ˢ S').card + (S' ×ˢ (T ∩ DV)).card := by
        refine (card_union_le _ _).trans ?_
        have := card_union_le (I ×ˢ I) ((T ∩ ZV) ×ˢ S')
        omega
    _ = I.card * I.card + (T ∩ ZV).card * k ch.sc.s.castSucc +
          k ch.sc.s.castSucc * (T ∩ DV).card := by
        simp only [card_product, hS']
    _ ≤ _ := by
        have : (T ∩ ZV).card * k ch.sc.s.castSucc + k ch.sc.s.castSucc * (T ∩ DV).card ≤
            k ch.sc.s.castSucc * (T ∩ s062U ω).card := by
          rw [mul_comm ((T ∩ ZV).card), ← mul_add]
          exact Nat.mul_le_mul_left _ hZDU
        omega

/-- **One configuration and a close `k`-set.** -/
theorem s186g_CB_le (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) {S' : Finset (Fin n)}
    (hS' : S'.card = k ch.sc.s.castSucc) :
    s186gCB RF ch k ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * (1 - 1 / 2) ^ (k ch.sc.s.castSucc * k ch.sc.s.castSucc) *
        s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc) *
        2 ^ ((ω ch.sc.s.castSucc ∩ S').card * (ω ch.sc.s.castSucc ∩ S').card) *
        ∏ v ∈ S' \ ω ch.sc.s.castSucc,
          (if v ∈ s062U ω then (2 : ℝ) ^ k ch.sc.s.castSucc else 1) := by
  set i := (ω ch.sc.s.castSucc ∩ S').card
  set ks := k ch.sc.s.castSucc
  set T := S' \ ω ch.sc.s.castSucc
  obtain ⟨he0, he1⟩ := s186g_E_bounds ch k
  have hAS := s186g_card_AS hsc hω hS'
  have e := card_union_add_card_inter (s186gA RF ch ω) (S' ×ˢ S')
  rw [s186g_card_A hω, card_product, hS'] at e
  have hq := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s186gA RF ch ω ∪ S' ×ˢ S').card) (b := s186gAl RF ch k + ks * ks)
    (d := (s186gA RF ch ω ∩ S' ×ˢ S').card) (by omega)
  rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, pow_add] at hq
  have h2 : (2 : ℝ) ^ (s186gA RF ch ω ∩ S' ×ˢ S').card ≤ 2 ^ (i * i) *
      ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1) := by
    rw [s077b_prod_ite, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) (hAS.trans (le_of_eq ?_))
    rw [mul_comm ks]
  have hout : n - (∑ a, k a) - ks ≤ (univ \ (s062U ω ∪ S')).card := by
    have h := card_union_le (s062U ω) S'
    rw [s062_card_U hω, hS'] at h
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hpe : s186gE ch (1 - 1 / 2) k ^ (univ \ (s062U ω ∪ S')).card ≤
      s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - ks) := pow_le_pow_of_le_one he0 he1 hout
  unfold s186gCB
  have hP : 0 ≤ ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1) :=
    Finset.prod_nonneg fun v _ => by split_ifs <;> positivity
  calc (1 - 1 / 2 : ℝ) ^ (s186gA RF ch ω ∪ S' ×ˢ S').card *
        s186gE ch (1 - 1 / 2) k ^ (univ \ (s062U ω ∪ S')).card
      ≤ ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * (1 - 1 / 2) ^ (ks * ks) *
          (2 ^ (i * i) * ∏ v ∈ T, (if v ∈ s062U ω then (2 : ℝ) ^ ks else 1))) *
          s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - ks) := by
        refine mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hpe
          (pow_nonneg he0 _) (by positivity)
    _ = _ := by ring

/-- The close sum `Σ_close`. -/
noncomputable def s186gSigC (n k T i₁ : ℕ) : ℝ :=
  ∑ i ∈ Ioo i₁ k, 2 ^ (i * i) * ((k.choose i : ℝ) *
    (((n : ℝ) + T * 2 ^ k) ^ (k - i) / (k - i).factorial))

/-- **The close pairs, summed over the `k`-sets** (Lemma D). -/
theorem s186g_close_sum (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (i₁ : ℕ) :
    ∑ S' ∈ powersetCard (k ch.sc.s.castSucc) univ with i₁ < (ω ch.sc.s.castSucc ∩ S').card ∧
        ω ch.sc.s.castSucc ≠ S', s186gCB RF ch k ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * (1 - 1 / 2) ^ (k ch.sc.s.castSucc * k ch.sc.s.castSucc) *
        s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc) *
        s186gSigC n (k ch.sc.s.castSucc) (∑ a, k a) i₁ := by
  classical
  set ks := k ch.sc.s.castSucc
  set K0 := (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * (1 - 1 / 2) ^ (ks * ks) *
    s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - ks)
  have hK0 : 0 ≤ K0 := by
    have := (s186g_E_bounds ch k).1
    have := pow_nonneg this (n - (∑ a, k a) - ks)
    positivity
  have hS0 : (ω ch.sc.s.castSucc).card = ks := (s062_mem_cfg.1 hω).1 _
  set w : Fin n → ℝ := fun v => if v ∈ s062U ω then (2 : ℝ) ^ ks else 1 with hw
  have hw0 : ∀ v, 0 ≤ w v := fun v => by simp only [hw]; split_ifs <;> positivity
  have hsumw : ∑ v ∈ univ \ ω ch.sc.s.castSucc, w v ≤ (n : ℝ) + (∑ a, k a : ℕ) * 2 ^ ks := by
    calc ∑ v ∈ univ \ ω ch.sc.s.castSucc, w v ≤ ∑ v, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw0 v
      _ ≤ ∑ v, (1 + (if v ∈ s062U ω then (2 : ℝ) ^ ks else 0)) :=
          Finset.sum_le_sum fun v _ => by simp only [hw]; split_ifs <;> simp
      _ = (n : ℝ) + (∑ a, k a : ℕ) * 2 ^ ks := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, sum_const, sum_const,
            card_univ, Fintype.card_fin, s062_card_U hω]
          simp only [nsmul_eq_mul, mul_one]
  unfold s186gSigC
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (ω ch.sc.s.castSucc ∩ S').card)
    (t := Ioo i₁ ks)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : ∀ S' ∈ ((powersetCard ks univ).filter (fun S' =>
        i₁ < (ω ch.sc.s.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc ≠ S')).filter
        (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i),
        s186gCB RF ch k ω S' ≤ K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc, w v) := by
      intro S' hS'
      obtain ⟨hS'1, hS'i⟩ := mem_filter.1 hS'
      have hS'k : S'.card = ks := (mem_powersetCard.1 (mem_filter.1 hS'1).1).2
      have := s186g_CB_le hsc hω hS'k
      rw [hS'i] at this
      refine this.trans (le_of_eq ?_)
      simp only [K0, hw]; ring
    have hmeet := s062_sum_meet_le (i := i) (ω ch.sc.s.castSucc) hS0 w hw0
    have hsub : ((powersetCard ks univ).filter (fun S' =>
        i₁ < (ω ch.sc.s.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc ≠ S')).filter
        (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i) ⊆
        (powersetCard ks (univ : Finset (Fin n))).filter
          (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i) := by
      intro S' h
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
    calc _ ≤ ∑ S' ∈ ((powersetCard ks univ).filter (fun S' =>
          i₁ < (ω ch.sc.s.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc ≠ S')).filter
          (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc, w v) := Finset.sum_le_sum hterm
      _ ≤ ∑ S' ∈ (powersetCard ks (univ : Finset (Fin n))).filter
            (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω ch.sc.s.castSucc, w v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ =>
            mul_nonneg hK0 (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => hw0 v))
      _ = K0 * (2 ^ (i * i) * ∑ S' ∈ (powersetCard ks (univ : Finset (Fin n))).filter
            (fun S' => (ω ch.sc.s.castSucc ∩ S').card = i),
            ∏ v ∈ S' \ ω ch.sc.s.castSucc, w v) := by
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
    have h1 : ω ch.sc.s.castSucc ∩ S' = ω ch.sc.s.castSucc :=
      eq_of_subset_of_card_le inter_subset_left (by rw [heq, hS0])
    exact eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by rw [hS'k, hS0])

/-- **Close pairs** (`S' ≠ S`, `|S ∩ S'| > i₁`), with the multiplicity bound (1). -/
theorem s186g_close_part (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (i₁ : ℕ) :
    ∑ ω' ∈ s062Cfg n k with ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
        i₁ < (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card,
        pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) ≤
      ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k *
          (1 - 1 / 2) ^ (k ch.sc.s.castSucc * k ch.sc.s.castSucc) *
          s186gE ch (1 - 1 / 2) k ^ (n - (∑ a, k a) - k ch.sc.s.castSucc) *
          s186gSigC n (k ch.sc.s.castSucc) (∑ a, k a) i₁) := by
  classical
  set Cf := s062Cfg n k
  set N := (powersetCard (k ch.sc.s.castSucc) (univ : Finset (Fin n))).filter fun S' =>
    i₁ < (ω ch.sc.s.castSucc ∩ S').card ∧ ω ch.sc.s.castSucc ≠ S'
  have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) Cf (fun _ => (1 : ℝ))
    (s186gG RF ch) (fun ω' => ω' ch.sc.s.castSucc) N
    (fun _ => (((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℕ) : ℝ))
    (fun S' => Ind S') (s186gG RF ch ω)
    (Cf.filter fun ω' => ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
      i₁ < (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card) (filter_subset _ _)
    (fun ω' hω' => by
      obtain ⟨hc, hne, hlt⟩ := mem_filter.1 hω'
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hc).1 _⟩, hlt,
        fun h => hne h.symm⟩)
    (fun _ _ => zero_le_one)
    (fun S' _ x => gsm_mult_of_card Cf (s186gG RF ch) (fun ω => ω ch.sc.s.castSucc) S' (Ind S')
      ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc))
      (fun ω _ x h0 hg i hi => by
        rw [← h0] at hi
        obtain ⟨a, b⟩ := i
        simp only [mem_product] at hi
        exact s186g_neg hg (s184_mem_A.2 ⟨_, _, by simpa using hsc.seed, hi.1, hi.2⟩))
      (fun x _ T hT hTS => s186g_mult hsc hQ S' x T hT hTS) x)
  simp only [one_mul] at h
  refine h.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.sum_le_sum fun S' _ => s186g_close_le hω S').trans (s186g_close_sum hsc hω i₁)

/-! ## The ratio -/

/-- The far part of the bound (as in `s062_ratio_le`), with `R` requirements. -/
noncomputable def s186gFarB (n t R x₀ : ℕ) (ι e ε θ θ' : ℝ) : ℝ :=
  ι⁻¹ ^ 2 * e⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
    (s062Dl R n (ε ^ 2 * 2 ^ x₀) e * (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t +
      s062Dl R n ε e / θ' ^ (x₀ + 1) * (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t)

/-- **The second moment at a fixed `n`.** -/
theorem s186g_ratio_le (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) {ε η θ θ' δ : ℝ} (x₀ i₁ m₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε) (hη0 : 0 ≤ η)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ η)
    (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ') (he0 : 0 < s186gE ch (1 - 1 / 2) k)
    (hΛ : ∀ ω ∈ s062Cfg n k, ∀ ω' ∈ s062Cfg n k,
      (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁ →
        (2 : ℝ) ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + m₀ + 1)
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (hι : 0 < 1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε)
    (htn : 2 * (∑ a, k a) + k ch.sc.s.castSucc + ∑ t ∈ s186gCh ch, k t.castSucc ≤ n)
    (ht2 : ((∑ a, k a : ℕ) : ℝ) ^ 2 < n) (hN : 0 < (s062Cfg n k).card) :
    ex (1 / 2) (fun x => s186gW RF ch k (n := n) x ^ 2) /
        ex (1 / 2) (s186gW RF ch k (n := n)) ^ 2 ≤
      s186gFarB n (∑ a, k a) (m + m) x₀ (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε)
          (s186gE ch (1 - 1 / 2) k) ε θ θ' +
        ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
          (1 - 1 / 2) ^ (k ch.sc.s.castSucc * k ch.sc.s.castSucc) *
          s186gSigC n (k ch.sc.s.castSucc) (∑ a, k a) i₁ /
          (((s062Cfg n k).card * ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k *
            s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a)) *
            (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε)) *
            (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε) *
            s186gE ch (1 - 1 / 2) k ^ k ch.sc.s.castSucc) +
        s077bNcl (k ch.c.castSucc) (k ch.c.castSucc + k (s186gRi ch)) m₀ /
          (((s062Cfg n k).card * ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k *
            s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a)) *
            (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε)) *
            (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε)) +
        2 ^ (s186gAl RF ch k - s186gAlc ch k) * (1 + δ / s186gE ch (1 - 1 / 2) k ^ 2) ^ n *
          ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
          (∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1))) /
          ((s062Cfg n k).card *
            s186gE ch (1 - 1 / 2) k ^ (2 * ∑ t ∈ s186gCh ch, k t.castSucc) *
            (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε) ^ 2) := by
  classical
  set Cf := s062Cfg n k
  set t := ∑ a, k a with ht
  set ks := k ch.sc.s.castSucc
  set κ := ∑ t ∈ s186gCh ch, k t.castSucc
  set ι := 1 - (m + m : ℕ) * (t : ℕ) * ε with hιdef
  set e0 := s186gE ch (1 - 1 / 2) k with he0def
  set N : ℝ := (Cf.card : ℝ) with hNdef
  set α := s186gAl RF ch k with hα
  set q : ℝ := 1 - 1 / 2 with hq
  set P0 := q ^ α * e0 ^ (n - t) with hP0
  set Cb := ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ)
  set SD := ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1))
  have hq0 : 0 < q := by norm_num [hq]
  have hN0 : 0 < N := Nat.cast_pos.2 hN
  have hP0pos : 0 < P0 := mul_pos (by positivity) (pow_pos he0 _)
  set Elow := N * P0 * ι with hElow
  have hElow0 : 0 < Elow := by positivity
  -- the first moment
  have hEW : Elow ≤ ex (1 / 2) (s186gW RF ch k (n := n)) := by
    unfold s186gW; rw [gsm_ex_W]
    calc Elow = ∑ ω ∈ Cf, P0 * ι := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [hElow, hNdef]; ring
      _ ≤ _ := Finset.sum_le_sum fun ω hω => by
          rw [one_mul]; exact s186g_pr_ge hω hε0 hε
  -- the three parts
  set XF := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * s062P n k θ +
      s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * s062P n k (θ * θ'))
  set XC := Cb * (q ^ α * q ^ (ks * ks) * e0 ^ (n - t - ks) * s186gSigC n ks t i₁)
  set XS := s077bNcl (k ch.c.castSucc) (k ch.c.castSucc + k (s186gRi ch)) m₀ * P0 +
    q ^ (2 * α) * 2 ^ (α - s186gAlc ch k) * (e0 ^ (2 * (n - t - κ)) * (1 + δ / e0 ^ 2) ^ n) *
      Cb * SD
  have hinner : ∀ ω ∈ Cf, ∑ ω' ∈ Cf,
      pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) ≤ XF + XC + XS := by
    intro ω hω
    rw [← Finset.sum_filter_add_sum_filter_not Cf
      (fun ω' => ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc)
      (fun ω' => (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁)]
    have h1 := s186g_far_part hω x₀ i₁ hε0 hε hθ hθ' he0 (hΛ ω hω)
    have h2 := s186g_close_part hsc hQ hω i₁
    have h3 := s186g_same_part hsc hω hQ hε0 hη0 hε hη hδ he0
    have e1 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc).filter
          (fun ω' => (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
          (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) := by
      rw [Finset.filter_filter]
    have e2 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc).filter
          (fun ω' => ¬ (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
          i₁ < (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card),
          pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'; simp only [mem_filter, not_le]
    rw [e1, e2]
    refine (add_le_add h3 (add_le_add h1 h2)).trans (le_of_eq ?_)
    simp only [XF, XC, XS, P0, Cb, SD, e0, q, α, t, ks, κ]
    ring
  -- the second moment
  have hEW2 : ex (1 / 2) (fun x => s186gW RF ch k (n := n) x ^ 2) ≤ N * (XF + XC + XS) := by
    unfold s186gW; rw [gsm_ex_W_sq]
    calc ∑ ω ∈ Cf, ∑ ω' ∈ Cf, (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
          pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x)
        ≤ ∑ ω ∈ Cf, (XF + XC + XS) := Finset.sum_le_sum fun ω hω => by
          simp only [one_mul]; exact hinner ω hω
      _ = N * (XF + XC + XS) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the ratio
  have hW0 : 0 ≤ ex (1 / 2) (fun x => s186gW RF ch k (n := n) x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have hr1 : ex (1 / 2) (fun x => s186gW RF ch k (n := n) x ^ 2) /
      ex (1 / 2) (s186gW RF ch k (n := n)) ^ 2 ≤ N * (XF + XC + XS) / Elow ^ 2 :=
    div_le_div₀ (hW0.trans hEW2) hEW2 (by positivity) (pow_le_pow_left₀ hElow0.le hEW 2)
  refine hr1.trans ?_
  have hsplit : N * (XF + XC + XS) / Elow ^ 2 =
      N * XF / Elow ^ 2 + N * XC / Elow ^ 2 + N * XS / Elow ^ 2 := by ring
  rw [hsplit]
  have he0k : e0 ^ (n - t) = e0 ^ (n - t - ks) * e0 ^ ks := by
    rw [← pow_add]; congr 1; omega
  -- close
  have hC : N * XC / Elow ^ 2 = Cb * q ^ (ks * ks) * s186gSigC n ks t i₁ /
      ((N * P0 * ι) * ι * e0 ^ ks) := by
    simp only [XC, hElow, hP0, he0k]
    field_simp
  -- same seed
  have hS : N * XS / Elow ^ 2 =
      s077bNcl (k ch.c.castSucc) (k ch.c.castSucc + k (s186gRi ch)) m₀ / ((N * P0 * ι) * ι) +
      2 ^ (α - s186gAlc ch k) * (1 + δ / e0 ^ 2) ^ n * Cb * SD / (N * e0 ^ (2 * κ) * ι ^ 2) := by
    have p1 : e0 ^ (n - t) = e0 ^ (n - t - κ) * e0 ^ κ := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - t - κ)) = (e0 ^ (n - t - κ)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : e0 ^ (2 * κ) = (e0 ^ κ) ^ 2 := by rw [← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [XS, hElow, hP0]
    rw [p1, p2, p3, p4]
    have : 0 < e0 ^ (n - t - κ) := pow_pos he0 _
    have : 0 < e0 ^ κ := pow_pos he0 _
    field_simp
  -- far
  have hF : N * XF / Elow ^ 2 ≤ s186gFarB n t (m + m) x₀ ι e0 ε θ θ' := by
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) ht2
      exact_mod_cast this
    have hts : ∑ a, k a < n := by
      have : ((∑ a, k a : ℕ) : ℝ) < n := by
        rcases Nat.eq_zero_or_pos (∑ a, k a) with h | h
        · rw [h]; exact_mod_cast hn1
        · have : ((∑ a, k a : ℕ) : ℝ) ≤ ((∑ a, k a : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((∑ a, k a : ℕ) : ℝ) := by exact_mod_cast h
            nlinarith
          linarith
      exact_mod_cast this
    have hP1 := s062_P_le k hθ hts
    have hP2 := s062_P_le k (mul_nonneg hθ (zero_le_one.trans hθ')) hts
    have hcard := s062_card_cfg_ge k hn1 (n := n)
    have hsr : ∑ a, (k a : ℝ) = (t : ℝ) := by rw [ht]; push_cast; rfl
    rw [hsr] at hP1 hP2 hcard
    set PC := ∏ a, (n.choose (k a) : ℝ)
    have hPC0 : 0 ≤ PC := Finset.prod_nonneg fun _ _ => by positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact ht2
    have hPCN : PC ≤ N / (1 - (t : ℝ) ^ 2 / n) := by
      rw [le_div_iff₀ hfrac]; exact hcard
    set Q1 := (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t
    set Q2 := (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
    set D1 := s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0
    set D2 := s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1)
    have hD1 : 0 ≤ D1 := s062Dl_nonneg (m + m) n (by positivity)
    have hD2 : 0 ≤ D2 := div_nonneg (s062Dl_nonneg (m + m) n hε0) (pow_nonneg (by linarith) _)
    have hY : D1 * s062P n k θ + D2 * s062P n k (θ * θ') ≤
        N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2) := by
      have hQ1 : 0 ≤ Q1 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        positivity
      have hQ2 : 0 ≤ Q2 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
        positivity
      calc D1 * s062P n k θ + D2 * s062P n k (θ * θ')
          ≤ D1 * (PC * Q1) + D2 * (PC * Q2) := by gcongr
        _ = PC * (D1 * Q1 + D2 * Q2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPCN (by positivity)
    have hXF : XF ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
        (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2)) :=
      mul_le_mul_of_nonneg_left hY (mul_nonneg (by positivity) (pow_nonneg he0.le _))
    have p1 : e0 ^ (n - t) = e0 ^ (n - 2 * t) * e0 ^ t := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - 2 * t)) = (e0 ^ (n - 2 * t)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : e0⁻¹ ^ (2 * t) = ((e0 ^ t)⁻¹) ^ 2 := by rw [← inv_pow, ← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    calc N * XF / Elow ^ 2 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
          (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2))) / Elow ^ 2 := by gcongr
      _ = s186gFarB n t (m + m) x₀ ι e0 ε θ θ' := by
          simp only [s186gFarB, hElow, hP0, D1, D2, Q1, Q2]
          rw [p1, p2, p3, p4]
          have : 0 < e0 ^ (n - 2 * t) := pow_pos he0 _
          have : 0 < e0 ^ t := pow_pos he0 _
          field_simp
  rw [hC, hS]
  linarith [hF]

end Modal.GenSM
