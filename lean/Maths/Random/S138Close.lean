import Maths.Random.S138Gen

/-!
# S138, part 2: the close pairs, generically, and the cells

The close pairs of Theorem 138 (book: appendix A1), as `S121Close` and `S121Cells` for Theorems
121 and 123, but for configurations of any number `m` of sets with a core of three of them
(`ci : Fin 3 → Fin m`), and for any event `G_ω` with forbidden arrows `A(ω) ⊆ U × U` and the
requirements `rq` of the outside points (`S062Data`).

* `s138_close_sum`: suppose the core of a good configuration determines it (`hdet`), the
  forbidden core arrows `K(ω')` are absent on `G_ω'` (`hK`), a close `ω'` without new core points
  is `ω` on `G_ω ∧ G_ω'` (`hsame`), and **the cost bound** (`hcost`)
  `q^{|K(ω') \ A(ω)|} ≤ ∏_{new z} (βu or βa)`. Then the close pairs contribute at most
  `Pr(G_ω) + q^{|A|} e₀^{n-u-c} · 24 M^E (M (n βa + u βu))`. The proof is that of
  `s121_close_sum`: disjoint events for the same core, the device of Theorem 79
  (`s079_pr_close_le`), and a union bound over the cores (`s138_sum_cores`).
* For `m = 5`: the six classes `ω̂` (the five sets and the rest, `s138hat`), the cells
  `y a i = |ω̂ a ∩ c i|` (`s138y`), the exact count of the arrows that cost (`s138_card_cost`),
  the column sums, and the numbers of new points inside and outside `ω`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The core of a configuration. -/
def s138core (ci : Fin 3 → Fin m) (ω : Fin m → Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  fun i => ω (ci i)

/-- The new points of core set `i` of `c`, compared with `ω (σ i)`. -/
def s138New (ω : Fin m → Finset (Fin n)) (σ : Fin 3 → Fin m) (c : Fin 3 → Finset (Fin n))
    (i : Fin 3) : Finset (Fin n) :=
  c i \ ω (σ i)

/-- The product of the weights of the new points. -/
noncomputable def s138Wt (ω : Fin m → Finset (Fin n)) (σ : Fin 3 → Fin m)
    (c : Fin 3 → Finset (Fin n)) (βa βu : ℝ) : ℝ :=
  ∏ i, ∏ z ∈ s138New ω σ c i, s121wt (s062U ω) βa βu z

lemma s138Wt_nonneg (ω : Fin m → Finset (Fin n)) (σ : Fin 3 → Fin m)
    (c : Fin 3 → Finset (Fin n)) {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) :
    0 ≤ s138Wt ω σ c βa βu :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => s121wt_nonneg ha hu _

/-- **The sum over the cores** with a new point in some core set. -/
theorem s138_sum_cores (ω : Fin m → Finset (Fin n)) (σ : Fin 3 → Fin m) (sc : Fin 3 → ℕ)
    {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) (M : ℕ) (hM : 1 ≤ M) (e : Fin 3 → ℕ)
    (he : ∀ i, (ω (σ i)).card ≤ sc i + e i) (hXM : ∀ i, (ω (σ i)).card ≤ M)
    (hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2) :
    ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (sc i) (univ : Finset (Fin n))).filter
        (fun c => ∃ i, (s138New ω σ c i).Nonempty), s138Wt ω σ c βa βu ≤
      24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu)) := by
  classical
  set W := (n : ℝ) * βa + (s062U ω).card * βu
  refine (s121_sum_exists_le _ (fun i c => (s138New ω σ c i).Nonempty) _
    (fun c => s138Wt_nonneg ω σ c ha hu)).trans ?_
  have hone : ∀ i₀ : Fin 3, ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
      powersetCard (sc i) (univ : Finset (Fin n))).filter
        (fun c => (s138New ω σ c i₀).Nonempty),
      s138Wt ω σ c βa βu ≤ 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
    intro i₀
    have hset : (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (sc i) (univ : Finset (Fin n))).filter
        (fun c => (s138New ω σ c i₀).Nonempty) = Fintype.piFinset (fun i =>
          (powersetCard (sc i) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card)) := by
      ext c
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp only [Finset.mem_filter, s138New]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨h1 i, ?_⟩
        split_ifs with h
        · subst h; exact card_pos.2 h2
        · exact Nat.zero_le _
      · intro h
        refine ⟨fun i => (h i).1, ?_⟩
        have := (h i₀).2
        simp only [ite_true] at this
        exact card_pos.1 this
    rw [hset]
    unfold s138Wt s138New
    rw [← Finset.prod_univ_sum (t := fun i =>
          (powersetCard (sc i) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card))
      (f := fun i S' => ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z)]
    have hfac : ∀ i, ∑ S' ∈ (powersetCard (sc i) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card),
          ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z ≤
        2 * (M : ℝ) ^ e i * ((M : ℝ) * W) ^ (if i = i₀ then 1 else 0) :=
      fun i => s121_sum_one (ω (σ i)) (sc i) (e i) _ M _
        (fun v => s121wt_nonneg ha hu v) (he i) (hXM i) hM
        (s121_sum_wt_le (s062U ω) (ω (σ i)) ha hu) hMW
    calc ∏ i, ∑ S' ∈ (powersetCard (sc i) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card),
          ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z
        ≤ ∏ i : Fin 3, (2 * (M : ℝ) ^ e i * ((M : ℝ) * W) ^ (if i = i₀ then 1 else 0)) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun S' _ =>
            Finset.prod_nonneg fun z _ => s121wt_nonneg ha hu z) fun i _ => hfac i
      _ = 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
          rw [Fin.prod_univ_three, Fin.sum_univ_three]
          fin_cases i₀ <;> simp <;> ring
  calc ∑ i, ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (sc i) (univ : Finset (Fin n))).filter
          (fun c => (s138New ω σ c i).Nonempty), s138Wt ω σ c βa βu
      ≤ ∑ _i : Fin 3, 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = 24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin]; ring

/-- **The close pairs**, generically. -/
theorem s138_close_sum (s : Fin m → ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq)
    (A : (Fin m → Finset (Fin n)) → Finset (Fin n × Fin n))
    (G : (Fin m → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop)
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hAU : A ω ⊆ s062U ω ×ˢ s062U ω) (hGA : ∀ x, G ω x → ∀ i ∈ A ω, x i = false)
    (hGE : ∀ x, G ω x → ∀ v ∉ s062U ω, s062E rq ω v x)
    (ci : Fin 3 → Fin m) (Pc : Fin 3 → Fin 3 × Fin 3) (σ : Fin 3 → Fin m)
    (cl : (Fin m → Finset (Fin n)) → Prop) [DecidablePred cl]
    (hK : ∀ ω' ∈ s062Cfg n s, ∀ x, G ω' x → ∀ i ∈ s120Forb Pc (s138core ci ω'), x i = false)
    (hdet : ∀ ω' ∈ s062Cfg n s, ∀ ω'' ∈ s062Cfg n s, ∀ x, G ω' x → G ω'' x →
      s138core ci ω' = s138core ci ω'' → ω' = ω'')
    (hsame : ∀ ω' ∈ s062Cfg n s, cl ω' → (∀ i, s138New ω σ (s138core ci ω') i = ∅) →
      ∀ x, G ω x → G ω' x → ω' = ω)
    {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu)
    (hcost : ∀ ω' ∈ s062Cfg n s, cl ω' → (∃ i, (s138New ω σ (s138core ci ω') i).Nonempty) →
      (1 - p) ^ (s120Forb Pc (s138core ci ω') \ A ω).card ≤
        s138Wt ω σ (s138core ci ω') βa βu)
    (M : ℕ) (hM : 1 ≤ M) (e : Fin 3 → ℕ)
    (he : ∀ i, (ω (σ i)).card ≤ s (ci i) + e i) (hXM : ∀ i, (ω (σ i)).card ≤ M)
    (hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2) :
    ∑ ω' ∈ (s062Cfg n s).filter cl, pr p (fun x => G ω x ∧ G ω' x) ≤
      pr p (G ω) + (1 - p) ^ (A ω).card *
        s062e0 (1 - p) s rq ^ (n - (∑ a, s a + ∑ i : Fin 3, s (ci i))) *
        (24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu))) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q s rq with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg hq0 hq1 _ _
  have he01 : e0 ≤ 1 := s062e0_le_one hq0 hq1 _ _
  set C := (s062Cfg n s).filter cl
  set Nw : (Fin m → Finset (Fin n)) → Prop :=
    fun ω' => ∃ i, (s138New ω σ (s138core ci ω') i).Nonempty
  set f := fun ω' => pr p (fun x => G ω x ∧ G ω' x)
  rw [← Finset.sum_filter_add_sum_filter_not C Nw]
  have h0 : ∑ ω' ∈ C.filter (fun ω' => ¬ Nw ω'), f ω' ≤ pr p (G ω) := by
    have hle : ∀ ω' ∈ C.filter (fun ω' => ¬ Nw ω'),
        f ω' ≤ if ω' = ω then pr p (G ω) else 0 := by
      intro ω' hω'
      simp only [C, Nw, mem_filter, not_exists, not_nonempty_iff_eq_empty] at hω'
      split_ifs with h
      · exact pr_mono hp hp1 fun x hx => hx.1
      · refine le_of_eq (s121_pr_false _ fun x hx => h ?_)
        exact hsame ω' hω'.1.1 hω'.1.2 hω'.2 x hx.1 hx.2
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact pr_nonneg hp hp1 _
  set C1 := C.filter Nw
  set T3 := Fintype.piFinset fun i : Fin 3 =>
    powersetCard (s (ci i)) (univ : Finset (Fin n))
  have hcore_mem : ∀ ω' ∈ s062Cfg n s, s138core ci ω' ∈ T3 := fun ω' hω' => by
    rw [Fintype.mem_piFinset]; intro i
    exact mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hω').1 _⟩
  set Z := (1 - p) ^ (A ω).card * e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s (ci i)))
  have hZ0 : 0 ≤ Z := by positivity
  have hfib : ∀ c ∈ C1.image (s138core ci), ∑ ω' ∈ C1.filter (fun ω' => s138core ci ω' = c),
      f ω' ≤ Z * s138Wt ω σ c βa βu := by
    intro c hc
    obtain ⟨ω₁, hω₁, rfl⟩ := mem_image.1 hc
    have hω₁' : ω₁ ∈ s062Cfg n s ∧ cl ω₁ ∧ Nw ω₁ := by
      simp only [C1, C, mem_filter] at hω₁; exact ⟨hω₁.1.1, hω₁.1.2, hω₁.2⟩
    set K := s120Forb Pc (s138core ci ω₁)
    have h1 := s121_sum_pr_le hp hp1 (C1.filter (fun ω' => s138core ci ω' = s138core ci ω₁))
      (G ω) (fun x => ∀ i ∈ K, x i = false) (fun ω' => G ω')
      (fun x a ha b hb hxa hxb => by
        simp only [C1, C, mem_filter] at ha hb
        exact hdet a ha.1.1.1 b hb.1.1.1 x hxa hxb (ha.2.trans hb.2.symm))
      (fun x a ha hxa => by
        simp only [C1, C, mem_filter] at ha
        have := hK a ha.1.1.1 x hxa
        rw [ha.2] at this
        exact this)
    refine h1.trans ?_
    set S' := univ.biUnion (s138core ci ω₁)
    have hKS : K ⊆ S' ×ˢ S' := by
      rintro ⟨u, v⟩ h
      simp only [K, s120Forb, mem_biUnion, mem_univ, true_and, mem_product] at h
      obtain ⟨e', hu', hv'⟩ := h
      simp only [S', mem_product, mem_biUnion, mem_univ, true_and]
      exact ⟨⟨_, hu'⟩, ⟨_, hv'⟩⟩
    have h2 := s079_pr_close_le hp hp1 hω hrq hAU (G := G ω) (hGA) (hGE) S' K hKS
    refine h2.trans ?_
    have hAK : (A ω ∪ K).card = (A ω).card + (K \ A ω).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    have hS'c : S'.card ≤ ∑ i : Fin 3, s (ci i) := by
      refine (card_biUnion_le).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      exact (s062_mem_cfg.1 hω₁'.1).1 _
    have hexp : n - (∑ a, s a + ∑ i : Fin 3, s (ci i)) ≤
        (univ \ (s062U ω ∪ S')).card := by
      have h3 : (s062U ω ∪ S').card ≤ ∑ a, s a + ∑ i : Fin 3, s (ci i) := by
        refine (card_union_le _ _).trans ?_
        rw [s062_card_U hω]; omega
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have he' : e0 ^ (univ \ (s062U ω ∪ S')).card ≤
        e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s (ci i))) :=
      pow_le_pow_of_le_one he00 he01 hexp
    have hc := hcost ω₁ hω₁'.1 hω₁'.2.1 hω₁'.2.2
    rw [hAK, pow_add]
    calc (1 - p) ^ (A ω).card * (1 - p) ^ (K \ A ω).card *
          s062e0 (1 - p) s rq ^ (univ \ (s062U ω ∪ S')).card
        ≤ (1 - p) ^ (A ω).card * s138Wt ω σ (s138core ci ω₁) βa βu *
          e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s (ci i))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) he'
            (by positivity) (by
              have := s138Wt_nonneg ω σ (s138core ci ω₁) ha hu; positivity)
      _ = Z * s138Wt ω σ (s138core ci ω₁) βa βu := by ring
  have h1 : ∑ ω' ∈ C1, f ω' ≤ Z * ∑ c ∈ C1.image (s138core ci), s138Wt ω σ c βa βu := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun ω' h => mem_image_of_mem (s138core ci) h),
      Finset.mul_sum]
    exact Finset.sum_le_sum hfib
  have hsub : C1.image (s138core ci) ⊆ T3.filter
      (fun c => ∃ i, (s138New ω σ c i).Nonempty) := by
    intro c hc
    obtain ⟨ω₁, hω₁, rfl⟩ := mem_image.1 hc
    simp only [C1, C, mem_filter] at hω₁
    exact mem_filter.2 ⟨hcore_mem ω₁ hω₁.1.1, hω₁.2⟩
  have h2 : ∑ c ∈ C1.image (s138core ci), s138Wt ω σ c βa βu ≤
      24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
      s138Wt_nonneg ω σ c ha hu).trans
      (s138_sum_cores ω σ (fun i => s (ci i)) ha hu M hM e he hXM hMW)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hZ0)
  change ∑ ω' ∈ C.filter Nw, f ω' + ∑ ω' ∈ C.filter (fun ω' => ¬ Nw ω'), f ω' ≤ _
  linarith

/-! ## Cells, for five sets -/

/-- The five sets and the rest. -/
def s138hat (ω : Fin 5 → Finset (Fin n)) (a : Fin 6) : Finset (Fin n) :=
  if h : a.val < 5 then ω ⟨a.val, h⟩ else univ \ s062U ω

/-- The cells. -/
def s138y (ω : Fin 5 → Finset (Fin n)) (c : Fin 3 → Finset (Fin n)) (a : Fin 6) (i : Fin 3) :
    ℕ :=
  (s138hat ω a ∩ c i).card

lemma s138_hat_cs (ω : Fin 5 → Finset (Fin n)) (j : Fin 5) : s138hat ω j.castSucc = ω j := by
  simp [s138hat, j.isLt]

lemma s138_hat_last (ω : Fin 5 → Finset (Fin n)) : s138hat ω 5 = univ \ s062U ω := by
  simp [s138hat]

lemma s138_hat_cover (ω : Fin 5 → Finset (Fin n)) (u : Fin n) : ∃ a, u ∈ s138hat ω a := by
  by_cases hu : u ∈ s062U ω
  · obtain ⟨j, hj⟩ := s062_mem_U.1 hu
    exact ⟨j.castSucc, by rw [s138_hat_cs]; exact hj⟩
  · exact ⟨5, by rw [s138_hat_last]; simp [hu]⟩

lemma s138_hat_disj {ω : Fin 5 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (a b : Fin 6) (hab : a ≠ b) : Disjoint (s138hat ω a) (s138hat ω b) := by
  unfold s138hat
  split_ifs with ha hb hb
  · exact hω _ _ fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_sdiff.1 hu').2 (s062_mem_U.2 ⟨_, hu⟩)
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_sdiff.1 hu).2 (s062_mem_U.2 ⟨_, hu'⟩)
  · exact absurd (Fin.ext (by omega)) hab

lemma s138_hat_unique {ω : Fin 5 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    {u : Fin n} {a b : Fin 6} (ha : u ∈ s138hat ω a) (hb : u ∈ s138hat ω b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 (s138_hat_disj hω a b h) ha hb

/-- **The arrows of `K` not forbidden for `ω`, counted by cells.** -/
theorem s138_card_cost (P : Fin 5 → Fin 5 × Fin 5) (Pc : Fin 3 → Fin 3 × Fin 3)
    (hPc : Function.Injective Pc) {ω : Fin 5 → Finset (Fin n)}
    (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j)) {c : Fin 3 → Finset (Fin n)}
    (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) (tab : Fin 6 → Fin 6 → Bool)
    (htab : ∀ a b, tab a b = true ↔ ¬ ∃ e, (P e).1.castSucc = a ∧ (P e).2.castSucc = b) :
    ((s120Forb Pc c \ s120Forb P ω).card : ℝ) =
      ∑ e, ∑ a, ∑ b, if tab a b then
        (s138y ω c a (Pc e).1 : ℝ) * s138y ω c b (Pc e).2 else 0 := by
  classical
  set I := (univ : Finset (Fin 3 × Fin 6 × Fin 6)).filter (fun t => tab t.2.1 t.2.2 = true)
  set F : Fin 3 × Fin 6 × Fin 6 → Finset (Fin n × Fin n) := fun t =>
    (s138hat ω t.2.1 ∩ c (Pc t.1).1) ×ˢ (s138hat ω t.2.2 ∩ c (Pc t.1).2)
  have heq : s120Forb Pc c \ s120Forb P ω = I.biUnion F := by
    ext ⟨u, v⟩
    simp only [mem_sdiff, s120Forb, mem_biUnion, mem_univ, true_and, mem_product, I, F,
      mem_filter, mem_inter, Prod.exists]
    constructor
    · rintro ⟨⟨e, hu, hv⟩, hA⟩
      obtain ⟨a, ha⟩ := s138_hat_cover ω u
      obtain ⟨b, hb⟩ := s138_hat_cover ω v
      refine ⟨e, a, b, (htab a b).2 ?_, ⟨ha, hu⟩, ⟨hb, hv⟩⟩
      rintro ⟨e', rfl, rfl⟩
      rw [s138_hat_cs] at ha hb
      exact hA ⟨e', ha, hb⟩
    · rintro ⟨e, a, b, ht, ⟨ha, hu⟩, ⟨hb, hv⟩⟩
      refine ⟨⟨e, hu, hv⟩, ?_⟩
      rintro ⟨e', hu', hv'⟩
      rw [← s138_hat_cs ω] at hu' hv'
      exact (htab a b).1 ht ⟨e', s138_hat_unique hω hu' ha, s138_hat_unique hω hv' hb⟩
  have hdisj : (I : Set (Fin 3 × Fin 6 × Fin 6)).PairwiseDisjoint F := by
    rintro ⟨e, a, b⟩ - ⟨e', a', b'⟩ - hne
    simp only [Function.onFun, F]
    rw [disjoint_product]
    by_cases h1 : e = e'
    · subst h1
      by_cases h2 : a = a'
      · subst h2
        have h3 : b ≠ b' := fun h => hne (by rw [h])
        exact Or.inr ((s138_hat_disj hω b b' h3).mono inter_subset_left inter_subset_left)
      · exact Or.inl ((s138_hat_disj hω a a' h2).mono inter_subset_left inter_subset_left)
    · have h3 : Pc e ≠ Pc e' := fun h => h1 (hPc h)
      by_cases h4 : (Pc e).1 = (Pc e').1
      · have h5 : (Pc e).2 ≠ (Pc e').2 := fun h => h3 (Prod.ext h4 h)
        exact Or.inr ((hc _ _ h5).mono inter_subset_right inter_subset_right)
      · exact Or.inl ((hc _ _ h4).mono inter_subset_right inter_subset_right)
  rw [heq, card_biUnion hdisj]
  push_cast
  simp only [F, card_product, Nat.cast_mul, I, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- A column of cells sums to `|c i|`. -/
theorem s138_col_sum {ω : Fin 5 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    ∑ a, (s138y ω c a i : ℝ) = (c i).card := by
  have hd : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun a => s138hat ω a ∩ c i) := fun a _ b _ hab =>
    (s138_hat_disj hω a b hab).mono inter_subset_left inter_subset_left
  have h := card_biUnion hd
  have heq : univ.biUnion (fun a => s138hat ω a ∩ c i) = c i := by
    ext u
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨a, -, hu⟩; exact hu
    · intro hu
      obtain ⟨a, ha⟩ := s138_hat_cover ω u
      exact ⟨a, ha, hu⟩
  rw [heq] at h
  rw [h]; push_cast; rfl

/-- The new points of `c i` outside `ω`. -/
theorem s138_new_out (ω : Fin 5 → Finset (Fin n)) (σ : Fin 3 → Fin 5)
    (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    ((s138New ω σ c i).filter (fun z => z ∉ s062U ω)).card = s138y ω c 5 i := by
  unfold s138y s138New
  rw [s138_hat_last]
  congr 1
  ext u
  simp only [mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨⟨h1, fun h => h2 (s062_mem_U.2 ⟨_, h⟩)⟩, h2⟩

/-- The new points of `c i` in `ω`. -/
theorem s138_new_in {ω : Fin 5 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (σ : Fin 3 → Fin 5) (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    (((s138New ω σ c i).filter (fun z => z ∈ s062U ω)).card : ℝ) =
      ∑ a : Fin 5, if a = σ i then 0 else (s138y ω c a.castSucc i : ℝ) := by
  have hd : (((univ : Finset (Fin 5)).filter (fun a => a ≠ σ i)) : Set (Fin 5)).PairwiseDisjoint
      (fun a => ω a ∩ c i) := fun a _ b _ hab =>
    (hω a b hab).mono inter_subset_left inter_subset_left
  have h := card_biUnion hd
  have heq : ((univ : Finset (Fin 5)).filter (fun a => a ≠ σ i)).biUnion
      (fun a => ω a ∩ c i) = (s138New ω σ c i).filter (fun z => z ∈ s062U ω) := by
    ext u
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_inter, s138New, mem_sdiff]
    constructor
    · rintro ⟨a, ha, hu, hc⟩
      refine ⟨⟨hc, fun h => ?_⟩, s062_mem_U.2 ⟨a, hu⟩⟩
      exact Finset.disjoint_left.1 (hω a (σ i) ha) hu h
    · rintro ⟨⟨hc, hn⟩, hU⟩
      obtain ⟨a, ha⟩ := s062_mem_U.1 hU
      exact ⟨a, fun h => hn (h ▸ ha), ha, hc⟩
  rw [← heq, h]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold s138y
  rw [s138_hat_cs]
  split_ifs <;> simp_all

/-- The product of the weights. -/
theorem s138_Wt_eq (ω : Fin 5 → Finset (Fin n)) (σ : Fin 3 → Fin 5)
    (c : Fin 3 → Finset (Fin n)) (βa βu : ℝ) :
    s138Wt ω σ c βa βu = ∏ i, (βu ^ ((s138New ω σ c i).filter (fun z => z ∈ s062U ω)).card *
      βa ^ s138y ω c 5 i) := by
  unfold s138Wt s121wt
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, s138_new_out]

/-- **From the cell inequality to the cost bound** (`hcost` of `s138_close_sum`, `p = 1/2`): if
`αa · #(new outside) + αu · #(new inside) ≤ #(arrows that cost)` as a real inequality in the
cells, then `2^{-|K \ A|} ≤ ∏ (2^{-αu} or 2^{-αa})`. -/
theorem s138_cost_of_ineq (P : Fin 5 → Fin 5 × Fin 5) (Pc : Fin 3 → Fin 3 × Fin 3)
    (hPc : Function.Injective Pc) {ω : Fin 5 → Finset (Fin n)}
    (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j)) {c : Fin 3 → Finset (Fin n)}
    (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) (tab : Fin 6 → Fin 6 → Bool)
    (htab : ∀ a b, tab a b = true ↔ ¬ ∃ e, (P e).1.castSucc = a ∧ (P e).2.castSucc = b)
    (σ : Fin 3 → Fin 5) (aa au : ℝ)
    (hineq : aa * ∑ i, (s138y ω c 5 i : ℝ) +
      au * ∑ i, ∑ a : Fin 5, (if a = σ i then 0 else (s138y ω c a.castSucc i : ℝ)) ≤
      ∑ e, ∑ a, ∑ b, (if tab a b then
        (s138y ω c a (Pc e).1 : ℝ) * s138y ω c b (Pc e).2 else 0)) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb Pc c \ s120Forb P ω).card ≤
      s138Wt ω σ c ((1 / 2 : ℝ) ^ aa) ((1 / 2 : ℝ) ^ au) := by
  have hcard := s138_card_cost P Pc hPc hω hc tab htab
  have hin : ∀ i, ∑ a : Fin 5, (if a = σ i then 0 else (s138y ω c a.castSucc i : ℝ)) =
      (((s138New ω σ c i).filter (fun z => z ∈ s062U ω)).card : ℝ) :=
    fun i => (s138_new_in hω σ c i).symm
  simp_rw [hin] at hineq
  rw [← hcard] at hineq
  set A : Fin 3 → ℕ := fun i => s138y ω c 5 i
  set B : Fin 3 → ℕ := fun i => ((s138New ω σ c i).filter (fun z => z ∈ s062U ω)).card
  rw [s138_Wt_eq]
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hprod : ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i) =
      (1 / 2 : ℝ) ^ (aa * ∑ i, (A i : ℝ) + au * ∑ i, (B i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.rpow_sum_of_pos h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_add h2, ← Real.rpow_mul_natCast h2.le, ← Real.rpow_mul_natCast h2.le]
    ring
  change (1 - 1 / 2 : ℝ) ^ _ ≤ ∏ i, (((1 / 2 : ℝ) ^ au) ^ B i * ((1 / 2 : ℝ) ^ aa) ^ A i)
  rw [hprod, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge h2 (by norm_num) hineq

end Modal.Random
