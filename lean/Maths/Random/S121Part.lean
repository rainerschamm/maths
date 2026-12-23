import Maths.Random.S121Det

/-!
# S121, part 6: the partition of Theorem 121

Frame 25017853 (six points; the central `x = none` and `w, t, r, q', s = y₁, …, y₅`) has exactly
the absent arrows `w → t`, `t → s`, `r → s`, `q' → r`, `s → q'`. With a good configuration
`(R, Q, S, T)` of `s120P`, the clusters are `R, Q, S, T`, the set `V` of the points outside the
configuration without an arrow into `T`, and the rest (the central point).

The two properties of `V` and of the rest are asked of every set `T` of size `t`, so that they do
not depend on `ω` (`s121Ev`): for every `T` of size `t`, every set `B` of size `b` and every point
`u`, `u` sends an arrow to a point outside `B` without an arrow into `T`, and to a point outside
`B` with an arrow into `T`.

* `s121_pr_not_ev`: `Pr(¬Ev) ≤ n C(n,t) C(n,b) ((1 - 2^{-t-1})^{n-b-1} + (3/4)^{n-b-1})`.
* `s121_map`: on `G_ω ∧ Ev` (and `|⋃ω| ≤ b ≤ n`) the graph maps onto frame 25017853.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The event of the outside clusters. -/
def s121Ev (t b : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ T ∈ powersetCard t (univ : Finset (Fin n)), ∀ B ∈ powersetCard b (univ : Finset (Fin n)),
    ∀ u, (∃ v ∉ B, x (u, v) = true ∧ ∀ w ∈ T, x (v, w) = false) ∧
      (∃ v ∉ B, x (u, v) = true ∧ ∃ w ∈ T, x (v, w) = true)

/-! ## The probability of `Ev` -/

/-- One point `u`: the probability that no `v ∈ W` has `x(u,v)` and the property `R` of its
row on `T`. -/
lemma s121_pr_row {u : Fin n} {W T : Finset (Fin n)} (hu : u ∉ W)
    (R : (Fin n → Bool) → Prop) (hR : ∀ f g : Fin n → Bool, (∀ w ∈ T, f w = g w) → (R f ↔ R g))
    {c : ℝ} (hc : ∀ v ∈ W, c ≤ pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      x (u, v) = true ∧ R (fun w => x (v, w)))) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ∀ v ∈ W, ¬ (x (u, v) = true ∧ R (fun w => x (v, w)))) ≤ (1 - c) ^ W.card := by
  classical
  rw [pr_forall_finset W _ (fun v => (↑({(u, v)} ∪ {v} ×ˢ T) : Set (Fin n × Fin n)))]
  · rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg (by norm_num) (by norm_num) _)
      fun v hv => ?_
    have h := pr_add_not (p := (1 / 2 : ℝ))
      (fun x : Fin n × Fin n → Bool => x (u, v) = true ∧ R (fun w => x (v, w)))
    linarith [hc v hv]
  · intro v _ x y hxy
    have h1 : x (u, v) = y (u, v) := hxy _ (by simp)
    have h2 : R (fun w => x (v, w)) ↔ R (fun w => y (v, w)) :=
      hR _ _ fun w hw => hxy _ (by simp [hw])
    exact not_congr (and_congr (by rw [h1]) h2)
  · intro v hv v' hv' hne
    rw [Finset.disjoint_coe]
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    simp only [mem_union, mem_singleton, mem_product] at hi hi'
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    have huv' : u ≠ v' := fun h => hu (h ▸ hv')
    rcases i with ⟨a, b⟩
    simp only [Prod.mk.injEq] at hi hi'
    rcases hi with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> rcases hi' with ⟨h1', h2'⟩ | ⟨h1', -⟩
    · exact hne (h2.symm.trans h2')
    · exact huv' (h1.symm.trans h1')
    · exact huv (h1'.symm.trans h1)
    · exact hne (h1.symm.trans h1')

/-- The probability of an arrow `u → v` and no arrow from `v` into `T` (`u ≠ v`). -/
lemma s121_pr_miss {u v : Fin n} (huv : u ≠ v) (T : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => x (u, v) = true ∧ (fun f => ∀ w ∈ T, f w = false)
      (fun w => x (v, w))) = 1 / 2 * (1 - 1 / 2) ^ T.card := by
  classical
  have h := pr_and (p := (1 / 2 : ℝ)) (A := fun x : Fin n × Fin n → Bool => ∀ i ∈
      ({(u, v)} : Finset (Fin n × Fin n)), x i = true)
    (B := fun x => ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ T, x i = false)
    (K := ↑({(u, v)} : Finset (Fin n × Fin n))) (K' := ↑(({v} : Finset (Fin n)) ×ˢ T))
    (fun x y hxy => by simp only [mem_coe] at hxy; exact ⟨fun h i hi => (hxy i hi) ▸ h i hi,
      fun h i hi => (hxy i hi).symm ▸ h i hi⟩)
    (fun x y hxy => by simp only [mem_coe] at hxy; exact ⟨fun h i hi => (hxy i hi) ▸ h i hi,
      fun h i hi => (hxy i hi).symm ▸ h i hi⟩)
    (by
      rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
      simp only [mem_product, mem_singleton, not_and]
      exact fun h _ => huv h)
  rw [pr_allTrue, pr_allFalse, card_singleton, card_product, card_singleton, one_mul,
    pow_one] at h
  rw [← h]
  refine pr_congr fun x => ?_
  simp

/-- The probability of an arrow `u → v` and an arrow from `v` into `T` (`u ≠ v`). -/
lemma s121_pr_hit {u v : Fin n} (huv : u ≠ v) (T : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => x (u, v) = true ∧ (fun f => ∃ w ∈ T, f w = true)
      (fun w => x (v, w))) = 1 / 2 * (1 - (1 - 1 / 2) ^ T.card) := by
  classical
  have h := pr_and (p := (1 / 2 : ℝ)) (A := fun x : Fin n × Fin n → Bool => ∀ i ∈
      ({(u, v)} : Finset (Fin n × Fin n)), x i = true)
    (B := fun x => ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ T, x i = true)
    (K := ↑({(u, v)} : Finset (Fin n × Fin n))) (K' := ↑(({v} : Finset (Fin n)) ×ˢ T))
    (fun x y hxy => by simp only [mem_coe] at hxy; exact ⟨fun h i hi => (hxy i hi) ▸ h i hi,
      fun h i hi => (hxy i hi).symm ▸ h i hi⟩)
    (fun x y hxy => by
      simp only [mem_coe] at hxy
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, (hxy i hi) ▸ h⟩,
        fun ⟨i, hi, h⟩ => ⟨i, hi, (hxy i hi).symm ▸ h⟩⟩)
    (by
      rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
      simp only [mem_product, mem_singleton, not_and]
      exact fun h _ => huv h)
  rw [pr_allTrue, pr_someTrue, card_singleton, card_product, card_singleton, one_mul,
    pow_one] at h
  rw [← h]
  refine pr_congr fun x => ?_
  simp

/-- **The probability of `¬Ev`.** -/
theorem s121_pr_not_ev (t b : ℕ) (ht : 1 ≤ t) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s121Ev t b x) ≤
      n * n.choose t * n.choose b * ((1 - 1 / 2 * (1 / 2 : ℝ) ^ t) ^ (n - b - 1) +
        (3 / 4 : ℝ) ^ (n - b - 1)) := by
  classical
  set I := (univ : Finset (Fin n)) ×ˢ (powersetCard t (univ : Finset (Fin n)) ×ˢ
    powersetCard b (univ : Finset (Fin n)))
  set W : Fin n → Finset (Fin n) → Finset (Fin n) := fun u B => univ \ (insert u B)
  have hW : ∀ u B, u ∉ W u B := fun u B => by simp [W]
  have hWc : ∀ u (B : Finset (Fin n)), B.card = b → n - b - 1 ≤ (W u B).card := fun u B hB => by
    have := card_insert_le u B
    simp only [W, card_univ_sdiff]
    simp only [Fintype.card_fin]; omega
  set E1 : Fin n × Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop :=
    fun i x => ∀ v ∈ W i.1 i.2.2, ¬ (x (i.1, v) = true ∧
      (fun f : Fin n → Bool => ∀ w ∈ i.2.1, f w = false) (fun w => x (v, w)))
  set E2 : Fin n × Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop :=
    fun i x => ∀ v ∈ W i.1 i.2.2, ¬ (x (i.1, v) = true ∧
      (fun f : Fin n → Bool => ∃ w ∈ i.2.1, f w = true) (fun w => x (v, w)))
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s121Ev t b x → ∃ i ∈ I, E1 i x ∨ E2 i x := by
    intro x hx
    simp only [s121Ev, not_forall] at hx
    obtain ⟨T, hT, B, hB, u, hu⟩ := hx
    refine ⟨(u, T, B), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hT, hB⟩⟩, ?_⟩
    rcases not_and_or.1 hu with h | h
    · refine Or.inl fun v hv hE => h ⟨v, fun hvB => ?_, hE⟩
      simp [W] at hv; exact hv.2 hvB
    · refine Or.inr fun v hv hE => h ⟨v, fun hvB => ?_, hE⟩
      simp [W] at hv; exact hv.2 hvB
  have hb1 : ∀ i ∈ I, pr (1 / 2) (E1 i) ≤ (1 - 1 / 2 * (1 / 2 : ℝ) ^ t) ^ (n - b - 1) := by
    intro i hi
    have hT := (mem_product.1 (mem_product.1 hi).2).1
    have hB := (mem_product.1 (mem_product.1 hi).2).2
    have hTc := (mem_powersetCard.1 hT).2
    have hBc := (mem_powersetCard.1 hB).2
    refine (s121_pr_row (hW i.1 i.2.2) (fun f => ∀ w ∈ i.2.1, f w = false)
      (fun f g hfg => ⟨fun h w hw => (hfg w hw) ▸ h w hw, fun h w hw => (hfg w hw).symm ▸ h w hw⟩)
      (c := 1 / 2 * (1 / 2 : ℝ) ^ t) fun v hv => ?_).trans ?_
    · rw [s121_pr_miss (fun h : i.1 = v => hW i.1 i.2.2 (h.symm ▸ hv : i.1 ∈ W i.1 i.2.2)), hTc]
      norm_num
    · have h1 : 1 / 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 2 := by
        have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h0 : 0 ≤ 1 / 2 * (1 / 2 : ℝ) ^ t := by positivity
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (hWc i.1 _ hBc)
  have hb2 : ∀ i ∈ I, pr (1 / 2) (E2 i) ≤ (3 / 4 : ℝ) ^ (n - b - 1) := by
    intro i hi
    have hT := (mem_product.1 (mem_product.1 hi).2).1
    have hB := (mem_product.1 (mem_product.1 hi).2).2
    have hTc := (mem_powersetCard.1 hT).2
    have hBc := (mem_powersetCard.1 hB).2
    refine (s121_pr_row (hW i.1 i.2.2) (fun f => ∃ w ∈ i.2.1, f w = true)
      (fun f g hfg => ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, (hfg w hw) ▸ h⟩, fun ⟨w, hw, h⟩ =>
        ⟨w, hw, (hfg w hw).symm ▸ h⟩⟩) (c := 1 / 4) fun v hv => ?_).trans ?_
    · rw [s121_pr_hit (fun h : i.1 = v => hW i.1 i.2.2 (h.symm ▸ hv : i.1 ∈ W i.1 i.2.2)), hTc]
      have : (1 - 1 / 2 : ℝ) ^ t ≤ 1 / 2 := by
        calc (1 - 1 / 2 : ℝ) ^ t ≤ (1 - 1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
          _ = 1 / 2 := by norm_num
      linarith
    · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hWc i.1 _ hBc)).trans_eq'
        (by norm_num)
  calc pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s121Ev t b x)
      ≤ pr (1 / 2) (fun x => ∃ i ∈ I, E1 i x ∨ E2 i x) := pr_mono (by norm_num) (by norm_num) hsub
    _ ≤ ∑ i ∈ I, pr (1 / 2) (fun x => E1 i x ∨ E2 i x) := pr_exists_le (by norm_num)
        (by norm_num) _ _
    _ ≤ ∑ _i ∈ I, ((1 - 1 / 2 * (1 / 2 : ℝ) ^ t) ^ (n - b - 1) + (3 / 4 : ℝ) ^ (n - b - 1)) :=
        Finset.sum_le_sum fun i hi => (pr_or_le (by norm_num) (by norm_num) _ _).trans
          (add_le_add (hb1 i hi) (hb2 i hi))
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp only [I, card_product, card_univ, Fintype.card_fin, card_powersetCard]
        push_cast; ring

/-! ## The partition -/

/-- The absent arrows of frame 25017853. -/
lemma s121_frame : ∀ a b : Option (Fin 5), ¬ s017codeFrame 5 25017853 a b ↔
    (a = some 0 ∧ b = some 1) ∨ (a = some 1 ∧ b = some 4) ∨ (a = some 2 ∧ b = some 4) ∨
      (a = some 3 ∧ b = some 2) ∨ (a = some 4 ∧ b = some 3) := by decide

/-- The sets `N_j` of `s120P`. -/
lemma s121_N0 {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s121N s120P ω (0 : Fin 3).castSucc ↔ u ∈ ω 1 := by
  rw [s121_mem_N]
  constructor
  · rintro ⟨e, he, h⟩; fin_cases e <;> simp_all [s120P]
  · intro h; exact ⟨0, rfl, h⟩

lemma s121_N1 {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s121N s120P ω (1 : Fin 3).castSucc ↔ u ∈ ω 2 := by
  rw [s121_mem_N]
  constructor
  · rintro ⟨e, he, h⟩; fin_cases e <;> simp_all [s120P]
  · intro h; exact ⟨1, rfl, h⟩

lemma s121_N2 {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s121N s120P ω (2 : Fin 3).castSucc ↔ u ∈ ω 0 ∨ u ∈ ω 3 := by
  rw [s121_mem_N]
  constructor
  · rintro ⟨e, he, h⟩; fin_cases e <;> simp_all [s120P]
  · rintro (h | h)
    · exact ⟨2, rfl, h⟩
    · exact ⟨3, rfl, h⟩

/-- The clusters `V, T, R, Q, S` (the points `y₁, …, y₅`). -/
def s121X (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Fin 5 → Finset (Fin n) :=
  ![univ.filter (fun u => u ∉ s062U ω ∧ ∀ w ∈ ω 3, x (u, w) = false), ω 3, ω 0, ω 1, ω 2]

/-- **A good configuration and `Ev` give a partition.** -/
theorem s121_map {r t b : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s121s r t))
    (hr : 2 ≤ r) (ht : 1 ≤ t) (hb : (s062U ω).card ≤ b) (hbn : b ≤ n)
    {x : Fin n × Fin n → Bool} (hG : s121Good s120P ω x) (hE : s121Ev t b x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 25017853) := by
  classical
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s121s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u => s062_mem_U4
  set X := s121X ω x with hXdef
  have mX0 : ∀ u, u ∈ X 0 ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, x (u, w) = false := fun u => by
    simp [X, s121X]
  have mX1 : X 1 = ω 3 := rfl
  have mX2 : X 2 = ω 0 := rfl
  have mX3 : X 3 = ω 1 := rfl
  have mX4 : X 4 = ω 2 := rfl
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV : ∀ k : Fin 4, Disjoint (X 0) (ω k) := fun k => Finset.disjoint_left.2
      fun u hu hk => ((mX0 u).1 hu).1 (s062_mem_U.2 ⟨k, hk⟩)
    have hd := (s062_mem_cfg.1 hω).2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first
        | exact hV _ | exact (hV _).symm | exact hd _ _ (by decide)
  -- a superset of `U` of size `b`, and `T`
  obtain ⟨B, hUB, hB⟩ := Finset.exists_superset_card_eq hb (by simpa using hbn)
  have hT : ω 3 ∈ powersetCard t (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, c3⟩
  have hBm : B ∈ powersetCard b (univ : Finset (Fin n)) := mem_powersetCard.2 ⟨subset_univ _, hB⟩
  have hR : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0]; omega)
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨⟨v, hvB, -, hv⟩, -⟩ := hE _ hT _ hBm hR.choose
      exact ⟨v, (mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩⟩
    · exact Finset.card_pos.1 (by change 0 < (ω 3).card; rw [c3]; omega)
    · exact hR
    · exact Finset.card_pos.1 (by change 0 < (ω 1).card; rw [c1]; omega)
    · exact Finset.card_pos.1 (by change 0 < (ω 2).card; rw [c2]; omega)
  have hA : ∃ v, ∀ i, v ∉ X i := by
    obtain ⟨-, ⟨v, hvB, -, w, hw, hx⟩⟩ := hE _ hT _ hBm hR.choose
    have hvU : v ∉ s062U ω := fun h => hvB (hUB h)
    refine ⟨v, fun i hi => ?_⟩
    fin_cases i
    · rw [((mX0 v).1 hi).2 w hw] at hx; exact Bool.false_ne_true hx
    · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
    · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have en : ∀ v, s059toF X v = none ↔ ∀ i, v ∉ X i := s059toF_eq_none hX
  refine s059_mapsOnto_toF _ x X hX hne hA ?_ ?_
  · intro u v h
    rcases (s121_frame _ _).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [e] at h1 h2
    · exact ((mX0 u).1 h1).2 v h2
    · exact s121_forb hG (s121_mem_forb.2 ⟨3, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨2, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨0, h1, h2⟩)
    · exact s121_forb hG (s121_mem_forb.2 ⟨1, h1, h2⟩)
  · intro u z hz
    have hn : ∀ j i : Fin 5, ¬ s017codeFrame 5 25017853 (some j) (some i) →
        z = some i → u ∉ X j := fun j i hji hzi hu => by
      rw [(e u j).2 hu, hzi] at hz; exact hji hz
    rcases z with _ | i
    · obtain ⟨-, ⟨v, hvB, hxuv, w, hw, hvw⟩⟩ := hE _ hT _ hBm u
      have hvU : v ∉ s062U ω := fun h => hvB (hUB h)
      refine ⟨v, (en v).2 fun i hi => ?_, hxuv⟩
      fin_cases i
      · rw [((mX0 v).1 hi).2 w hw] at hvw; exact Bool.false_ne_true hvw
      · exact hvU (s062_mem_U.2 ⟨3, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨0, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨1, hi⟩)
      · exact hvU (s062_mem_U.2 ⟨2, hi⟩)
    fin_cases i
    · obtain ⟨⟨v, hvB, hxuv, hv⟩, -⟩ := hE _ hT _ hBm u
      exact ⟨v, (e v 0).2 ((mX0 v).2 ⟨fun h => hvB (hUB h), hv⟩), hxuv⟩
    · have hu0 : u ∉ X 0 := hn 0 1 (by decide) rfl
      by_cases hU' : u ∈ s062U ω
      · obtain ⟨v, hv, hx⟩ := hG.2 u hU'
        exact ⟨v, (e v 1).2 hv, hx⟩
      · have : ¬ ∀ w ∈ ω 3, x (u, w) = false := fun h => hu0 ((mX0 u).2 ⟨hU', h⟩)
        push Not at this
        obtain ⟨v, hv, hx⟩ := this
        exact ⟨v, (e v 1).2 hv, by simpa using hx⟩
    · have hu : u ∉ ω 1 := hn 3 2 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 0 (fun h => hu (s121_N0.1 h))
      exact ⟨v, (e v 2).2 hv, hx⟩
    · have hu : u ∉ ω 2 := hn 4 3 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 1 (fun h => hu (s121_N1.1 h))
      exact ⟨v, (e v 3).2 hv, hx⟩
    · have hu1 : u ∉ ω 3 := hn 1 4 (by decide) rfl
      have hu2 : u ∉ ω 0 := hn 2 4 (by decide) rfl
      obtain ⟨v, hv, hx⟩ := s121_hit hG 2 (fun h => (s121_N2.1 h).elim hu2 hu1)
      exact ⟨v, (e v 4).2 hv, hx⟩

end Modal.Random
