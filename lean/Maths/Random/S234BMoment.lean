import Maths.Random.S234BFail
import Maths.Random.S234Moment

/-!
# S234, part 17: the configurations of Theorem 233 for `ψ₂` with the shape conditions

For a configuration `ω = (D⁻, E, {r}, {y})` of Theorem 233 for `ψ₂` (flag `true`:
`|D| = |D⁻ ∪ {y}| = k`, `|E| = m`) the event `s234b_Good ω`: the prescribed arrows of `F_ω`,
every point outside `D ∪ E ∪ {r}` has an arrow into `D`, and the shape conditions
`s234b_Shape` for the book's set of labels `s234b_S2`.

* `s234b_good_maps`: on `Good ω` the frame maps onto the book's `𝓕²_ρ` with `ρ = [y → r]`;
* `s234b_good_holds`: `Good ω` implies the event `F_ω` counted by `Y` of Theorem 233;
* `s234b_pr_good`: `P(Good ω) ≥ π (1 - δ)` from `s234b_shape_fail`;
* `s234b_pz`: Paley–Zygmund for the number `W` of good configurations.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S233 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The good event of a configuration for `ψ₂`. -/
def s234b_Good (ω : Fin 4 → Finset (Fin n)) (x : s234_St n) : Prop :=
  ∃ r y, ω 2 = {r} ∧ ω 3 = {y} ∧
    ((s233_spec true ω).Pre x ∧
      ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
      s234b_Shape (ω 0) (ω 1) r y s234b_S2 x

lemma s234b_D_eq (ω : Fin 4 → Finset (Fin n)) : s233_D true ω = ω 0 ∪ ω 3 := by simp [s233_D]

lemma s234b_E_eq (ω : Fin 4 → Finset (Fin n)) : s233_E true ω = ω 1 := by simp [s233_E]

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {r y : Fin n}

lemma s234b_card0 (F : s233_Facts true k m ω) : (ω 0).card + 1 = k := by
  have := F.c0; simpa using this

lemma s234b_card1 (F : s233_Facts true k m ω) : (ω 1).card = m := by
  have := F.cE; rwa [s234b_E_eq] at this

lemma s234b_cf (F : s233_Facts true k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s234b_Cf (ω 0) (ω 1) r y := by
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, F.d 0 1 (by decide)⟩
  · exact F.nn (a := 2) (b := 3) (by decide) hr2 (h ▸ hy3)
  · exact F.nn (a := 0) (b := 2) (by decide) h hr2
  · exact F.nn (a := 0) (b := 3) (by decide) h hy3
  · exact F.nn (a := 1) (b := 2) (by decide) h hr2
  · exact F.nn (a := 1) (b := 3) (by decide) h hy3

lemma s234b_U_eq (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s062U ω = s234b_U (ω 0) (ω 1) r y := by
  ext v
  rw [s229b_mem_U, s234b_mem_U, hr, hy, mem_singleton, mem_singleton]

lemma s234b_card_R (F : s233_Facts true k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    (s234b_R (ω 0) (ω 1) r y).card = n - (k + m + 1) := by
  unfold s234b_R
  rw [card_compl, ← s234b_U_eq hr hy, F.card_U, Fintype.card_fin]

lemma s234b_insert (hy : ω 3 = {y}) : insert y (ω 0) = ω 0 ∪ ω 3 := by
  rw [hy, union_comm]; rfl

/-- The prescribed arrows give the conditions of Lemma 1. -/
lemma s234b_base (hr : ω 2 = {r}) (hy : ω 3 = {y}) {x : s234_St n}
    (hP : (s233_spec true ω).Pre x)
    (hG : ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) :
    s234b_Base (ω 0) (ω 1) r y x := by
  obtain ⟨hpos, hneg⟩ := hP
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun u hu d hd => hneg (u, d) ?_, fun e he => hneg (r, e) ?_,
    hpos (r, y) (mem_product.2 ⟨hr2, hy3⟩), fun e he => hneg (y, e) ?_, fun v hv => ?_⟩
  · refine s233_UD_neg ?_ (by rw [s234b_D_eq, hy]; exact hd)
    rw [s234b_D_eq, s234b_E_eq, hy]
    simp only [mem_union, mem_singleton] at hu ⊢
    tauto
  · refine s233_r_neg hr2 ?_
    rw [hr]; exact he
  · refine s233_y_neg hy3 ?_
    rw [s234b_E_eq]; exact he
  · obtain ⟨d, hd, hx⟩ := hG v hv
    rcases mem_insert.1 hd with rfl | hd
    · exact Or.inr hx
    · exact Or.inl ⟨d, hd, hx⟩

/-- The prescriptions do not use the arrows of the key or from `D⁻ ∪ E` into `E`. -/
lemma s234b_dep_pre (F : s233_Facts true k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    Dep (s233_spec true ω).Pre (↑(s234b_U (ω 0) (ω 1) r y ×ˢ s234b_U (ω 0) (ω 1) r y) \
      s234b_K2 (ω 0) (ω 1) r) := by
  have hc := s234b_cf F hr hy
  refine (gsm_dep_pre (s233_spec true ω)).mono fun c hc' => ⟨?_, ?_⟩
  · have := gsm_pre_sub (s233_spec true ω) F.valid (mem_coe.1 hc')
    rw [← s234b_U_eq hr hy]
    exact mem_coe.2 this
  · have hrDE : r ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
    have hyDE : y ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hyD hc.hyE
    have hc'' : c ∈ ω 2 ×ˢ ω 3 ∪ s233_Neg true ω := mem_coe.1 hc'
    rcases mem_union.1 hc'' with h | h
    · obtain ⟨h1, h2⟩ := mem_product.1 h
      rw [hr, mem_singleton] at h1
      rw [hy, mem_singleton] at h2
      rintro (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact hrDE (h1 ▸ h3)
      · exact hc.hyD (h2 ▸ h3)
    · unfold s233_Neg at h
      rw [s234b_D_eq, s234b_E_eq, hy] at h
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · -- into `D`, from `D ∪ E`
          obtain ⟨h1, h2⟩ := mem_product.1 h
          have h2' : c.2 ∈ ω 0 ∨ c.2 = y := by
            simp only [mem_union, mem_singleton] at h2; exact h2
          rintro (⟨-, h3 | h3⟩ | ⟨h3, -⟩)
          · rcases h2' with h4 | h4
            · exact Finset.disjoint_left.1 hc.hDE h4 h3
            · exact hc.hyE (h4 ▸ h3)
          · rcases h2' with h4 | h4
            · exact hc.hrD (h3 ▸ h4)
            · exact hc.hry (h3.symm.trans h4)
          · have h1' : c.1 ∈ ω 0 ∨ c.1 = y ∨ c.1 ∈ ω 1 := by
              simp only [mem_union, mem_singleton] at h1; tauto
            rw [h3] at h1'
            rcases h1' with h4 | h4 | h4
            · exact hc.hrD h4
            · exact hc.hry h4
            · exact hc.hrE h4
        · -- from `r` into `E ∪ {r}`
          obtain ⟨h1, h2⟩ := mem_product.1 h
          rw [hr, mem_singleton] at h1
          rintro (⟨h3, -⟩ | ⟨-, h3⟩)
          · exact hrDE (h1 ▸ h3)
          · rcases mem_union.1 h2 with h2 | h2
            · exact Finset.disjoint_left.1 hc.hDE h3 h2
            · rw [hr, mem_singleton] at h2; exact hc.hrD (h2 ▸ h3)
      · -- from `y` into `E`
        obtain ⟨h1, h2⟩ := mem_product.1 h
        rw [mem_singleton] at h1
        rintro (⟨h3, -⟩ | ⟨h3, -⟩)
        · exact hyDE (h1 ▸ h3)
        · exact hc.hry (h3.symm.trans h1)

lemma s234b_g_eq (F : s233_Facts true k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s234_g (insert y (ω 0)) = 1 - (1 / 2 : ℝ) ^ k := by
  unfold s234_g
  rw [card_insert_of_notMem (s234b_cf F hr hy).hyD, s234b_card0 F]

/-- `P(prescriptions ∧ (R → D)) = π`. -/
lemma s234b_pr_B (F : s233_Facts true k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    pr (1 / 2) (fun x => (s233_spec true ω).Pre x ∧
      ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) = s233_pi true n k m := by
  have hdepA := (s234b_dep_pre F hr hy).mono Set.sdiff_subset
  have := s234b_pr_prodH (s233_spec true ω).Pre (fun _ => True) hdepA
    (s234b_R (ω 0) (ω 1) r y) subset_rfl ∅ (fun _ _ _ => Iff.rfl)
    (fun c hc => absurd hc (Set.notMem_empty c)) (fun c hc => absurd hc (Set.notMem_empty c))
  rw [pr_true, mul_one] at this
  rw [pr_congr (fun x => (by simp : ((s233_spec true ω).Pre x ∧
    ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ↔
    ((s233_spec true ω).Pre x ∧
      (∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧ True))), this,
    gsm_pr_pre _ F.valid, s234b_g_eq F hr hy, s234b_card_R F hr hy]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s233_Neg true ω).card * _ = _
  rw [card_product, F.c2, F.c3, F.card_Neg]
  unfold s233_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]

end cfg

section good

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **On the good event the frame maps onto the book's `𝓕²_ρ`**, `ρ = [y → r]` (Lemma 1). -/
theorem s234b_good_maps (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz true k m))
    {x : s234_St n} (h : s234b_Good ω x) :
    ∃ ρ : Bool, MapsOnto (fun u v : Fin n => x (u, v) = true) (s234b_F2 ρ) := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, hS⟩ := h
  exact ⟨_, s234b_partition (s234b_cf (s233_facts hk hm hω) hr hy) (s234b_base hr hy hP hG) hS⟩

/-- The good event implies the event `F_ω` of Theorem 233. -/
lemma s234b_good_holds {x : s234_St n} (h : s234b_Good ω x) : (s233_spec true ω).Holds x := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, -⟩ := h
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨hP, fun v ρ hρ => ?_⟩
  have hvO : v ∉ s233_D true ω ∪ s233_E true ω := (mem_filter.1 hρ).2
  rw [s234b_D_eq, s234b_E_eq, hy] at hvO
  have hsee : ∃ d ∈ ω 0 ∪ ω 3, x (v, d) = true := by
    by_cases hvr : v = r
    · exact ⟨y, mem_union_right _ hy3, by rw [hvr]; exact hP.1 (r, y) (mem_product.2 ⟨hr2, hy3⟩)⟩
    · have hvR : v ∈ s234b_R (ω 0) (ω 1) r y := by
        refine s234b_mem_R.2 ?_
        simp only [mem_union, mem_singleton, not_or] at hvO
        exact ⟨hvO.1.1, hvO.2, hvr, hvO.1.2⟩
      obtain ⟨d, hd, hx⟩ := hG v hvR
      exact ⟨d, by rw [← s234b_insert hy]; exact hd, hx⟩
  obtain ⟨d, hd, hx⟩ := hsee
  refine ⟨(v, d), ?_, hx⟩
  change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ s233_D true ω
  rw [s234b_D_eq]
  exact mem_product.2 ⟨mem_singleton_self _, hd⟩

/-- **The probability of the good event** for `ψ₂`, for `m = ⌈9k/8⌉`. -/
theorem s234b_pr_good (hk : 2 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz true k m))
    {h q smin : ℕ} {s ε δ : ℝ} (hm1 : 9 * k ≤ 8 * m) (hm2 : 8 * m ≤ 9 * k + 7)
    (hq : 80 * q + 204 * h + 70 ≤ 5 * k) (hs1 : 2 * smin + h ≤ m)
    (hs2 : 5 * smin + h ≤ 3 * k) (hs : 0 < s)
    (hμ : s + |((n - (k + m + 1) : ℕ) : ℝ) *
      (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) - 3 * k / 5| ≤ ((h : ℝ) + 1) / 5)
    (hε0 : 0 ≤ ε)
    (hε : ∀ b K : ℕ, b + K = n - (k + m + 1) → 5 * K ≤ 4 * (3 * k + h) →
      (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ b * ((2 * (K : ℝ) + 4 * (((k - 1 : ℕ) : ℝ) + m + K + 1)) *
        (1 / 2 : ℝ) ^ smin) + s234b_eps3 n (k - 1) b (k - q) (k + q) ≤
        (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ b * ε)
    (hδ : (16 * ((k - 1 : ℕ) : ℝ) + 4 * m) / ((h : ℝ) + 1) ^ 2 +
      2 * ((k - 1 + m : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m +
      4 * (((n - (k + m + 1) : ℕ) : ℝ) *
        (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) / s ^ 2) + ε ≤ δ) :
    s233_pi true n k m * (1 - δ) ≤ pr (1 / 2) (s234b_Good ω) := by
  have F := s233_facts (by omega) hm hω
  obtain ⟨r, hr⟩ := card_eq_one.1 F.c2
  obtain ⟨y, hy⟩ := card_eq_one.1 F.c3
  have hc := s234b_cf F hr hy
  have hR := s234b_card_R F hr hy
  have hD := s234b_card0 F
  have hD' : (ω 0).card = k - 1 := by omega
  have hE := s234b_card1 F
  have hDE : (ω 0 ∪ ω 1).card = k - 1 + m := by
    rw [card_union_of_disjoint hc.hDE, hD', hE]
  have hg : s234_g (ω 0) = 1 - (1 / 2 : ℝ) ^ (k - 1) := by unfold s234_g; rw [hD']
  have ht : s234b_t (ω 0) y = 1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k) := by
    unfold s234b_t; rw [s234b_g_eq F hr hy, hD']
  have hfail := s234b_shape_fail hc (s233_spec true ω).Pre (s234b_dep_pre F hr hy)
    (h := h) (q := q) (k := k) (smin := smin) (s := s) (ε := ε) hD hk
    (by rw [hE]; exact hm1) (by rw [hE]; exact hm2) hq (by rw [hE]; exact hs1) hs2 hs
    (by rw [hR, ht]; exact hμ) hε0 (by rw [hR, hg, hD', hE]; exact hε)
  rw [s234b_pr_B F hr hy, hR, ht, hD', hE, hDE] at hfail
  have hsum := s230_pr_or_disj
    (A := fun x : s234_St n => ((s233_spec true ω).Pre x ∧
      ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
        s234b_Shape (ω 0) (ω 1) r y s234b_S2 x)
    (B := fun x : s234_St n => ((s233_spec true ω).Pre x ∧
      ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
        ¬ s234b_Shape (ω 0) (ω 1) r y s234b_S2 x)
    (fun x ⟨h1, h2⟩ => h2.2 h1.2)
  rw [pr_congr (fun x : s234_St n => (by tauto :
    ((((s233_spec true ω).Pre x ∧
        ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
        s234b_Shape (ω 0) (ω 1) r y s234b_S2 x) ∨
      (((s233_spec true ω).Pre x ∧
        ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
        ¬ s234b_Shape (ω 0) (ω 1) r y s234b_S2 x)) ↔
    ((s233_spec true ω).Pre x ∧
      ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x))),
    s234b_pr_B F hr hy] at hsum
  have hgood : pr (1 / 2) (s234b_Good ω) = pr (1 / 2) (fun x : s234_St n =>
      ((s233_spec true ω).Pre x ∧
        ∀ v ∈ s234b_R (ω 0) (ω 1) r y, s234_Gd (insert y (ω 0)) v x) ∧
        s234b_Shape (ω 0) (ω 1) r y s234b_S2 x) := by
    refine pr_congr fun x => ⟨?_, fun h => ⟨r, y, hr, hy, h⟩⟩
    rintro ⟨r', y', hr', hy', h⟩
    have e1 : r' = r := by
      have := hr'.symm.trans hr; exact singleton_injective this
    have e2 : y' = y := by
      have := hy'.symm.trans hy; exact singleton_injective this
    rw [e1, e2] at h
    exact h
  rw [hgood]
  have hπ0 := s233_pi_nonneg (t := true) (n := n) (m := m) (k := k) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hδ hπ0
  nlinarith

end good

/-! ## The count -/

/-- `W`: the number of good configurations for `ψ₂`. -/
noncomputable def s234b_W (n k m : ℕ) (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s233_sz true k m)) (fun _ => (1 : ℝ)) (fun ω => s234b_Good ω) x

lemma s234b_W_nonneg (k m : ℕ) (x : s234_St n) : 0 ≤ s234b_W n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s234b_W_le_Y (k m : ℕ) (x : s234_St n) : s234b_W n k m x ≤ s233_Y true n k m x := by
  classical
  unfold s234b_W s233_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s234b_Good ω x
  · simp only [h, s234b_good_holds h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s234b_pz (k m : ℕ) :
    ex (1 / 2) (s234b_W n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s233_Y true n k m x ^ 2) *
        pr (1 / 2) (fun x => s234b_W n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s234b_W n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s234b_W_nonneg k m x) (s234b_W_le_Y k m x) 2

/-- The first moment of `W`. -/
lemma s234b_ex_W_ge {k m : ℕ} {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s233_sz true k m), c ≤ pr (1 / 2) (s234b_Good ω)) :
    ((s062Cfg n (s233_sz true k m)).card : ℝ) * c ≤ ex (1 / 2) (s234b_W n k m) := by
  unfold s234b_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

end Modal.S234
