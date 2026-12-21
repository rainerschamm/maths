import Maths.Random.S234Shape
import Maths.Random.S233Moment

/-!
# S234, part 6: the configurations of Theorem 233 for `ψ₁` with the shape conditions

For a configuration `ω = (D, E₀, {r}, {y})` of Theorem 233 for `ψ₁` (`Maths/Random/S233Defs.lean`,
flag `false`: `|D| = k`, `|E| = |E₀ ∪ {y}| = m`) the event `s234_Good ω`: the prescribed arrows
of `F_ω`, every point outside `D ∪ E₀ ∪ {r, y}` has an arrow into `D`, and the shape conditions
`s234_Shape` for the book's set of labels `s234_S1`.

* `s234_good_maps`: on `Good ω` the frame maps onto the book's `𝓕¹_ρ` with `ρ = [y → r]`
  (Lemma 1);
* `s234_good_holds`: `Good ω` implies the event `F_ω` counted by `Y` of Theorem 233;
* `s234_pr_good`: `P(Good ω) ≥ π (1 - δ₁ - δ₂)` when `m = ⌈9k/8⌉`, the error terms of the key
  are at most `δ₁` and those of the bulk at most `δ₂`;
* `s234_pz`: Paley–Zygmund for the number `W` of good configurations with the second moment of
  `Y`: `E[W]² ≤ E[Y²] P(W ≠ 0)`.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S233 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The good event of a configuration. -/
def s234_Good (ω : Fin 4 → Finset (Fin n)) (x : s234_St n) : Prop :=
  ∃ r y, ω 2 = {r} ∧ ω 3 = {y} ∧
    ((s233_spec false ω).Pre x ∧ ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
      s234_Shape (ω 0) (ω 1) r y s234_S1 x

lemma s234_D_eq (ω : Fin 4 → Finset (Fin n)) : s233_D false ω = ω 0 := by simp [s233_D]

lemma s234_E_eq (ω : Fin 4 → Finset (Fin n)) : s233_E false ω = ω 1 ∪ ω 3 := by simp [s233_E]

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {r y : Fin n}

lemma s234_card0 (F : s233_Facts false k m ω) : (ω 0).card = k := by
  have := F.cD; rwa [s234_D_eq] at this

lemma s234_card1 (F : s233_Facts false k m ω) : (ω 1).card = m - 1 := by
  have := F.c1; simp at this; omega

lemma s234_cf (F : s233_Facts false k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s234_Cf (ω 0) (ω 1) r y := by
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, F.d 0 1 (by decide)⟩
  · exact F.nn (a := 2) (b := 3) (by decide) hr2 (h ▸ hy3)
  · exact F.nn (a := 0) (b := 2) (by decide) h hr2
  · exact F.nn (a := 0) (b := 3) (by decide) h hy3
  · exact F.nn (a := 1) (b := 2) (by decide) h hr2
  · exact F.nn (a := 1) (b := 3) (by decide) h hy3

lemma s234_U_eq (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s062U ω = s234_U (ω 0) (ω 1) r y := by
  ext v
  rw [s229b_mem_U, s234_mem_U, hr, hy, mem_singleton, mem_singleton]

lemma s234_card_T (F : s233_Facts false k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    (s234_T (ω 0) (ω 1) r y).card = n - (k + m + 1) := by
  unfold s234_T
  rw [card_compl, ← s234_U_eq hr hy, F.card_U, Fintype.card_fin]

/-- The prescribed arrows give the conditions of Lemma 1. -/
lemma s234_base (hr : ω 2 = {r}) (hy : ω 3 = {y}) {x : s234_St n}
    (hP : (s233_spec false ω).Pre x)
    (hG : ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) :
    s234_Base (ω 0) (ω 1) r y x := by
  obtain ⟨hpos, hneg⟩ := hP
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun u hu d hd => hneg (u, d) ?_, fun e he => hneg (r, e) ?_,
    hpos (r, y) (mem_product.2 ⟨hr2, hy3⟩), fun e he => hneg (y, e) ?_, fun v hv => hG v hv⟩
  · refine s233_UD_neg ?_ (by rw [s234_D_eq]; exact hd)
    rw [s234_D_eq, s234_E_eq, hy]
    simp only [mem_union, mem_singleton] at hu ⊢
    tauto
  · refine s233_r_neg hr2 ?_
    rw [hr]; exact he
  · refine s233_y_neg hy3 ?_
    rw [s234_E_eq, hy]; exact he

/-- The prescriptions do not use the arrows of the key or from `D ∪ E₀` into `E₀`. -/
lemma s234_dep_pre (F : s233_Facts false k m ω) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    Dep (s233_spec false ω).Pre (↑(s234_U (ω 0) (ω 1) r y ×ˢ s234_U (ω 0) (ω 1) r y) \
      s234_K2 (ω 0) (ω 1) r y) := by
  have hc := s234_cf F hr hy
  refine (gsm_dep_pre (s233_spec false ω)).mono fun c hc' => ⟨?_, ?_⟩
  · have := gsm_pre_sub (s233_spec false ω) F.valid (mem_coe.1 hc')
    rw [← s234_U_eq hr hy]
    exact mem_coe.2 this
  · have hrDE : r ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
    have hyDE : y ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hyD hc.hyE
    have hc'' : c ∈ ω 2 ×ˢ ω 3 ∪ s233_Neg false ω := mem_coe.1 hc'
    rcases mem_union.1 hc'' with h | h
    · -- the arrow `r → y`
      obtain ⟨h1, h2⟩ := mem_product.1 h
      rw [hr, mem_singleton] at h1
      rw [hy, mem_singleton] at h2
      rintro (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact hrDE (h1 ▸ h3)
      · exact hc.hyD (h2 ▸ h3)
    · unfold s233_Neg at h
      rw [s234_D_eq, s234_E_eq] at h
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · -- into `D`, from `D ∪ E`
          obtain ⟨h1, h2⟩ := mem_product.1 h
          rintro (⟨-, h3 | h3 | h3⟩ | ⟨h3, -⟩)
          · exact Finset.disjoint_left.1 hc.hDE h2 h3
          · exact hc.hrD (h3 ▸ h2)
          · exact hc.hyD (h3 ▸ h2)
          · rw [h3] at h1
            rcases mem_union.1 h1 with h1 | h1
            · exact hc.hrD h1
            · rcases mem_union.1 h1 with h1 | h1
              · exact hc.hrE h1
              · rw [hy, mem_singleton] at h1; exact hc.hry h1
        · -- from `r` into `E₀ ∪ {r}`
          obtain ⟨h1, h2⟩ := mem_product.1 h
          rw [hr, mem_singleton] at h1
          rintro (⟨h3, -⟩ | ⟨-, h3⟩)
          · exact hrDE (h1 ▸ h3)
          · rcases mem_union.1 h2 with h2 | h2
            · exact Finset.disjoint_left.1 hc.hDE h3 h2
            · rw [hr, mem_singleton] at h2; exact hc.hrD (h2 ▸ h3)
      · -- from `y` into `E`
        obtain ⟨h1, h2⟩ := mem_product.1 h
        rw [hy, mem_singleton] at h1
        rintro (⟨h3, -⟩ | ⟨h3, -⟩)
        · exact hyDE (h1 ▸ h3)
        · exact hc.hry (h3.symm.trans h1)

/-- `P(prescriptions) g^{|T|} = π`. -/
lemma s234_pr_pre_mul (F : s233_Facts false k m ω) :
    pr (1 / 2) (s233_spec false ω).Pre * s234_g (ω 0) ^ (n - (k + m + 1)) =
      s233_pi false n k m := by
  rw [gsm_pr_pre _ F.valid]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s233_Neg false ω).card * _ = _
  rw [card_product, F.c2, F.c3, F.card_Neg]
  unfold s233_pi s234_g
  rw [s234_card0 F, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]

end cfg

section good

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **On the good event the frame maps onto the book's `𝓕¹_ρ`**, `ρ = [y → r]` (Lemma 1). -/
theorem s234_good_maps (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz false k m))
    {x : s234_St n} (h : s234_Good ω x) :
    ∃ ρ : Bool, MapsOnto (fun u v : Fin n => x (u, v) = true) (s234_F1 ρ) := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, hS⟩ := h
  exact ⟨_, s234_partition (s234_cf (s233_facts hk hm hω) hr hy) (s234_base hr hy hP hG) hS⟩

/-- The good event implies the event `F_ω` of Theorem 233. -/
lemma s234_good_holds {x : s234_St n} (h : s234_Good ω x) : (s233_spec false ω).Holds x := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, hS⟩ := h
  refine ⟨hP, fun v ρ hρ => ?_⟩
  have hvO : v ∉ s233_D false ω ∪ s233_E false ω := (mem_filter.1 hρ).2
  rw [s234_D_eq, s234_E_eq, hy] at hvO
  have hsee : ∃ d ∈ ω 0, x (v, d) = true := by
    by_cases hvr : v = r
    · obtain ⟨d, hd, hi⟩ := hS.n1D (true, true, true)
      refine ⟨d, hd, ?_⟩
      have : (s234_patD r y x d).1 = true := by rw [hi]
      rw [hvr]; exact this
    · refine hG v (s234_mem_T.2 ?_)
      simp only [mem_union, mem_singleton, not_or] at hvO
      exact ⟨hvO.1, hvO.2.1, hvr, hvO.2.2⟩
  obtain ⟨d, hd, hx⟩ := hsee
  refine ⟨(v, d), ?_, hx⟩
  change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ s233_D false ω
  rw [s234_D_eq]
  exact mem_product.2 ⟨mem_singleton_self _, hd⟩

/-- **The probability of the good event**, for `m = ⌈9k/8⌉`. -/
theorem s234_pr_good (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz false k m))
    {h q : ℕ} (hm1 : 9 * k ≤ 8 * m) (hm2 : 8 * m ≤ 9 * k + 8)
    (hq : 32 * q + 60 * h + 32 ≤ k) {δ₁ δ₂ : ℝ}
    (hεK : (64 * (k : ℝ) + 16 * ((m - 1 : ℕ) : ℝ)) / ((h : ℝ) + 1) ^ 2 +
      4 * ((k + (m - 1) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (m - 1) ≤ δ₁)
    (hε3 : 32768 * (((n - (k + m + 1) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + q) *
        (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1) - 1)) +
      n * ((1 - (1 / 2 : ℝ) ^ k) - (1 / 2 : ℝ) ^ (k - q + 16)) ^ (n - (k + m + 1))) ≤
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1)) * δ₂) :
    s233_pi false n k m * (1 - δ₁ - δ₂) ≤ pr (1 / 2) (s234_Good ω) := by
  have F := s233_facts hk hm hω
  obtain ⟨r, hr⟩ := card_eq_one.1 F.c2
  obtain ⟨y, hy⟩ := card_eq_one.1 F.c3
  have hc := s234_cf F hr hy
  have hT := s234_card_T F hr hy
  have hD := s234_card0 F
  have hE := s234_card1 F
  have hDE : (ω 0 ∪ ω 1).card = k + (m - 1) := by
    rw [card_union_of_disjoint hc.hDE, hD, hE]
  have hdepA := s234_dep_pre F hr hy
  have hfail := s234_shape_fail hc (s233_spec false ω).Pre hdepA (h := h) (q := q)
    (by rw [hD, hE]; omega) (by rw [hD, hE]; omega) (by rw [hD]; exact hq)
  have hbase := s234_pr_base (s233_spec false ω).Pre (hdepA.mono Set.sdiff_subset)
  unfold s234_eps3 at hfail
  have hg : s234_g (ω 0) = 1 - (1 / 2 : ℝ) ^ k := by unfold s234_g; rw [hD]
  rw [hT, hD, hE, hDE, hg] at hfail
  rw [hT] at hbase
  have hmul := s234_pr_pre_mul (n := n) F
  rw [hg] at hmul
  rw [hg] at hbase
  -- `P(Good) = P(B) - P(B ∧ ¬ Shape)`
  have hsum := s230_pr_or_disj
    (A := fun x : s234_St n => ((s233_spec false ω).Pre x ∧
      ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
        s234_Shape (ω 0) (ω 1) r y s234_S1 x)
    (B := fun x : s234_St n => ((s233_spec false ω).Pre x ∧
      ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
        ¬ s234_Shape (ω 0) (ω 1) r y s234_S1 x)
    (fun x ⟨h1, h2⟩ => h2.2 h1.2)
  rw [pr_congr (fun x : s234_St n => (by tauto :
    ((((s233_spec false ω).Pre x ∧ ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
        s234_Shape (ω 0) (ω 1) r y s234_S1 x) ∨
      (((s233_spec false ω).Pre x ∧ ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
        ¬ s234_Shape (ω 0) (ω 1) r y s234_S1 x)) ↔
    ((s233_spec false ω).Pre x ∧ ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x))),
    hbase] at hsum
  have hgood : pr (1 / 2) (s234_Good ω) = pr (1 / 2) (fun x : s234_St n =>
      ((s233_spec false ω).Pre x ∧ ∀ v ∈ s234_T (ω 0) (ω 1) r y, s234_Gd (ω 0) v x) ∧
        s234_Shape (ω 0) (ω 1) r y s234_S1 x) := by
    refine pr_congr fun x => ⟨?_, fun h => ⟨r, y, hr, hy, h⟩⟩
    rintro ⟨r', y', hr', hy', h⟩
    have e1 : r' = r := by
      have := hr'.symm.trans hr; exact singleton_injective this
    have e2 : y' = y := by
      have := hy'.symm.trans hy; exact singleton_injective this
    rw [e1, e2] at h
    exact h
  rw [hgood]
  have hP0 : 0 ≤ pr (1 / 2) (s233_spec false ω).Pre := s230_pr_nonneg _
  -- arithmetic
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (s233_spec false ω).Pre := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + 1)) := ⟨_, rfl⟩
  rw [← hPdef] at hsum hfail hmul hP0
  rw [← hGdef] at hsum hfail hmul hε3
  rw [← hmul]
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    exact pow_nonneg (s229b_eps_pos hk).le _
  have h1 := mul_le_mul_of_nonneg_left hεK (mul_nonneg hP0 hG0)
  have h2 := mul_le_mul_of_nonneg_left hε3 hP0
  push_cast at hfail h1
  nlinarith

end good

/-! ## The count -/

/-- `W`: the number of good configurations. -/
noncomputable def s234_W (n k m : ℕ) (x : s234_St n) : ℝ :=
  gsm_W (s062Cfg n (s233_sz false k m)) (fun _ => (1 : ℝ)) (fun ω => s234_Good ω) x

lemma s234_W_nonneg (k m : ℕ) (x : s234_St n) : 0 ≤ s234_W n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s234_W_le_Y (k m : ℕ) (x : s234_St n) : s234_W n k m x ≤ s233_Y false n k m x := by
  classical
  unfold s234_W s233_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s234_Good ω x
  · simp only [h, s234_good_holds h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s234_pz (k m : ℕ) :
    ex (1 / 2) (s234_W n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s233_Y false n k m x ^ 2) *
        pr (1 / 2) (fun x => s234_W n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s234_W n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s234_W_nonneg k m x) (s234_W_le_Y k m x) 2

/-- The first moment of `W`. -/
lemma s234_ex_W_ge {k m : ℕ} {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s233_sz false k m), c ≤ pr (1 / 2) (s234_Good ω)) :
    ((s062Cfg n (s233_sz false k m)).card : ℝ) * c ≤ ex (1 / 2) (s234_W n k m) := by
  unfold s234_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

end Modal.S234
