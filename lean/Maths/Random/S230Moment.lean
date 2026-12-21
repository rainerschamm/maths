import Maths.Random.S230Shape
import Maths.Random.S229BLim

/-!
# S230, part 7: the configurations of Theorem 229 with the shape conditions

For a configuration `ω = (D, E₀, {r}, {y})` of Theorem 229 (`Maths/Random/S229BDefs.lean`) the
event `s230_Good ω`: the prescribed arrows of `F_ω`, every point outside `D ∪ E` has an arrow
into `D` and into `E₀` (the book's (S3)), and the shape conditions `s230_Shape`.

* `s230_good_maps`: on `Good ω` the frame maps onto `𝓕_S` for an admissible `S` (Lemma 1);
* `s230_good_holds`: `Good ω` implies the event `F_ω` counted by `Y` of Theorem 229;
* `s230_pr_good`: `P(Good ω) ≥ π (1 - 2^{-(m-2)})^{n-k-m} / 2` when the error terms are at most
  `1/4` each;
* `s230_pz`: Paley–Zygmund for the number `W` of good configurations with the second moment of
  `Y`: `E[W]² ≤ E[Y²] P(W ≠ 0)`.
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- The good event of a configuration. -/
def s230_Good (ω : Fin 4 → Finset (Fin n)) (x : s230_St n) : Prop :=
  ∃ r y, ω 2 = {r} ∧ ω 3 = {y} ∧
    ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
      s230_Shape (ω 0) (ω 1) r y x

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)} {r y : Fin n}

lemma s230_cf (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s230_Cf (ω 0) (ω 1) r y := by
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    s229b_disj hω (by decide)⟩
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 2) (b := 3) (by decide)) hr2 (h ▸ hy3)
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 0) (b := 2) (by decide)) h hr2
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 0) (b := 3) (by decide)) h hy3
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 2) (by decide)) h hr2
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 3) (by decide)) h hy3

lemma s230_U_eq (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s062U ω = s230_U (ω 0) (ω 1) r y := by
  rw [s229b_U_eq]
  unfold s229b_E s230_U s230_E
  rw [hr, hy]

lemma s230_E_eq (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    s229b_E ω = s230_E (ω 1) r y := by
  unfold s229b_E s230_E
  rw [hr, hy]

lemma s230_card_T (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) (hr : ω 2 = {r})
    (hy : ω 3 = {y}) : (s230_T (ω 0) (ω 1) r y).card = n - (k + m) := by
  unfold s230_T
  rw [card_compl, ← s230_U_eq hr hy, s229b_card_U hω hm, Fintype.card_fin]

/-- The prescribed arrows give the conditions of Lemma 1. -/
lemma s230_base (hr : ω 2 = {r}) (hy : ω 3 = {y}) {x : s230_St n}
    (hP : (s229b_spec ω).Pre x)
    (hG : ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) :
    s230_Base (ω 0) (ω 1) r y x := by
  obtain ⟨hpos, hneg⟩ := hP
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  refine ⟨fun u hu d hd => hneg (u, d) ?_, fun e he => hneg (r, e) ?_,
    hpos (r, y) (mem_product.2 ⟨hr2, hy3⟩), fun e he => hneg (y, e) ?_,
    fun v hv => (hG v hv).1, fun v hv => (hG v hv).2⟩
  · rw [← s230_U_eq hr hy] at hu
    exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨hu, hd⟩))
  · rw [← hr] at he
    exact mem_union_left _ (mem_union_right _ (mem_product.2 ⟨hr2, he⟩))
  · rw [← s230_E_eq hr hy] at he
    exact mem_union_right _ (mem_product.2 ⟨hy3, he⟩)

/-- The prescriptions do not use the arrows of the key or from `D ∪ E₀` into `E₀`. -/
lemma s230_dep_pre (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hr : ω 2 = {r}) (hy : ω 3 = {y}) :
    Dep (s229b_spec ω).Pre (↑(s230_U (ω 0) (ω 1) r y ×ˢ s230_U (ω 0) (ω 1) r y) \
      s230_K2 (ω 0) (ω 1) r y) := by
  have hc := s230_cf hω hr hy
  refine (gsm_dep_pre (s229b_spec ω)).mono fun c hc' => ⟨?_, ?_⟩
  · have := gsm_pre_sub (s229b_spec ω) (s229b_valid hω) (mem_coe.1 hc')
    rw [← s230_U_eq hr hy]
    exact mem_coe.2 this
  · rintro ⟨h1, h2⟩
    have hrDE : r ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
    have hyDE : y ∉ ω 0 ∪ ω 1 := fun h => (mem_union.1 h).elim hc.hyD hc.hyE
    have hc'' : c ∈ ω 2 ×ˢ ω 3 ∪ s229b_Neg ω := mem_coe.1 hc'
    rcases mem_union.1 hc'' with h | h
    · have := (mem_product.1 h).1
      rw [hr, mem_singleton] at this
      exact hrDE (this ▸ h1)
    · unfold s229b_Neg at h
      rcases mem_union.1 h with h | h
      · rcases mem_union.1 h with h | h
        · have hD := (mem_product.1 h).2
          rcases h2 with h2 | h2 | h2
          · exact Finset.disjoint_left.1 hc.hDE hD h2
          · exact hc.hrD (h2 ▸ hD)
          · exact hc.hyD (h2 ▸ hD)
        · have := (mem_product.1 h).1
          rw [hr, mem_singleton] at this
          exact hrDE (this ▸ h1)
      · have := (mem_product.1 h).1
        rw [hy, mem_singleton] at this
        exact hyDE (this ▸ h1)

/-- `P(prescriptions) g^{|T|} = π (1 - 2^{-(m-2)})^{n-k-m}`. -/
lemma s230_pr_pre_mul (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    pr (1 / 2) (s229b_spec ω).Pre * s230_g (ω 0) (ω 1) ^ (n - (k + m)) =
      s229b_pi n k m * (1 - (1 / 2 : ℝ) ^ (m - 2)) ^ (n - (k + m)) := by
  rw [gsm_pr_pre _ (s229b_valid hω)]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s229b_Neg ω).card * _ = _
  rw [card_product, s229b_card2 hω, s229b_card3 hω, s229b_card_Neg hω hm]
  unfold s229b_pi s230_g
  rw [s229b_card0 hω, s229b_card1 hω, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
    mul_pow, mul_assoc]

end cfg

section good

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **On the good event the frame maps onto some `𝓕_S`** (Lemma 1). -/
theorem s230_good_maps (hω : ω ∈ s062Cfg n (s229b_sz k m)) {x : s230_St n}
    (h : s230_Good ω x) :
    ∃ S : Finset s230_Lab, s230_Adm S ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s230_RF S) := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, hS⟩ := h
  exact ⟨_, s230_partition (s230_cf hω hr hy) (s230_base hr hy hP hG) hS⟩

/-- The good event implies the event `F_ω` of Theorem 229. -/
lemma s230_good_holds {x : s230_St n} (h : s230_Good ω x) : (s229b_spec ω).Holds x := by
  obtain ⟨r, y, hr, hy, ⟨hP, hG⟩, -⟩ := h
  rw [s229b_holds_iff]
  refine ⟨hP, fun v hv ρ _ => ?_⟩
  have hvU : v ∉ s062U ω := (mem_sdiff.1 hv).2
  have hvT : v ∈ s230_T (ω 0) (ω 1) r y := by
    unfold s230_T; rw [← s230_U_eq hr hy]; exact mem_compl.2 hvU
  obtain ⟨d, hd, hx⟩ := (hG v hvT).1
  exact ⟨(v, d), by
    change (v, d) ∈ ({v} : Finset (Fin n)) ×ˢ ω 0
    exact mem_product.2 ⟨mem_singleton_self _, hd⟩, hx⟩

/-- **The probability of the good event.** -/
theorem s230_pr_good (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) {w : ℕ} (hw : 0 < w)
    (hkw : 16 * w ^ 2 ≤ k) (hmw : 16 * w ^ 2 ≤ m - 2) (s0 s1 : ℕ)
    (hεK : 4 * (3 / 4 : ℝ) ^ k + 4 * (3 / 4 : ℝ) ^ (m - 2) +
      256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) +
      4 * ((k + (m - 2) : ℕ) : ℝ) * (7 / 8 : ℝ) ^ (m - 2) ≤ 1 / 4)
    (hε3 : 2048 * (((n - (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ s1 *
        ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ (n - (k + m) - 1)) +
      n * ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2)) - (1 / 2 : ℝ) ^ (s0 + 12)) ^
        (n - (k + m))) ≤
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^ (n - (k + m)) / 4) :
    s229b_pi n k m * (1 - (1 / 2 : ℝ) ^ (m - 2)) ^ (n - (k + m)) / 2 ≤
      pr (1 / 2) (s230_Good ω) := by
  obtain ⟨r, hr⟩ := card_eq_one.1 (s229b_card2 hω)
  obtain ⟨y, hy⟩ := card_eq_one.1 (s229b_card3 hω)
  have hc := s230_cf hω hr hy
  have hT := s230_card_T hω hm hr hy
  have hD := s229b_card0 hω
  have hE := s229b_card1 hω
  have hDE : (ω 0 ∪ ω 1).card = k + (m - 2) := by
    rw [card_union_of_disjoint hc.hDE, hD, hE]
  have hdepA := s230_dep_pre hω hr hy
  have hfail := s230_shape_fail hc (s229b_spec ω).Pre hdepA s0 s1 hw (by rw [hD]; exact hkw)
    (by rw [hE]; exact hmw)
  have hbase := s230_pr_base hc (s229b_spec ω).Pre (hdepA.mono Set.sdiff_subset)
  unfold s230_eps3 at hfail
  have hg : s230_g (ω 0) (ω 1) = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2)) := by
    unfold s230_g; rw [hD, hE]
  rw [hT, hD, hE, hDE, hg] at hfail
  rw [hT] at hbase
  have hmul := s230_pr_pre_mul hω hm
  rw [hg] at hmul
  rw [hg] at hbase
  -- `P(Good) = P(B) - P(B ∧ ¬ Shape)`
  have hsum := s230_pr_or_disj
    (A := fun x : s230_St n => ((s229b_spec ω).Pre x ∧
      ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧ s230_Shape (ω 0) (ω 1) r y x)
    (B := fun x : s230_St n => ((s229b_spec ω).Pre x ∧
      ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧ ¬ s230_Shape (ω 0) (ω 1) r y x)
    (fun x ⟨h1, h2⟩ => h2.2 h1.2)
  rw [pr_congr (fun x : s230_St n => (by tauto :
    ((((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        s230_Shape (ω 0) (ω 1) r y x) ∨
      (((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        ¬ s230_Shape (ω 0) (ω 1) r y x)) ↔
    ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x))),
    hbase] at hsum
  have hgood : pr (1 / 2) (s230_Good ω) = pr (1 / 2) (fun x : s230_St n =>
      ((s229b_spec ω).Pre x ∧ ∀ v ∈ s230_T (ω 0) (ω 1) r y, s230_Gd (ω 0) (ω 1) v x) ∧
        s230_Shape (ω 0) (ω 1) r y x) := by
    refine pr_congr fun x => ⟨?_, fun h => ⟨r, y, hr, hy, h⟩⟩
    rintro ⟨r', y', hr', hy', h⟩
    have e1 : r' = r := by
      have := hr'.symm.trans hr; exact singleton_injective this
    have e2 : y' = y := by
      have := hy'.symm.trans hy; exact singleton_injective this
    rw [e1, e2] at h
    exact h
  rw [hgood]
  have hP0 : 0 ≤ pr (1 / 2) (s229b_spec ω).Pre := s230_pr_nonneg _
  -- arithmetic
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (s229b_spec ω).Pre := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 2))) ^
    (n - (k + m)) := ⟨_, rfl⟩
  rw [← hPdef] at hsum hfail hmul hP0
  rw [← hGdef] at hsum hfail hmul hε3
  rw [← hmul]
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ (m - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (mul_nonneg (by linarith) (by linarith)) _
  have h1 := mul_le_mul_of_nonneg_left hεK (mul_nonneg hP0 hG0)
  have h2 := mul_le_mul_of_nonneg_left hε3 hP0
  linarith

end good

/-! ## The count -/

/-- `W`: the number of good configurations. -/
noncomputable def s230_W (n k m : ℕ) (x : s230_St n) : ℝ :=
  gsm_W (s062Cfg n (s229b_sz k m)) (fun _ => (1 : ℝ)) (fun ω => s230_Good ω) x

lemma s230_W_nonneg (k m : ℕ) (x : s230_St n) : 0 ≤ s230_W n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s230_W_le_Y (k m : ℕ) (x : s230_St n) : s230_W n k m x ≤ s229b_Y n k m x := by
  classical
  unfold s230_W s229b_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s230_Good ω x
  · simp only [h, s230_good_holds h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `W`, with the second moment of `Y`. -/
theorem s230_pz (k m : ℕ) :
    ex (1 / 2) (s230_W n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s229b_Y n k m x ^ 2) * pr (1 / 2) (fun x => s230_W n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s230_W n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s230_W_nonneg k m x) (s230_W_le_Y k m x) 2

/-- The first moment of `W`. -/
lemma s230_ex_W_ge {k m : ℕ} {c : ℝ}
    (h : ∀ ω ∈ s062Cfg n (s229b_sz k m), c ≤ pr (1 / 2) (s230_Good ω)) :
    ((s062Cfg n (s229b_sz k m)).card : ℝ) * c ≤ ex (1 / 2) (s230_W n k m) := by
  unfold s230_W
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact h ω hω

end Modal.S230
