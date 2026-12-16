import Maths.Random.S062Pair

/-!
# S062, part 3: determined configurations, the second moment at a fixed `n`

`S062Data` describes a determined configuration (sizes `s`, the first set `a0`, the
requirements `rq` of the outside points, the forbidden arrows `A`, the event `Good`);
`S062Data.Valid` collects its properties (forbidden arrows inside the configuration, the first
set independent, `Good` implies the forbidden arrows absent and the outside requirements,
uniqueness given the first set, and the condition for the cost arrows). `W` is the number of
good configurations.

`s062_ex_W_sq_le`: `E[W²] ≤ |Cfg| · Far + Mid + ι⁻¹ E[W] · Close`, splitting the pairs by
`i = |S ∩ S'|`: `i ≤ i₁` (far: `s062_pr_pair_le`, with the hypothesis
`q^{-|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, the book's bound for `Λ`), `i₁ < i ≤ i₂` (both sets
independent, the book's `B_i ≤ 1`), `i > i₂` (close: the cost arrows).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The data of a determined configuration. -/
structure S062Data (n m R : ℕ) where
  s : Fin m → ℕ
  a0 : Fin m
  rq : Fin R → Fin m × Bool
  A : (Fin m → Finset (Fin n)) → Finset (Fin n × Fin n)
  Good : (Fin m → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop

/-- The properties of a determined configuration. -/
structure S062Data.Valid (D : S062Data n m R) : Prop where
  rq_inj : Function.Injective D.rq
  A_sub : ∀ ω ∈ s062Cfg n D.s, D.A ω ⊆ s062U ω ×ˢ s062U ω
  ind_sub : ∀ ω ∈ s062Cfg n D.s, ω D.a0 ×ˢ ω D.a0 ⊆ D.A ω
  good_A : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = false
  good_E : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ v ∉ s062U ω, s062E D.rq ω v x
  uniq : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, ∀ x, D.Good ω x → D.Good ω' x →
    ω D.a0 = ω' D.a0 → ω = ω'
  close : ∀ ω ∈ s062Cfg n D.s, ∀ u, u ∉ ω D.a0 → ∀ w ∈ ω D.a0,
    (u ∉ s062U ω → (u, w) ∉ D.A ω ∧ (w, u) ∉ D.A ω) ∧ ((u, w) ∉ D.A ω ∨ (w, u) ∉ D.A ω)

/-- `W`: the number of good configurations. -/
noncomputable def s062W (D : S062Data n m R) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ ω ∈ s062Cfg n D.s, ind (D.Good ω) x

lemma s062_ex_W (D : S062Data n m R) :
    ex p (s062W D) = ∑ ω ∈ s062Cfg n D.s, pr p (D.Good ω) := by
  unfold s062W; rw [ex_sum]; simp_rw [ex_ind]

lemma s062_ex_W_sq (D : S062Data n m R) :
    ex p (fun x => s062W D x ^ 2) =
      ∑ ω ∈ s062Cfg n D.s, ∑ ω' ∈ s062Cfg n D.s, pr p (fun x => D.Good ω x ∧ D.Good ω' x) := by
  unfold s062W
  simp_rw [sq, Finset.sum_mul_sum, ind_mul_ind]
  rw [ex_sum]; simp_rw [ex_sum, ex_ind]

/-- The bound for the far pairs: `P(z) = ∏_a (n + t z)^{s a}/(s a)!`. -/
noncomputable def s062P (n : ℕ) (s : Fin m → ℕ) (z : ℝ) : ℝ :=
  ∏ a, ((n : ℝ) + (∑ b, (s b : ℝ)) * z) ^ s a / (s a).factorial

lemma s062P_nonneg (s : Fin m → ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ s062P n s z :=
  Finset.prod_nonneg fun a _ => by positivity

/-- `∑_{ω'} θ^{|U ∩ U'|} ≤ P(θ)`. -/
lemma s062_sum_theta (s : Fin m → ℕ) {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ ω' ∈ s062Cfg n s, θ ^ (s062U ω ∩ s062U ω').card ≤ s062P n s θ := by
  classical
  set z : Fin n → ℝ := fun v => if v ∈ s062U ω then θ else 1
  have hz : ∀ v, 0 ≤ z v := fun v => by simp only [z]; split_ifs <;> linarith
  calc ∑ ω' ∈ s062Cfg n s, θ ^ (s062U ω ∩ s062U ω').card
      = ∑ ω' ∈ s062Cfg n s, ∏ a, ∏ v ∈ ω' a, z v :=
        Finset.sum_congr rfl fun ω' hω' => s062_pow_inter hω' _ θ
    _ ≤ ∏ a, (∑ v, z v) ^ s a / (s a).factorial := s062_sum_cfg_le s z hz
    _ ≤ s062P n s θ := by
        unfold s062P
        refine Finset.prod_le_prod₀ (fun a _ => by
          have := Finset.sum_nonneg fun v (_ : v ∈ (univ : Finset (Fin n))) => hz v
          positivity) fun a _ => ?_
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hz v)
          ?_ _) (by positivity)
        have h1 : ∑ v, z v ≤ ∑ v : Fin n, ((if v ∈ s062U ω then θ else 0) + 1) :=
          Finset.sum_le_sum fun v _ => by simp only [z]; split_ifs <;> linarith
        have h2 : ∑ v : Fin n, ((if v ∈ s062U ω then θ else 0) + 1) =
            (s062U ω).card * θ + n := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one]
        have hc : ((s062U ω).card : ℝ) = ∑ b, (s b : ℝ) := by
          rw [s062_card_U hω]; push_cast; rfl
        rw [hc] at h2
        linarith

/-- `|H_r(v) ∩ H'_s(v)| ≤ |ω a ∩ ω' b|`. -/
lemma s062_card_HH (rq : Fin R → Fin m × Bool) (ω ω' : Fin m → Finset (Fin n)) {v : Fin n}
    (hv : v ∉ s062U ω) (r r' : Fin R) :
    (s062H rq ω v r ∩ s062H rq ω' v r').card ≤ (ω (rq r).1 ∩ ω' (rq r').1).card := by
  have hva : v ∉ ω (rq r).1 := fun h => hv (s062_sub_U ω _ h)
  unfold s062H
  split_ifs with h1 h2 h2
  · rw [product_inter_product, inter_self, card_product, card_singleton, one_mul]
  · rw [product_inter_product, card_product]
    have : ω (rq r).1 ∩ {v} = ∅ := by
      ext w; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hw rfl; exact hva hw
    rw [this, card_empty, mul_zero]; exact Nat.zero_le _
  · rw [product_inter_product, card_product]
    have : ω (rq r).1 ∩ {v} = ∅ := by
      ext w; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro hw rfl; exact hva hw
    rw [this, card_empty, zero_mul]; exact Nat.zero_le _
  · rw [product_inter_product, inter_self, card_product, card_singleton, mul_one]

/-- The product over the outside points. -/
lemma s062_prod_out {e b : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hb : 0 ≤ b) {Vc : Finset (Fin n)}
    {t : ℕ} (hV : n - 2 * t ≤ Vc.card) (f : Fin n → Fin R × Fin R → ℝ)
    (hf0 : ∀ v rs, 0 ≤ f v rs) (hf : ∀ v ∈ Vc, ∀ rs, f v rs ≤ b) :
    ∏ v ∈ Vc, (e ^ 2 + ∑ rs : Fin R × Fin R, f v rs) ≤
      e ^ (2 * (n - 2 * t)) * (1 + (R : ℝ) ^ 2 * b / e ^ 2) ^ n := by
  have hVn : Vc.card ≤ n := by
    simpa using Finset.card_le_univ Vc
  have hR : ∀ v ∈ Vc, e ^ 2 + ∑ rs : Fin R × Fin R, f v rs ≤ e ^ 2 + (R : ℝ) ^ 2 * b := by
    intro v hv
    have : ∑ rs : Fin R × Fin R, f v rs ≤ ∑ rs : Fin R × Fin R, b :=
      Finset.sum_le_sum fun rs _ => hf v hv rs
    simp only [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at this
    push_cast at this; nlinarith
  have hpos : ∀ v ∈ Vc, 0 ≤ e ^ 2 + ∑ rs : Fin R × Fin R, f v rs := fun v _ => by
    have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin R × Fin R))) => hf0 v rs
    positivity
  have he2 : 0 < e ^ 2 := by positivity
  have hx : 0 ≤ (R : ℝ) ^ 2 * b / e ^ 2 := by positivity
  calc ∏ v ∈ Vc, (e ^ 2 + ∑ rs : Fin R × Fin R, f v rs)
      ≤ ∏ v ∈ Vc, (e ^ 2 + (R : ℝ) ^ 2 * b) := Finset.prod_le_prod₀ hpos hR
    _ = (e ^ 2) ^ Vc.card * (1 + (R : ℝ) ^ 2 * b / e ^ 2) ^ Vc.card := by
        rw [Finset.prod_const, ← mul_pow]; congr 1; field_simp
    _ ≤ (e ^ 2) ^ (n - 2 * t) * (1 + (R : ℝ) ^ 2 * b / e ^ 2) ^ n := by
        have he21 : e ^ 2 ≤ 1 := by nlinarith
        exact mul_le_mul (pow_le_pow_of_le_one he2.le he21 hV)
          (pow_le_pow_right₀ (by linarith) hVn) (by positivity) (by positivity)
    _ = e ^ (2 * (n - 2 * t)) * (1 + (R : ℝ) ^ 2 * b / e ^ 2) ^ n := by rw [pow_mul]

/-- The factor `(1 + R² b/e₀²)^n` of the outside points. -/
noncomputable def s062Dl (R n : ℕ) (b e : ℝ) : ℝ := (1 + (R : ℝ) ^ 2 * b / e ^ 2) ^ n

lemma s062Dl_nonneg (R n : ℕ) {b e : ℝ} (hb : 0 ≤ b) : 0 ≤ s062Dl R n b e := by
  unfold s062Dl; positivity

section main

variable (D : S062Data n m R)

/-- **A far pair.** -/
theorem s062_far_pair (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) (hω' : ω' ∈ s062Cfg n D.s) {α : ℕ} (hα : (D.A ω).card = α)
    (hα' : (D.A ω').card = α) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (he0 : 0 < s062e0 (1 - p) D.s D.rq)
    (hΛ : (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      (1 - p) ^ (2 * α) * s062e0 (1 - p) D.s D.rq ^ (2 * (n - 2 * ∑ a, D.s a)) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  set a := (s062U ω ∩ s062U ω').card with ha
  have h1 := s062_pr_pair_le hp.le hp1.le hω hω' hD.rq_inj (hD.A_sub ω hω) (hD.A_sub ω' hω')
    (hD.good_A ω hω) (hD.good_E ω hω) (hD.good_A ω' hω') (hD.good_E ω' hω')
  rw [← hq] at h1
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := by
    have h2 := card_union_le (s062U ω) (s062U ω')
    rw [s062_card_U hω, s062_card_U hω'] at h2
    rw [hVc, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  -- the union of the forbidden arrows
  have hAA : q ^ (D.A ω ∪ D.A ω').card ≤ q ^ (2 * α) * θ ^ a := by
    have e := card_union_add_card_inter (D.A ω) (D.A ω')
    rw [hα, hα'] at e
    calc q ^ (D.A ω ∪ D.A ω').card ≤ q ^ (2 * α) * q⁻¹ ^ (D.A ω ∩ D.A ω').card :=
          Modal.S045.qpow_le hq0 hq1 (by omega)
      _ ≤ q ^ (2 * α) * θ ^ a := mul_le_mul_of_nonneg_left hΛ (by positivity)
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin R × Fin R,
      q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) →
        q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ ε ^ 2 * q⁻¹ ^ x₀) := by
    intro v hv rs
    have c1 := s062_card_H hω D.rq v rs.1
    have c2 := s062_card_H hω' D.rq v rs.2
    constructor
    · calc q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ q ^ D.s (D.rq rs.1).1 := by
            rw [← c1]; exact pow_le_pow_of_le_one hq0.le hq1 (card_le_card subset_union_left)
        _ ≤ ε := hε _
    · intro hsm
      have e := card_union_add_card_inter (s062H D.rq ω v rs.1) (s062H D.rq ω' v rs.2)
      have hi := (s062_card_HH D.rq ω ω' (hVout v hv) rs.1 rs.2).trans (hsm _ _)
      calc q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card
          ≤ q ^ (D.s (D.rq rs.1).1 + D.s (D.rq rs.2).1) * q⁻¹ ^ x₀ :=
            Modal.S045.qpow_le hq0 hq1 (by omega)
        _ ≤ ε ^ 2 * q⁻¹ ^ x₀ := by
            rw [pow_add, sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hε _) (hε _) (by positivity) hε0)
              (by positivity)
  have hf0 : ∀ v (rs : Fin R × Fin R),
      0 ≤ q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card := fun _ _ => by positivity
  have hD1 := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg R n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard
      (fun v rs => q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    refine h1.trans ?_
    calc q ^ (D.A ω ∪ D.A ω').card * ∏ v ∈ Vc, (e0 ^ 2 +
          ∑ rs : Fin R × Fin R, q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0) :=
          mul_le_mul hAA hP (Finset.prod_nonneg fun v _ => by
            have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin R × Fin R))) =>
              hf0 v rs
            positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          nlinarith
  · have hP := s062_prod_out he0 he1 hε0 hVcard
      (fun v rs => q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) hf0
      (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    refine h1.trans ?_
    calc q ^ (D.A ω ∪ D.A ω').card * ∏ v ∈ Vc, (e0 ^ 2 +
          ∑ rs : Fin R × Fin R, q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl R n ε e0) :=
          mul_le_mul hAA hP (Finset.prod_nonneg fun v _ => by
            have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin R × Fin R))) =>
              hf0 v rs
            positivity) (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl R n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          have : s062Dl R n ε e0 * θ ^ a ≤ s062Dl R n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          nlinarith
      _ ≤ _ := by
          have : 0 ≤ s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ a := by positivity
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          nlinarith

/-- **Grouping the second configurations by their first set.** -/
theorem s062_sum_first (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => P (ω' D.a0)),
        pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P,
        pr p (fun x => D.Good ω x ∧ Ind S' x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin m → Finset (Fin n) => ω' D.a0)
    (t := (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P)]
  · refine Finset.sum_le_sum fun S' _ => ?_
    refine s062_sum_uniq hp.le hp1.le _ _ _ _ (fun x ω1 h1 ω2 h2 g1 g2 => ?_) (fun x ω1 h1 g1 => ?_)
    · obtain ⟨h1, e1⟩ := mem_filter.1 h1
      obtain ⟨h2, e2⟩ := mem_filter.1 h2
      exact hD.uniq ω1 (mem_filter.1 h1).1 ω2 (mem_filter.1 h2).1 x g1 g2 (e1.trans e2.symm)
    · obtain ⟨h1, e1⟩ := mem_filter.1 h1
      rw [← e1]
      exact fun i hi => hD.good_A ω1 (mem_filter.1 h1).1 x g1 i
        (hD.ind_sub ω1 (mem_filter.1 h1).1 hi)
  · intro ω' hω'
    obtain ⟨hc, hP⟩ := mem_filter.1 hω'
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hP⟩
    exact (s062_mem_cfg.1 hc).1 _

/-- **The close term for one independent set.** -/
theorem s062_close_term (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) {α : ℕ} (hα : (D.A ω).card = α)
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {S' : Finset (Fin n)} (hS' : S'.card = D.s D.a0)
    (htn : 2 * ∑ a, D.s a ≤ n) :
    pr p (fun x => D.Good ω x ∧ Ind S' x) ≤
      (1 - p) ^ α * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) *
        ∏ u ∈ S' \ ω D.a0, ((if u ∈ s062U ω then (1 - p) ^ (ω D.a0 ∩ S').card
          else (1 - p) ^ (2 * (ω D.a0 ∩ S').card)) / s062e0 (1 - p) D.s D.rq) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set S := ω D.a0 with hSdef
  set i := (S ∩ S').card with hi
  set k := D.s D.a0 with hk
  set t := ∑ a, D.s a with ht
  have hSk : S.card = k := (s062_mem_cfg.1 hω).1 _
  have h1 := s062_pr_close_le hp.le hp1.le hω hD.rq_inj (hD.A_sub ω hω) (hD.good_A ω hω)
    (hD.good_E ω hω) S'
  rw [← hq] at h1
  refine h1.trans ?_
  have hcl := s062_card_close (A := D.A ω) (S := S) (U := s062U ω) (S' := S')
    (fun u hu w hw => hD.close ω hω u hu w hw)
  rw [hα] at hcl
  have hSU : S ⊆ s062U ω := s062_sub_U ω D.a0
  have hsd : (S' \ S).card = k - i := by
    have := card_sdiff_add_card_inter S' S
    rw [inter_comm] at this; omega
  have hik : i ≤ k := hSk ▸ card_le_card inter_subset_left
  have htk : k ≤ t := by
    rw [ht, hk]
    exact Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hV : n - t - (k - i) ≤ (univ \ (s062U ω ∪ S')).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h2 : (s062U ω ∪ S').card ≤ (s062U ω).card + (S' \ S).card := by
      calc (s062U ω ∪ S').card = (s062U ω ∪ (S' \ S)).card := by
            congr 1; ext v; simp only [mem_union, mem_sdiff]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · by_cases hv : v ∈ S
                · exact Or.inl (hSU hv)
                · exact Or.inr ⟨h, hv⟩
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr h.1
        _ ≤ _ := card_union_le _ _
    rw [s062_card_U hω] at h2
    omega
  -- the two factors
  have hA : q ^ (D.A ω ∪ S' ×ˢ S').card ≤
      q ^ α * ∏ u ∈ S' \ S, (if u ∈ s062U ω then q ^ i else q ^ (2 * i)) := by
    calc q ^ (D.A ω ∪ S' ×ˢ S').card
        ≤ q ^ (α + ∑ u ∈ S' \ S, (if u ∈ s062U ω then i else 2 * i)) :=
          pow_le_pow_of_le_one hq0.le hq1 hcl
      _ = _ := by
          rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
          congr 1
          exact Finset.prod_congr rfl fun u _ => by split_ifs <;> rfl
  have he : e0 ^ (univ \ (s062U ω ∪ S')).card ≤ e0 ^ (n - t) * ∏ _u ∈ S' \ S, e0⁻¹ := by
    rw [Finset.prod_const, hsd]
    calc e0 ^ (univ \ (s062U ω ∪ S')).card ≤ e0 ^ (n - t - (k - i)) :=
          pow_le_pow_of_le_one he0.le he1 hV
      _ = e0 ^ (n - t) * e0⁻¹ ^ (k - i) := by
          have hnt : k - i ≤ n - t := by omega
          rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
          congr 1; omega
  calc q ^ (D.A ω ∪ S' ×ˢ S').card * e0 ^ (univ \ (s062U ω ∪ S')).card
      ≤ (q ^ α * ∏ u ∈ S' \ S, (if u ∈ s062U ω then q ^ i else q ^ (2 * i))) *
          (e0 ^ (n - t) * ∏ _u ∈ S' \ S, e0⁻¹) :=
        mul_le_mul hA he (by positivity) (by
          have : ∀ u, 0 ≤ (if u ∈ s062U ω then q ^ i else q ^ (2 * i)) := fun u => by
            split_ifs <;> positivity
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun u _ => this u))
    _ = _ := by
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
        congr 1

/-- The weighted count of independent sets meeting `S` in `i` points. -/
lemma s062_close_sum (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) {α : ℕ} (hα : (D.A ω).card = α)
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) (htn : 2 * ∑ a, D.s a ≤ n) (i : ℕ) :
    ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter
        (fun S' => (ω D.a0 ∩ S').card = i), pr p (fun x => D.Good ω x ∧ Ind S' x) ≤
      (1 - p) ^ α * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) *
        (((D.s D.a0).choose i : ℝ) * (((((∑ a, D.s a : ℕ) : ℝ) * (1 - p) ^ i +
          n * (1 - p) ^ (2 * i)) / s062e0 (1 - p) D.s D.rq) ^ (D.s D.a0 - i) /
            (D.s D.a0 - i).factorial)) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  set S := ω D.a0 with hSdef
  have hSk : S.card = D.s D.a0 := (s062_mem_cfg.1 hω).1 _
  set w : Fin n → ℝ := fun u => (if u ∈ s062U ω then q ^ i else q ^ (2 * i)) / e0 with hw
  have hw0 : ∀ u, 0 ≤ w u := fun u => by
    simp only [w]; split_ifs <;> positivity
  have hK : 0 ≤ q ^ α * e0 ^ (n - ∑ a, D.s a) := by positivity
  calc ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter
          (fun S' => (S ∩ S').card = i), pr p (fun x => D.Good ω x ∧ Ind S' x)
      ≤ ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter
          (fun S' => (S ∩ S').card = i), q ^ α * e0 ^ (n - ∑ a, D.s a) * ∏ u ∈ S' \ S, w u := by
        refine Finset.sum_le_sum fun S' hS' => ?_
        obtain ⟨hS'1, hS'2⟩ := mem_filter.1 hS'
        have := s062_close_term D hD hp hp1 hω hα he0 (mem_powersetCard.1 hS'1).2 htn
        rw [hS'2] at this
        exact this
    _ = q ^ α * e0 ^ (n - ∑ a, D.s a) * ∑ S' ∈ (powersetCard (D.s D.a0)
          (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = i), ∏ u ∈ S' \ S, w u := by
        rw [Finset.mul_sum]
    _ ≤ q ^ α * e0 ^ (n - ∑ a, D.s a) * (((D.s D.a0).choose i : ℝ) *
          ((∑ u ∈ univ \ S, w u) ^ (D.s D.a0 - i) / (D.s D.a0 - i).factorial)) :=
        mul_le_mul_of_nonneg_left (s062_sum_meet_le S hSk w hw0) hK
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun u _ => hw0 u)
            ?_ _) (by positivity)) (by positivity)) hK
        calc ∑ u ∈ univ \ S, w u ≤ ∑ u, w u :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hw0 u
          _ ≤ ∑ u : Fin n, ((if u ∈ s062U ω then q ^ i else 0) + q ^ (2 * i)) / e0 :=
              Finset.sum_le_sum fun u _ => by
                simp only [w]
                refine div_le_div_of_nonneg_right ?_ he0.le
                split_ifs <;> simp [pow_nonneg hq0.le]
          _ = ((s062U ω).card * q ^ i + n * q ^ (2 * i)) / e0 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
                Fintype.card_fin]
          _ = _ := by rw [s062_card_U hω]

/-- **The second moment of `W` at a fixed `n`.** -/
theorem s062_ex_W_sq_le (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) :
    ex p (fun x => s062W D x ^ 2) ≤
      (s062Cfg n D.s).card * ((1 - p) ^ (2 * α) *
          s062e0 (1 - p) D.s D.rq ^ (2 * (n - 2 * ∑ a, D.s a)) *
          (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) * s062P n D.s θ +
            s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) +
        (n.choose (D.s D.a0) : ℝ) * ∑ i ∈ Ioc i₁ i₂, ((D.s D.a0).choose i : ℝ) *
          ((n - D.s D.a0).choose (D.s D.a0 - i) : ℝ) * (1 - p) ^ (2 * D.s D.a0 ^ 2 - i ^ 2) +
        ex p (s062W D) / ι * ∑ i ∈ Ioc i₂ (D.s D.a0), ((D.s D.a0).choose i : ℝ) *
          (((((∑ a, D.s a : ℕ) : ℝ) * (1 - p) ^ i + n * (1 - p) ^ (2 * i)) /
            s062e0 (1 - p) D.s D.rq) ^ (D.s D.a0 - i) / (D.s D.a0 - i).factorial) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  set k := D.s D.a0 with hk
  set cfg := s062Cfg n D.s with hcfg
  set iS : Finset (Fin n) → Finset (Fin n) → ℕ := fun S S' => (S ∩ S').card with hiS
  set FarB := q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
    (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * s062P n D.s θ +
      s062Dl R n ε e0 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) with hFarB
  set CS := ∑ i ∈ Ioc i₂ k, (k.choose i : ℝ) *
    (((((∑ a, D.s a : ℕ) : ℝ) * q ^ i + n * q ^ (2 * i)) / e0) ^ (k - i) / (k - i).factorial)
    with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun i _ => by positivity
  set f : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → ℝ :=
    fun ω ω' => pr p (fun x => D.Good ω x ∧ D.Good ω' x) with hf
  have hf0 : ∀ ω ω', 0 ≤ f ω ω' := fun _ _ => pr_nonneg hp.le hp1.le _
  -- the three parts for one `ω`
  have hsplit : ∀ ω, ∑ ω' ∈ cfg, f ω ω' =
      ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' +
      ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' +
      ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' := by
    intro ω
    rw [← Finset.sum_filter_add_sum_filter_not cfg (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁),
      ← Finset.sum_filter_add_sum_filter_not (cfg.filter fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁)
        (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₂), Finset.filter_filter, Finset.filter_filter]
    ring
  -- far
  have hfar : ∀ ω ∈ cfg,
      ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' ≤ FarB := by
    intro ω hω
    calc ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω'
        ≤ ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁),
            q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
              (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
                s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum fun ω' hω' => ?_
          obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
          exact s062_far_pair D hD hp hp1 hω hω'c (hα ω hω) (hα ω' hω'c) x₀ hε0 hε hθ hθ' he0
            (hΛ ω hω ω' hω'c hi)
      _ ≤ ∑ ω' ∈ cfg, q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
              (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
                s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => ?_
          have := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
          have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
          have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
          positivity
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
            (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * ∑ ω' ∈ cfg, θ ^ (s062U ω ∩ s062U ω').card +
              s062Dl R n ε e0 / θ' ^ (x₀ + 1) *
                ∑ ω' ∈ cfg, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ FarB := by
          have h1 := s062_sum_theta D.s hω hθ
          have h2 := s062_sum_theta D.s hω (mul_nonneg hθ (by linarith : (0 : ℝ) ≤ θ'))
          have := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
          have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
          have : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
          rw [hFarB]
          gcongr
  -- the middle and close parts, grouped by the first set
  have hmid1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤
      ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
        pr p (fun x => D.Good ω x ∧ Ind S' x) := fun ω _ =>
    s062_sum_first D hD hp hp1 (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂)
  have hclose1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤ pr p (D.Good ω) / ι * CS := by
    intro ω hω
    refine (s062_sum_first D hD hp hp1
      (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂)).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => iS (ω D.a0) S') (t := Ioc i₂ k)]
    · calc ∑ i ∈ Ioc i₂ k, ∑ S' ∈ ((powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂)).filter
              (fun S' => iS (ω D.a0) S' = i), pr p (fun x => D.Good ω x ∧ Ind S' x)
          ≤ ∑ i ∈ Ioc i₂ k, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => (ω D.a0 ∩ S').card = i), pr p (fun x => D.Good ω x ∧ Ind S' x) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ => pr_nonneg hp.le hp1.le _
            intro S' hS'
            simp only [mem_filter] at hS' ⊢
            exact ⟨hS'.1.1, hS'.2⟩
        _ ≤ ∑ i ∈ Ioc i₂ k, q ^ α * e0 ^ (n - ∑ a, D.s a) * ((k.choose i : ℝ) *
              (((((∑ a, D.s a : ℕ) : ℝ) * q ^ i + n * q ^ (2 * i)) / e0) ^ (k - i) /
                (k - i).factorial)) :=
            Finset.sum_le_sum fun i _ => s062_close_sum D hD hp hp1 hω (hα ω hω) he0 htn i
        _ = q ^ α * e0 ^ (n - ∑ a, D.s a) * CS := by rw [hCS, Finset.mul_sum]
        _ ≤ pr p (D.Good ω) / ι * CS := by
            refine mul_le_mul_of_nonneg_right ?_ hCS0
            rw [le_div_iff₀ hι]
            have := hπ ω hω
            linarith
    · intro S' hS'
      obtain ⟨h1, h2, h3⟩ := by simpa only [mem_filter] using hS'
      have hle : iS (ω D.a0) S' ≤ k := by
        have := card_le_card (inter_subset_right (s₁ := ω D.a0) (s₂ := S'))
        rw [(mem_powersetCard.1 h1).2] at this; exact this
      simp only [Finset.mem_Ioc]
      omega
  -- the middle part, summed over `ω`
  have hmid2 : ∑ ω ∈ cfg, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
        pr p (fun x => D.Good ω x ∧ Ind S' x) ≤
      (n.choose k : ℝ) * ∑ i ∈ Ioc i₁ i₂, (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
        q ^ (2 * k ^ 2 - i ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin m → Finset (Fin n) => ω D.a0)
      (t := powersetCard k (univ : Finset (Fin n)))]
    · calc ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ ω ∈ cfg.filter (fun ω => ω D.a0 = S),
            ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
              pr p (fun x => D.Good ω x ∧ Ind S' x)
          = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              ∑ ω ∈ cfg.filter (fun ω => ω D.a0 = S), pr p (fun x => Ind S' x ∧ D.Good ω x) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_comm' (t' := (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂))
              (s' := fun _ => cfg.filter (fun ω => ω D.a0 = S))]
            · refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun ω _ =>
                pr_congr fun x => and_comm
            · intro ω S'
              constructor
              · rintro ⟨hω, hS'⟩
                have e := (mem_filter.1 hω).2
                rw [e] at hS'
                exact ⟨hω, hS'⟩
              · rintro ⟨hω, hS'⟩
                have e := (mem_filter.1 hω).2
                rw [← e] at hS'
                exact ⟨hω, hS'⟩
        _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              pr p (fun x => Ind S' x ∧ Ind S x) := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => ?_
            refine s062_sum_uniq hp.le hp1.le _ _ _ _ (fun x ω1 h1 ω2 h2 g1 g2 => ?_)
              (fun x ω1 h1 g1 => ?_)
            · obtain ⟨h1, e1⟩ := mem_filter.1 h1
              obtain ⟨h2, e2⟩ := mem_filter.1 h2
              exact hD.uniq ω1 h1 ω2 h2 x g1 g2 (e1.trans e2.symm)
            · obtain ⟨h1, e1⟩ := mem_filter.1 h1
              rw [← e1]
              exact fun i hi => hD.good_A ω1 h1 x g1 i (hD.ind_sub ω1 h1 hi)
        _ = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              q ^ (2 * k ^ 2 - (iS S S') ^ 2) := by
            refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => ?_
            have hSk := (mem_powersetCard.1 hS).2
            have hS'k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
            rw [show (fun x => Ind S' x ∧ Ind S x) = fun x => ∀ i ∈ S ×ˢ S ∪ S' ×ˢ S',
                x i = false from funext fun x => propext (by
                  simp only [Ind, mem_union]; constructor
                  · rintro ⟨h1, h2⟩ i (hi | hi)
                    · exact h2 i hi
                    · exact h1 i hi
                  · intro h; exact ⟨fun i hi => h i (Or.inr hi), fun i hi => h i (Or.inl hi)⟩),
              pr_allFalse]
            congr 1
            have := card_sq_union S S'
            rw [hSk, hS'k] at this
            simp only [iS]
            omega
        _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ i ∈ Ioc i₁ i₂,
              (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * q ^ (2 * k ^ 2 - i ^ 2) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSk := (mem_powersetCard.1 hS).2
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => iS S S') (t := Ioc i₁ i₂)]
            · refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.sum_congr rfl fun S' hS' => by rw [(mem_filter.1 hS').2],
                Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h := card_meet_le (i := i) S hSk
              have hsub : ((powersetCard k (univ : Finset (Fin n))).filter
                  (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂)).filter (fun S' => iS S S' = i) ⊆
                  (powersetCard k (univ : Finset (Fin n))).filter
                    (fun S' => (S ∩ S').card = i) := by
                intro S' hS'; simp only [mem_filter] at hS' ⊢; exact ⟨hS'.1.1, hS'.2⟩
              have := (card_le_card hsub).trans h
              exact_mod_cast this
            · intro S' hS'
              simp only [mem_filter] at hS'
              simp only [Finset.mem_Ioc]
              omega
        _ = _ := by rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    · intro ω hω
      exact mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hω).1 _⟩
  -- assemble
  rw [s062_ex_W_sq, s062_ex_W]
  change ∑ ω ∈ cfg, ∑ ω' ∈ cfg, f ω ω' ≤ _
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' ≤
      cfg.card * FarB := by
    calc _ ≤ ∑ ω ∈ cfg, FarB := Finset.sum_le_sum fun ω hω => hfar ω hω
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have e2 := (Finset.sum_le_sum fun ω hω => hmid1 ω hω).trans hmid2
  have e3 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤ (∑ ω ∈ cfg, pr p (D.Good ω)) / ι * CS := by
    calc _ ≤ ∑ ω ∈ cfg, pr p (D.Good ω) / ι * CS := Finset.sum_le_sum fun ω hω => hclose1 ω hω
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div]
  linarith

end main

end Modal.Random
