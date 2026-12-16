import Maths.Random.S079Asym

/-!
# S64, part 1: the generic second moment with prescribed arrows of both kinds

The generic machinery of S062/S079 (`S062Data`, `S079Valid`, `s079_present_half`) asks that the
arrows of `A ω` be **absent** whenever `G_ω` holds. In the configurations of Theorem 64 some
prescribed arrows are present (the arrows from the seed and its class to the anchor, and the loop
at the anchor, according to the frame). At `p = 1/2` this makes no difference: prescribing the
state of every arrow of a set `K` has probability `2^{-|K|}` whatever the states are, and two
prescriptions on `A ω` and `A ω'` imply one prescription on `A ω ∪ A ω'`.

* `s064_pr_pair_le`: the pair bound `s062_pr_pair_le` with prescribed values, at `p = 1/2`;
* `S064Valid`, `s064_far_pair`, `s064_ratio_le`, `s064_present_half`: copies of `S079Valid`,
  `s079_far_pair`, `s079_ratio_le`, `s079_present_half` (`Maths/Random/S079Pair.lean`,
  `S079Asym.lean`) with `x i = val i` in place of `x i = false`; the proofs are unchanged except
  for the call of the pair bound.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- **Two configurations with prescribed arrows**, at `p = 1/2`: as `s062_pr_pair_le`. -/
theorem s064_pr_pair_le (hph : p = 1 / 2) {s : Fin m → ℕ}
    {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq)
    {A : (Fin m → Finset (Fin n)) → Finset (Fin n × Fin n)}
    (hAU : A ω ⊆ s062U ω ×ˢ s062U ω) (hAU' : A ω' ⊆ s062U ω' ×ˢ s062U ω')
    {G G' : (Fin n × Fin n → Bool) → Prop} {val val' : Fin n × Fin n → Bool}
    (hGA : ∀ x, G x → ∀ i ∈ A ω, x i = val i) (hGE : ∀ x, G x → ∀ v ∉ s062U ω, s062E rq ω v x)
    (hGA' : ∀ x, G' x → ∀ i ∈ A ω', x i = val' i)
    (hGE' : ∀ x, G' x → ∀ v ∉ s062U ω', s062E rq ω' v x) :
    pr p (fun x => G x ∧ G' x) ≤
      (1 - p) ^ (A ω ∪ A ω').card *
        ∏ v ∈ univ \ (s062U ω ∪ s062U ω'),
          (s062e0 (1 - p) s rq ^ 2 +
            ∑ rs : Fin R × Fin R, (1 - p) ^ (s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2).card) := by
  classical
  subst hph
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set g : Fin n × Fin n → Bool := fun i => if i ∈ A ω then val i else val' i with hg
  set V := s062U ω ∪ s062U ω'
  set Vc := univ \ V
  have hVc : ∀ v ∈ Vc, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hmono : pr (1 / 2 : ℝ) (fun x => G x ∧ G' x) ≤
      pr (1 / 2 : ℝ) (fun x => (∀ i ∈ A ω ∪ A ω', x i = g i) ∧
        ∀ v ∈ Vc, s062E rq ω v x ∧ s062E rq ω' v x) := by
    refine pr_mono hp hp1 fun x ⟨hg', hg''⟩ => ⟨fun i hi => ?_, fun v hv => ⟨hGE x hg' v ?_,
      hGE' x hg'' v ?_⟩⟩
    · by_cases h : i ∈ A ω
      · rw [hg]; simp only [h, ↓reduceIte]; exact hGA x hg' i h
      · rw [hg]; simp only [h, ↓reduceIte]
        exact hGA' x hg'' i ((mem_union.1 hi).resolve_left h)
    · exact fun h => hVc v hv (mem_union_left _ h)
    · exact fun h => hVc v hv (mem_union_right _ h)
  refine hmono.trans ?_
  have hdep1 : ∀ v ∈ Vc, DependsOn (fun x => s062E rq ω v x ∧ s062E rq ω' v x) ↑(s062KK V v) :=
    fun v _ => ((s062_dep_E (V := V) rq ω v subset_union_left).and
      (s062_dep_E (V := V) rq ω' v subset_union_right)).mono (by simp)
  have hdep := DependsOn.forall_finset Vc (fun v x => s062E rq ω v x ∧ s062E rq ω' v x)
    (fun v => ↑(s062KK V v)) hdep1
  have hAV : A ω ∪ A ω' ⊆ V ×ˢ V := by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · have := hAU hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hAU' hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_right _ this.1, mem_union_right _ this.2⟩
  have hdepA : DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ A ω ∪ A ω', x i = g i)
      ↑(A ω ∪ A ω') := fun x y h => forall₂_congr fun i hi => by rw [h i hi]
  have hprA : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ i ∈ A ω ∪ A ω', x i = g i) =
      (1 - 1 / 2 : ℝ) ^ (A ω ∪ A ω').card := by
    rw [pr_allEq, Finset.prod_congr rfl fun i _ => (by cases g i <;> norm_num [af] :
      af (1 / 2 : ℝ) (g i) = 1 - 1 / 2), Finset.prod_const]
  rw [pr_and hdepA hdep, hprA, pr_forall_finset Vc
    (fun v x => s062E rq ω v x ∧ s062E rq ω' v x) (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => s062_pr_EE_le hp hp1 hω hω' hrq (fun h => hVc v hv (mem_union_left _ h))
        (fun h => hVc v hv (mem_union_right _ h))) (pow_nonneg (by norm_num) _)
  · exact Set.disjoint_iUnion₂_right.2 fun v hv =>
      Finset.disjoint_coe.2 (s062_KK_disj_A hAV (hVc v hv))

/-- The properties of a configuration used for the far pairs: as `S079Valid`, but the arrows
of `A ω` have prescribed values (not necessarily absent). -/
structure S064Valid (D : S062Data n m R) : Prop where
  rq_inj : Function.Injective D.rq
  A_sub : ∀ ω, D.A ω ⊆ s062U ω ×ˢ s062U ω
  good_A : ∀ ω ∈ s062Cfg n D.s, ∃ val : Fin n × Fin n → Bool,
    ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = val i
  good_E : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ v ∉ s062U ω, s062E D.rq ω v x

section main

variable (D : S062Data n m R)

theorem s064_far_pair (hD : S064Valid D) (hp : 0 < p) (hp1 : p < 1) (hph : p = 1 / 2)
    {ω ω' : Fin m → Finset (Fin n)}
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
  obtain ⟨val, hval⟩ := hD.good_A ω hω
  obtain ⟨val', hval'⟩ := hD.good_A ω' hω'
  have h1 := s064_pr_pair_le hph hω hω' hD.rq_inj (hD.A_sub ω) (hD.A_sub ω')
    hval (hD.good_E ω hω) hval' (hD.good_E ω' hω')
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

/-- **The second-moment ratio at a fixed `n`.** -/
theorem s064_ratio_le (hD : S064Valid D) (hp : 0 < p) (hp1 : p < 1) (hph : p = 1 / 2)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (far : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop) [DecidableRel far]
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, far ω ω' →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hclose : ∀ ω ∈ s062Cfg n D.s, ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => ¬ far ω ω'),
      pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤ pr p (D.Good ω) * Cl)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      Cl / s062Elow p D α ι := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  have htR : ((t : ℕ) : ℝ) = ∑ a, (D.s a : ℝ) := by rw [ht]; push_cast; rfl
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) ht2
    exact_mod_cast this
  have htn' : t < n := by
    have : ((t : ℕ) : ℝ) < n := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; push_cast; exact_mod_cast hn1
      · have : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast h
          nlinarith
        linarith
    exact_mod_cast this
  set π := q ^ α * ι * e0 ^ (n - t) with hπdef
  have hπ0 : 0 < π := by positivity
  set N := ((s062Cfg n D.s).card : ℝ) with hN
  set Cp := ∏ a, (n.choose (D.s a) : ℝ) with hCp
  have hCp0 : 0 < Cp := Finset.prod_pos fun a _ => by
    have : D.s a ≤ n := (Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _)
      (mem_univ a)).trans htn'.le
    exact_mod_cast Nat.choose_pos this
  have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one (by exact_mod_cast hn1)]; exact ht2
  have hNge := s062_card_cfg_ge D.s hn1
  rw [← hCp, ← htR] at hNge
  have hN0 : 0 < N := lt_of_lt_of_le (mul_pos hCp0 hfrac) hNge
  have hEW : N * π ≤ ex p (s062W D) := by
    rw [s062_ex_W]
    calc N * π = ∑ ω ∈ s062Cfg n D.s, π := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω => hπ ω hω
  have hEW0 : 0 < ex p (s062W D) := lt_of_lt_of_le (mul_pos hN0 hπ0) hEW
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set FarB := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (D1 * s062P n D.s θ + D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) with hFarB
  set cfg := s062Cfg n D.s with hcfg
  set f : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → ℝ :=
    fun ω ω' => pr p (fun x => D.Good ω x ∧ D.Good ω' x) with hf
  -- the far pairs of one `ω`
  have hfar : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'), f ω ω' ≤ FarB := by
    intro ω hω
    calc ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'), f ω ω'
        ≤ ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'),
            q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
              (D1 * θ ^ (s062U ω ∩ s062U ω').card +
                D2 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum fun ω' hω' => ?_
          obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
          exact s064_far_pair D hD hp hp1 hph hω hω'c (hα ω hω) (hα ω' hω'c) x₀ hε0 hε hθ hθ' he0
            (hΛ ω hω ω' hω'c hi)
      _ ≤ ∑ ω' ∈ cfg, q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
              (D1 * θ ^ (s062U ω ∩ s062U ω').card +
                D2 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => ?_
          positivity
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (D1 * ∑ ω' ∈ cfg, θ ^ (s062U ω ∩ s062U ω').card +
              D2 / θ' ^ (x₀ + 1) * ∑ ω' ∈ cfg, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ FarB := by
          have h1 := s062_sum_theta D.s hω hθ
          have h2 := s062_sum_theta D.s hω hθθ
          rw [hFarB]
          gcongr
  -- the second moment
  have hmain : ex p (fun x => s062W D x ^ 2) ≤ N * FarB + ex p (s062W D) * Cl := by
    rw [s062_ex_W_sq, s062_ex_W, Finset.sum_mul]
    have hN' : N * FarB = ∑ _ω ∈ cfg, FarB := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hN', ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [← Finset.sum_filter_add_sum_filter_not cfg (fun ω' => far ω ω')]
    exact add_le_add (hfar ω hω) (hclose ω hω)
  -- the far part of the ratio
  have hP1 := s062_P_le D.s hθ htn'
  have hP2 := s062_P_le D.s hθθ htn'
  rw [← hCp, ← ht, ← htR] at hP1 hP2
  set Q1 := (((n : ℝ) + (t : ℝ) * θ) / ((n - t : ℕ) : ℝ)) ^ t
  set Q2 := (((n : ℝ) + (t : ℝ) * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
  have hnt0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  have hQ1 : 0 ≤ Q1 := by positivity
  have hQ2 : 0 ≤ Q2 := by positivity
  have he2t : e0 ^ (2 * (n - 2 * t)) = e0 ^ (2 * (n - t)) * e0⁻¹ ^ (2 * t) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
    congr 1; omega
  have hFar : N * FarB / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * FarB := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * FarB / ex p (s062W D) ^ 2
        ≤ N * FarB / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity) (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hFarB, hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hcl : ex p (s062W D) * Cl / ex p (s062W D) ^ 2 ≤ Cl / s062Elow p D α ι := by
    rw [show ex p (s062W D) * Cl / ex p (s062W D) ^ 2 = Cl / ex p (s062W D) by field_simp]
    refine div_le_div_of_nonneg_left hCl (by unfold s062Elow; positivity) ?_
    unfold s062Elow; exact hEW
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * FarB + ex p (s062W D) * Cl) / ex p (s062W D) ^ 2 :=
        div_le_div_of_nonneg_right hmain (by positivity)
    _ = N * FarB / ex p (s062W D) ^ 2 + ex p (s062W D) * Cl / ex p (s062W D) ^ 2 := by
        rw [add_div]
    _ ≤ _ := add_le_add hFar hcl

end main

variable {m R : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Presence at `p = 1/2` from configurations determined by one set.** -/
theorem s064_present_half {F : Type*} (RF : F → F → Prop) (D : (n : ℕ) → S062Data n m R)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) (α : ℕ → ℕ) (ι : ℕ → ℝ) (Cl : ℕ → ℝ)
    (far : (n : ℕ) → (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop)
    [∀ n, DecidableRel (far n)] {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, S064Valid (D n))
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card)
    (hCl0 : ∀ᶠ n in atTop, 0 ≤ Cl n)
    (hclose : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s,
      ∑ ω' ∈ (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω'),
        pr (1 / 2) (fun x => (D n).Good ω x ∧ (D n).Good ω' x) ≤ pr (1 / 2) ((D n).Good ω) * Cl n)
    (hE : ∀ᶠ n in atTop, 0 < s062Elow (1 / 2) (D n) (α n) (ι n))
    (hClE : Tendsto (fun n => Cl n / s062Elow (1 / 2) (D n) (α n) (ι n)) atTop (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set G := fun n : ℕ => s079G R K (s059L n) (ι n) + Cl n / Elow n with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 / 32) (by norm_num) (8 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 / 160)
      (by positivity)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (8 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 32 * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 / 160 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have := hA.add hClE
    have h10 : (1 : ℝ) + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => rfl
  refine s062_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap ?_ G ?_ hG1 hEv
  · -- `E W > 0`
    filter_upwards [hE, hπ] with n hpos hπn
    calc 0 < Elow n := hpos
      _ ≤ ex (1 / 2) (s062W (D n)) := by
          rw [s062_ex_W]
          simp only [Elow, s062Elow]
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ω hω => hπn ω hω
  · -- the ratio is at most `G`
    have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
    have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
    have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
    have e4 := s062_ev_small 2 (b := 3 / 160) (by norm_num) (8 * K ^ 2) (c := 1) one_pos
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hCl0, hclose, hE, e1, e2, e3, e4, e7,
      eventually_ge_atTop 1] with n hv hαn hι0n hπn htn hεn hΛn hCl0n hclosen hEn h1 h2 h3 h4 h7 hn
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set e0 := s062e0 (1 - 1 / 2) (D n).s (D n).rq with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have ht2 : (t : ℝ) ^ 2 < n := by
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have h2' : K ^ 2 * L ^ 2 ≤ 1 / 2 * n := by
        rw [← hinv] at h2
        have hn' : (n : ℝ) ≠ 0 := hn0.ne'
        calc K ^ 2 * L ^ 2 = K ^ 2 * (L ^ 2 * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
          _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith
    have h2t : 2 * t ≤ n := by
      have : 2 * (t : ℝ) ≤ n := by
        have h3' : 2 * K * L ≤ 1 / 2 * n := by
          rw [← hinv] at h3
          have hn' : (n : ℝ) ≠ 0 := hn0.ne'
          calc 2 * K * L = 2 * K * (L * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
            _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h3 hn0.le
        nlinarith
      exact_mod_cast this
    -- `e₀`
    set ε := K * L / n with hεdef
    have hε0 : 0 ≤ ε := by positivity
    have hx : (R : ℝ) * ε ≤ 1 / 2 := by
      rw [hεdef, div_eq_mul_inv, hinv]
      have : (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) ≤ 4 * R * K * (L * (2 : ℝ) ^ (-L)) := by
        have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
        nlinarith
      linarith
    have he0ge : 1 - R * ε ≤ e0 := s062_e0_ge (by norm_num) (by norm_num) _ _ hεn
    have he0h : 1 / 2 ≤ e0 := by linarith
    have he0 : 0 < e0 := by linarith
    have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
    -- the ratio bound
    have hθ : 0 ≤ s079θ n := by unfold s079θ; positivity
    have hθ' : 1 ≤ s079θ' n := by
      unfold s079θ'; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := s064_ratio_le (D n) hv (by norm_num) (by norm_num) rfl hαn hι0n hπn he0 (s062x0 n)
      hε0 hεn hθ hθ' (far n) hΛ' hCl0n hclosen h2t ht2
    refine hr.trans ?_
    simp only [G, s079G]
    rw [← he0def]
    -- the pieces
    have hp1 : e0⁻¹ ^ (2 * t) ≤ Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) := by
      have hxR : (R : ℝ) * ε ≤ 1 / 2 := hx
      have h1' : e0⁻¹ ≤ (1 - R * ε)⁻¹ := inv_anti₀ (by nlinarith) he0ge
      have h2' := s062_inv_le_exp (by positivity) hxR
      calc e0⁻¹ ^ (2 * t) ≤ (Real.exp (2 * (R * ε))) ^ (2 * t) :=
            pow_le_pow_left₀ (by positivity) (h1'.trans h2') _
        _ = Real.exp (4 * t * (R * ε)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            rw [hεdef, div_eq_mul_inv, hinv]
            have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
            have e : 4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) =
                4 * (K * L) * (R * (K * L * (2 : ℝ) ^ (-L))) := by ring_nf
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) this
    have hp2 : (t : ℝ) ^ 2 / n ≤ K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
      rw [div_eq_mul_inv, hinv]
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have e : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        ring_nf
      rw [e]; exact mul_le_mul_of_nonneg_right this h2L.le
    have hb1 : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) < 1 := by
      have : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-L)) := by
        ring_nf
      rw [this]; linarith
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by linarith
    -- `D₁`
    have hD1 : s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 ≤
        Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have hx0 : (2 : ℝ) ^ s062x0 n ≤ (2 : ℝ) ^ (L / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, hεdef]
      have hnε : (n : ℝ) * (K * L / n) ^ 2 = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        rw [← hinv]; field_simp
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ((K * L / n) ^ 2 * 2 ^ s062x0 n) / e0 ^ 2)
          = (R : ℝ) ^ 2 * ((n : ℝ) * (K * L / n) ^ 2) * 2 ^ s062x0 n * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 2) * 4 := by
            rw [hnε]; gcongr
        _ = 4 * R ^ 2 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L / 2))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `Q₁`
    have hnt : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * t : ℝ) ≤ n := by exact_mod_cast h2t
      linarith
    have hntpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by linarith
    have hQ : ∀ z : ℝ, 0 ≤ z → (((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (2 * t * (t * z + t) / n) := by
      intro z hz
      have e : ((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ) = 1 + (t * z + t) / ((n - t : ℕ) : ℝ) := by
        have hne : ((n - t : ℕ) : ℝ) ≠ 0 := hntpos.ne'
        field_simp
        rw [Nat.cast_sub (by omega)]; ring
      rw [e]
      refine (one_add_pow_le_exp (by positivity) t).trans (Real.exp_le_exp.2 ?_)
      have : (t * z + t) / ((n - t : ℕ) : ℝ) ≤ 2 * ((t * z + t) / n) := by
        rw [div_le_iff₀ hntpos]
        rw [show 2 * ((t * z + t) / (n : ℝ)) * ((n - t : ℕ) : ℝ) =
          (t * z + t) * (2 * ((n - t : ℕ) : ℝ) / n) by field_simp]
        have : 1 ≤ 2 * ((n - t : ℕ) : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
        have h0 : 0 ≤ (t : ℝ) * z + t := by positivity
        nlinarith
      rw [show 2 * (t : ℝ) * (t * z + t) / n = t * (2 * ((t * z + t) / n)) by ring]
      exact mul_le_mul_of_nonneg_left this ht0
    have hθ2 : s079θ n + 1 ≤ 4 * (2 : ℝ) ^ (31 / 32 * L) := s079_θ_le hL0
    have hQ1 : (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 32 * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s079θ n + t) / n = 2 * t ^ 2 * (s079θ n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s079θ n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ (31 / 32 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (31 / 32 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `D₂ Q₂ / θ'^{x₀+1}`
    have hD2 : s062Dl R n ε e0 ≤ Real.exp (4 * R ^ 2 * K * L) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ε / e0 ^ 2) = (R : ℝ) ^ 2 * (n * ε) * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K * L) * 4 := by
            rw [hεdef, show (n : ℝ) * (K * L / n) = K * L by field_simp]; gcongr
        _ = _ := by ring
    have hQ2 : (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s079θ n * s079θ' n) + t) / n =
          2 * t ^ 2 * (s079θ n * s079θ' n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s079θ n * s079θ' n + 1 ≤ 4 * (2 : ℝ) ^ (157 / 160 * L) := s079_θθ_le hL0
      calc 2 * (t : ℝ) ^ 2 * (s079θ n * s079θ' n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ (157 / 160 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (157 / 160 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 160 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 / 160 * L ^ 2) ≤ s079θ' n ^ (s062x0 n + 1) := by
      unfold s079θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : L / 80 * (L / 2) ≤ L / 80 * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have := mul_le_mul_of_nonneg_left this hl2.le
      push_cast at this ⊢
      nlinarith
    have hp6 : s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 160 * L ^ 2) := by
      have hpos : 0 < s079θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 / 160 * L ^ 2) * Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elow n := by
      simp only [Elow, s062Elow]; positivity
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 32 * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 160 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s079θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have e_cl : Cl n / s062Elow (1 / 2) (D n) (α n) (ι n) = Cl n / Elow n := rfl
    rw [e_cl]
    linarith


end Modal.Random
