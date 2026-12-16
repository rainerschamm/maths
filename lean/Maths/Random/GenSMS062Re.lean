import Maths.Random.GenSMS062

/-!
# GenSM, part 4: `s062_present_half` re-derived through the framework

A verbatim copy of the second-moment chain of `Maths/Random/S062Moment.lean` (section `main`),
`Maths/Random/S062Ratio.lean` (section `ratio`) and `Maths/Random/S062Asym.lean`
(`s062_present_half`), with the theorems renamed `gsm062r_…` and the four probabilistic inputs
replaced by their framework versions (`Maths/Random/GenSMS062.lean`):
`s062_pr_pair_le` ↦ `gsm062_pr_pair_le`, `s062_pr_close_le` ↦ `gsm062_pr_close_le`,
`s062_sum_uniq` ↦ `gsm062_sum_uniq`, `s062_present_of_ratio` ↦ `gsm062_present_of_ratio`.
The counting and real-number lemmas and the definitions (`S062Data`, `s062W`, `s062Mid`,
`s062Close`, `s062Elow`, `s062G`, …) are the old ones, imported. So `gsm062r_present_half` has
exactly the statement of `s062_present_half`, and its independence bounds (pairs, close pairs)
and its uniqueness step go through `GenSM` (linearity of expectation, `s062_ex_W`/`s062_ex_W_sq`,
is reused). `gsm062r_present30639_half` re-derives frame 30639 from it.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {n m R : ℕ} {p : ℝ}

section main

variable (D : S062Data n m R)

/-- **A far pair.** -/
theorem gsm062r_far_pair (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω ω' : Fin m → Finset (Fin n)}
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
  have h1 := gsm062_pr_pair_le hp.le hp1.le hD hω hω'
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
theorem gsm062r_sum_first (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => P (ω' D.a0)),
        pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P,
        pr p (fun x => D.Good ω x ∧ Ind S' x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin m → Finset (Fin n) => ω' D.a0)
    (t := (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P)]
  · refine Finset.sum_le_sum fun S' _ => ?_
    refine gsm062_sum_uniq hp.le hp1.le _ _ _ _ (fun x ω1 h1 ω2 h2 g1 g2 => ?_)
      (fun x ω1 h1 g1 => ?_)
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
theorem gsm062r_close_term (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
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
  have h1 := gsm062_pr_close_le hp.le hp1.le hD hω S'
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
            congr 1; ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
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
lemma gsm062r_close_sum (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) {ω : Fin m → Finset (Fin n)}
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
        have := gsm062r_close_term D hD hp hp1 hω hα he0 (mem_powersetCard.1 hS'1).2 htn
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
theorem gsm062r_ex_W_sq_le (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1)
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
          exact gsm062r_far_pair D hD hp hp1 hω hω'c (hα ω hω) (hα ω' hω'c) x₀ hε0 hε hθ hθ' he0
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
    gsm062r_sum_first D hD hp hp1 (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂)
  have hclose1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤ pr p (D.Good ω) / ι * CS := by
    intro ω hω
    refine (gsm062r_sum_first D hD hp hp1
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
            Finset.sum_le_sum fun i _ => gsm062r_close_sum D hD hp hp1 hω (hα ω hω) he0 htn i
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
            refine gsm062_sum_uniq hp.le hp1.le _ _ _ _ (fun x ω1 h1 ω2 h2 g1 g2 => ?_)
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

section ratio

variable (D : S062Data n m R)

/-- **The ratio at a fixed `n`.** -/
theorem gsm062r_ratio_le (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      s062Mid p n (D.s D.a0) i₁ i₂ / ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a))) ^ 2 +
      s062Close p n (D.s D.a0) (∑ a, D.s a) i₂ (s062e0 (1 - p) D.s D.rq) /
        (ι * ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)))) := by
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
  have hmain := gsm062r_ex_W_sq_le D hD hp hp1 hα hι hπ he0 x₀ i₁ i₂ hε0 hε hθ hθ' hΛ htn
  rw [← hq, ← he0def, ← hN, ← ht] at hmain
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set Mid := s062Mid p n (D.s D.a0) i₁ i₂
  set Cl := s062Close p n (D.s D.a0) t i₂ e0
  have hMid0 : 0 ≤ Mid := by
    unfold Mid s062Mid
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hCl0 : 0 ≤ Cl := Finset.sum_nonneg fun i _ => by positivity
  have hmain' : ex p (fun x => s062W D x ^ 2) ≤
      N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + Mid + ex p (s062W D) / ι * Cl := by
    convert hmain using 3 <;> rfl
  -- the far part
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
  have hfar : N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2
        ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity)
            (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hmid : Mid / ex p (s062W D) ^ 2 ≤ Mid / (N * π) ^ 2 :=
    div_le_div_of_nonneg_left hMid0 (by positivity) (pow_le_pow_left₀ (by positivity) hEW 2)
  have hcl : ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 ≤ Cl / (ι * (N * π)) := by
    rw [show ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 = Cl / (ι * ex p (s062W D)) by
      field_simp]
    exact div_le_div_of_nonneg_left hCl0 (by positivity) (mul_le_mul_of_nonneg_left hEW hι.le)
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + Mid + ex p (s062W D) / ι * Cl) /
          ex p (s062W D) ^ 2 := div_le_div_of_nonneg_right hmain' (by positivity)
    _ = N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 +
        Mid / ex p (s062W D) ^ 2 + ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 := by
        rw [add_div, add_div]
    _ ≤ _ := by
        have := add_le_add (add_le_add hfar hmid) hcl
        convert this using 2

end ratio

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **Presence at `p = 1/2` from a determined configuration.** -/
theorem gsm062r_present_half {F : Type*} (RF : F → F → Prop) (D : (n : ℕ) → S062Data n m R)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) (α : ℕ → ℕ) (ι : ℕ → ℝ) (i₁ i₂ : ℕ → ℕ)
    {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, (D n).Valid)
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
      (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s062θ n ^ (s062U ω ∩ s062U ω').card)
    (hi₂ : ∀ᶠ n in atTop, 3 / 5 * s059L n ≤ i₂ n)
    (hE : Tendsto (fun n => s062Elow (1 / 2) (D n) (α n) (ι n)) atTop atTop)
    (hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      s062Elow (1 / 2) (D n) (α n) (ι n) ^ 2) atTop (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set Mid := fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) with hMiddef
  set G := fun n : ℕ => s062G R K (s059L n) (ι n) (Mid n) (Elow n) with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 / 5) (by norm_num) (4 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 / 20)
      (by positivity)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (4 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 5 * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 / 20 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have hB : Tendsto (fun n => 2 / (ι n * Elow n)) atTop (𝓝 0) := by
      have := (hι.pos_mul_atTop one_pos hE)
      exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop this
    have := (hA.add hMid).add hB
    have h10 : (1 : ℝ) + 0 + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => rfl
  refine gsm062_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap ?_ G ?_ hG1 hEv
  · -- `E W > 0`
    filter_upwards [hE.eventually_gt_atTop 0, hπ] with n hpos hπn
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
    have e4 := s062_ev_small 2 (b := 1 / 10) (by norm_num) (4 * K ^ 2) (c := 1) one_pos
    have e5 := s062_ev_small 2 (b := 3 / 5) (by norm_num) (2 * K ^ 2) (c := 1 / 4) (by norm_num)
    have e6 := s062_ev_small 1 (b := 1 / 5) (by norm_num) (2 * K) (c := 1 / 4) (by norm_num)
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hi₂, e1, e2, e3, e4, e5, e6, e7,
      eventually_ge_atTop 1] with n hv hαn hι0n hπn htn hεn hΛn hi₂n h1 h2 h3 h4 h5 h6 h7 hn
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set k := (D n).s (D n).a0 with hkdef
    set e0 := s062e0 (1 - 1 / 2) (D n).s (D n).rq with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
    have hkt : (k : ℝ) ≤ t := by
      have : k ≤ t := Finset.single_le_sum (f := (D n).s) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact_mod_cast this
    have hkK : (k : ℝ) ≤ K * L := hkt.trans htn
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
    have hθ : 0 ≤ s062θ n := by unfold s062θ; positivity
    have hθ' : 1 ≤ s062θ' n := by
      unfold s062θ'; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
        (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s062θ n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := gsm062r_ratio_le (D n) hv (by norm_num) (by norm_num) hαn hι0n hπn he0 (s062x0 n)
      (i₁ n) (i₂ n) hε0 hεn hθ hθ' hΛ' h2t ht2
    refine hr.trans ?_
    simp only [G, s062G]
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
    have hθ2 : s062θ n + 1 ≤ 2 * (2 : ℝ) ^ (4 / 5 * L) := by
      unfold s062θ
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (4 / 5 * L) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hQ1 : (((n : ℝ) + t * s062θ n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 5 * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s062θ n + t) / n = 2 * t ^ 2 * (s062θ n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s062θ n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ (4 / 5 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (4 / 5 * L) * (2 : ℝ) ^ (-L))) := by ring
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
    have hQ2 : (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s062θ n * s062θ' n) + t) / n =
          2 * t ^ 2 * (s062θ n * s062θ' n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s062θ n * s062θ' n + 1 ≤ 2 * (2 : ℝ) ^ (9 / 10 * L) := by
        unfold s062θ s062θ'
        rw [← Real.rpow_add (by norm_num)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 * L) := Real.one_le_rpow (by norm_num) (by positivity)
        have e2 : 4 / 5 * L + L / 10 = 9 / 10 * L := by ring
        rw [e2]; linarith
      calc 2 * (t : ℝ) ^ 2 * (s062θ n * s062θ' n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ (9 / 10 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (9 / 10 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 10 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 / 20 * L ^ 2) ≤ s062θ' n ^ (s062x0 n + 1) := by
      unfold s062θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : L / 10 * (L / 2) ≤ L / 10 * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have := mul_le_mul_of_nonneg_left this hl2.le
      push_cast at this ⊢
      nlinarith
    have hp6 : s062Dl R n ε e0 / s062θ' n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 20 * L ^ 2) := by
      have hpos : 0 < s062θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s062θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 / 20 * L ^ 2) * Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- the close term
    have hcl : s062Close (1 / 2) n k t (i₂ n) e0 ≤ 2 := by
      refine s062_close_le_two hn hK he0h hkK htn hi₂n ?_
      simp only [pow_one]
      linarith
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elow n := by
      simp only [Elow, s062Elow]; positivity
    have hMid0 : 0 ≤ Mid n := by
      simp only [Mid, s062Mid]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s062θ n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s062θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 5 * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 20 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s062θ n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s062θ' n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s062θ n * s062θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s062θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have hT3 : s062Close (1 / 2) n k t (i₂ n) e0 / (ι n * Elow n) ≤ 2 / (ι n * Elow n) := by
      gcongr
    have e_mid : s062Mid (1 / 2) n k (i₁ n) (i₂ n) /
        ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t))) ^ 2 =
        Mid n / Elow n ^ 2 := rfl
    have e_cl : s062Close (1 / 2) n k t (i₂ n) e0 /
        (ι n * ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t)))) =
        s062Close (1 / 2) n k t (i₂ n) e0 / (ι n * Elow n) := rfl
    rw [e_mid, e_cl]
    linarith


end Modal.GenSM
