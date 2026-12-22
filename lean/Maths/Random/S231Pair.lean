import Maths.Random.S231Defs

/-!
# S231, part 2: pairs of configurations (Lemma 3 of Theorem 229 for the siblings)

For two configurations `ω = (D₀, E₀, {p}, {q})`, `ω' = (D₀', E₀', {p'}, {q'})`, `i = |D ∩ D'|`,
and the events `F_ω = s231_spec f ω`:

* `s231_far_pair` (`i ≤ i₀`): the bound of `s235_far_pair` (Theorem 235) with a factor `2`
  (the two prescribed present arrows may coincide);
* `s231_core_pair`, `s231_close_pair`: `P(F_ω ∩ "κ independent" ∩ "the arrows of X are absent")`
  for a set `X` of arrows from points outside `U ∪ κ`;
* `s231_one_eq`, `s231_ext_key`: `F_ω` determines `E₀` from `D` and `q`, so for a given frame at
  most one configuration with given `(D, p, q)` holds; `s231_key_event`: then `D` is independent
  and `q` has no arrow into `D \ {p}`;
* `s231_same_t`, `s231_same_f` (`D' = D`, `ω' ≠ ω`): for `τ₂''` the set `E` agrees and a row
  of `p'` or `q'` into `E₀` is new; for `τ₂'` the point `q'` lies outside `U` and has no arrow
  into `(D \ {p'}) ∪ E₀`.

The second and third items replace "`F_ω'` determines `E'`, so at most `k m` configurations
share a `D'`" of Theorems 229 and 235: for `τ₂'` the point `q' = r'` may be any of the `n`
points, and its `k - 1` absent arrows into `D'` pay for the choice.
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235

variable {n : ℕ}

lemma s231_delta_eq (f : Bool) (ω ω' : Fin 4 → Finset (Fin n)) (v : Fin n) :
    gsm_delta (1 / 2) (s231_spec f ω) (s231_spec f ω') v =
      gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v := rfl

section basic

variable {k m : ℕ} {f : Bool} {ω ω' : Fin 4 → Finset (Fin n)}

/-- A prescribed absent arrow. -/
lemma s231_neg_false {x : Fin n × Fin n → Bool} (h : (s231_spec f ω).Holds x) {a b : Fin n}
    (h1 : (a, b) ∈ s235_Neg ω) (h2 : (a, b) ∉ s231_arr f ω) : x (a, b) = false :=
  h.1.2 _ (mem_sdiff.2 ⟨h1, h2⟩)

/-- `F_ω` determines `E₀` from `D` and `q`. -/
lemma s231_one_eq (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s231_spec f ω).Holds x) : ω 1 = s229b_Eset (s235_D ω) x \ ω 3 := by
  have hDE := Finset.disjoint_left.1 (s235_disj_DE hω)
  have h13 := Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide))
  have h12 := Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 2) (by decide))
  ext v
  simp only [s229b_Eset, mem_sdiff, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    refine ⟨⟨fun h0 => hDE h0 (s235_mem_E.2 (Or.inl hv)), fun d hd => ?_⟩, h13 hv⟩
    refine s231_neg_false h (s235_UD_neg (s062_sub_U ω 1 hv) hd) fun ha => ?_
    rcases s231_mem_arr.1 ha with ⟨-, ha', -⟩ | ⟨-, ha', -⟩
    · exact h12 hv ha'
    · exact h13 hv ha'
  · rintro ⟨⟨hvD, hvno⟩, hv3⟩
    by_contra hv1
    have hvU : v ∉ s062U ω := by
      rw [s229b_mem_U]
      rintro (h0 | h0 | h0 | h0)
      · exact hvD (s235_mem_D.2 (Or.inl h0))
      · exact hv1 h0
      · exact hvD (s235_mem_D.2 (Or.inr h0))
      · exact hv3 h0
    obtain ⟨i, hi, hx⟩ := h.2 v (0 : Fin 1) (by
      change (0 : Fin 1) ∈ (s235_spec ω).act v
      rw [s235_act_out hvU]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    have := hvno i.2 hi2
    rw [← hi1, hx] at this
    exact Bool.noConfusion this

/-- For a given frame at most one configuration with given `(D, {p}, {q})` holds. -/
lemma s231_ext_key (hω : ω ∈ s062Cfg n (s235_sz k m)) (hω' : ω' ∈ s062Cfg n (s235_sz k m))
    {x : Fin n × Fin n → Bool} (h : (s231_spec f ω).Holds x) (h' : (s231_spec f ω').Holds x)
    (hD : s235_D ω' = s235_D ω) (h2 : ω' 2 = ω 2) (h3 : ω' 3 = ω 3) : ω' = ω := by
  refine s235_ext hω hω' hD ?_ h2 h3
  unfold s235_E
  rw [s231_one_eq hω h, s231_one_eq hω' h', hD, h3]

/-- On `F_ω` the set `D` is independent and `q` has no arrow into `D \ {p}`. -/
lemma s231_key_event (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s231_spec f ω).Holds x) :
    (s229b_ind (s235_D ω)).Pre x ∧ ∀ i ∈ ω 3 ×ˢ (s235_D ω \ ω 2), x i = false := by
  have hDE := Finset.disjoint_left.1 (s235_disj_DE hω)
  refine ⟨⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩, ?_⟩
  · have hi' : i ∈ s235_D ω ×ˢ s235_D ω := hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi'
    refine s231_neg_false (a := i.1) (b := i.2) h (s235_UD_neg (s235_D_sub_U ω h1) h2)
      fun ha => ?_
    rcases s231_mem_arr.1 ha with ⟨-, -, hb⟩ | ⟨-, ha', -⟩
    · exact hDE h2 (s235_mem_E.2 (Or.inr hb))
    · exact hDE h1 (s235_mem_E.2 (Or.inr ha'))
  · rintro ⟨a, b⟩ hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    obtain ⟨hbD, hb2⟩ := mem_sdiff.1 h2
    refine s231_neg_false h (s235_UD_neg (s062_sub_U ω 3 h1) hbD) fun ha => ?_
    rcases s231_mem_arr.1 ha with ⟨-, -, hb⟩ | ⟨-, -, hb⟩
    · exact hDE hbD (s235_mem_E.2 (Or.inr hb))
    · exact hb2 hb

end basic

/-! ## Far pairs -/

section far

variable {k m : ℕ} {f : Bool} {ω ω' : Fin 4 → Finset (Fin n)}

/-- **Far pairs**: the bound of Theorem 235 with a factor `2`. -/
theorem s231_far_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) {i0 : ℕ}
    (hi : (s235_D ω ∩ s235_D ω').card ≤ i0) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m ^ 2 * (2 * ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card) *
        (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
          (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m)) := by
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have h0' := gsm_pr_pair_ratio (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s231_spec f ω)
    (s231_spec f ω') (s231_valid f ω) (s231_valid f ω') (s235_pr_E_pos hk hω)
    (s235_pr_E_pos hk hω')
  rw [s231_pr_core hω hk hm, s231_pr_core hω' hk hm] at h0'
  have h : pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m * s235_pi n k m *
        ((((1 / 2 : ℝ)) ^ (s231_arr f ω ∩ s231_arr f ω').card)⁻¹ *
          (((1 - 1 / 2 : ℝ)) ^
            ((s235_Neg ω \ s231_arr f ω) ∩ (s235_Neg ω' \ s231_arr f ω')).card)⁻¹) *
        (∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
          (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
            (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v)))) /
        ((∏ v ∈ (s235_spec ω').U \ (s235_spec ω).U, pr (1 / 2) ((s235_spec ω).E v)) *
          ∏ v ∈ (s235_spec ω).U \ (s235_spec ω').U, pr (1 / 2) ((s235_spec ω').E v)) := h0'
  refine h.trans ?_
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 := by positivity
    linarith
  -- the overlap factor
  have h1 : (((1 / 2 : ℝ)) ^ (s231_arr f ω ∩ s231_arr f ω').card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^
        ((s235_Neg ω \ s231_arr f ω) ∩ (s235_Neg ω' \ s231_arr f ω')).card)⁻¹ ≤
      2 * ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
    have hP : (s231_arr f ω ∩ s231_arr f ω').card ≤ 1 :=
      (card_le_card inter_subset_left).trans (le_of_eq (s231_card_arr hω))
    have hN : ((s235_Neg ω \ s231_arr f ω) ∩ (s235_Neg ω' \ s231_arr f ω')).card ≤
        (i0 + 4) * (s062U ω ∩ s062U ω').card :=
      (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
        ((s235_card_negInter hω hω').trans (Nat.mul_le_mul_right _ (by omega)))
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← inv_pow, ← inv_pow,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← pow_mul]
    refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) hN) (by positivity) (by norm_num)
    calc (2 : ℝ) ^ (s231_arr f ω ∩ s231_arr f ω').card ≤ 2 ^ 1 :=
          pow_le_pow_right₀ (by norm_num) hP
      _ = 2 := by norm_num
  -- the outside points
  have h2 : ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
      (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
        (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v))) ≤ B ^ n := by
    calc ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
          (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
            (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v)))
        ≤ ∏ _v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U), B := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v hv => ?_
          · have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s235_spec ω)
              (s235_spec ω') v
            have := s235_pr_E_pos hk hω v
            have := s235_pr_E_pos hk hω' v
            positivity
          · have hvU := (mem_sdiff.1 hv).2
            have hv1 : v ∉ s062U ω := fun h => hvU (mem_union_left _ h)
            have hv2 : v ∉ s062U ω' := fun h => hvU (mem_union_right _ h)
            rw [s235_pr_E hω hk hv1, s235_pr_E hω' hk hv2, hB, ← sq]
            have := s235_delta_le hω hω' hk hi hv1 hv2
            gcongr
      _ = B ^ (univ \ ((s235_spec ω).U ∪ (s235_spec ω').U)).card := Finset.prod_const _
      _ ≤ B ^ n := by
          refine pow_le_pow_right₀ hB1 ?_
          have := Finset.card_le_univ (univ \ ((s235_spec ω).U ∪ (s235_spec ω').U))
          simpa using this
  -- the points of one support only
  have h3 : ε ^ (k + m) ≤ ∏ v ∈ (s235_spec ω').U \ (s235_spec ω).U,
      pr (1 / 2) ((s235_spec ω).E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s235_spec ω').U \ (s235_spec ω).U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω').card ≤ _
          rw [s235_card_U hω' hk hm]
      _ = ∏ _v ∈ (s235_spec ω').U \ (s235_spec ω).U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s235_pr_E hω hk (mem_sdiff.1 hv).2).symm
  have h4 : ε ^ (k + m) ≤ ∏ v ∈ (s235_spec ω).U \ (s235_spec ω').U,
      pr (1 / 2) ((s235_spec ω').E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s235_spec ω).U \ (s235_spec ω').U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω).card ≤ _
          rw [s235_card_U hω hk hm]
      _ = ∏ _v ∈ (s235_spec ω).U \ (s235_spec ω').U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s235_pr_E hω' hk (mem_sdiff.1 hv).2).symm
  have h5 : ε ^ (2 * (k + m)) ≤
      (∏ v ∈ (s235_spec ω').U \ (s235_spec ω).U, pr (1 / 2) ((s235_spec ω).E v)) *
        ∏ v ∈ (s235_spec ω).U \ (s235_spec ω').U, pr (1 / 2) ((s235_spec ω').E v) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h3 h4 (by positivity) ((by positivity : (0 : ℝ) ≤ ε ^ (k + m)).trans h3)
  have h0 : 0 ≤ ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
      (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
        (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v))) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s235_spec ω)
        (s235_spec ω') v
      have := s235_pr_E_pos hk hω v
      have := s235_pr_E_pos hk hω' v
      positivity
  have hinv0 : 0 ≤ (((1 / 2 : ℝ)) ^ (s231_arr f ω ∩ s231_arr f ω').card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^
        ((s235_Neg ω \ s231_arr f ω) ∩ (s235_Neg ω' \ s231_arr f ω')).card)⁻¹ := by positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) h5
  rw [← sq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h0 (by positivity)

end far

/-! ## `F_ω`, an independent set and absent arrows from outside points -/

section close

variable {k m : ℕ} {f : Bool} {ω : Fin 4 → Finset (Fin n)}

/-- The specification "`κ` is independent and the arrows of `X` are absent". -/
def s231_indX (ω : Fin 4 → Finset (Fin n)) (κ Q : Finset (Fin n))
    (X : Finset (Fin n × Fin n)) : Spec n where
  U := s062U ω ∪ κ ∪ Q
  Pos := ∅
  Neg := κ ×ˢ κ ∪ X
  R := 0
  req := Fin.elim0

/-- **`F_ω`, an independent set `κ` and absent arrows from points outside `U ∪ κ`.** -/
theorem s231_core_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (κ Q : Finset (Fin n)) (X : Finset (Fin n × Fin n))
    (hQ : Disjoint Q (s062U ω ∪ κ)) (hX : X ⊆ Q ×ˢ (s062U ω ∪ κ)) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s229b_ind κ).Pre x ∧
        ∀ i ∈ X, x i = false) ≤
      (1 / 2 : ℝ) ^ (1 + ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card + X.card) *
        (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m + κ.card + Q.card)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set τ := s231_indX ω κ Q X with hτ
  have hneg : κ ×ˢ κ ∪ X ⊆ (s062U ω ∪ κ ∪ Q) ×ˢ (s062U ω ∪ κ ∪ Q) := by
    refine union_subset (product_subset_product ?_ ?_) (hX.trans (product_subset_product ?_ ?_))
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
    · exact subset_union_left
  have hτv : τ.Valid := ⟨empty_subset _, hneg, fun r => Fin.elim0 r, disjoint_empty_left _⟩
  have hev : pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s229b_ind κ).Pre x ∧
      ∀ i ∈ X, x i = false) = pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ τ.Pre x) := by
    refine pr_congr fun x => and_congr Iff.rfl ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩
      have hi' : i ∈ κ ×ˢ κ ∪ X := hi
      rcases mem_union.1 hi' with h | h
      · exact h1.2 i h
      · exact h2 i h
    · rintro ⟨-, h2⟩
      exact ⟨⟨fun i hi => absurd hi (notMem_empty _), fun i hi => h2 i (mem_union_left _ hi)⟩,
        fun i hi => h2 i (mem_union_right _ hi)⟩
  rw [hev]
  refine (gsm_pr_holds_pre_le hp hp1 (s231_spec f ω) τ (s231_valid f ω) hτv).trans ?_
  -- the outside points
  have hUU : (s231_spec f ω).U ∪ τ.U = s062U ω ∪ κ ∪ Q := by
    change s062U ω ∪ (s062U ω ∪ κ ∪ Q) = _
    ext v; simp only [mem_union]; tauto
  have hout : ∏ v ∈ univ \ ((s231_spec f ω).U ∪ τ.U), pr (1 / 2) ((s231_spec f ω).E v) ≤
      ε ^ (n - (k + m + κ.card + Q.card)) := by
    calc ∏ v ∈ univ \ ((s231_spec f ω).U ∪ τ.U), pr (1 / 2) ((s231_spec f ω).E v)
        = ∏ _v ∈ univ \ ((s231_spec f ω).U ∪ τ.U), ε :=
          Finset.prod_congr rfl fun v hv => s235_pr_E hω hk fun h =>
            (mem_sdiff.1 hv).2 (mem_union_left _ h)
      _ = ε ^ (univ \ ((s231_spec f ω).U ∪ τ.U)).card := Finset.prod_const _
      _ ≤ ε ^ (n - (k + m + κ.card + Q.card)) := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          rw [hUU, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have h1 := card_union_le (s062U ω ∪ κ) Q
          have h2 := card_union_le (s062U ω) κ
          have h3 := s235_card_U hω hk hm
          omega
  -- the prescriptions
  have hpre := s229b_pr_pre_le (s231_spec f ω) τ
  have hXd : Disjoint ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ) X := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have haQ := (mem_product.1 (hX h2)).1
    have hnot := Finset.disjoint_left.1 hQ haQ
    rcases mem_union.1 h1 with h | h
    · exact hnot (mem_union_left _ (mem_product.1 (s235_neg_sub ω (mem_sdiff.1 h).1)).1)
    · exact hnot (mem_union_right _ (mem_product.1 h).1)
  have hcard : ((s231_spec f ω).Neg ∪ τ.Neg).card =
      ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card + X.card := by
    change ((s235_Neg ω \ s231_arr f ω) ∪ (κ ×ˢ κ ∪ X)).card = _
    rw [← union_assoc, card_union_of_disjoint hXd]
  have hPos : (s231_spec f ω).Pos.card = 1 := s231_card_arr hω
  rw [hPos, hcard] at hpre
  calc pr (1 / 2) (fun x => (s231_spec f ω).Pre x ∧ τ.Pre x) *
        ∏ v ∈ univ \ ((s231_spec f ω).U ∪ τ.U), pr (1 / 2) ((s231_spec f ω).E v)
      ≤ ((1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^
          (((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card + X.card)) *
          ε ^ (n - (k + m + κ.card + Q.card)) :=
        mul_le_mul hpre hout (Finset.prod_nonneg fun v _ => (s235_pr_E_pos hk hω v).le)
          (by positivity)
    _ = _ := by rw [← pow_add, ← add_assoc]

/-- **`F_ω`, another independent `k`-set `κ` and absent arrows from points outside `U ∪ κ`.** -/
theorem s231_close_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    {κ : Finset (Fin n)} (hκ : κ.card = k) (hi : (s235_D ω ∩ κ).card < k)
    (Q : Finset (Fin n)) (X : Finset (Fin n × Fin n)) (hn : 2 * k + m + Q.card ≤ n)
    (hQ : Disjoint Q (s062U ω ∪ κ)) (hX : X ⊆ Q ×ˢ (s062U ω ∪ κ)) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s229b_ind κ).Pre x ∧
        ∀ i ∈ X, x i = false) ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - (s235_D ω ∩ κ).card ^ 2) *
        (∏ v ∈ κ \ s235_D ω, s235_w k ω v) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ X.card / (1 - (1 / 2 : ℝ) ^ k) ^ Q.card) := by
  classical
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set i := (s235_D ω ∩ κ).card with hidef
  set l1 := (κ ∩ s235_E ω).card with hl1
  refine (s231_core_pair (f := f) hk hm hω κ Q X hQ hX).trans ?_
  rw [hκ, ← hεdef]
  have hcard : (k + m) * k + 2 * m + (k ^ 2 - i ^ 2) ≤
      1 + ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card + l1 * (k + 1) := by
    have h1 := card_union_add_card_inter (s235_Neg ω \ s231_arr f ω) (κ ×ˢ κ)
    have h2 : (κ ×ˢ κ).card = k ^ 2 := by rw [card_product, hκ, sq]
    have h3 : ((s235_Neg ω \ s231_arr f ω) ∩ κ ×ˢ κ).card ≤ (i + l1) * i + 2 * l1 :=
      (card_le_card (inter_subset_inter sdiff_subset subset_rfl)).trans (s235_card_negInd hω κ)
    have h4 : (i + l1) * i + 2 * l1 ≤ i ^ 2 + l1 * (k + 1) := by
      have : l1 * i + 2 * l1 ≤ l1 * (k + 1) := by
        have : l1 * (i + 2) ≤ l1 * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        calc l1 * i + 2 * l1 = l1 * (i + 2) := by ring
          _ ≤ _ := this
      calc (i + l1) * i + 2 * l1 = i ^ 2 + (l1 * i + 2 * l1) := by ring
        _ ≤ _ := Nat.add_le_add_left this _
    have h5 : i ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hi.le 2
    have h6 := s231_card_Neg (f := f) hω hk hm
    omega
  have hpow := s229b_half_pow_le
    (a := 1 + ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card)
    (b := (k + m) * k + 2 * m + (k ^ 2 - i ^ 2)) (c := l1 * (k + 1)) hcard
  have hw : ∏ v ∈ κ \ s235_D ω, s235_w k ω v = (2 : ℝ) ^ (l1 * (k + 1)) := by
    unfold s235_w
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← pow_mul,
      mul_comm (k + 1)]
    congr 2
    rw [hl1]
    congr 1
    ext v
    simp only [mem_filter, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h0 => Finset.disjoint_left.1 (s235_disj_DE hω) h0 h2⟩, h2⟩
  have hεk : ε ^ (n - (k + m + k + Q.card)) = ε ^ (n - (k + m)) / ε ^ k / ε ^ Q.card := by
    rw [div_div, eq_div_iff (by positivity), ← pow_add, ← pow_add]
    congr 1; omega
  rw [hεk, hw, pow_add (1 / 2 : ℝ) (1 + _)]
  calc (1 / 2 : ℝ) ^ (1 + ((s235_Neg ω \ s231_arr f ω) ∪ κ ×ˢ κ).card) * (1 / 2 : ℝ) ^ X.card *
        (ε ^ (n - (k + m)) / ε ^ k / ε ^ Q.card)
      ≤ ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (k ^ 2 - i ^ 2)) * 2 ^ (l1 * (k + 1))) *
          (1 / 2 : ℝ) ^ X.card * (ε ^ (n - (k + m)) / ε ^ k / ε ^ Q.card) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity))
          (by positivity)
    _ = _ := by
        unfold s235_pi
        rw [pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m), ← hεdef]
        ring

/-- **`F_ω` and absent arrows from points outside `U`.** -/
theorem s231_extra_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (Q : Finset (Fin n)) (X : Finset (Fin n × Fin n)) (hn : k + m + Q.card ≤ n)
    (hQ : Disjoint Q (s062U ω)) (hX : X ⊆ Q ×ˢ s062U ω) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ ∀ i ∈ X, x i = false) ≤
      s235_pi n k m * ((1 / 2 : ℝ) ^ X.card / (1 - (1 / 2 : ℝ) ^ k) ^ Q.card) := by
  classical
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have h := s231_core_pair (f := f) hk hm hω ∅ Q X (by simpa using hQ) (by simpa using hX)
  have hev : pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ ∀ i ∈ X, x i = false) =
      pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s229b_ind ∅).Pre x ∧
        ∀ i ∈ X, x i = false) := by
    refine pr_congr fun x => and_congr Iff.rfl ⟨fun h => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, h⟩,
      fun h => h.2⟩
    · exact absurd hi (notMem_empty _)
    · have hi' : i ∈ (∅ : Finset (Fin n)) ×ˢ (∅ : Finset (Fin n)) := hi
      simp at hi'
  rw [hev]
  refine h.trans (le_of_eq ?_)
  have h6 := s231_card_Neg (f := f) hω hk hm
  have hεk : ε ^ (n - (k + m + 0 + Q.card)) = ε ^ (n - (k + m)) / ε ^ Q.card := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  rw [card_empty, product_empty, union_empty, ← hεdef, hεk,
    show 1 + (s235_Neg ω \ s231_arr f ω).card = (k + m) * k + 2 * m by omega, pow_add]
  unfold s235_pi
  rw [← hεdef]
  ring

end close

/-! ## Pairs with the same `D` -/

lemma s231_single_eq {S S' : Finset (Fin n)} (h1 : S.card = 1) (h2 : S'.card = 1) {a : Fin n}
    (ha : a ∈ S) (ha' : a ∈ S') : S = S' := by
  obtain ⟨b, rfl⟩ := card_eq_one.1 h1
  obtain ⟨b', rfl⟩ := card_eq_one.1 h2
  rw [mem_singleton] at ha ha'
  rw [← ha, ← ha']

section same

variable {k m : ℕ} {f : Bool} {ω ω' : Fin 4 → Finset (Fin n)}

/-- `F_ω` and a new row without an arrow into a subset of `E⁺`. -/
lemma s231_row_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    {S H : Finset (Fin n)} (hS : S.card = 1) (hSU : S ⊆ ω 0 ∪ ω 1) (hH : H ⊆ s235_E ω) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ ∀ i ∈ S ×ˢ H, x i = false) =
      s235_pi n k m * (1 / 2 : ℝ) ^ H.card := by
  have hK : S ×ˢ H ⊆ (s231_spec f ω).U ×ˢ (s231_spec f ω).U :=
    product_subset_product
      (hSU.trans (union_subset (s062_sub_U ω 0) (s062_sub_U ω 1)))
      (hH.trans (s235_E_sub_U ω))
  have hKd : Disjoint (S ×ˢ H) ((s231_spec f ω).Pos ∪ (s231_spec f ω).Neg) := by
    have hsub : (s231_spec f ω).Pos ∪ (s231_spec f ω).Neg ⊆ s235_Neg ω :=
      union_subset (s231_arr_sub f ω) sdiff_subset
    refine disjoint_of_subset_right hsub ?_
    rw [Finset.disjoint_left]
    rintro ⟨a, e⟩ h1 h2
    obtain ⟨ha, he⟩ := mem_product.1 h1
    unfold s235_Neg at h2
    rcases mem_union.1 h2 with h2 | h2
    · exact Finset.disjoint_left.1 (s235_disj_DE hω) (mem_product.1 h2).2 (hH he)
    · have ha23 := (mem_product.1 h2).1
      rcases mem_union.1 (hSU ha) with h | h <;> rcases mem_union.1 ha23 with h' | h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 2) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 3) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 2) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) h h'
  have h := gsm_pr_core_absent (p := (1 / 2 : ℝ)) (s231_spec f ω) (s231_valid f ω) hK hKd
  rw [s231_pr_core hω hk hm, card_product, hS, one_mul,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  exact pr_congr fun x => and_congr (s231_holds_iff f ω x) Iff.rfl

/-- For `τ₂''`, `F_ω` determines `E`. -/
lemma s231_E_eq_t (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s231_spec true ω).Holds x) : s235_E ω = s229b_Eset (s235_D ω) x := by
  have hDE := Finset.disjoint_left.1 (s235_disj_DE hω)
  have h23 := Finset.disjoint_left.1 (s235_disj hω (a := 2) (b := 3) (by decide))
  have hsub : ω 3 ⊆ s229b_Eset (s235_D ω) x := by
    intro v hv
    simp only [s229b_Eset, mem_filter, mem_univ, true_and]
    refine ⟨fun h0 => hDE h0 (s235_mem_E.2 (Or.inr hv)), fun d hd => ?_⟩
    refine s231_neg_false h (s235_UD_neg (s062_sub_U ω 3 hv) hd) fun ha => ?_
    rcases s231_mem_arr.1 ha with ⟨-, ha', -⟩ | ⟨hf, -, -⟩
    · exact h23 ha' hv
    · cases hf
  unfold s235_E
  rw [s231_one_eq hω h, sdiff_union_of_subset hsub]

/-- For `τ₂'`, `F_ω` determines `E₀`. -/
lemma s231_one_eq_f (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s231_spec false ω).Holds x) : ω 1 = s229b_Eset (s235_D ω) x := by
  rw [s231_one_eq hω h]
  refine sdiff_eq_self_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro v hvE hv3
  obtain ⟨p, hp⟩ := card_eq_one.1 (s235_card2 hω)
  have hp2 : p ∈ ω 2 := by rw [hp]; exact mem_singleton_self _
  have hx : x (v, p) = true := h.1.1 _ (s231_mem_arr.2 (Or.inr ⟨rfl, hv3, hp2⟩))
  have := (mem_filter.1 hvE).2.2 p (s235_mem_D.2 (Or.inr hp2))
  rw [hx] at this
  exact Bool.noConfusion this

/-- `τ₂''`, same `D`, different `E`: impossible. -/
lemma s231_pair_zero_t (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) (h0 : s235_D ω' = s235_D ω)
    (hE : s235_E ω' ≠ s235_E ω) :
    pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω').Holds x) = 0 := by
  rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
  refine pr_congr fun x => iff_of_false (fun h => hE ?_) id
  rw [s231_E_eq_t hω h.1, s231_E_eq_t hω' h.2, h0]

/-- **`τ₂''`, same `D` and `E`, another `(p', q')`.** -/
theorem s231_same_t (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) (h0 : s235_D ω' = s235_D ω)
    (hE : s235_E ω' = s235_E ω) (hne : ω' ≠ ω) :
    pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω').Holds x) ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ (m - 1) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hd' : ∀ {a b : Fin 4}, a ≠ b → ∀ {v}, v ∈ ω' a → v ∈ ω' b → False := fun h v h1 h2 =>
    Finset.disjoint_left.1 (s235_disj hω' h) h1 h2
  by_cases h3 : ω' 3 = ω 3
  · have h2 : ω' 2 ≠ ω 2 := fun h2 => hne (s235_ext hω hω' h0 hE h2 h3)
    have h1 : ω' 1 = ω 1 := by rw [s235_one_eq hω, s235_one_eq hω', hE, h3]
    have hSU : ω' 2 ⊆ ω 0 ∪ ω 1 := by
      intro v hv
      have hvD : v ∈ s235_D ω := by rw [← h0]; exact s235_mem_D.2 (Or.inr hv)
      rcases s235_mem_D.1 hvD with h | h
      · exact mem_union_left _ h
      · exact absurd (s231_single_eq (s235_card2 hω') (s235_card2 hω) hv h) h2
    have hH : ω 1 ⊆ s235_E ω := fun v hv => s235_mem_E.2 (Or.inl hv)
    rw [← s235_card1 hω, ← s231_row_pair (f := true) hk hm hω (s235_card2 hω') hSU hH]
    refine pr_mono hp hp1 fun x ⟨hx, hx'⟩ => ⟨hx, ?_⟩
    rintro ⟨a, b⟩ hi
    obtain ⟨ha, hb⟩ := mem_product.1 hi
    rw [← h1] at hb
    refine s231_neg_false hx' ?_ fun har => ?_
    · unfold s235_Neg
      exact mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha, s235_mem_E.2 (Or.inl hb)⟩)
    · rcases s231_mem_arr.1 har with ⟨-, -, hb'⟩ | ⟨hf, -, -⟩
      · exact hd' (a := 1) (b := 3) (by decide) hb hb'
      · cases hf
  · have hSU : ω' 3 ⊆ ω 0 ∪ ω 1 := by
      intro v hv
      have hvE : v ∈ s235_E ω := by rw [← hE]; exact s235_mem_E.2 (Or.inr hv)
      rcases s235_mem_E.1 hvE with h | h
      · exact mem_union_right _ h
      · exact absurd (s231_single_eq (s235_card3 hω') (s235_card3 hω) hv h) h3
    have hle : s235_pi n k m * (1 / 2 : ℝ) ^ (s235_E ω).card ≤
        s235_pi n k m * (1 / 2 : ℝ) ^ (m - 1) := by
      rw [s235_card_E hω hm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)) hπ
    refine le_trans ?_ hle
    rw [← s231_row_pair (f := true) hk hm hω (s235_card3 hω') hSU subset_rfl]
    refine pr_mono hp hp1 fun x ⟨hx, hx'⟩ => ⟨hx, ?_⟩
    rintro ⟨a, b⟩ hi
    obtain ⟨ha, hb⟩ := mem_product.1 hi
    rw [← hE] at hb
    refine s231_neg_false hx' ?_ fun har => ?_
    · unfold s235_Neg
      exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ ha, hb⟩)
    · rcases s231_mem_arr.1 har with ⟨-, ha', -⟩ | ⟨hf, -, -⟩
      · exact hd' (a := 2) (b := 3) (by decide) ha' ha
      · cases hf

/-- **`τ₂'`, same `D`, another configuration**: `E₀' = E₀`, the point `q'` lies outside `U` and
has no arrow into `(D \ {p'}) ∪ E₀`. -/
theorem s231_same_f (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) (hω' : ω' ∈ s062Cfg n (s235_sz k m))
    (h0 : s235_D ω' = s235_D ω) (hne : ω' ≠ ω) :
    pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧ (s231_spec false ω').Holds x) ≤
      if ω' 1 = ω 1 then
        s235_pi n k m * ((1 / 2 : ℝ) ^ (k + m - 2) / (1 - (1 / 2 : ℝ) ^ k)) else 0 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hd' : ∀ {a b : Fin 4}, a ≠ b → ∀ {v}, v ∈ ω' a → v ∈ ω' b → False := fun h v h1 h2 =>
    Finset.disjoint_left.1 (s235_disj hω' h) h1 h2
  split_ifs with h1
  · by_cases hQ : Disjoint (ω' 3) (s062U ω)
    · have hX : ω' 3 ×ˢ (ω' 0 ∪ ω 1) ⊆ ω' 3 ×ˢ s062U ω := by
        refine product_subset_product subset_rfl (union_subset ?_ (s062_sub_U ω 1))
        intro v hv
        exact s235_D_sub_U ω (h0 ▸ s235_mem_D.2 (Or.inl hv))
      have hcard : (ω' 3 ×ˢ (ω' 0 ∪ ω 1)).card = k + m - 2 := by
        have hdis : Disjoint (ω' 0) (ω 1) := by
          rw [← h1]; exact s235_disj hω' (by decide)
        rw [card_product, card_union_of_disjoint hdis, s235_card3 hω', s235_card0 hω',
          s235_card1 hω]
        omega
      have h := s231_extra_pair (f := false) hk hm hω (ω' 3) (ω' 3 ×ˢ (ω' 0 ∪ ω 1))
        (by rw [s235_card3 hω']; exact hn) hQ hX
      rw [hcard, s235_card3 hω', pow_one] at h
      refine le_trans (pr_mono hp hp1 fun x ⟨hx, hx'⟩ => ⟨hx, ?_⟩) h
      rintro ⟨a, b⟩ hi
      obtain ⟨ha, hb⟩ := mem_product.1 hi
      rcases mem_union.1 hb with hb | hb
      · refine s231_neg_false hx' (s235_UD_neg (s062_sub_U ω' 3 ha)
          (s235_mem_D.2 (Or.inl hb))) fun har => ?_
        rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb'⟩
        · cases hf
        · exact hd' (a := 0) (b := 2) (by decide) hb hb'
      · rw [← h1] at hb
        refine s231_neg_false hx' ?_ fun har => ?_
        · unfold s235_Neg
          exact mem_union_right _
            (mem_product.2 ⟨mem_union_right _ ha, s235_mem_E.2 (Or.inl hb)⟩)
        · rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb'⟩
          · cases hf
          · exact hd' (a := 1) (b := 2) (by decide) hb hb'
    · -- impossible
      have hz : pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧
          (s231_spec false ω').Holds x) = 0 := by
        rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
        refine pr_congr fun x => iff_of_false (fun ⟨hx, hx'⟩ => hQ ?_) id
        rw [Finset.disjoint_left]
        intro v hv3 hvU
        rcases s229b_mem_U.1 hvU with h | h | h | h
        · exact Finset.disjoint_left.1 (s235_disj_DE hω')
            (h0 ▸ s235_mem_D.2 (Or.inl h)) (s235_mem_E.2 (Or.inr hv3))
        · rw [← h1] at h; exact hd' (a := 1) (b := 3) (by decide) h hv3
        · exact Finset.disjoint_left.1 (s235_disj_DE hω')
            (h0 ▸ s235_mem_D.2 (Or.inr h)) (s235_mem_E.2 (Or.inr hv3))
        · have h3 : ω' 3 = ω 3 := s231_single_eq (s235_card3 hω') (s235_card3 hω) hv3 h
          obtain ⟨p', hp'⟩ := card_eq_one.1 (s235_card2 hω')
          have hp2' : p' ∈ ω' 2 := by rw [hp']; exact mem_singleton_self _
          have hxp : x (v, p') = true :=
            hx'.1.1 _ (s231_mem_arr.2 (Or.inr ⟨rfl, hv3, hp2'⟩))
          have hp2 : p' ∈ ω 2 := by
            by_contra hnot
            have := s231_neg_false hx (s235_UD_neg hvU
              (h0 ▸ s235_mem_D.2 (Or.inr hp2'))) fun har => by
                rcases s231_mem_arr.1 har with ⟨hf, -, -⟩ | ⟨-, -, hb'⟩
                · cases hf
                · exact hnot hb'
            rw [hxp] at this; exact Bool.noConfusion this
          have h2 : ω' 2 = ω 2 := s231_single_eq (s235_card2 hω') (s235_card2 hω) hp2' hp2
          refine hne (s235_ext hω hω' h0 ?_ h2 h3)
          unfold s235_E; rw [h1, h3]
      rw [hz]
      have := s229b_eps_pos hk
      have := s235_pi_nonneg (n := n) (m := m) hk
      positivity
  · refine le_of_eq ?_
    rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
    refine pr_congr fun x => iff_of_false (fun ⟨hx, hx'⟩ => h1 ?_) id
    rw [s231_one_eq_f hω hx, s231_one_eq_f hω' hx', h0]

end same

end Modal.S231
