import Maths.Random.S186Det
import Maths.Random.S077BPair

/-!
# S186 (general), part 3: one configuration, and the far pairs

For a scheme with one choice at `p = 1/2`, configurations with sizes `k` (`T = ∑ k`):
* `s186g_card_A`: `|A| = α(k) = ∑_{a ↛ b} k_a k_b` (over the absent arrows of the extended
  frame);
* `s186g_pr_E`: at an outside point the requirements have probability
  `e₀ = ∏_t (1 - q^{k_t}) ∏_{t with a D-child} (1 - q^{k_t})`;
* `s186g_pr_le`, `s186g_pr_ge`: `q^α e₀^{n-T} (1 - 2m T ε) ≤ Pr(G_ω) ≤ q^α e₀^{n-T}` when
  every `q^{k_t}` is at most `ε`;
* `s186g_far_pair`: the pair bound in the shape of `s062_far_pair` (`R = 2m` requirements),
  and `s186g_far_part`: summed over the far pairs with the elementary symmetric bound.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-! ## The active requirements at an outside point -/

/-- The requirements that apply at all: (R2) always, (R3) at a point with a `D`-child. -/
def s186gOn (ch : S186gScheme m) : Fin m ⊕ Fin m → Prop
  | .inl _ => True
  | .inr t => ch.sc.HasD t

instance (ch : S186gScheme m) : DecidablePred (s186gOn ch) := fun r => by
  cases r <;> unfold s186gOn <;> infer_instance

/-- The active requirements at an outside point. -/
def s186gAct (ch : S186gScheme m) : Finset (Fin (m + m)) :=
  univ.filter fun r => s186gOn ch (finSumFinEquiv.symm r)

lemma s186g_mem_act (r : Fin (m + m)) :
    r ∈ s186gAct ch ↔ s186gOn ch (finSumFinEquiv.symm r) := by
  simp [s186gAct]

lemma s186g_act_out {ω : Fin (m + 1) → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s186gSpec RF ch ω).act v = s186gAct ch := by
  ext r
  have key : v ∉ ((s186gSpec RF ch ω).req r).O ↔ s186gOn ch (finSumFinEquiv.symm r) := by
    show v ∉ (s186gReq RF ch ω (finSumFinEquiv.symm r)).O ↔ s186gOn ch (finSumFinEquiv.symm r)
    generalize finSumFinEquiv.symm r = s
    rcases s with t | t
    · simp only [s186gReq, s186gOn, iff_true]
      intro hv'
      obtain ⟨a, -, ha⟩ := s186g_mem_Nin.1 hv'
      exact hv (s062_sub_U ω a ha)
    · simp only [s186gReq, s186gOn]
      split_ifs with hD
      · simp only [hD, iff_true]
        intro hv'
        obtain ⟨a, -, ha⟩ := s186g_mem_Nout.1 hv'
        exact hv (s062_sub_U ω a ha)
      · simp [hD]
  constructor
  · intro h
    exact (s186g_mem_act r).2 (key.1 (Finset.mem_filter.1 h).2)
  · intro h
    exact Finset.mem_filter.2 ⟨mem_univ _, key.2 ((s186g_mem_act r).1 h)⟩

/-- A product over the active requirements. -/
lemma s186g_prod_act (ch : S186gScheme m) (f : Fin m ⊕ Fin m → ℝ) :
    ∏ r ∈ s186gAct ch, f (finSumFinEquiv.symm r) =
      (∏ t, f (.inl t)) * ∏ t, (if ch.sc.HasD t then f (.inr t) else 1) := by
  rw [s186gAct, Finset.prod_filter]
  rw [← Equiv.prod_comp finSumFinEquiv (fun r => if s186gOn ch (finSumFinEquiv.symm r)
    then f (finSumFinEquiv.symm r) else 1)]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, s186gOn, ite_true]

/-- A sum over the active requirements. -/
lemma s186g_sum_act (ch : S186gScheme m) (f : Fin m ⊕ Fin m → ℝ) :
    ∑ r ∈ s186gAct ch, f (finSumFinEquiv.symm r) =
      (∑ t, f (.inl t)) + ∑ t, (if ch.sc.HasD t then f (.inr t) else 0) := by
  rw [s186gAct, Finset.sum_filter]
  rw [← Equiv.sum_comp finSumFinEquiv (fun r => if s186gOn ch (finSumFinEquiv.symm r)
    then f (finSumFinEquiv.symm r) else 0)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, s186gOn, ite_true]

lemma s186g_card_act (ch : S186gScheme m) : (s186gAct ch).card ≤ m + m := by
  have := Finset.card_le_univ (s186gAct ch)
  rwa [Fintype.card_fin] at this

/-- The class of a requirement. -/
def s186gCl : Fin m ⊕ Fin m → Fin m
  | .inl t => t
  | .inr t => t

lemma s186g_X (ω : Fin (m + 1) → Finset (Fin n)) (r : Fin (m + m)) :
    ((s186gSpec RF ch ω).req r).X = ω (s186gCl (finSumFinEquiv.symm r)).castSucc := by
  simp only [s186gSpec]
  rcases finSumFinEquiv.symm r with t | t <;> rfl

lemma s186g_out (ω : Fin (m + 1) → Finset (Fin n)) (r : Fin (m + m)) :
    ((s186gSpec RF ch ω).req r).out = (finSumFinEquiv.symm r).isLeft := by
  simp only [s186gSpec]
  rcases finSumFinEquiv.symm r with t | t <;> rfl

/-! ## One configuration -/

/-- `e₀`. -/
noncomputable def s186gE (ch : S186gScheme m) (q : ℝ) (k : Fin (m + 1) → ℕ) : ℝ :=
  (∏ t : Fin m, (1 - q ^ k t.castSucc)) *
    ∏ t : Fin m, (if ch.sc.HasD t then 1 - q ^ k t.castSucc else 1)

lemma s186g_E_eq (ch : S186gScheme m) (q : ℝ) (k : Fin (m + 1) → ℕ) :
    s186gE ch q k = ∏ r ∈ s186gAct ch, (1 - q ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) := by
  rw [s186g_prod_act ch (fun s => 1 - q ^ k (s186gCl s).castSucc)]
  rfl

lemma s186g_E_bounds (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) :
    0 ≤ s186gE ch (1 - 1 / 2) k ∧ s186gE ch (1 - 1 / 2) k ≤ 1 := by
  rw [s186g_E_eq]
  have h : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j ∧ 1 - (1 - 1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (1 - 1 / 2 : ℝ) ^ j := by positivity
    constructor <;> linarith
  exact ⟨Finset.prod_nonneg fun r _ => (h _).1, Finset.prod_le_one₀ (fun r _ => (h _).1)
    fun r _ => (h _).2⟩

/-- At an outside point: `Pr(E_v) = e₀`. -/
theorem s186g_pr_E {p : ℝ} {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p ((s186gSpec RF ch ω).E v) = s186gE ch (1 - p) k := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  rw [gsm_pr_E_eq, s186g_act_out hv, s186g_E_eq]
  · refine Finset.prod_congr rfl fun (r : Fin (m + m)) _ => ?_
    rw [s186g_X, hc]
  · intro (r : Fin (m + m)) _ (r' : Fin (m + m)) _ hrr'
    refine gsm_H_disj _ _ (by rw [s186g_X]; exact fun h => hv (s062_sub_U ω _ h)) fun ho => ?_
    rw [s186g_X, s186g_X]
    refine hd _ _ fun e => hrr' ?_
    rw [s186g_out, s186g_out] at ho
    have e' := s186g_cs_inj e
    apply finSumFinEquiv.symm.injective
    rcases h1 : finSumFinEquiv.symm r with t | t <;>
      rcases h2 : finSumFinEquiv.symm r' with t' | t' <;>
      rw [h1, h2] at ho e' <;> simp_all [s186gCl]

/-- `α(k)`: the number of forbidden arrows. -/
noncomputable def s186gAl (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) : ℕ :=
  ∑ ab ∈ s184F (s186gRF RF ch), k ab.1 * k ab.2

/-- **`|A| = α`.** -/
lemma s186g_card_A {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : (s186gA RF ch ω).card = s186gAl RF ch k := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  unfold s186gA s184A s186gAl
  rw [card_biUnion]
  · exact Finset.sum_congr rfl fun ab _ => by rw [card_product, hc, hc]
  · intro ab _ ab' _ hne
    show Disjoint (ω ab.1 ×ˢ ω ab.2) (ω ab'.1 ×ˢ ω ab'.2)
    rw [disjoint_product]
    by_cases h1 : ab.1 = ab'.1
    · right; exact hd _ _ fun h2 => hne (Prod.ext h1 h2)
    · left; exact hd _ _ h1

/-- The requirements never use a forbidden arrow where they apply. -/
lemma s186g_H_A {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (v : Fin n) (r : Fin (m + m)) (hr : v ∉ ((s186gSpec RF ch ω).req r).O) :
    Disjoint (((s186gSpec RF ch ω).req r).H v) (s186gA RF ch ω) := by
  rw [Finset.disjoint_left]
  rintro ⟨u, w⟩ hH hA
  obtain ⟨a, b, hab, hu, hw⟩ := s184_mem_A.1 hA
  simp only [s186gSpec] at hH hr
  rcases h : finSumFinEquiv.symm r with t | t <;> rw [h] at hH hr <;>
    simp only [s186gReq, Req.H, ite_true, Bool.false_eq_true, ite_false, mem_product,
      mem_singleton] at hH hr
  · obtain ⟨rfl, hw'⟩ := hH
    rw [s186g_eq_of_mem hω hw hw'] at hab
    exact hr (s186g_mem_Nin.2 ⟨a, hab, hu⟩)
  · obtain ⟨hu', rfl⟩ := hH
    rw [s186g_eq_of_mem hω hu hu'] at hab
    split_ifs at hr with hD
    · exact hr (s186g_mem_Nout.2 ⟨b, hab, hw⟩)
    · exact hr (mem_univ _)

/-- **Upper bound for one configuration**: `Pr(G_ω) ≤ q^α e₀^{n-T}`. -/
theorem s186g_pr_le {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) :
    pr (1 / 2) (s186gG RF ch ω) ≤
      (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a) := by
  have h1 : pr (1 / 2) (s186gG RF ch ω) ≤ pr (1 / 2) (s186gSpec RF ch ω).Core :=
    pr_mono (by norm_num) (by norm_num) fun x hx => Spec.holds_core hx
  refine h1.trans (le_of_eq ?_)
  rw [gsm_pr_core _ (s186g_valid RF ch ω), show (s186gSpec RF ch ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv => s186g_pr_E (p := 1 / 2) hω (mem_sdiff.1 hv).2,
    Finset.prod_const]
  simp only [s186gSpec, card_empty, pow_zero, one_mul]
  rw [s186g_card_A hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]

/-- **Lower bound for one configuration**: `q^α e₀^{n-T} (1 - 2m T ε) ≤ Pr(G_ω)`. -/
theorem s186g_pr_ge {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε) :
    (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a) *
      (1 - (m + m : ℕ) * (∑ a, k a : ℕ) * ε) ≤ pr (1 / 2) (s186gG RF ch ω) := by
  have h := gsm_pr_holds_ge (p := 1 / 2) (by norm_num) (by norm_num) (s186gSpec RF ch ω)
    (s186g_valid RF ch ω)
  rw [gsm_pr_core _ (s186g_valid RF ch ω), show (s186gSpec RF ch ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv =>
    s186g_pr_E (p := 1 / 2) hω (mem_sdiff.1 hv).2, Finset.prod_const] at h
  have hPos : (s186gSpec RF ch ω).Pos = ∅ := rfl
  have hNeg : (s186gSpec RF ch ω).Neg = s186gA RF ch ω := rfl
  rw [hPos, hNeg, card_empty, pow_zero, one_mul, empty_union, s186g_card_A hω, card_sdiff,
    inter_univ, card_univ, Fintype.card_fin, s062_card_U hω] at h
  refine le_trans ?_ h
  have he := (s186g_E_bounds ch k).1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ v ∈ s062U ω, ∑ r ∈ (s186gSpec RF ch ω).act v,
      (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v \ s186gA RF ch ω).card ≤
      ∑ v ∈ s062U ω, ((m + m : ℕ) : ℝ) * ε := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ r ∈ (s186gSpec RF ch ω).act v,
          (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v \ s186gA RF ch ω).card
        ≤ ∑ r ∈ (s186gSpec RF ch ω).act v, ε := by
          refine Finset.sum_le_sum fun (r : Fin (m + m)) hr => ?_
          have hr' : v ∉ ((s186gSpec RF ch ω).req r).O := (mem_filter.1 hr).2
          rw [sdiff_eq_self_of_disjoint (s186g_H_A hω v r hr'), Req.card_H, s186g_X,
            (s062_mem_cfg.1 hω).1]
          exact hε _
      _ = ((s186gSpec RF ch ω).act v).card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m + m : ℕ) : ℝ) * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0
          have := Finset.card_le_univ ((s186gSpec RF ch ω).act v)
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  rw [Finset.sum_const, nsmul_eq_mul, s062_card_U hω] at hsum
  push_cast at hsum ⊢
  linarith

/-! ## Two configurations -/

/-- The pair bound of the framework for two configurations. -/
noncomputable def s186gPB (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) (ω ω' : Fin (m + 1) → Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card *
    ∏ v ∈ univ \ (s062U ω ∪ s062U ω'), (s186gE ch (1 - 1 / 2) k ^ 2 +
      ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
        (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪
          ((s186gSpec RF ch ω').req r').H v).card)

lemma s186g_pair_le {k : Fin (m + 1) → ℕ} {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) ≤ s186gPB RF ch k ω ω' := by
  refine (gsm_pr_pair_le (by norm_num) (by norm_num) _ _ (s186g_valid RF ch ω)
    (s186g_valid RF ch ω')).trans (le_of_eq ?_)
  rw [gsm_pr_pre_pair _ _ (by simp [s186gSpec])]
  unfold s186gPB
  simp only [s186gSpec, union_empty, card_empty, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hvU' : v ∉ s062U ω' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
  have e1 := s186g_pr_E (RF := RF) (ch := ch) (p := 1 / 2) hω hvU
  have e2 := s186g_pr_E (RF := RF) (ch := ch) (p := 1 / 2) hω' hvU'
  have a1 := s186g_act_out (RF := RF) (ch := ch) hvU
  have a2 := s186g_act_out (RF := RF) (ch := ch) hvU'
  simp only [s186gSpec] at e1 e2 a1 a2
  rw [e1, e2, sq, a1, a2]

/-- The cells of two configurations, all at most `x₀`. -/
lemma s186g_far_HH {ω ω' : Fin (m + 1) → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω)
    (r r' : Fin (m + m)) {ε : ℝ} {k : Fin (m + 1) → ℕ} (hω : ω ∈ s062Cfg n k)
    (hω' : ω' ∈ s062Cfg n k) (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε)
    (hε0 : 0 ≤ ε) (x₀ : ℕ) :
    (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card
      ≤ ε ∧ ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) →
      (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪
        ((s186gSpec RF ch ω').req r').H v).card ≤ ε ^ 2 * 2 ^ x₀) := by
  have hX : v ∉ ((s186gSpec RF ch ω).req r).X := by
    rw [s186g_X]; exact fun h => hv (s062_sub_U ω _ h)
  have c1 : (1 - 1 / 2 : ℝ) ^ ((s186gSpec RF ch ω).req r).X.card ≤ ε := by
    rw [s186g_X, (s062_mem_cfg.1 hω).1]; exact hε _
  have c2 : (1 - 1 / 2 : ℝ) ^ ((s186gSpec RF ch ω').req r').X.card ≤ ε := by
    rw [s186g_X, (s062_mem_cfg.1 hω').1]; exact hε _
  constructor
  · exact (s077b_pow_H_le _ _ v).trans c1
  · intro hsm
    refine (s077b_pow_HH _ _ hX).trans ?_
    have hi : (((s186gSpec RF ch ω).req r).X ∩ ((s186gSpec RF ch ω').req r').X).card ≤ x₀ := by
      rw [s186g_X, s186g_X]; exact hsm _ _
    have h2 : (2 : ℝ) ^ (((s186gSpec RF ch ω).req r).X ∩
        ((s186gSpec RF ch ω').req r').X).card ≤ 2 ^ x₀ := pow_le_pow_right₀ (by norm_num) hi
    rw [sq]
    exact mul_le_mul (mul_le_mul c1 c2 (by positivity) hε0) h2 (by positivity) (by positivity)

/-- `q^{|A ∪ A'|} ≤ q^{2α} 2^{|A ∩ A'|}`. -/
lemma s186g_AA {k : Fin (m + 1) → ℕ} {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    (1 - 1 / 2 : ℝ) ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) * 2 ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card := by
  have e := card_union_add_card_inter (s186gA RF ch ω) (s186gA RF ch ω')
  rw [s186g_card_A hω, s186g_card_A hω'] at e
  have := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s186gA RF ch ω ∪ s186gA RF ch ω').card) (b := 2 * s186gAl RF ch k)
    (d := (s186gA RF ch ω ∩ s186gA RF ch ω').card) (by omega)
  rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

/-- The outside points of a pair. -/
lemma s186g_card_out {k : Fin (m + 1) → ℕ} {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    n - 2 * (∑ a, k a) ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have h2 := card_union_le (s062U ω) (s062U ω')
  rw [s062_card_U hω, s062_card_U hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **A far pair**, in the shape of `s062_far_pair`. -/
theorem s186g_far_pair {k : Fin (m + 1) → ℕ} {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s186gE ch (1 - 1 / 2) k)
    (hΛ : (2 : ℝ) ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤
      θ ^ (s062U ω ∩ s062U ω').card) :
    s186gPB RF ch k ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) *
        s186gE ch (1 - 1 / 2) k ^ (2 * (n - 2 * ∑ a, k a)) *
        (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) (s186gE ch (1 - 1 / 2) k) *
            θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl (m + m) n ε (s186gE ch (1 - 1 / 2) k) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  set e0 := s186gE ch (1 - 1 / 2) k with he0def
  have he1 : e0 ≤ 1 := (s186g_E_bounds ch k).2
  set α := s186gAl RF ch k
  set t := ∑ a, k a
  set a := (s062U ω ∩ s062U ω').card with ha
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := s186g_card_out hω hω'
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hAA : q ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card ≤ q ^ (2 * α) * θ ^ a :=
    (s186g_AA hω hω').trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
  set f : Fin n → Fin (m + m) × Fin (m + m) → ℝ := fun v rs =>
    if rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch then
      q ^ (((s186gSpec RF ch ω).req rs.1).H v ∪ ((s186gSpec RF ch ω').req rs.2).H v).card
    else 0 with hf
  have hf0 : ∀ v rs, 0 ≤ f v rs := fun _ _ => by simp only [hf]; split_ifs <;> positivity
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin (m + m) × Fin (m + m), f v rs ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) → f v rs ≤ ε ^ 2 * 2 ^ x₀) := by
    intro v hv rs
    have h := s186g_far_HH (RF := RF) (ch := ch) (hVout v hv) rs.1 rs.2 hω hω' hε hε0 x₀
    simp only [hf]
    split_ifs
    · exact h
    · exact ⟨hε0, fun _ => by positivity⟩
  have hprod : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
      q ^ (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card) =
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not univ
      (fun rs : Fin (m + m) × Fin (m + m) => rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch)]
    have h0 : ∑ rs ∈ univ.filter (fun rs : Fin (m + m) × Fin (m + m) =>
        ¬ (rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch)), f v rs = 0 :=
      Finset.sum_eq_zero fun rs h => by
        simp only [hf, if_neg (mem_filter.1 h).2]
    rw [h0, add_zero]
    refine Finset.sum_congr ?_ fun rs h => ?_
    · ext rs; simp [mem_product]
    · simp only [hf, if_pos (mem_filter.1 h).2]
  have hPB : s186gPB RF ch k ω ω' =
      q ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card *
        ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) := by
    rw [← hprod]; rfl
  rw [hPB]
  have hD1 := s062Dl_nonneg (m + m) n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg (m + m) n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  have hpos : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin (m + m) × Fin (m + m)))) =>
        hf0 v rs
      positivity
  have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard f hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    calc q ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card *
          ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) *
            s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a) := by ring
      _ ≤ _ := by
          have : 0 ≤ s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this) h0
  · have hP := s062_prod_out he0 he1 hε0 hVcard f hf0 (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    calc q ^ (s186gA RF ch ω ∪ s186gA RF ch ω').card *
          ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl (m + m) n ε e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl (m + m) n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have : s062Dl (m + m) n ε e0 * θ ^ a ≤
              s062Dl (m + m) n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          calc q ^ (2 * α) * θ ^ a * (e0 ^ (2 * (n - 2 * t)) * s062Dl (m + m) n ε e0)
              = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl (m + m) n ε e0 * θ ^ a) := by
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this h0
      _ ≤ _ := by
          have : 0 ≤ s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left this) h0

/-- **Far pairs**, summed. -/
theorem s186g_far_part {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {ε θ θ' : ℝ} (x₀ i₁ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s186gE ch (1 - 1 / 2) k)
    (hΛ : ∀ ω' ∈ s062Cfg n k, (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁ →
      (2 : ℝ) ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    ∑ ω' ∈ s062Cfg n k with ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
        (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁,
        pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) *
        s186gE ch (1 - 1 / 2) k ^ (2 * (n - 2 * ∑ a, k a)) *
        (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) (s186gE ch (1 - 1 / 2) k) * s062P n k θ +
          s062Dl (m + m) n ε (s186gE ch (1 - 1 / 2) k) / θ' ^ (x₀ + 1) *
            s062P n k (θ * θ')) := by
  set Cf := s062Cfg n k
  set e0 := s186gE ch (1 - 1 / 2) k
  set K := (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) * e0 ^ (2 * (n - 2 * ∑ a, k a))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (pow_nonneg he0.le _)
  have hD1 := s062Dl_nonneg (m + m) n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg (m + m) n (b := ε) (e := e0) hε0
  have hθ'0 : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set F : (Fin (m + 1) → Finset (Fin n)) → ℝ := fun ω' => K *
    (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
      s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card)
  have hF0 : ∀ ω', 0 ≤ F ω' := fun ω' => by
    have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
    positivity
  calc ∑ ω' ∈ Cf with ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
        (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁,
        pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x)
      ≤ ∑ ω' ∈ Cf with ω' ch.sc.s.castSucc ≠ ω ch.sc.s.castSucc ∧
        (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁, F ω' := by
        refine Finset.sum_le_sum fun ω' h => ?_
        obtain ⟨hω', -, hi⟩ := mem_filter.1 h
        exact (s186g_pair_le hω hω').trans
          (s186g_far_pair hω hω' x₀ hε0 hε hθ hθ' he0 (hΛ ω' hω' hi))
    _ ≤ ∑ ω' ∈ Cf, F ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => hF0 ω'
    _ = K * (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 *
          ∑ ω' ∈ Cf, θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) *
          ∑ ω' ∈ Cf, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by
        have h1 := s062_sum_theta k hω hθ
        have h2 := s062_sum_theta k hω (mul_nonneg hθ (by linarith : 0 ≤ θ'))
        gcongr

end Modal.GenSM
