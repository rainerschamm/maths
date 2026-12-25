import Maths.Statements.S189Count

/-!
# S189, part (b), the union bound (monograph Theorem 10.32(b))

Notation of `Maths/Statements/S189Frame.lean`. For a labelling `ℓ : W → s189Lab V W`:
`d` (`s189d`) the number of points of `D = W ∖ Q`, `nr` (`s189nr`) the number of least points
of larger pure blocks, `na` (`s189na`) the number of anchored points, `|S|` (`s189S`), `|Q|`
(`s189Q`), and the number of points of the mixed blocks (`s189Mix`); `σ = |S| + |Q|`.

* `s189_E1_card`: the event `s189E1 RF ℓ` has at most `2^N (1/2)^{σ · na}` members
  (`N = |W| (|V| + |W|)`): the anchored points' arrows to `S ∪ Q` are fixed by their anchors
  (`s189_card_le`).
* `s189_E2_card`: the event `s189E2 RF g` has at most `2^N (1/2)^{B (m - 3 + π)}` members, `B`
  the number of points of mixed blocks and `π` that of pure points (`|N(v)| ≥ m - 3`).
* The weights: `s189_wA` (`4d ≤ k`: `(1/2)^{σ na} ≤ (c₀^k)^d` with `c₀^4 = 1/2`), `s189_wB`
  (`k < 4d`, `|S| ≥ K₁`), `s189_wC` (`B ≥ B₀`), from `d = nr + na`, `nr ≤ na` (valid),
  `|Q| = |W| - d` and `|S| + #mixed ≥ |V|`.
* The sums of the weights over all labellings in closed form: `s189_sumA`, `s189_sumB`,
  `s189_sumC` (`s189_sum_prod`).

This is the book's union bound reorganised: regime 1 is split by `d ≤ k/4` (where
`σ ≥ k - 2d ≥ k/2` and no condition on `σ` is needed) and `d > k/4` (with `|S| ≥ K₁`), the
count of the divisions with given `d, d_P, b` is replaced by weights per point (a least point
weighs `1/λ`, an anchored point `λ 2^{-σ}`, using `nr ≤ na`), and regime 2 (`|S| < K₁`) uses
only the coarse labels (mixed, pure, `A_W`) and the arrows from mixed points to all pure points
(the book uses those to the larger pure blocks and counts `Q` separately).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Anchored labels. -/
def s189IsAnc : s189Lab V W → Bool
  | some (some _) => true
  | _ => false

instance s189InX_dec (ℓ : W → s189Lab V W) : DecidablePred (s189InX ℓ) := fun c => by
  cases c <;> unfold s189InX <;> infer_instance

/-- `d`: the points of `W` that are not blocks of their own. -/
def s189d (ℓ : W → s189Lab V W) : ℕ := (univ.filter fun w => ℓ w ≠ none).card
/-- `nr`: the least points of larger pure blocks. -/
def s189nr (ℓ : W → s189Lab V W) : ℕ := (univ.filter fun w => ℓ w = some none).card
/-- `na`: the anchored points. -/
def s189na (ℓ : W → s189Lab V W) : ℕ := (univ.filter fun w => s189IsAnc (ℓ w) = true).card
/-- `|S|`. -/
def s189S (ℓ : W → s189Lab V W) : ℕ := (univ.filter fun v => s189InX ℓ (.inl v)).card
/-- `|Q|`. -/
def s189Q (ℓ : W → s189Lab V W) : ℕ := (univ.filter fun t => ℓ t = none).card
/-- The points of the mixed blocks. -/
def s189Mix (ℓ : W → s189Lab V W) : ℕ :=
  (univ.filter fun w => ∃ v, ℓ w = some (some (some (.inl v)))).card

section facts

variable (ℓ : W → s189Lab V W)

lemma s189_d_eq : s189d ℓ = s189nr ℓ + s189na ℓ := by
  unfold s189d s189nr s189na
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rcases ℓ w with _ | _ | _ <;> simp [s189IsAnc]

lemma s189_Q_add_d : s189Q ℓ + s189d ℓ = Fintype.card W := by
  unfold s189Q s189d
  rw [card_filter_add_card_filter_not, card_univ]

lemma s189_nr_le (hv : s189Valid ℓ) : s189nr ℓ ≤ s189na ℓ := by
  unfold s189nr s189na
  refine card_le_card_of_surjOn (fun w => match ℓ w with
    | some (some (some (.inr r))) => r
    | _ => w) ?_
  intro r hr
  have hr' : ℓ r = some none := by simpa using hr
  obtain ⟨w, hw⟩ := hv.2 r hr'
  refine ⟨w, by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hw]; rfl, ?_⟩
  simp only [hw]

lemma s189_mix_le : s189Mix ℓ ≤ s189na ℓ := by
  unfold s189Mix s189na
  refine card_le_card fun w hw => ?_
  obtain ⟨v, hv⟩ := (mem_filter.1 hw).2
  simp only [mem_filter, mem_univ, true_and, hv]
  rfl

lemma s189_S_add_mix [Nonempty V] : Fintype.card V ≤ s189S ℓ + s189Mix ℓ := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have h1 : (univ.filter fun v => ¬ s189InX ℓ (.inl v)).card ≤ s189Mix ℓ := by
    unfold s189Mix
    refine card_le_card_of_surjOn (fun w => match ℓ w with
      | some (some (some (.inl v))) => v
      | _ => v0) ?_
    intro v hv
    have hv' : ¬ s189InX ℓ (.inl v) := by simpa using hv
    simp only [s189InX, not_forall, not_not] at hv'
    obtain ⟨w, hw⟩ := hv'
    exact ⟨w, by simp [hw], by simp only [hw]⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => s189InX ℓ (.inl v))
  rw [card_univ] at h2
  unfold s189S
  omega

/-- The number of points of a sum type with a property. -/
lemma s189_card_sum_filter (P : V ⊕ W → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun v => P (.inl v)).card +
      (univ.filter fun t => P (.inr t)).card := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]

lemma s189_sigma_eq : (univ.filter (s189InX ℓ)).card = s189S ℓ + s189Q ℓ := by
  rw [s189_card_sum_filter]
  rfl

end facts

/-! ## The events -/

section events

variable (RF : Option V → Option V → Prop)

/-- The coordinates fixed in regime 1. -/
def s189T1 (ℓ : W → s189Lab V W) : Finset (W × (V ⊕ W)) :=
  univ.filter fun j => s189IsAnc (ℓ j.1) = true ∧ s189InX ℓ j.2

lemma s189_T1_card (ℓ : W → s189Lab V W) :
    (s189T1 ℓ).card = s189na ℓ * (s189S ℓ + s189Q ℓ) := by
  unfold s189T1
  rw [s189_card_prod_filter (fun w c => s189IsAnc (ℓ w) = true ∧ s189InX ℓ c)]
  have : ∀ w, (univ.filter fun c => s189IsAnc (ℓ w) = true ∧ s189InX ℓ c).card =
      if s189IsAnc (ℓ w) = true then s189S ℓ + s189Q ℓ else 0 := by
    intro w
    split_ifs with h
    · rw [← s189_sigma_eq]; simp [h]
    · simp [h]
  rw [sum_congr rfl fun w _ => this w, sum_ite, sum_const_zero, add_zero, sum_const,
    smul_eq_mul]
  rfl

open Classical in
/-- The values that the anchors force in regime 1. -/
noncomputable def s189g1 (ℓ : W → s189Lab V W) (j : W × (V ⊕ W)) (x : W × (V ⊕ W) → Bool) :
    Bool :=
  match ℓ j.1 with
  | some (some y) => decide (s189G RF x y (some j.2))
  | _ => false

open Classical in
/-- **The count of regime 1**: `#E1 ≤ 2^N (1/2)^{σ · na}`. -/
theorem s189_E1_card (ℓ : W → s189Lab V W) :
    ((univ.filter fun e => s189E1 RF ℓ e).card : ℝ) ≤
      2 ^ Fintype.card (W × (V ⊕ W)) * (1 / 2) ^ (s189na ℓ * (s189S ℓ + s189Q ℓ)) := by
  rw [← s189_T1_card]
  by_cases hv : s189Valid ℓ
  · refine s189_card_le_real (s189T1 ℓ) (s189g1 RF ℓ) ?_ _ ?_
    · intro j hj x x' hxx'
      obtain ⟨w, c⟩ := j
      have hj' := (mem_filter.1 hj).2
      simp only at hj'
      unfold s189g1
      simp only
      rcases hl : ℓ w with _ | _ | y
      · rfl
      · rfl
      · rcases y with _ | v | r
        · rfl
        · rcases c with u | t <;> rfl
        · have hr := hv.1 w r hl
          have hnot : (r, c) ∉ s189T1 ℓ := by
            intro h
            have := (mem_filter.1 h).2.1
            simp only [hr] at this
            simp [s189IsAnc] at this
          have hx : x (r, c) = x' (r, c) := hxx' _ hnot
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_iff]
          simp only [s189G, hx]
    · intro x hx j hj
      obtain ⟨w, c⟩ := j
      obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
      simp only at h1 h2
      unfold s189g1
      simp only
      rcases hl : ℓ w with _ | _ | y
      · rw [hl] at h1; simp [s189IsAnc] at h1
      · rw [hl] at h1; simp [s189IsAnc] at h1
      · have := hx.2.2 w y hl c h2
        simp only [← this]
        cases x (w, c) <;> simp
  · have : (univ.filter fun e => s189E1 RF ℓ e) = ∅ :=
      filter_eq_empty_iff.2 fun e _ h => hv h.1
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- The coordinates fixed in regime 2. -/
def s189P2 (g : W → Option (Option V)) (w : W) (c : V ⊕ W) : Prop :=
  match g w, c with
  | some (some v), .inl u => ¬ RF (some v) (some u)
  | some (some _), .inr t => g t = none
  | _, _ => False

/-- The number of points of the mixed blocks of a coarse labelling. -/
def s189B (g : W → Option (Option V)) : ℕ :=
  (univ.filter fun w => ∃ v, g w = some (some v)).card

/-- The number of pure points of a coarse labelling. -/
def s189Pi (g : W → Option (Option V)) : ℕ := (univ.filter fun t => g t = none).card

open Classical in
/-- **The count of regime 2**: `#E2 ≤ 2^N (1/2)^{B (m - 3 + π)}`. -/
theorem s189_E2_card (hN : ∀ v, Fintype.card V - 3 ≤
      (univ.filter fun u => ¬ RF (some v) (some u)).card) (g : W → Option (Option V)) :
    ((univ.filter fun e => s189E2 RF g e).card : ℝ) ≤
      2 ^ Fintype.card (W × (V ⊕ W)) *
        (1 / 2) ^ (s189B g * (Fintype.card V - 3 + s189Pi g)) := by
  set T : Finset (W × (V ⊕ W)) := univ.filter fun j => s189P2 RF g j.1 j.2
  have hT : s189B g * (Fintype.card V - 3 + s189Pi g) ≤ T.card := by
    rw [s189_card_prod_filter (s189P2 RF g)]
    unfold s189B
    rw [card_eq_sum_ones, sum_mul, one_mul, sum_filter]
    refine sum_le_sum fun w _ => ?_
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [s189_card_sum_filter]
      unfold s189P2 s189Pi
      simp only [hv]
      exact Nat.add_le_add (hN v) le_rfl
    · exact Nat.zero_le _
  have hc := s189_card_le_real T (fun _ _ => false) (fun _ _ _ _ _ => rfl)
    (fun e => s189E2 RF g e) (by
      intro e he j hj
      obtain ⟨w, c⟩ := j
      have hj' := (mem_filter.1 hj).2
      simp only [s189P2] at hj'
      rcases hgw : g w with _ | _ | v
      · rw [hgw] at hj'; exact absurd hj' (by rcases c <;> simp)
      · rw [hgw] at hj'; exact absurd hj' (by rcases c <;> simp)
      · rw [hgw] at hj'
        rcases c with u | t
        · exact (he w v hgw).1 u hj'
        · exact (he w v hgw).2 t hj')
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hT

end events

/-! ## Two real inequalities -/

lemma s189_wB_real {k nr na K1 : ℕ} (hexp : k + 3 * nr ≤ 11 * na) :
    (1 / 2 : ℝ) ^ (K1 * na) ≤ (1 / 2) ^ k * (1 / 8) ^ nr * (2 ^ 11 * (1 / 2) ^ K1) ^ na := by
  obtain ⟨t, ht⟩ : ∃ t, 11 * na = k + 3 * nr + t := ⟨_, (Nat.add_sub_cancel' hexp).symm⟩
  rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ht,
    pow_add, pow_add]
  have h1 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (3 * nr) * 2 ^ (3 * nr) = 1 := by rw [← mul_pow]; norm_num
  have h3 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ (K1 * na) := by positivity
  calc (1 / 2 : ℝ) ^ (K1 * na) ≤ 2 ^ t * (1 / 2) ^ (K1 * na) := le_mul_of_one_le_left h4 h3
    _ = ((1 / 2) ^ k * 2 ^ k) * ((1 / 2) ^ (3 * nr) * 2 ^ (3 * nr)) * 2 ^ t *
          (1 / 2) ^ (K1 * na) := by rw [h1, h2]; ring
    _ = _ := by rw [mul_comm K1 na]; ring

/-! ## The weights -/

section weights

variable (ℓ : W → s189Lab V W)

/-- **Weight A** (`4d ≤ k`): `(1/2)^{σ na} ≤ (c₀^k)^d`. -/
theorem s189_wA [Nonempty V] (hv : s189Valid ℓ) (h4 : 4 * s189d ℓ ≤ Fintype.card V + Fintype.card W)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hc4 : c0 ^ 4 = 1 / 2) :
    (1 / 2 : ℝ) ^ (s189na ℓ * (s189S ℓ + s189Q ℓ)) ≤
      (c0 ^ (Fintype.card V + Fintype.card W)) ^ s189d ℓ := by
  have hd := s189_d_eq ℓ
  have hq := s189_Q_add_d ℓ
  have hnr := s189_nr_le ℓ hv
  have hS := s189_S_add_mix ℓ
  have hmix := s189_mix_le ℓ
  set k := Fintype.card V + Fintype.card W
  have h2s : k ≤ 2 * (s189S ℓ + s189Q ℓ) := by omega
  have h2a : s189d ℓ ≤ 2 * s189na ℓ := by omega
  have hkey : k * s189d ℓ ≤ 4 * (s189na ℓ * (s189S ℓ + s189Q ℓ)) := by
    calc k * s189d ℓ ≤ (2 * (s189S ℓ + s189Q ℓ)) * (2 * s189na ℓ) :=
          Nat.mul_le_mul h2s h2a
      _ = 4 * (s189na ℓ * (s189S ℓ + s189Q ℓ)) := by ring
  rw [← hc4, ← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one hc0 hc1 (by linarith)

/-- **Weight B** (`k < 4d`, `|S| ≥ K₁`). -/
theorem s189_wB (hv : s189Valid ℓ) (h4 : Fintype.card V + Fintype.card W < 4 * s189d ℓ)
    {K1 : ℕ} (hK : K1 ≤ s189S ℓ) :
    (1 / 2 : ℝ) ^ (s189na ℓ * (s189S ℓ + s189Q ℓ)) ≤
      (1 / 2) ^ (Fintype.card V + Fintype.card W) * (1 / 8) ^ s189nr ℓ *
        (2 ^ 11 * (1 / 2) ^ K1) ^ s189na ℓ := by
  have hd := s189_d_eq ℓ
  have hnr := s189_nr_le ℓ hv
  set k := Fintype.card V + Fintype.card W
  have h1 : (1 / 2 : ℝ) ^ (s189na ℓ * (s189S ℓ + s189Q ℓ)) ≤ (1 / 2) ^ (K1 * s189na ℓ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  refine h1.trans ?_
  have hexp : k + 3 * s189nr ℓ ≤ 11 * s189na ℓ := by omega
  exact s189_wB_real hexp

end weights

section weightC

/-- **Weight C** (`B ≥ B₀`). -/
theorem s189_wC {B P B0 a : ℕ} (hB : B0 ≤ B) :
    (1 / 2 : ℝ) ^ (B * (a + P)) ≤
      (1 / 8) ^ B0 * ((1 / 2) ^ B0) ^ P * (8 * (1 / 2) ^ a) ^ B := by
  obtain ⟨t, rfl⟩ : ∃ t, B = B0 + t := ⟨_, (Nat.add_sub_cancel' hB).symm⟩
  have h1 : (1 / 8 : ℝ) ^ B0 * 8 ^ B0 = 1 := by rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ ((B0 + t) * P) ≤ (1 / 2) ^ (B0 * P) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have h3 : (1 : ℝ) ≤ 8 ^ t := one_le_pow₀ (by norm_num)
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ ((B0 + t) * a) := by positivity
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ (B0 * P) := by positivity
  calc (1 / 2 : ℝ) ^ ((B0 + t) * (a + P))
        = (1 / 2) ^ ((B0 + t) * a) * (1 / 2) ^ ((B0 + t) * P) := by rw [mul_add, pow_add]
    _ ≤ (1 / 2) ^ ((B0 + t) * a) * (1 / 2) ^ (B0 * P) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 8 ^ t * ((1 / 2) ^ ((B0 + t) * a) * (1 / 2) ^ (B0 * P)) :=
        le_mul_of_one_le_left (by positivity) h3
    _ = ((1 / 8) ^ B0 * 8 ^ B0) * 8 ^ t * ((1 / 2) ^ ((B0 + t) * a) * (1 / 2) ^ (B0 * P)) := by
        rw [h1]; ring
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

end weightC

/-! ## The sums of the weights -/

section sums

/-- **The sum of regime 1, `d ≤ k/4`**: `∑_ℓ [d ≥ 1] c^d = (1 + (k+2) c)^{|W|} - 1`. -/
theorem s189_sumA (c : ℝ) :
    ∑ ℓ : W → s189Lab V W, (if 1 ≤ s189d ℓ then c ^ s189d ℓ else 0) =
      (1 + (Fintype.card V + Fintype.card W + 2) * c) ^ Fintype.card W - 1 := by
  have hprod : ∀ ℓ : W → s189Lab V W, c ^ s189d ℓ = ∏ w, (if ℓ w ≠ none then c else 1) :=
    fun ℓ => by rw [s189_prod_ite]; rfl
  have htot : ∑ ℓ : W → s189Lab V W, c ^ s189d ℓ =
      (1 + (Fintype.card V + Fintype.card W + 2) * c) ^ Fintype.card W := by
    simp_rw [hprod]
    rw [s189_sum_prod (fun l : s189Lab V W => if l ≠ none then c else 1)]
    congr 1
    rw [Fintype.sum_option]
    simp only [ne_eq, not_true_eq_false, ite_false, reduceCtorEq, not_false_eq_true, ite_true,
      sum_const, card_univ, Fintype.card_option, Fintype.card_sum, nsmul_eq_mul]
    push_cast
    ring
  have hzero : ∑ ℓ : W → s189Lab V W, (if s189d ℓ = 0 then c ^ s189d ℓ else 0) = 1 := by
    have : ∀ ℓ : W → s189Lab V W, (if s189d ℓ = 0 then c ^ s189d ℓ else 0) =
        if ℓ = fun _ => none then 1 else 0 := by
      intro ℓ
      have hiff : s189d ℓ = 0 ↔ ℓ = fun _ => none := by
        unfold s189d
        rw [card_eq_zero, filter_eq_empty_iff, funext_iff]
        simp
      by_cases h : ℓ = fun _ => none
      · rw [ite_eq_left (hiff.2 h), ite_eq_left h, hiff.2 h, pow_zero]
      · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
    simp_rw [this]
    rw [sum_ite_eq' univ (fun _ => none) (fun _ => (1 : ℝ))]
    simp
  have hsplit : ∀ ℓ : W → s189Lab V W, c ^ s189d ℓ =
      (if 1 ≤ s189d ℓ then c ^ s189d ℓ else 0) + (if s189d ℓ = 0 then c ^ s189d ℓ else 0) := by
    intro ℓ
    by_cases h : s189d ℓ = 0
    · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
    · rw [ite_eq_left (by omega), ite_eq_right h, add_zero]
  rw [← htot, ← hzero, Finset.sum_congr rfl (fun ℓ _ => hsplit ℓ), sum_add_distrib]
  ring

/-- **The sum of regime 1, `d > k/4`**. -/
theorem s189_sumB (b : ℝ) :
    ∑ ℓ : W → s189Lab V W, (1 / 8 : ℝ) ^ s189nr ℓ * b ^ s189na ℓ =
      (1 + 1 / 8 + (Fintype.card V + Fintype.card W + 1) * b) ^ Fintype.card W := by
  have hprod : ∀ ℓ : W → s189Lab V W, (1 / 8 : ℝ) ^ s189nr ℓ * b ^ s189na ℓ =
      ∏ w, ((if ℓ w = some none then 1 / 8 else 1) *
        (if s189IsAnc (ℓ w) = true then b else 1)) := by
    intro ℓ
    rw [prod_mul_distrib, s189_prod_ite, s189_prod_ite]
    rfl
  simp_rw [hprod]
  rw [s189_sum_prod (fun l : s189Lab V W => (if l = some none then 1 / 8 else 1) *
    (if s189IsAnc l = true then b else 1))]
  congr 1
  rw [Fintype.sum_option, Fintype.sum_option]
  simp [s189IsAnc, Fintype.card_option, Fintype.card_sum]
  ring

/-- **The sum of regime 2**. -/
theorem s189_sumC (a z : ℝ) :
    ∑ g : W → Option (Option V), a ^ s189Pi g * z ^ s189B g =
      (1 + a + Fintype.card V * z) ^ Fintype.card W := by
  have hprod : ∀ g : W → Option (Option V), a ^ s189Pi g * z ^ s189B g =
      ∏ w, ((if g w = none then a else 1) * (if ∃ v, g w = some (some v) then z else 1)) := by
    intro g
    rw [prod_mul_distrib, s189_prod_ite, s189_prod_ite]
    rfl
  simp_rw [hprod]
  rw [s189_sum_prod (fun l : Option (Option V) => (if l = none then a else 1) *
    (if ∃ v, l = some (some v) then z else 1))]
  congr 1
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [reduceCtorEq, ite_false, ite_true, exists_false, mul_one, one_mul, Option.some.injEq,
    exists_eq', sum_const, card_univ, nsmul_eq_mul, not_false_eq_true]
  ring

end sums

end Modal
