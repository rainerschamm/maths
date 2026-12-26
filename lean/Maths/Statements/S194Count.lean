import Maths.Statements.S194a
import Maths.Statements.S189c

/-!
# S194(b), the event `Ω` and the cells (monograph Theorem 10.36(b))

Notation of `Maths/Statements/S194a.lean`; `n = |W|`, `r = |V|`. `Ω` (`s194Ω`) is (E1) and (E2).
The *weight* of a pattern `p : V → Bool` (`s194wt`) is `0` if it has fewer than four ones, `1/2`
if it is one of the `a j`, and `1` otherwise; `τ = ∑_p wt(p)` (`s194τ`).

* `s194_card_false`: `#{y : ι → Bool | y = false on K} = 2^{|ι|} (1/2)^{|K|}`.
* `s194_card_Ω`: `|Ω| = 2^{n²} τ^n`, exactly: for fixed arrows into `V` (E1), (E2) fixes the
  arrows `u_j → t` for the `t` with pattern `a_j`, one for each `t` whose pattern is some `a_j`
  (`a` injective).
* `s194_card_miss`: for `w ≠ u_j`, the frames of `Ω` in which `w` has no arrow into the cell of
  `a_j` are at most `2^{n²} (τ - 1/4)^n` (`s194_sum_wt'`): these arrows are not fixed by (E2)
  (if `w = u_i`, `i ≠ j`, its fixed arrows go to the cell of `a_i`, disjoint from that of `a_j`).

This replaces the book's sum over the configurations with good cells: `|Ω|` is computed exactly,
and the probability that `w` misses the cell of `a_j` is averaged over the configurations, so no
tail bounds for the sizes of the cells are needed.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option linter.unusedSectionVars false

namespace Modal

open Finset

/-- **Coordinates fixed to `false`**: `2^{|ι|} (1/2)^{|K|}` maps. -/
lemma s194_card_false {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι) :
    ((univ.filter fun y : ι → Bool => ∀ i ∈ K, y i = false).card : ℝ) =
      2 ^ Fintype.card ι * (1 / 2) ^ K.card := by
  have hset : (univ.filter fun y : ι → Bool => ∀ i ∈ K, y i = false) =
      Fintype.piFinset fun i => if i ∈ K then {false} else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · simp [h i hi]
      · exact mem_univ _
    · intro h i hi
      have := h i
      rw [ite_eq_left hi] at this
      simpa using this
  rw [hset, Fintype.card_piFinset]
  push_cast
  have : ∀ i, ((if i ∈ K then ({false} : Finset Bool) else univ).card : ℝ) =
      2 * (if i ∈ K then 1 / 2 else 1) := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_const, card_univ,
    s189_prod_ite]
  congr 2
  rw [filter_mem_eq_inter, univ_inter]

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {s : ℕ}

/-- `Ω`: (E1) and (E2). -/
def s194Ω (u : Fin s → W) (a : Fin s → V → Bool) (e : W × (V ⊕ W) → Bool) : Prop :=
  s193E1 e ∧ s194E2 u a e

/-- `w` has no arrow into the cell of `a j`. -/
def s194Miss (a : Fin s → V → Bool) (j : Fin s) (w : W) (e : W × (V ⊕ W) → Bool) : Prop :=
  ∀ t, s194Pat e t = a j → e (w, .inr t) = false

open Classical in
/-- The weight of a pattern. -/
noncomputable def s194wt (a : Fin s → V → Bool) (p : V → Bool) : ℝ :=
  (if 4 ≤ (univ.filter fun v => p v = true).card then 1 else 0) *
    (if ∃ j, a j = p then 1 / 2 else 1)

/-- `τ`. -/
noncomputable def s194τ (a : Fin s → V → Bool) : ℝ := ∑ p, s194wt a p

open Classical in
/-- The weight with the cell of `a j` missed. -/
noncomputable def s194wt' (a : Fin s → V → Bool) (j : Fin s) (p : V → Bool) : ℝ :=
  s194wt a p * (if p = a j then 1 / 2 else 1)

lemma s194wt_nonneg (a : Fin s → V → Bool) (p : V → Bool) : 0 ≤ s194wt a p := by
  unfold s194wt; split_ifs <;> norm_num

lemma s194wt_le_one (a : Fin s → V → Bool) (p : V → Bool) : s194wt a p ≤ 1 := by
  unfold s194wt; split_ifs <;> norm_num

/-- `∑_p wt'(p) = τ - 1/4` when `a j` has at least four ones. -/
lemma s194_sum_wt' {a : Fin s → V → Bool} (j : Fin s)
    (ha4 : 4 ≤ (univ.filter fun v => a j v = true).card) :
    ∑ p, s194wt' a j p = s194τ a - 1 / 4 := by
  classical
  have h : ∀ p, s194wt' a j p = s194wt a p - (if p = a j then 1 / 4 else 0) := by
    intro p
    unfold s194wt' s194wt
    by_cases hp : p = a j
    · subst hp
      rw [ite_eq_left ha4, ite_eq_left ⟨j, rfl⟩, ite_eq_left rfl, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hp, ite_eq_right hp]; ring
  rw [Finset.sum_congr rfl fun p _ => h p, sum_sub_distrib, sum_ite_eq' univ (a j)]
  simp [s194τ]

section split

variable (u : Fin s → W) (a : Fin s → V → Bool)

open Classical in
/-- The coordinates that (E2) fixes, for the arrows `x` into `V`. -/
noncomputable def s194K (x : W × V → Bool) : Finset (W × W) :=
  univ.filter fun i => ∃ j, i.1 = u j ∧ (fun v => x (i.2, v)) = a j

open Classical in
lemma s194_card_K (ha : Function.Injective a) (x : W × V → Bool) :
    (s194K u a x).card = (univ.filter fun t => ∃ j, a j = fun v => x (t, v)).card := by
  unfold s194K
  rw [card_filter, Fintype.sum_prod_type_right, card_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : ∃ j, a j = fun v => x (t, v)
  · obtain ⟨j0, hj0⟩ := h
    rw [ite_eq_left ⟨j0, hj0⟩]
    rw [← card_filter]
    rw [card_eq_one]
    refine ⟨u j0, ?_⟩
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨j, hw, hj⟩
      rw [hw, ha (hj0.trans hj)]
    · intro hw
      exact ⟨j0, hw, hj0.symm⟩
  · rw [ite_eq_right h]
    refine sum_eq_zero fun w _ => ?_
    rw [ite_eq_right]
    rintro ⟨j, -, hj⟩
    exact h ⟨j, hj.symm⟩

open Classical in
/-- The coordinates of "`w` misses the cell of `a j`". -/
noncomputable def s194M (j : Fin s) (w : W) (x : W × V → Bool) : Finset (W × W) :=
  univ.filter fun i => i.1 = w ∧ (fun v => x (i.2, v)) = a j

open Classical in
lemma s194_card_M (j : Fin s) (w : W) (x : W × V → Bool) :
    (s194M a j w x).card = (univ.filter fun t => (fun v => x (t, v)) = a j).card := by
  unfold s194M
  rw [card_filter, Fintype.sum_prod_type, card_filter]
  rw [Finset.sum_eq_single w]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma s194_disj (ha : Function.Injective a) {j : Fin s} {w : W}
    (hw : w ≠ u j) (x : W × V → Bool) : Disjoint (s194K u a x) (s194M a j w x) := by
  classical
  rw [disjoint_left]
  intro i hK hM
  obtain ⟨j', h1, h2⟩ := (mem_filter.1 hK).2
  obtain ⟨h3, h4⟩ := (mem_filter.1 hM).2
  have : j' = j := ha (h2.symm.trans h4)
  subst this
  exact hw (h3.symm.trans h1)

end split

open Classical in
/-- Sums of products over the rows on `V`: `∑_x ∏_t g(row_x(t)) = (∑_p g(p))^n`. -/
lemma s194_sum_rows (g : (V → Bool) → ℝ) :
    ∑ x : W × V → Bool, ∏ t, g (fun v => x (t, v)) = (∑ p, g p) ^ Fintype.card W := by
  rw [← s189_sum_prod g]
  exact Fintype.sum_equiv (Equiv.curry W V Bool) _ _ fun x => rfl

open Classical in
/-- **`|Ω| = 2^{n²} τ^n`.** -/
theorem s194_card_Ω {u : Fin s → W} {a : Fin s → V → Bool} (ha : Function.Injective a) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e).card : ℝ) =
      2 ^ (Fintype.card W * Fintype.card W) * s194τ a ^ Fintype.card W := by
  set E1x : (W × V → Bool) → Prop := fun x =>
    ∀ w, 4 ≤ (univ.filter fun v => x (w, v) = true).card
  have hcard : (univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e).card =
      (univ.filter fun xy : (W × V → Bool) × (W × W → Bool) =>
        E1x xy.1 ∧ ∀ i ∈ s194K u a xy.1, xy.2 i = false).card := by
    refine card_equiv s189Split fun e => ?_
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    simp only [s194Ω, s193E1, s194E2, s194K, E1x, s189Split, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨w, t⟩ hi
      obtain ⟨j, rfl, hj⟩ := (mem_filter.1 hi).2
      exact h2 j t hj
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j t ht => h2 (u j, t) (mem_filter.2 ⟨mem_univ _, j, rfl, ht⟩)⟩
  have hprod := s189_card_prod_filter (fun x (y : W × W → Bool) =>
    E1x x ∧ ∀ i ∈ s194K u a x, y i = false)
  beta_reduce at hprod
  rw [hcard, hprod]
  push_cast
  have hx : ∀ x : W × V → Bool, ((univ.filter fun y : W × W → Bool =>
      E1x x ∧ ∀ i ∈ s194K u a x, y i = false).card : ℝ) =
      2 ^ (Fintype.card W * Fintype.card W) * ∏ t, s194wt a (fun v => x (t, v)) := by
    intro x
    have hprod : ∏ t, s194wt a (fun v => x (t, v)) =
        (if E1x x then 1 else 0) * (1 / 2) ^ (s194K u a x).card := by
      unfold s194wt
      rw [prod_mul_distrib, Fintype.prod_boole, s189_prod_ite, s194_card_K u a ha]
    rw [hprod]
    by_cases hE : E1x x
    · rw [ite_eq_left hE, one_mul]
      have : (univ.filter fun y : W × W → Bool => E1x x ∧ ∀ i ∈ s194K u a x, y i = false) =
          univ.filter fun y : W × W → Bool => ∀ i ∈ s194K u a x, y i = false := by
        ext y; simp [hE]
      rw [this, s194_card_false, Fintype.card_prod]
    · rw [ite_eq_right hE, zero_mul, mul_zero]
      have : (univ.filter fun y : W × W → Bool => E1x x ∧ ∀ i ∈ s194K u a x, y i = false) =
          ∅ := by
        ext y; simp [hE]
      rw [this, card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun x _ => hx x, ← mul_sum, s194_sum_rows]
  rfl

open Classical in
/-- **Missing a cell**: for `w ≠ u j`, `|Ω ∧ w misses the cell of a j| ≤ 2^{n²} (τ - 1/4)^n`. -/
theorem s194_card_miss {u : Fin s → W} {a : Fin s → V → Bool} (ha : Function.Injective a)
    (j : Fin s) (ha4 : 4 ≤ (univ.filter fun v => a j v = true).card)
    {w : W} (hw : w ≠ u j) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e ∧ s194Miss a j w e).card : ℝ) ≤
      2 ^ (Fintype.card W * Fintype.card W) * (s194τ a - 1 / 4) ^ Fintype.card W := by
  set E1x : (W × V → Bool) → Prop := fun x =>
    ∀ w, 4 ≤ (univ.filter fun v => x (w, v) = true).card
  have hcard : (univ.filter fun e : W × (V ⊕ W) → Bool => s194Ω u a e ∧ s194Miss a j w e).card =
      (univ.filter fun xy : (W × V → Bool) × (W × W → Bool) =>
        E1x xy.1 ∧ ∀ i ∈ s194K u a xy.1 ∪ s194M a j w xy.1, xy.2 i = false).card := by
    refine card_equiv s189Split fun e => ?_
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    simp only [s194Ω, s193E1, s194E2, s194K, s194M, s194Miss, E1x, mem_union,
      s189Split, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rintro ⟨w', t⟩ (hi | hi)
      · obtain ⟨j', rfl, hj⟩ := (mem_filter.1 hi).2
        exact h2 j' t hj
      · obtain ⟨rfl, hj⟩ := (mem_filter.1 hi).2
        exact h3 t hj
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j' t ht => h2 (u j', t) (Or.inl (mem_filter.2 ⟨mem_univ _, j', rfl, ht⟩))⟩,
        fun t ht => h2 (w, t) (Or.inr (mem_filter.2 ⟨mem_univ _, rfl, ht⟩))⟩
  have hprod := s189_card_prod_filter (fun x (y : W × W → Bool) =>
    E1x x ∧ ∀ i ∈ s194K u a x ∪ s194M a j w x, y i = false)
  beta_reduce at hprod
  rw [hcard, hprod]
  push_cast
  have hx : ∀ x : W × V → Bool, ((univ.filter fun y : W × W → Bool =>
      E1x x ∧ ∀ i ∈ s194K u a x ∪ s194M a j w x, y i = false).card : ℝ) =
      2 ^ (Fintype.card W * Fintype.card W) * ∏ t, s194wt' a j (fun v => x (t, v)) := by
    intro x
    have hprod : ∏ t, s194wt' a j (fun v => x (t, v)) =
        (if E1x x then 1 else 0) * (1 / 2) ^ (s194K u a x ∪ s194M a j w x).card := by
      unfold s194wt' s194wt
      rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_boole, s189_prod_ite, s189_prod_ite,
        card_union_of_disjoint (s194_disj u a ha hw x), s194_card_K u a ha, s194_card_M,
        pow_add, mul_assoc]
    rw [hprod]
    by_cases hE : E1x x
    · rw [ite_eq_left hE, one_mul]
      have : (univ.filter fun y : W × W → Bool =>
          E1x x ∧ ∀ i ∈ s194K u a x ∪ s194M a j w x, y i = false) =
          univ.filter fun y : W × W → Bool => ∀ i ∈ s194K u a x ∪ s194M a j w x, y i = false := by
        ext y; simp [hE]
      rw [this, s194_card_false, Fintype.card_prod]
    · rw [ite_eq_right hE, zero_mul, mul_zero]
      have : (univ.filter fun y : W × W → Bool =>
          E1x x ∧ ∀ i ∈ s194K u a x ∪ s194M a j w x, y i = false) = ∅ := by
        ext y; simp [hE]
      rw [this, card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun x _ => hx x, ← mul_sum, s194_sum_rows, s194_sum_wt' j ha4]

end Modal
