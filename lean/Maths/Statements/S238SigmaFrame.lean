import Maths.Statements.S238
import Maths.Statements.S230SigmaFrame

/-!
# S238σ, part 1: the keys, the points of `𝓗^τ_{σ,f}`, and the labels that occur

Source: the monograph, chapter 14, Definition `def:H-tau-frames` and the proof of Theorem 14.65
(`\stno{238}`); `thesis/statements/238-frames-for-the-last-three-types-without-g1.md`.

## Keys and the count of points

A *triple* (`s238sg_Tri`) is `(M_D, M_E, M_K)`, three sets of patterns; its weight is
`w = |M_D| + |M_E| + 2 |M_K|` (`s238sg_wt3`). It is *low* (`s238sg_low`) if `|M_D|, |M_E| ≤ 3`
and `w ≤ 3`, and a *key* (`s238sg_key`) if `|M_D|, |M_E| ≤ 3` and `w = 4`. A label is a value
`(α, β_C, β_B)` at `r̂, ŷ_C, ŷ_B` with a triple (`s238sg_labEquiv`).

* `s238sg_card_low`: `129` triples are low; `s238sg_card_key`: there are `186` keys (both
  `decide +kernel`);
* `s238sg_card_bookS`: for every `σ`, `|s238_bookS σ| = 8 · (129 + N_σ)`, where `N_σ` is the
  number of keys with `σ = 1` (`s238sg_nkey`, at most `186`);
* `s238sg_card_points`, `s238sg_points_range`: **the book's frame `𝓗^τ_{σ,f}`
  (`s238_H … (s238_bookS σ)`) has `15 + 8 · (129 + N_σ)` points, between `1,047` and `2,535`.**

## The labels that occur (the deterministic step of the book's proof)

For classes `π` on a set `Q` of a frame `x` put `σ_x(t) = [s(0,0,0,t) ≤ s₀]`
(`s238sg_sig`; `s(M)` is `s238_sG`, the number of points of `Q` in the classes of `M`).
`s238sg_SL_eq`: assume

* (KG) `s238_KG Q π s₀ s₁` with `s₀ + 3 < s₁`;
* every point outside `Q` has an admissible label with `s(M) ≤ s₀` (from `s238_Gd`, N3), and
  every admissible label with `s(M) ≤ s₀` is the label of a point outside `Q` (N4);
* the single classes `r̂, ŷ_C, ŷ_B` have at most one point of `Q`;
* (Bal) every `D`- and `E`-class has between `lo` and `hi` points and every `K`-class between
  `2 lo` and `2 hi`, with `3 hi + 3 ≤ s₀ < 5 lo`.

Then the set of the labels that occur (`s238_SL Q π x`) is exactly `s238_bookS σ_x`. The proof is
the book's: `s(M)` lies between `w · lo` and `w · hi + 3`, so `w ≤ 3` gives `s(M) ≤ s₀` and
`w ≥ 5` gives `s(M) > s₀`; for `w = 4`, `s(M)` and `s(0,0,0,t)` differ by at most `3`, so (KG)
makes them lie on the same side of the gap.
-/

namespace Modal.S238

open Finset Modal.S230 Modal.S234

/-! ## Triples, keys, and the count of points -/

/-- A triple `(M_D, M_E, M_K)`. -/
abbrev s238sg_Tri := (Bool × Bool → Bool) × (Bool × Bool → Bool) × (Bool × Bool → Bool)

/-- The weight `|M_D| + |M_E| + 2 |M_K|`. -/
def s238sg_wt3 (t : s238sg_Tri) : ℕ := s238_cnt t.1 + s238_cnt t.2.1 + 2 * s238_cnt t.2.2

/-- A low triple: `|M_D|, |M_E| ≤ 3` and `w ≤ 3`. -/
def s238sg_low (t : s238sg_Tri) : Prop :=
  s238_cnt t.1 ≤ 3 ∧ s238_cnt t.2.1 ≤ 3 ∧ s238sg_wt3 t ≤ 3

/-- A key: `|M_D|, |M_E| ≤ 3` and `w = 4`. -/
def s238sg_key (t : s238sg_Tri) : Prop :=
  s238_cnt t.1 ≤ 3 ∧ s238_cnt t.2.1 ≤ 3 ∧ s238sg_wt3 t = 4

instance : DecidablePred s238sg_low := fun t => by unfold s238sg_low; infer_instance

instance : DecidablePred s238sg_key := fun t => by unfold s238sg_key; infer_instance

/-- `129` triples are low. -/
lemma s238sg_card_low : (univ.filter s238sg_low).card = 129 := by
  decide +kernel

/-- **There are `186` keys.** -/
lemma s238sg_card_key : (univ.filter s238sg_key).card = 186 := by
  decide +kernel

/-- The label with the values `a` at `r̂, ŷ_C, ŷ_B` and the triple `t`. -/
def s238sg_mk (a : Bool × Bool × Bool) (t : s238sg_Tri) : s238_Lab
  | .r => a.1
  | .c => a.2.1
  | .b => a.2.2
  | .d i => t.1 i
  | .e i => t.2.1 i
  | .k i => t.2.2 i

/-- The triple of a label. -/
def s238sg_tri (l : s238_Lab) : s238sg_Tri :=
  (fun i => l (.d i), fun i => l (.e i), fun i => l (.k i))

/-- Labels are values at `r̂, ŷ_C, ŷ_B` with a triple. -/
def s238sg_labEquiv : (Bool × Bool × Bool) × s238sg_Tri ≃ s238_Lab where
  toFun p := s238sg_mk p.1 p.2
  invFun l := ((l .r, l .c, l .b), s238sg_tri l)
  left_inv p := by rcases p with ⟨⟨a1, a2, a3⟩, t1, t2, t3⟩; rfl
  right_inv l := by funext j; cases j <;> rfl

/-- The number of keys with `σ = 1`. -/
def s238sg_nkey (σ : s238sg_Tri → Bool) : ℕ :=
  ((univ.filter s238sg_key).filter fun t => σ t = true).card

lemma s238sg_nkey_le (σ : s238sg_Tri → Bool) : s238sg_nkey σ ≤ 186 := by
  unfold s238sg_nkey
  rw [← s238sg_card_key]
  exact card_filter_le _ _

/-- The book's labels, as the image of a product. -/
lemma s238sg_bookS_eq (σ : s238sg_Tri → Bool) :
    s238_bookS σ = ((univ : Finset (Bool × Bool × Bool)) ×ˢ
      (univ.filter s238sg_low ∪ (univ.filter s238sg_key).filter fun t => σ t = true)).map
        s238sg_labEquiv.toEmbedding := by
  ext l
  rw [mem_map_equiv, s238_bookS, mem_filter, mem_product, mem_union, mem_filter, mem_filter,
    mem_filter]
  have hu : ∀ {α : Type} [Fintype α] (a : α), a ∈ (univ : Finset α) := fun a => mem_univ a
  constructor
  · rintro ⟨-, h1, h2, h3 | ⟨h3, h4⟩⟩
    · exact ⟨hu _, Or.inl ⟨hu _, h1, h2, h3⟩⟩
    · exact ⟨hu _, Or.inr ⟨⟨hu _, h1, h2, h3⟩, h4⟩⟩
  · rintro ⟨-, ⟨-, h1, h2, h3⟩ | ⟨⟨-, h1, h2, h3⟩, h4⟩⟩
    · exact ⟨hu _, h1, h2, Or.inl h3⟩
    · exact ⟨hu _, h1, h2, Or.inr ⟨h3, h4⟩⟩

/-- **`|s238_bookS σ| = 8 · (129 + N_σ)`.** -/
lemma s238sg_card_bookS (σ : s238sg_Tri → Bool) :
    (s238_bookS σ).card = 8 * (129 + s238sg_nkey σ) := by
  rw [s238sg_bookS_eq, card_map, card_product, card_union_of_disjoint, s238sg_card_low]
  · rfl
  · rw [Finset.disjoint_left]
    intro t h1 h2
    have := (mem_filter.1 h1).2.2.2
    have := (mem_filter.1 (mem_filter.1 h2).1).2.2.2
    omega

lemma s238sg_card_C : Fintype.card s238_C = 15 := by rfl

/-- **The count of the book**: `𝓗^τ_{σ,f}` has `15 + 8 · (129 + N_σ)` points. -/
theorem s238sg_card_points (σ : s238sg_Tri → Bool) :
    Fintype.card (s238_Pt (s238_bookS σ)) = 15 + 8 * (129 + s238sg_nkey σ) := by
  rw [Fintype.card_sum, s238sg_card_C, Fintype.card_coe, s238sg_card_bookS]

/-- **The range of the book**: between `1,047` and `2,535` points. -/
theorem s238sg_points_range (σ : s238sg_Tri → Bool) :
    1047 ≤ Fintype.card (s238_Pt (s238_bookS σ)) ∧
      Fintype.card (s238_Pt (s238_bookS σ)) ≤ 2535 := by
  rw [s238sg_card_points]
  have := s238sg_nkey_le σ
  omega

/-- Both ends of the range occur. -/
lemma s238sg_range_attained :
    Fintype.card (s238_Pt (s238_bookS fun _ => false)) = 1047 ∧
      Fintype.card (s238_Pt (s238_bookS fun _ => true)) = 2535 := by
  rw [s238sg_card_points, s238sg_card_points]
  refine ⟨?_, ?_⟩
  · simp [s238sg_nkey]
  · have : s238sg_nkey (fun _ => true) = 186 := by
      unfold s238sg_nkey
      rw [filter_true_of_mem fun _ _ => rfl, s238sg_card_key]
    rw [this]

/-! ## Sums over the classes -/

/-- The classes, as an option type. -/
def s238sg_cEquiv : s238_C ≃ Option (Option (Option
    ((Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool)))) where
  toFun
    | .r => none
    | .c => some none
    | .b => some (some none)
    | .d i => some (some (some (.inl i)))
    | .e i => some (some (some (.inr (.inl i))))
    | .k i => some (some (some (.inr (.inr i))))
  invFun
    | none => .r
    | some none => .c
    | some (some none) => .b
    | some (some (some (.inl i))) => .d i
    | some (some (some (.inr (.inl i)))) => .e i
    | some (some (some (.inr (.inr i)))) => .k i
  left_inv j := by cases j <;> rfl
  right_inv o := by rcases o with _ | _ | _ | i | i | i <;> rfl

lemma s238sg_sum_C (f : s238_C → ℕ) :
    ∑ j, f j = f .r + f .c + f .b + ∑ i, f (.d i) + ∑ i, f (.e i) + ∑ i, f (.k i) := by
  rw [← Fintype.sum_equiv s238sg_cEquiv.symm (fun o => f (s238sg_cEquiv.symm o)) f
    (fun _ => rfl)]
  simp only [Fintype.sum_option, Fintype.sum_sum_type]
  change f .r + (f .c + (f .b + (∑ i, f (.d i) + (∑ i, f (.e i) + ∑ i, f (.k i))))) = _
  ring

variable {n : ℕ}

/-- The number of points of `Q` in the class `j`. -/
def s238sg_cc (Q : Finset (Fin n)) (π : Fin n → s238_C) (j : s238_C) : ℕ :=
  (Q.filter fun d => π d = j).card

lemma s238sg_sG_sum (Q : Finset (Fin n)) (π : Fin n → s238_C) (M : s238_Lab) :
    s238_sG Q π M = ∑ j, if M j = true then s238sg_cc Q π j else 0 := by
  unfold s238_sG
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_filter]
  split_ifs with h
  · unfold s238sg_cc
    congr 1
    refine filter_congr fun d _ => ?_
    constructor
    · exact fun h' => h'.2
    · intro h'; exact ⟨by rw [h']; exact h, h'⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro d - ⟨h1, h2⟩
    exact h (h2 ▸ h1)

/-- The part of `s(M)` in the `D`-, `E`- and `K`-classes. -/
def s238sg_s3 (Q : Finset (Fin n)) (π : Fin n → s238_C) (t : s238sg_Tri) : ℕ :=
  (∑ i, if t.1 i = true then s238sg_cc Q π (.d i) else 0) +
    (∑ i, if t.2.1 i = true then s238sg_cc Q π (.e i) else 0) +
    ∑ i, if t.2.2 i = true then s238sg_cc Q π (.k i) else 0

lemma s238sg_sG_split (Q : Finset (Fin n)) (π : Fin n → s238_C) (M : s238_Lab) :
    s238_sG Q π M = (if M .r = true then s238sg_cc Q π .r else 0) +
      (if M .c = true then s238sg_cc Q π .c else 0) +
      (if M .b = true then s238sg_cc Q π .b else 0) + s238sg_s3 Q π (s238sg_tri M) := by
  rw [s238sg_sG_sum, s238sg_sum_C]
  unfold s238sg_s3 s238sg_tri
  ring

/-- `σ_x(t) = [s(0,0,0,t) ≤ s₀]`. -/
def s238sg_sig (Q : Finset (Fin n)) (π : Fin n → s238_C) (s0 : ℕ) (t : s238sg_Tri) : Bool :=
  decide (s238sg_s3 Q π t ≤ s0)

/-- With (Bal), `w · lo ≤ s₃(t) ≤ w · hi`. -/
lemma s238sg_s3_bounds {Q : Finset (Fin n)} {π : Fin n → s238_C} {lo hi : ℕ}
    (hBal : ∀ i, (lo ≤ s238sg_cc Q π (.d i) ∧ s238sg_cc Q π (.d i) ≤ hi) ∧
      (lo ≤ s238sg_cc Q π (.e i) ∧ s238sg_cc Q π (.e i) ≤ hi) ∧
      (2 * lo ≤ s238sg_cc Q π (.k i) ∧ s238sg_cc Q π (.k i) ≤ 2 * hi))
    (t : s238sg_Tri) :
    s238sg_wt3 t * lo ≤ s238sg_s3 Q π t ∧ s238sg_s3 Q π t ≤ s238sg_wt3 t * hi := by
  have hD := s230sg_sum_bounds (c := fun i => s238sg_cc Q π (.d i)) (fun i => (hBal i).1) t.1
  have hE := s230sg_sum_bounds (c := fun i => s238sg_cc Q π (.e i)) (fun i => (hBal i).2.1)
    t.2.1
  have hK := s230sg_sum_bounds (c := fun i => s238sg_cc Q π (.k i)) (fun i => (hBal i).2.2)
    t.2.2
  have e1 : s230_sz t.1 = s238_cnt t.1 := rfl
  have e2 : s230_sz t.2.1 = s238_cnt t.2.1 := rfl
  have e3 : s230_sz t.2.2 = s238_cnt t.2.2 := rfl
  rw [e1] at hD
  rw [e2] at hE
  rw [e3] at hK
  unfold s238sg_s3 s238sg_wt3
  constructor <;> nlinarith [hD.1, hD.2, hE.1, hE.2, hK.1, hK.2]

lemma s238sg_ite_le {P : Prop} [Decidable P] {a : ℕ} (h : a ≤ 1) : (if P then a else 0) ≤ 1 := by
  split_ifs <;> omega

lemma s238sg_cnt_le_three {M : Bool × Bool → Bool} : s238_cnt M ≤ 3 ↔ ∃ i, M i = false := by
  refine ⟨s238_exists_false, ?_⟩
  revert M
  decide

/-- **The labels that occur are those of `σ_x`.** -/
theorem s238sg_SL_eq {Q : Finset (Fin n)} {π : Fin n → s238_C} {x : s234_St n}
    {s0 s1 lo hi : ℕ} (hKG : s238_KG Q π s0 s1) (hs : s0 + 3 < s1)
    (hadm : ∀ v, v ∉ Q → s238_admL (s234_miss Q π x v))
    (hN3 : ∀ v, v ∉ Q → s238_sG Q π (s234_miss Q π x v) ≤ s0)
    (hN4 : ∀ M, s238_admL M → s238_sG Q π M ≤ s0 → ∃ v, v ∉ Q ∧ s234_miss Q π x v = M)
    (hr : s238sg_cc Q π .r ≤ 1) (hc : s238sg_cc Q π .c ≤ 1) (hb : s238sg_cc Q π .b ≤ 1)
    (hBal : ∀ i, (lo ≤ s238sg_cc Q π (.d i) ∧ s238sg_cc Q π (.d i) ≤ hi) ∧
      (lo ≤ s238sg_cc Q π (.e i) ∧ s238sg_cc Q π (.e i) ≤ hi) ∧
      (2 * lo ≤ s238sg_cc Q π (.k i) ∧ s238sg_cc Q π (.k i) ≤ 2 * hi))
    (hhi : 3 * hi + 3 ≤ s0) (hlo : s0 < 5 * lo) :
    s238_SL Q π x = s238_bookS (s238sg_sig Q π s0) := by
  have hsplit := s238sg_sG_split Q π
  have hb3 := s238sg_s3_bounds hBal
  -- `s(M)` and `s₃` differ by at most `3`
  have hdiff : ∀ M : s238_Lab, s238sg_s3 Q π (s238sg_tri M) ≤ s238_sG Q π M ∧
      s238_sG Q π M ≤ s238sg_s3 Q π (s238sg_tri M) + 3 := by
    intro M
    rw [hsplit M]
    have := s238sg_ite_le (P := M .r = true) hr
    have := s238sg_ite_le (P := M .c = true) hc
    have := s238sg_ite_le (P := M .b = true) hb
    omega
  have hwt : ∀ M : s238_Lab, s238_wt M = s238sg_wt3 (s238sg_tri M) := fun _ => rfl
  ext M
  simp only [s238_SL, s238_bookS, mem_image, mem_compl, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hD, hE⟩ := hadm v hv
    have h3 := hN3 v hv
    refine ⟨s238sg_cnt_le_three.2 hD, s238sg_cnt_le_three.2 hE, ?_⟩
    obtain ⟨hlo3, -⟩ := hb3 (s238sg_tri (s234_miss Q π x v))
    obtain ⟨hd1, -⟩ := hdiff (s234_miss Q π x v)
    rw [hwt]
    set w := s238sg_wt3 (s238sg_tri (s234_miss Q π x v))
    have hw4 : w ≤ 4 := by
      by_contra hw
      have : 5 * lo ≤ w * lo := Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hw3 : w ≤ 3
    · exact Or.inl hw3
    · refine Or.inr ⟨by omega, ?_⟩
      unfold s238sg_sig
      exact decide_eq_true (by unfold s238sg_tri at hd1; omega)
  · rintro ⟨hD, hE, hw⟩
    have hadmM : s238_admL M := ⟨s238sg_cnt_le_three.1 hD, s238sg_cnt_le_three.1 hE⟩
    refine hN4 M hadmM ?_
    obtain ⟨-, hhi3⟩ := hb3 (s238sg_tri M)
    obtain ⟨-, hd2⟩ := hdiff M
    rw [hwt] at hw
    rcases hw with hw | ⟨hw, hσ⟩
    · have : s238sg_wt3 (s238sg_tri M) * hi ≤ 3 * hi := Nat.mul_le_mul_right _ hw
      omega
    · have h0 : s238sg_s3 Q π (s238sg_tri M) ≤ s0 := of_decide_eq_true hσ
      rcases hKG.2 M hadmM with h | h
      · exact h
      · omega

end Modal.S238
