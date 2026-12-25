import Maths.Statements.S189Frame

/-!
# S189, part (b), the counting tools (monograph Theorem 10.32(b))

General lemmas for the union bound of the proof of (b), at `p = 1/2`, stated as counts of the maps
`x : ι → Bool` (`ι` finite):

* `s189_card_le`: if every `x` in an event satisfies `x j = g j x` for `j ∈ T`, where `g j`
  depends only on the coordinates outside `T`, the event has at most `2^{|ι| - |T|}` members
  (`s189_card_le_real`: at most `2^{|ι|} (1/2)^{|T|}`).
* `s189_sum_prod`: `∑_{f : W → L} ∏_w h (f w) = (∑_l h l)^{|W|}`.
* `s189_prod_ite`: `∏_w (if p w then a else 1) = a^{#{w | p w}}`.
* `s189_card_prod_filter`: the number of pairs `(a, b)` with `P a b` is `∑_a #{b | P a b}`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset

/-- **The count of an event that fixes the coordinates in `T`.** -/
theorem s189_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (g : ι → (ι → Bool) → Bool)
    (hg : ∀ j ∈ T, ∀ x y : ι → Bool, (∀ i, i ∉ T → x i = y i) → g j x = g j y)
    (P : (ι → Bool) → Prop) [DecidablePred P] (hP : ∀ x, P x → ∀ j ∈ T, x j = g j x) :
    (univ.filter P).card * 2 ^ T.card ≤ 2 ^ Fintype.card ι := by
  let φ : (ι → Bool) → ({i // i ∉ T} → Bool) := fun x i => x i.1
  have hinj : Set.InjOn φ (univ.filter P : Set (ι → Bool)) := by
    intro x hx y hy hxy
    have hoff : ∀ i, i ∉ T → x i = y i := fun i hi => congrFun hxy ⟨i, hi⟩
    funext i
    by_cases hi : i ∈ T
    · have hx' : P x := (mem_filter.1 hx).2
      have hy' : P y := (mem_filter.1 hy).2
      rw [hP x hx' i hi, hP y hy' i hi, hg i hi x y hoff]
    · exact hoff i hi
  have h1 := card_le_card_of_injOn φ (s := univ.filter P) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _)) hinj
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_coe] at h1
  have hT : T.card ≤ Fintype.card ι := card_le_univ T
  calc (univ.filter P).card * 2 ^ T.card ≤ 2 ^ (Fintype.card ι - T.card) * 2 ^ T.card :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hT]

/-- The same in `ℝ`: at most `2^{|ι|} (1/2)^{|T|}`. -/
theorem s189_card_le_real {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (g : ι → (ι → Bool) → Bool)
    (hg : ∀ j ∈ T, ∀ x y : ι → Bool, (∀ i, i ∉ T → x i = y i) → g j x = g j y)
    (P : (ι → Bool) → Prop) [DecidablePred P] (hP : ∀ x, P x → ∀ j ∈ T, x j = g j x) :
    ((univ.filter P).card : ℝ) ≤ 2 ^ Fintype.card ι * (1 / 2) ^ T.card := by
  have h := s189_card_le T g hg P hP
  have h' : ((univ.filter P).card : ℝ) * 2 ^ T.card ≤ 2 ^ Fintype.card ι := by exact_mod_cast h
  have hpos : (0 : ℝ) < 2 ^ T.card := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact h'

/-- Sums of products over all maps. -/
theorem s189_sum_prod {W L : Type*} [Fintype W] [DecidableEq W] [Fintype L] (h : L → ℝ) :
    ∑ f : W → L, ∏ w, h (f w) = (∑ l, h l) ^ Fintype.card W := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  rw [Finset.prod_univ_sum (t := fun _ : W => (univ : Finset L)) (f := fun _ l => h l)]
  rw [Fintype.piFinset_univ]

/-- A product of `a` over the points with a property. -/
theorem s189_prod_ite {W : Type*} [Fintype W] (p : W → Prop) [DecidablePred p] (a : ℝ) :
    ∏ w, (if p w then a else 1) = a ^ (univ.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- The number of pairs with a property. -/
theorem s189_card_prod_filter {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    (univ.filter fun j : α × β => P j.1 j.2).card = ∑ a, (univ.filter (P a)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

end Modal
