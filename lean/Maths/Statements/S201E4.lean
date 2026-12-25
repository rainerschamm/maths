import Maths.Statements.S199b
import Maths.Statements.S201

/-!
# S201: `E*(κ)` bounds the probability that condition (E4) of Theorem 199(c) fails

Among `κ` points (a finite type `V`, `|V| = κ`) with independent fair arrows
(`e : V × V → Bool`, loops included), a *near-kernel* (`s201NK B`) is a non-empty set `B` without
arrows inside it such that every point outside `B` that receives an arrow from `B` has an arrow
into `B` (the sets `B'` of condition (E4) of Theorem 199(c)).

* `s201_pr_NK`: a given `B` with `b` points is a near-kernel with probability exactly
  `2^{-b²} (1 - 2^{-b} + 4^{-b})^{κ-b}` (the book's computation, proof of Theorem 199(c));
* `s201_pr_E4`: the probability that some near-kernel exists is at most `E*(κ)` (the union
  bound; the book: "the expected number of sets `B'`");
* `S201a_E4`: with Lemma 201(a), at most `1/10` for every `κ ≥ 2^30`.

**Proof.** The book's: the `b²` arrows inside `B` are absent; for each point `u` outside `B`, not
both "some arrow from `B` to `u`" and "no arrow from `u` to `B`"; these events concern disjoint
sets of arrows (`pr_and`, `pr_forall_finset` of `Maths/Random/Indep.lean`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` is a near-kernel: non-empty, no arrows inside, and every point outside that receives an
arrow from `B` has an arrow into `B`. -/
def s201NK (B : Finset V) (e : V × V → Bool) : Prop :=
  (∀ q ∈ B ×ˢ B, e q = false) ∧
    ∀ v ∈ univ \ B, ¬ ((∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false)

/-- The coordinates of the condition at a point `v` outside `B`. -/
def s201K (B : Finset V) (v : V) : Set (V × V) :=
  {q | ∃ a ∈ B, q = (a, v)} ∪ {q | ∃ b ∈ B, q = (v, b)}

/-- **The probability of one near-kernel.** -/
theorem s201_pr_NK (B : Finset V) :
    pr (1 / 2) (s201NK B) = (1 / 2 : ℝ) ^ (B.card ^ 2) *
      (1 - (1 / 2) ^ B.card + (1 / 4) ^ B.card) ^ (Fintype.card V - B.card) := by
  classical
  unfold s201NK
  rw [pr_and (K := ((B ×ˢ B : Finset (V × V)) : Set (V × V)))
    (K' := ⋃ v ∈ univ \ B, s201K B v)]
  · congr 1
    · refine (s199_pr_forall_single (B ×ˢ B) id (fun _ _ _ _ h => h) (fun _ => false)).trans ?_
      rw [card_product, sq]
    · rw [pr_forall_finset _ _ (fun v => s201K B v)]
      · have hone : ∀ v ∈ univ \ B, pr (1 / 2) (fun e : V × V → Bool =>
            ¬ ((∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false)) =
            1 - (1 / 2 : ℝ) ^ B.card + (1 / 4) ^ B.card := by
          intro v hv
          have hvB : v ∉ B := (mem_sdiff.1 hv).2
          have hX : pr (1 / 2) (fun e : V × V → Bool => ∃ a ∈ B, e (a, v) = true) =
              1 - (1 / 2 : ℝ) ^ B.card := by
            have := pr_someTrue (p := (1 / 2 : ℝ)) (B.image fun a => (a, v))
            rw [card_image_of_injective _ (fun a a' h => (Prod.mk.inj h).1)] at this
            calc pr (1 / 2) (fun e : V × V → Bool => ∃ a ∈ B, e (a, v) = true)
                = pr (1 / 2) (fun e : V × V → Bool =>
                    ∃ i ∈ B.image (fun a => (a, v)), e i = true) :=
                  pr_congr fun e => by simp [mem_image]
              _ = 1 - (1 - 1 / 2 : ℝ) ^ B.card := this
              _ = 1 - (1 / 2 : ℝ) ^ B.card := by norm_num
          have hY : pr (1 / 2) (fun e : V × V → Bool => ∀ b ∈ B, e (v, b) = false) =
              (1 / 2 : ℝ) ^ B.card :=
            s199_pr_forall_single B (fun b => (v, b)) (fun _ _ _ _ h => (Prod.mk.inj h).2)
              (fun _ => false)
          have hXY : pr (1 / 2) (fun e : V × V → Bool =>
              (∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false) =
              (1 - (1 / 2 : ℝ) ^ B.card) * (1 / 2) ^ B.card := by
            rw [pr_and (K := {q | ∃ a ∈ B, q = (a, v)}) (K' := {q | ∃ b ∈ B, q = (v, b)}), hX, hY]
            · intro e e' h
              change (∃ a ∈ B, e (a, v) = true) ↔ (∃ a ∈ B, e' (a, v) = true)
              exact exists_congr fun a => and_congr_right fun ha => by rw [h _ ⟨a, ha, rfl⟩]
            · intro e e' h
              change (∀ b ∈ B, e (v, b) = false) ↔ (∀ b ∈ B, e' (v, b) = false)
              exact forall₂_congr fun b hb => by rw [h _ ⟨b, hb, rfl⟩]
            · rw [Set.disjoint_left]
              rintro q ⟨a, ha, rfl⟩ ⟨b, hb, hq⟩
              exact hvB ((Prod.mk.inj hq).1 ▸ ha)
          have := pr_add_not (p := (1 / 2 : ℝ)) (fun e : V × V → Bool =>
            (∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false)
          rw [hXY] at this
          have h4 : (1 / 4 : ℝ) ^ B.card = ((1 / 2) ^ B.card) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4]
          linarith
        rw [prod_congr rfl hone, prod_const, card_sdiff_of_subset (subset_univ _), card_univ]
      · intro v _ e e' h
        have h1 : ∀ a ∈ B, e (a, v) = e' (a, v) := fun a ha => h _ (Or.inl ⟨a, ha, rfl⟩)
        have h2 : ∀ b ∈ B, e (v, b) = e' (v, b) := fun b hb => h _ (Or.inr ⟨b, hb, rfl⟩)
        change ¬ ((∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false) ↔
          ¬ ((∃ a ∈ B, e' (a, v) = true) ∧ ∀ b ∈ B, e' (v, b) = false)
        have hX : (∃ a ∈ B, e (a, v) = true) ↔ (∃ a ∈ B, e' (a, v) = true) :=
          exists_congr fun a => and_congr_right fun ha => by rw [h1 a ha]
        have hY : (∀ b ∈ B, e (v, b) = false) ↔ (∀ b ∈ B, e' (v, b) = false) :=
          forall₂_congr fun b hb => by rw [h2 b hb]
        rw [hX, hY]
      · intro v hv v' hv' hne
        have hvB := (mem_sdiff.1 hv).2
        have hv'B := (mem_sdiff.1 hv').2
        rw [Set.disjoint_left]
        rintro q (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', hq⟩ | ⟨b', hb', hq⟩)
        · exact hne (Prod.mk.inj hq).2
        · exact hvB ((Prod.mk.inj hq).2 ▸ hb')
        · exact hv'B ((Prod.mk.inj hq).2 ▸ hb)
        · exact hne (Prod.mk.inj hq).1
  · intro e e' h
    refine forall₂_congr fun q hq => ?_
    rw [h q hq]
  · refine DependsOn.forall_finset _ _ _ fun v _ => ?_
    intro e e' h
    have h1 : ∀ a ∈ B, e (a, v) = e' (a, v) := fun a ha => h _ (Or.inl ⟨a, ha, rfl⟩)
    have h2 : ∀ b ∈ B, e (v, b) = e' (v, b) := fun b hb => h _ (Or.inr ⟨b, hb, rfl⟩)
    change ¬ ((∃ a ∈ B, e (a, v) = true) ∧ ∀ b ∈ B, e (v, b) = false) ↔
      ¬ ((∃ a ∈ B, e' (a, v) = true) ∧ ∀ b ∈ B, e' (v, b) = false)
    have hX : (∃ a ∈ B, e (a, v) = true) ↔ (∃ a ∈ B, e' (a, v) = true) :=
      exists_congr fun a => and_congr_right fun ha => by rw [h1 a ha]
    have hY : (∀ b ∈ B, e (v, b) = false) ↔ (∀ b ∈ B, e' (v, b) = false) :=
      forall₂_congr fun b hb => by rw [h2 b hb]
    rw [hX, hY]
  · rw [Set.disjoint_left]
    intro q hq hq'
    simp only [Set.mem_iUnion] at hq'
    obtain ⟨v, hv, hq'⟩ := hq'
    have hvB := (mem_sdiff.1 hv).2
    have hq2 := mem_product.1 (Finset.mem_coe.1 hq)
    rcases hq' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hvB hq2.2
    · exact hvB hq2.1

/-- **The union bound**: some near-kernel exists with probability at most `E*(κ)`. -/
theorem s201_pr_E4 :
    pr (1 / 2) (fun e : V × V → Bool => ∃ B ∈ (univ : Finset (Finset V)).filter Finset.Nonempty,
      s201NK B e) ≤ s201E (Fintype.card V) := by
  classical
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans (le_of_eq ?_)
  simp only [s201_pr_NK]
  set κ := Fintype.card V with hκ
  let f : ℕ → ℝ := fun b => if b = 0 then 0 else
    (1 / 2 : ℝ) ^ (b ^ 2) * (1 - (1 / 2) ^ b + (1 / 4) ^ b) ^ (κ - b)
  have h1 : ∑ B ∈ (univ : Finset (Finset V)).filter Finset.Nonempty,
      (1 / 2 : ℝ) ^ (B.card ^ 2) * (1 - (1 / 2) ^ B.card + (1 / 4) ^ B.card) ^ (κ - B.card) =
      ∑ B ∈ (univ : Finset V).powerset, f B.card := by
    rw [sum_filter, powerset_univ]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : B.Nonempty
    · simp [f, hB, hB.card_pos.ne']
    · simp [f, not_nonempty_iff_eq_empty.1 hB]
  rw [h1, sum_powerset_apply_card, card_univ, ← hκ, sum_range_succ']
  simp only [f, ite_true, smul_zero, add_zero, nsmul_eq_mul]
  unfold s201E s201T
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right]
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.succ_ne_zero, ite_false, add_comm 1 i]
  ring

/-- With Lemma 201(a): for `κ ≥ 2^30` some near-kernel exists with probability at most
`1/10`. -/
theorem S201a_E4 (hκ : 2 ^ 30 ≤ Fintype.card V) :
    pr (1 / 2) (fun e : V × V → Bool => ∃ B ∈ (univ : Finset (Finset V)).filter Finset.Nonempty,
      s201NK B e) ≤ 1 / 10 :=
  s201_pr_E4.trans (S201a hκ)

end Modal
