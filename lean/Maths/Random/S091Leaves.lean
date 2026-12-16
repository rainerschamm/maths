import Maths.Random.S091Seed
import Maths.Statements.S148

/-!
# S106, S145 (Theorems 5.22, 5.24): a chain of three clusters and two leaves

The structure common to Theorems 106 and 145. Three small clusters `A₀, A₁, A₂` (the head and
the cluster `P_b = A₂`) and the set `R` of the points outside `T = A₀ ∪ A₁ ∪ A₂` that receive no
arrow from `A₂`. A partition with these clusters forces (`s106E3`):
(n1) no arrows in the absent directions `Dh` of the head; (n2') every point outside `T ∪ R`
sends arrows into `A₀, A₁, A₂`; (n3) two disjoint subsets `X₁, X₂ ⊆ R` (the leaves), each with
at least `K₁` points, into which every point outside `T ∪ R` sends an arrow.

For a fixed value of `R` the conditions (the definition of `R`, (n1), (n2')) form a block of
absent and required arrows (`s148_pr_block`), and (n3) depends on the arrows from outside
`T ∪ R` into `R` only, so it is independent of the block; its probability is at most
`min(1, N₂)`, `N₂` the expected number of pairs of leaves (`s106_prob_E3`). This is the book's
conditioning on `R` and Markov's inequality, written as a sum over the values of `R`.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section event

variable {n : ℕ}

/-- `T = A₀ ∪ A₁ ∪ A₂`. -/
def s106T (A : Fin 3 → Finset (Fin n)) : Finset (Fin n) := univ.biUnion A

/-- The region `R`: points outside `T` with no arrow from `A₂`. -/
def s106R (A : Fin 3 → Finset (Fin n)) (E : Config n) : Finset (Fin n) :=
  univ.filter fun z => z ∉ s106T A ∧ ∀ v ∈ A 2, E v z = false

/-- The two leaves inside `R`, forced from the points outside `T ∪ R`. -/
def s106Lv (K1 : ℕ) (A : Fin 3 → Finset (Fin n)) (R : Finset (Fin n)) (E : Config n) : Prop :=
  ∃ X1 ⊆ R, ∃ X2 ⊆ R, Disjoint X1 X2 ∧ K1 ≤ X1.card ∧ K1 ≤ X2.card ∧
    ∀ z, z ∉ s106T A → z ∉ R → (∃ v ∈ X1, E z v = true) ∧ ∃ v ∈ X2, E z v = true

/-- **The event of three clusters** `A₀, A₁, A₂` with head pairs `Dh`. -/
def s106E3 (K1 : ℕ) (Dh : Finset (Fin 3 × Fin 3)) (A : Fin 3 → Finset (Fin n))
    (E : Config n) : Prop :=
  (∀ e ∈ Dh, ∀ u ∈ A e.1, ∀ v ∈ A e.2, E u v = false) ∧
  (∀ z, z ∉ s106T A → z ∉ s106R A E → ∀ i, ∃ v ∈ A i, E z v = true) ∧
  s106Lv K1 A (s106R A E) E

/-- The block for a fixed `R`. -/
def s106Blk (Dh : Finset (Fin 3 × Fin 3)) (A : Fin 3 → Finset (Fin n)) (R : Finset (Fin n))
    (E : Config n) : Prop :=
  (∀ z ∈ R, ∀ v ∈ A 2, E v z = false) ∧
  (∀ z, z ∉ s106T A → z ∉ R → ∃ v ∈ A 2, E v z = true) ∧
  (∀ e ∈ Dh, ∀ u ∈ A e.1, ∀ v ∈ A e.2, E u v = false) ∧
  (∀ z, z ∉ s106T A → z ∉ R → ∀ i, ∃ v ∈ A i, E z v = true)

lemma s106_E3_sub {K1 : ℕ} {Dh : Finset (Fin 3 × Fin 3)} {A : Fin 3 → Finset (Fin n)}
    {E : Config n} (h : s106E3 K1 Dh A E) :
    ∃ R ∈ (univ.filter fun z => z ∉ s106T A).powerset, s106Blk Dh A R E ∧ s106Lv K1 A R E := by
  refine ⟨s106R A E, Finset.mem_powerset.2 fun z hz => ?_, ⟨fun z hz v hv => ?_, fun z hz hzR => ?_,
    h.1, h.2.1⟩, h.2.2⟩
  · simp only [s106R, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.1
  · simp only [s106R, Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact hz.2 v hv
  · simp only [s106R, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall] at hzR
    obtain ⟨v, hv, h'⟩ := hzR hz
    exact ⟨v, hv, by simpa using h'⟩

end event

section prob

variable {n : ℕ}

/-- The points outside `T ∪ R`. -/
def s106Out (A : Fin 3 → Finset (Fin n)) (R : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun z => z ∉ s106T A ∧ z ∉ R

/-- The absent arrows of the block. -/
def s106F (Dh : Finset (Fin 3 × Fin 3)) (A : Fin 3 → Finset (Fin n)) (R : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (A 2 ×ˢ R) ∪ Dh.biUnion fun e => A e.1 ×ˢ A e.2

/-- The required arrows of the block: from `A₂` to an outside point, from an outside point
into `A_j`. -/
def s106G (A : Fin 3 → Finset (Fin n)) (a : Fin n × Option (Fin 3)) : Finset (Fin n × Fin n) :=
  match a.2 with
  | none => A 2 ×ˢ {a.1}
  | some j => {a.1} ×ˢ A j

variable {A : Fin 3 → Finset (Fin n)} {R : Finset (Fin n)}

lemma s106_mem_T {i : Fin 3} {v : Fin n} (hv : v ∈ A i) : v ∈ s106T A :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩

lemma s106_blk_iff (Dh : Finset (Fin 3 × Fin 3)) (x : Fin n × Fin n → Bool) :
    s106Blk Dh A R (fun u v => x (u, v)) ↔
      (∀ i ∈ s106F Dh A R, x i = false) ∧
        ∀ a ∈ s106Out A R ×ˢ (univ : Finset (Option (Fin 3))), ∃ i ∈ s106G A a, x i = true := by
  unfold s106Blk
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨hv, hz⟩ := Finset.mem_product.1 hi
        exact h1 _ hz _ hv
      · obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.1 hi
        obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
        exact h3 e he _ hu _ hv
    · obtain ⟨hz, -⟩ := Finset.mem_product.1 ha
      simp only [s106Out, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨z, o⟩ := a
      cases o with
      | none =>
        obtain ⟨v, hv, h⟩ := h2 z hz.1 hz.2
        exact ⟨(v, z), by simp [s106G, hv], h⟩
      | some j =>
        obtain ⟨v, hv, h⟩ := h4 z hz.1 hz.2 j
        exact ⟨(z, v), by simp [s106G, hv], h⟩
  · rintro ⟨hF, hG⟩
    have hout : ∀ z, z ∉ s106T A → z ∉ R → z ∈ s106Out A R := fun z h1 h2 => by
      simp [s106Out, h1, h2]
    refine ⟨fun z hz v hv => hF (v, z) (Finset.mem_union_left _ (Finset.mem_product.2 ⟨hv, hz⟩)),
      fun z h1 h2 => ?_, fun e he u hu v hv => hF (u, v) (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_product.2 ⟨hu, hv⟩⟩)), fun z h1 h2 j => ?_⟩
    · obtain ⟨i, hi, h⟩ := hG (z, none) (Finset.mem_product.2 ⟨hout z h1 h2, Finset.mem_univ _⟩)
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hi
      obtain ⟨hv, hz⟩ := hi
      exact ⟨i.1, hv, by rw [← hz]; exact h⟩
    · obtain ⟨i, hi, h⟩ := hG (z, some j)
        (Finset.mem_product.2 ⟨hout z h1 h2, Finset.mem_univ _⟩)
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hi
      obtain ⟨hz, hv⟩ := hi
      exact ⟨i.2, hv, by rw [← hz]; exact h⟩

variable (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hR : ∀ z ∈ R, z ∉ s106T A)
include hA hR

lemma s106_FG_disj (Dh : Finset (Fin 3 × Fin 3)) :
    ∀ a ∈ s106Out A R ×ˢ (univ : Finset (Option (Fin 3))), Disjoint (s106F Dh A R) (s106G A a) := by
  rintro ⟨z, o⟩ ha
  obtain ⟨hz, -⟩ := Finset.mem_product.1 ha
  simp only [s106Out, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ hF hG
  rcases Finset.mem_union.1 hF with hF | hF
  · obtain ⟨hu, hv⟩ := Finset.mem_product.1 hF
    cases o with
    | none =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hG
      exact hz.2 (hG.2 ▸ hv)
    | some j =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hG
      exact hz.1 (hG.1 ▸ s106_mem_T hu)
  · obtain ⟨e, -, hF⟩ := Finset.mem_biUnion.1 hF
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hF
    cases o with
    | none =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hG
      exact hz.1 (hG.2 ▸ s106_mem_T hv)
    | some j =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at hG
      exact hz.1 (hG.1 ▸ s106_mem_T hu)

lemma s106_GG_disj :
    ∀ a ∈ s106Out A R ×ˢ (univ : Finset (Option (Fin 3))),
      ∀ b ∈ s106Out A R ×ˢ (univ : Finset (Option (Fin 3))), a ≠ b →
        Disjoint (s106G A a) (s106G A b) := by
  rintro ⟨z, o⟩ ha ⟨z', o'⟩ hb hab
  obtain ⟨hz, -⟩ := Finset.mem_product.1 ha
  obtain ⟨hz', -⟩ := Finset.mem_product.1 hb
  simp only [s106Out, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ h1 h2
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hab (by rw [← h1.2, ← h2.2])
    | some j =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hz'.1 (h2.1 ▸ s106_mem_T h1.1)
  | some j =>
    cases o' with
    | none =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hz.1 (h1.1 ▸ s106_mem_T h2.1)
    | some j' =>
      simp only [s106G, Finset.mem_product, Finset.mem_singleton] at h1 h2
      have hzz : z = z' := h1.1.symm.trans h2.1
      have hjj : j = j' := by
        by_contra hne
        exact Finset.disjoint_left.1 (hA j j' hne) h1.2 h2.2
      exact hab (by rw [hzz, hjj])

end prob

section prob2

variable {n : ℕ} {A : Fin 3 → Finset (Fin n)} {R : Finset (Fin n)}

/-- The expected number of pairs of leaves in a region of `r` points, with `N` outside points. -/
noncomputable def s106N2 (K1 r N : ℕ) : ℝ :=
  ∑ x1 ∈ range (r + 1), (r.choose x1 : ℝ) * ∑ x2 ∈ range (r - x1 + 1), ((r - x1).choose x2 : ℝ) *
    (if K1 ≤ x1 ∧ K1 ≤ x2 then ((1 - (1 / 2 : ℝ) ^ x1) * (1 - (1 / 2 : ℝ) ^ x2)) ^ N else 0)

/-- `Y = (1 - 2^{-a₂}) ∏_j (1 - 2^{-a_j})`. -/
noncomputable def s106Y (A : Fin 3 → Finset (Fin n)) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (A 2).card) * ∏ j, (1 - (1 / 2 : ℝ) ^ (A j).card)

lemma s106_half_le (m : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ m ∧ 1 - (1 / 2 : ℝ) ^ m ≤ 1 :=
  ⟨by have := pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith,
    by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m; linarith⟩

/-- **The leaves**: `Pr(Lv) ≤ N₂(|R|, |Out|)`. -/
lemma s106_prob_lv (K1 : ℕ) :
    prob (1 / 2) (s106Lv K1 A R) ≤ s106N2 K1 R.card (s106Out A R).card := by
  classical
  set Out := s106Out A R
  set h : ℕ → ℕ → ℝ := fun x1 x2 =>
    if K1 ≤ x1 ∧ K1 ≤ x2 then ((1 - (1 / 2 : ℝ) ^ x1) * (1 - (1 / 2 : ℝ) ^ x2)) ^ Out.card else 0
  have hstep : ∀ X1 X2 : Finset (Fin n), Disjoint X1 X2 →
      prob (1 / 2) (fun E : Config n => K1 ≤ X1.card ∧ K1 ≤ X2.card ∧
        ∀ z ∈ Out, (∃ v ∈ X1, E z v = true) ∧ ∃ v ∈ X2, E z v = true) ≤ h X1.card X2.card := by
    intro X1 X2 hX
    by_cases hc : K1 ≤ X1.card ∧ K1 ≤ X2.card
    · simp only [h, if_pos hc]
      set G : Fin n × Bool → Finset (Fin n × Fin n) := fun a =>
        {a.1} ×ˢ (if a.2 then X1 else X2)
      have hval := s148_pr_block (p := 1 / 2) (∅ : Finset (Fin n × Fin n))
        (Out ×ˢ (univ : Finset Bool)) G (fun _ _ => Finset.disjoint_empty_left _) (by
          rintro ⟨z, β⟩ - ⟨z', β'⟩ - hne
          rw [Finset.disjoint_left]
          rintro ⟨u, v⟩ h1 h2
          simp only [G, Finset.mem_product, Finset.mem_singleton] at h1 h2
          apply hne
          have hz : z = z' := h1.1.symm.trans h2.1
          subst hz
          cases β <;> cases β' <;> simp_all [Finset.disjoint_left])
      rw [prob_eq_pr]
      calc _ ≤ pr (1 / 2) (fun x : Fin n × Fin n → Bool => (∀ i ∈ (∅ : Finset (Fin n × Fin n)),
            x i = false) ∧ ∀ a ∈ Out ×ˢ (univ : Finset Bool), ∃ i ∈ G a, x i = true) := by
            refine pr_mono (by norm_num) (by norm_num) fun x hx => ⟨by simp, ?_⟩
            rintro ⟨z, β⟩ ha
            obtain ⟨hz, -⟩ := Finset.mem_product.1 ha
            obtain ⟨⟨v1, hv1, e1⟩, ⟨v2, hv2, e2⟩⟩ := hx.2.2 z hz
            cases β
            · exact ⟨(z, v2), by simp [G, hv2], e2⟩
            · exact ⟨(z, v1), by simp [G, hv1], e1⟩
        _ = _ := by
            rw [hval, Finset.card_empty, pow_zero, one_mul, Finset.prod_product]
            simp only [Fintype.prod_bool, G, Finset.card_product, Finset.card_singleton, one_mul,
              ↓reduceIte, Bool.false_eq_true]
            rw [Finset.prod_const]
            norm_num
    · simp only [h, if_neg hc]
      exact le_of_eq (by
        unfold prob
        refine Finset.sum_eq_zero fun E _ => ?_
        rw [if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩)])
  have himp : ∀ E : Config n, s106Lv K1 A R E → ∃ X1 ∈ R.powerset, ∃ X2 ∈ (R \ X1).powerset,
      K1 ≤ X1.card ∧ K1 ≤ X2.card ∧ ∀ z ∈ Out, (∃ v ∈ X1, E z v = true) ∧
        ∃ v ∈ X2, E z v = true := by
    rintro E ⟨X1, h1, X2, h2, hd, c1, c2, hf⟩
    refine ⟨X1, Finset.mem_powerset.2 h1, X2, Finset.mem_powerset.2 fun v hv =>
      Finset.mem_sdiff.2 ⟨h2 hv, Finset.disjoint_right.1 hd hv⟩, c1, c2, fun z hz => ?_⟩
    simp only [Out, s106Out, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact hf z hz.1 hz.2
  calc prob (1 / 2) (s106Lv K1 A R)
      ≤ prob (1 / 2) (fun E => ∃ X1 ∈ R.powerset, ∃ X2 ∈ (R \ X1).powerset,
          K1 ≤ X1.card ∧ K1 ≤ X2.card ∧ ∀ z ∈ Out, (∃ v ∈ X1, E z v = true) ∧
            ∃ v ∈ X2, E z v = true) := prob_mono (by norm_num) (by norm_num) himp
    _ ≤ ∑ X1 ∈ R.powerset, ∑ X2 ∈ (R \ X1).powerset, h X1.card X2.card := by
        refine (prob_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun X1 hX1 => ?_)
        refine (prob_exists_le (by norm_num) (by norm_num) _ _).trans
          (Finset.sum_le_sum fun X2 hX2 => hstep X1 X2 ?_)
        exact Finset.disjoint_left.2 fun v hv hv2 =>
          (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hX2 hv2)).2 hv
    _ = s106N2 K1 R.card Out.card := by
        have hin : ∀ X1 ∈ R.powerset, ∑ X2 ∈ (R \ X1).powerset, h X1.card X2.card =
            ∑ x2 ∈ range (R.card - X1.card + 1), ((R.card - X1.card).choose x2 : ℝ) *
              h X1.card x2 := by
          intro X1 hX1
          have hc : (R \ X1).card = R.card - X1.card :=
            Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hX1)
          rw [Finset.sum_powerset_apply_card (fun m => h X1.card m), hc]
          simp [nsmul_eq_mul]
        rw [Finset.sum_congr rfl hin, Finset.sum_powerset_apply_card (fun x1 =>
          ∑ x2 ∈ range (R.card - x1 + 1), ((R.card - x1).choose x2 : ℝ) * h x1 x2)]
        simp [nsmul_eq_mul, s106N2, h]

lemma s106N2_nonneg (K1 r N : ℕ) : 0 ≤ s106N2 K1 r N := by
  unfold s106N2
  refine Finset.sum_nonneg fun x1 _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x2 _ =>
    mul_nonneg (by positivity) ?_)
  split_ifs
  · exact pow_nonneg (mul_nonneg (s106_half_le _).1 (s106_half_le _).1) _
  · exact le_rfl

end prob2

section prob3

variable {n : ℕ} {A : Fin 3 → Finset (Fin n)} {R : Finset (Fin n)}

lemma s106_card_F (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hR : ∀ z ∈ R, z ∉ s106T A)
    (Dh : Finset (Fin 3 × Fin 3)) :
    (s106F Dh A R).card = (A 2).card * R.card + ∑ e ∈ Dh, (A e.1).card * (A e.2).card := by
  unfold s106F
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_biUnion]
  · simp [Finset.card_product]
  · intro e _ e' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    obtain ⟨h1u, h1v⟩ := Finset.mem_product.1 h1
    obtain ⟨h2u, h2v⟩ := Finset.mem_product.1 h2
    by_cases h : e.1 = e'.1
    · have h' : e.2 ≠ e'.2 := fun h' => hne (Prod.ext h h')
      exact Finset.disjoint_left.1 (hA _ _ h') h1v h2v
    · exact Finset.disjoint_left.1 (hA _ _ h) h1u h2u
  · rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    obtain ⟨-, hv⟩ := Finset.mem_product.1 h1
    obtain ⟨e, -, h2⟩ := Finset.mem_biUnion.1 h2
    exact hR v hv (s106_mem_T (Finset.mem_product.1 h2).2)

lemma s106_card_out (hR : ∀ z ∈ R, z ∉ s106T A) :
    (s106Out A R).card = n - (s106T A).card - R.card := by
  have h1 : s106Out A R = (univ.filter fun z => z ∉ s106T A) \ R := by
    ext z; simp [s106Out, and_comm]
  have h2 : R ⊆ univ.filter fun z => z ∉ s106T A := fun z hz => by simpa using hR z hz
  rw [h1, Finset.card_sdiff_of_subset h2, Finset.filter_not, Finset.card_sdiff_of_subset
    (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The block and the leaves** for a fixed region `R`. -/
lemma s106_prob_blk_lv (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hR : ∀ z ∈ R, z ∉ s106T A)
    (Dh : Finset (Fin 3 × Fin 3)) (K1 : ℕ) :
    prob (1 / 2) (fun E => s106Blk Dh A R E ∧ s106Lv K1 A R E) ≤
      (1 / 2 : ℝ) ^ ((A 2).card * R.card + ∑ e ∈ Dh, (A e.1).card * (A e.2).card) *
        s106Y A ^ (s106Out A R).card *
          min 1 (s106N2 K1 R.card (s106Out A R).card) := by
  classical
  set Out := s106Out A R
  set Tx := Out ×ˢ (univ : Finset (Option (Fin 3)))
  set F := s106F Dh A R
  set K : Finset (Fin n × Fin n) := F ∪ Tx.biUnion (s106G A)
  have hdepB : DependsOn (fun x : Fin n × Fin n → Bool =>
      s106Blk Dh A R (fun u v => x (u, v))) (K : Set (Fin n × Fin n)) := by
    intro x y hxy
    show s106Blk Dh A R (fun u v => x (u, v)) ↔ s106Blk Dh A R (fun u v => y (u, v))
    rw [s106_blk_iff, s106_blk_iff]
    refine and_congr (forall₂_congr fun i hi => by
      rw [hxy i (Finset.mem_coe.2 (Finset.mem_union_left _ hi))]) (forall₂_congr fun a ha =>
        exists_congr fun i => and_congr_right fun hi => by
          rw [hxy i (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨a, ha, hi⟩)))])
  have hdepL : DependsOn (fun x : Fin n × Fin n → Bool =>
      s106Lv K1 A R (fun u v => x (u, v))) ((Out ×ˢ R : Finset (Fin n × Fin n)) :
        Set (Fin n × Fin n)) := by
    intro x y hxy
    unfold s106Lv
    have hz : ∀ z, z ∉ s106T A → z ∉ R → z ∈ Out := fun z h1 h2 => by
      simp [Out, s106Out, h1, h2]
    refine exists_congr fun X1 => and_congr_right fun h1 => exists_congr fun X2 =>
      and_congr_right fun h2 => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hzT =>
          forall_congr' fun hzR => ?_
    have hzO := hz z hzT hzR
    refine and_congr (exists_congr fun v => and_congr_right fun hv => ?_)
      (exists_congr fun v => and_congr_right fun hv => ?_)
    · show x (z, v) = true ↔ y (z, v) = true
      rw [hxy (z, v) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hzO, h1 hv⟩))]
    · show x (z, v) = true ↔ y (z, v) = true
      rw [hxy (z, v) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hzO, h2 hv⟩))]
  have hdisj : Disjoint (K : Set (Fin n × Fin n)) ((Out ×ˢ R : Finset (Fin n × Fin n)) :
      Set (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ hK hOR
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hOR
    simp only [Out, s106Out, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases Finset.mem_union.1 hK with hF | hG
    · rcases Finset.mem_union.1 hF with h | h
      · exact hu.1 (s106_mem_T (Finset.mem_product.1 h).1)
      · obtain ⟨e, -, h⟩ := Finset.mem_biUnion.1 h
        exact hu.1 (s106_mem_T (Finset.mem_product.1 h).1)
    · obtain ⟨⟨z, o⟩, -, h⟩ := Finset.mem_biUnion.1 hG
      cases o with
      | none =>
        simp only [s106G, Finset.mem_product] at h
        exact hu.1 (s106_mem_T h.1)
      | some j =>
        simp only [s106G, Finset.mem_product] at h
        exact hR v hv (s106_mem_T h.2)
  have hblk := s148_pr_block (p := 1 / 2) F Tx (s106G A) (s106_FG_disj hA hR Dh)
    (s106_GG_disj hA hR)
  have hprodG : ∏ a ∈ Tx, (1 - (1 - 1 / 2 : ℝ) ^ (s106G A a).card) = s106Y A ^ Out.card := by
    rw [Finset.prod_product, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [Fintype.prod_option]
    simp only [s106G, s106Y, Finset.card_product, Finset.card_singleton, one_mul, mul_one]
    norm_num
  have hL1 : prob (1 / 2) (s106Lv K1 A R) ≤ min 1 (s106N2 K1 R.card Out.card) :=
    le_min (prob_le_one (by norm_num) (by norm_num) _) (s106_prob_lv K1)
  rw [prob_eq_pr, pr_and hdepB hdepL hdisj, pr_congr (s106_blk_iff Dh), hblk, hprodG,
    s106_card_F hA hR Dh, ← prob_eq_pr (A := s106Lv K1 A R)]
  have hY0 : 0 ≤ s106Y A ^ Out.card := by
    unfold s106Y
    exact pow_nonneg (mul_nonneg (s106_half_le _).1
      (Finset.prod_nonneg fun j _ => (s106_half_le _).1)) _
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h12]
  exact mul_le_mul_of_nonneg_left hL1 (by positivity)

end prob3

section prob4

variable {n : ℕ}

/-- `Y(a) = (1 - 2^{-a₂}) ∏_j (1 - 2^{-a_j})` for sizes `a`. -/
noncomputable def s106Ya (a : Fin 3 → ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ a 2) * ∏ j, (1 - (1 / 2 : ℝ) ^ a j)

/-- **The bound for three clusters of sizes `a`**: a sum over the size `r` of `R`. -/
noncomputable def s106Phi (n K1 : ℕ) (Dh : Finset (Fin 3 × Fin 3)) (a : Fin 3 → ℕ) : ℝ :=
  ∑ r ∈ range (n - ∑ i, a i + 1), ((n - ∑ i, a i).choose r : ℝ) *
    ((1 / 2 : ℝ) ^ (a 2 * r + ∑ e ∈ Dh, a e.1 * a e.2) *
      s106Ya a ^ (n - ∑ i, a i - r) * min 1 (s106N2 K1 r (n - ∑ i, a i - r)))

lemma s106_card_T {A : Fin 3 → Finset (Fin n)} (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (s106T A).card = ∑ i, (A i).card := by
  unfold s106T
  rw [Finset.card_biUnion fun i _ j _ hij => hA i j hij]

/-- **The event of three clusters**: `Pr(E3) ≤ Φ(|A₀|, |A₁|, |A₂|)`. -/
lemma s106_prob_E3 {A : Fin 3 → Finset (Fin n)} (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (Dh : Finset (Fin 3 × Fin 3)) (K1 : ℕ) :
    prob (1 / 2) (s106E3 K1 Dh A) ≤ s106Phi n K1 Dh (fun i => (A i).card) := by
  classical
  set Tc := univ.filter fun z : Fin n => z ∉ s106T A
  have hTc : Tc.card = n - ∑ i, (A i).card := by
    simp only [Tc]
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter,
      s106_card_T hA]
  have hYa : s106Y A = s106Ya fun i => (A i).card := rfl
  calc prob (1 / 2) (s106E3 K1 Dh A)
      ≤ prob (1 / 2) (fun E => ∃ R ∈ Tc.powerset, s106Blk Dh A R E ∧ s106Lv K1 A R E) :=
        prob_mono (by norm_num) (by norm_num) fun E h => s106_E3_sub h
    _ ≤ ∑ R ∈ Tc.powerset, prob (1 / 2) (fun E => s106Blk Dh A R E ∧ s106Lv K1 A R E) :=
        prob_exists_le (by norm_num) (by norm_num) _ _
    _ ≤ ∑ R ∈ Tc.powerset, ((1 / 2 : ℝ) ^ ((A 2).card * R.card +
          ∑ e ∈ Dh, (A e.1).card * (A e.2).card) *
          s106Ya (fun i => (A i).card) ^ (n - ∑ i, (A i).card - R.card) *
          min 1 (s106N2 K1 R.card (n - ∑ i, (A i).card - R.card))) := by
        refine Finset.sum_le_sum fun R hRm => ?_
        have hR : ∀ z ∈ R, z ∉ s106T A := fun z hz => by
          have := Finset.mem_powerset.1 hRm hz
          simpa [Tc] using this
        have h := s106_prob_blk_lv hA hR Dh K1
        rwa [s106_card_out hR, s106_card_T hA, hYa] at h
    _ = s106Phi n K1 Dh (fun i => (A i).card) := by
        rw [Finset.sum_powerset_apply_card (fun r => (1 / 2 : ℝ) ^ ((A 2).card * r +
          ∑ e ∈ Dh, (A e.1).card * (A e.2).card) *
          s106Ya (fun i => (A i).card) ^ (n - ∑ i, (A i).card - r) *
          min 1 (s106N2 K1 r (n - ∑ i, (A i).card - r))), hTc]
        simp [s106Phi, nsmul_eq_mul]

end prob4

/-! ## From a partition to the event of three clusters -/

section reduce106

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The common hypotheses of Theorems 106 and 145.** `S₀ = {h₁, h₂, b, l₁, l₂}` (five distinct
points) is not excluded and all its points are forced; `b ↛ l₁`, `b ↛ l₂`; the head pairs `Dh`
(indices `0, 1, 2` for `h₁, h₂, b`) are absent arrows. -/
structure S106Gen (RF : V → V → Prop) [DecidableRel RF] (h1 h2 b l1 l2 : V)
    (Dh : Finset (Fin 3 × Fin 3)) : Prop where
  d12 : h1 ≠ h2
  d1b : h1 ≠ b
  d1l : h1 ≠ l1
  d1m : h1 ≠ l2
  d2b : h2 ≠ b
  d2l : h2 ≠ l1
  d2m : h2 ≠ l2
  dbl : b ≠ l1
  dbm : b ≠ l2
  dlm : l1 ≠ l2
  notExcl : ¬ s088Excluded RF {h1, h2, b, l1, l2}
  forced : ∀ t ∈ ({h1, h2, b, l1, l2} : Finset V), t ∈ s088Forced RF {h1, h2, b, l1, l2}
  bl1 : ¬ RF b l1
  bl2 : ¬ RF b l2
  head : ∀ e ∈ Dh, ¬ RF (![h1, h2, b] e.1) (![h1, h2, b] e.2)

variable {h1 h2 b l1 l2 : V} {Dh : Finset (Fin 3 × Fin 3)}

/-- **A good configuration gives the event of three clusters.** -/
lemma s106_E3_of (H : S106Gen RF h1 h2 b l1 l2 Dh) {n K1 bb B' : ℕ}
    {P : V → Finset (Fin n)} (hP : P ∈ s088Configs n bb {h1, h2, b, l1, l2})
    (hgood : ∀ t ∈ s088Forced RF {h1, h2, b, l1, l2}, K1 ≤ (P t).card) {E : Config n}
    (hEv : s088Ev RF {h1, h2, b, l1, l2} P B' E) :
    s106E3 K1 Dh (fun i => P (![h1, h2, b] i)) E := by
  classical
  set S0 : Finset V := {h1, h2, b, l1, l2}
  set pt3 : Fin 3 → V := ![h1, h2, b]
  have hdisj : s088Disj S0 P := (Finset.mem_filter.1 hP).2
  have hptS : ∀ i, pt3 i ∈ S0 := fun i => by fin_cases i <;> simp [pt3, S0]
  have hl1 : l1 ∈ S0 := by simp [S0]
  have hl2 : l2 ∈ S0 := by simp [S0]
  have hptl1 : ∀ i, pt3 i ≠ l1 := fun i => by
    fin_cases i <;> simp [pt3, H.d1l, H.d2l, H.dbl]
  have hptl2 : ∀ i, pt3 i ≠ l2 := fun i => by
    fin_cases i <;> simp [pt3, H.d1m, H.d2m, H.dbm]
  set A : Fin 3 → Finset (Fin n) := fun i => P (pt3 i)
  -- the leaves lie in `R`
  have hlR : ∀ l ∈ ({l1, l2} : Finset V), P l ⊆ s106R A E := by
    intro l hl v hv
    have hlS : l ∈ S0 := by simp at hl; rcases hl with rfl | rfl <;> simp [S0]
    have hbl : ¬ RF b l := by simp at hl; rcases hl with rfl | rfl; exact H.bl1; exact H.bl2
    simp only [s106R, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hT => ?_, fun w hw => hEv.1 b (by simp [S0]) l hlS hbl w hw v hv⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hT
    have hne : pt3 i ≠ l := by simp at hl; rcases hl with rfl | rfl; exact hptl1 i; exact hptl2 i
    exact Finset.disjoint_left.1 (hdisj _ (hptS i) _ hlS hne) hi hv
  -- a point outside `T ∪ R` is in no small cluster
  have hout : ∀ z, z ∉ s106T A → z ∉ s106R A E → z ∉ S0.biUnion P := by
    intro z hT hR hU
    obtain ⟨t, ht, hz⟩ := Finset.mem_biUnion.1 hU
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact hT (s106_mem_T (i := 0) hz)
    · exact hT (s106_mem_T (i := 1) hz)
    · exact hT (s106_mem_T (i := 2) hz)
    · exact hR (hlR _ (by simp) hz)
    · exact hR (hlR _ (by simp) hz)
  have hforce : ∀ z, z ∉ S0.biUnion P → ∀ t ∈ S0, ∃ v ∈ P t, E z v = true := by
    intro z hz t ht
    obtain ⟨a, ha, hpat, -⟩ := hEv.2.1 z hz
    have htf := H.forced t ht
    have hat : RF a t := by
      by_contra hat
      exact H.notExcl (Or.inr (Or.inr ⟨t, ht, (Finset.mem_filter.1 htf).2, a, ha, Or.inl hat⟩))
    exact (hpat t ht).2 hat
  refine ⟨fun e he u hu v hv => hEv.1 _ (hptS e.1) _ (hptS e.2) (H.head e he) u hu v hv,
    fun z hT hR i => hforce z (hout z hT hR) _ (hptS i),
    ⟨P l1, hlR l1 (by simp), P l2, hlR l2 (by simp), hdisj _ hl1 _ hl2 H.dlm,
      hgood _ (H.forced _ hl1), hgood _ (H.forced _ hl2), fun z hT hR =>
        ⟨hforce z (hout z hT hR) _ hl1, hforce z (hout z hT hR) _ hl2⟩⟩⟩

/-- **The good configurations of `S₀`**: their event has probability at most
`∑_{sizes} ∏ C(n, a_i) Φ(a)`. -/
lemma s106_good_le (H : S106Gen RF h1 h2 b l1 l2 Dh) {n K1 bb B' : ℕ} :
    prob (1 / 2) (fun E : Config n =>
        ∃ P ∈ (s088Configs n bb {h1, h2, b, l1, l2}).filter
          (fun P => ∀ t ∈ s088Forced RF {h1, h2, b, l1, l2}, K1 ≤ (P t).card),
          s088Ev RF {h1, h2, b, l1, l2} P B' E ∧ s090N4 RF {h1, h2, b, l1, l2} P E) ≤
      ∑ k ∈ Fintype.piFinset (fun _ : Fin 3 => Icc K1 bb),
        (∏ i, (n.choose (k i) : ℝ)) * s106Phi n K1 Dh k := by
  classical
  set pt3 : Fin 3 → V := ![h1, h2, b]
  set Trip := (Fintype.piFinset fun _ : Fin 3 => (univ : Finset (Finset (Fin n))).filter
    (fun X => X.card ∈ Icc K1 bb)).filter (fun A => ∀ i j, i ≠ j → Disjoint (A i) (A j))
  have hptS : ∀ i, pt3 i ∈ ({h1, h2, b, l1, l2} : Finset V) := fun i => by
    fin_cases i <;> simp [pt3]
  have hptinj : ∀ i j, i ≠ j → pt3 i ≠ pt3 j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pt3, H.d12, H.d1b, H.d2b, Ne.symm H.d12,
      Ne.symm H.d1b, Ne.symm H.d2b]
  have hPhi0 : ∀ k, 0 ≤ s106Phi n K1 Dh k := fun k => by
    unfold s106Phi s106Ya
    refine Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
      (by positivity) (pow_nonneg (mul_nonneg (s106_half_le _).1
        (Finset.prod_nonneg fun j _ => (s106_half_le _).1)) _)) (le_min zero_le_one
          (s106N2_nonneg _ _ _)))
  calc _ ≤ prob (1 / 2) (fun E : Config n => ∃ A ∈ Trip, s106E3 K1 Dh A E) := by
        refine prob_mono (by norm_num) (by norm_num) fun E hE => ?_
        obtain ⟨P, hP, hEv, -⟩ := hE
        obtain ⟨hPc, hg⟩ := Finset.mem_filter.1 hP
        have hdisj : s088Disj {h1, h2, b, l1, l2} P := (Finset.mem_filter.1 hPc).2
        have hbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hPc).1
        refine ⟨fun i => P (pt3 i), Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
          fun i j hij => hdisj _ (hptS i) _ (hptS j) (hptinj i j hij)⟩, s106_E3_of H hPc hg hEv⟩
        have h1 := hbox (pt3 i)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hptS i, ↓reduceIte,
          Finset.mem_Icc] at h1 ⊢
        exact ⟨hg _ (H.forced _ (hptS i)), h1.2⟩
    _ ≤ ∑ A ∈ Trip, prob (1 / 2) (s106E3 K1 Dh A) := prob_exists_le (by norm_num) (by norm_num) _ _
    _ ≤ ∑ A ∈ Fintype.piFinset (fun _ : Fin 3 => (univ : Finset (Finset (Fin n))).filter
          (fun X => X.card ∈ Icc K1 bb)), s106Phi n K1 Dh (fun i => (A i).card) := by
        refine (Finset.sum_le_sum fun A hA => s106_prob_E3 (Finset.mem_filter.1 hA).2 Dh K1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => hPhi0 _)
    _ = _ := s088_sum_by_sizes (fun _ => Icc K1 bb) (s106Phi n K1 Dh)

end reduce106

end Modal.Random
