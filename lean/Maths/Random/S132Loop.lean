import Maths.Random.S132Frame
import Maths.Random.S125Det

/-!
# S132, part 2: the configuration when `t` has a loop

The book's changes to Theorem 125 when `t` has a loop: the forbidden pairs are `S → S`,
`C → S`, `T → C` only (`F = k² + ck + yc`), and `G_ω` has the requirements (f), (d1), (d2),
(d3) and

* (d4) every point of `T` sends an arrow into `T` (loops count).

Here: the event (`s132GL`), the data of the generic second moment (`s132DL`, with the same
sizes and outside requirements as frame 15831), its validity (uniqueness: `C = Z(S) \ S`,
`T = Z(C)`), `|A| = k² + ck + yc`, and `Pr(G_ω) ≥ q^α (1 - q^y)^{2t} e₀^{n-t}`
(`s132_pr_L_ge`): the requirements concern disjoint sets of arrows (the book's remark), and a
point of `U` has at most two requirements.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The event `G_ω` when `t` has a loop. -/
def s132GL (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u ∈ T, ∀ v ∈ C, x (u, v) = false) ∧
  (∀ u, u ∉ S ∪ C → s055Sees x u S) ∧ (∀ u, u ∉ T → s055Sees x u C) ∧
  (∀ u ∈ S ∪ C, s055Sees x u T) ∧ (∀ u ∈ T, s055Sees x u T)

/-- The forbidden arrows when `t` has a loop. -/
def s132AL (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1

/-- The data when `t` has a loop (sizes and outside requirements as for frame 15831). -/
def s132DL (n k c y : ℕ) : S062Data n 3 2 where
  s := ![k, c, y]
  a0 := 0
  rq := ![(0, true), (1, true)]
  A := s132AL
  Good := fun ω x => s132GL (ω 0) (ω 1) (ω 2) x

lemma s132_AL_sub (ω : Fin 3 → Finset (Fin n)) : s132AL ω ⊆ s062A15831 ω := by
  intro i hi
  simp only [s132AL, s062A15831, mem_union, mem_product] at hi ⊢
  tauto

/-- **The configuration with a looped `t` is valid.** -/
theorem s132_validL (k c y : ℕ) : (s132DL n k c y).Valid where
  rq_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [s132DL] at h)
  A_sub := by
    intro ω _ i hi
    simp only [s132DL, s132AL, mem_union, mem_product] at hi
    simp only [mem_product, s062_mem_U3]
    rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> tauto
  ind_sub := by
    intro ω _ i hi
    simp only [s132DL, s132AL, mem_union]
    exact Or.inl (Or.inl hi)
  good_A := by
    intro ω _ x hg i hi
    simp only [s132DL, s132AL, mem_union, mem_product] at hi hg
    obtain ⟨h0, h1, h2, -⟩ := hg
    rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
    · exact h0 _ a _ b
    · exact h1 _ a _ b
    · exact h2 _ a _ b
  good_E := by
    intro ω _ x hg v hv r
    simp only [s132DL] at hg ⊢
    obtain ⟨-, -, -, hS, hC, -⟩ := hg
    rw [s062_mem_U3] at hv
    push Not at hv
    fin_cases r
    · obtain ⟨w, hw, hx⟩ := hS v (by simp [hv.1, hv.2.1])
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hC v hv.2.2
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    simp only [s132DL] at hg hg' h0 hω hω'
    obtain ⟨-, -, -, d01, -, -⟩ := s062_cfg3 hω
    obtain ⟨-, -, -, d01', -, -⟩ := s062_cfg3 hω'
    obtain ⟨-, hCS, hTC, hSall, hCall, -⟩ := hg
    obtain ⟨-, hCS', hTC', hSall', hCall', -⟩ := hg'
    have hC : ω 1 = ω' 1 := by
      rw [s125_cls_eq d01 hCS hSall, s125_cls_eq d01' hCS' hSall', h0]
    have hT : ω 2 = ω' 2 := by
      rw [s125_T_eq hTC hCall, s125_T_eq hTC' hCall', hC]
    funext a
    fin_cases a
    · exact h0
    · exact hC
    · exact hT
  close := by
    intro ω hω u hu w hw
    simp only [s132DL, s132AL, mem_union, mem_product] at hu hw ⊢
    refine ⟨fun hU => ?_, Or.inr ?_⟩
    · rw [s062_mem_U3] at hU
      push Not at hU
      constructor <;> tauto
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩)
      · exact hu b
      · exact hu b
      · obtain ⟨-, -, -, d01, d02, d12⟩ := s062_cfg3 hω
        exact Finset.disjoint_left.1 d02 hw a

/-- `|A| = k² + c k + y c`. -/
lemma s132_card_AL {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s132DL n k c y).s) :
    (s132AL ω).card = k ^ 2 + c * k + y * c := by
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s132DL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  unfold s132AL
  have e1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) := Finset.disjoint_product.2 (Or.inl d01)
  have e2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 2 ×ˢ ω 1) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_product.2 (Or.inl d02),
      Finset.disjoint_product.2 (Or.inl d12)⟩
  rw [card_union_of_disjoint e2, card_union_of_disjoint e1, card_product, card_product,
    card_product, c0, c1, c2]
  ring

/-- The sets that the requirements of a point look into (slot `0`: `T` for points of `S ∪ C`,
else `S`; slot `1`: `C`, for points outside `T`; slot `2`: `T`, for points of `T`). -/
def s132XL (ω : Fin 3 → Finset (Fin n)) (uj : Fin n × Fin 3) : Finset (Fin n) :=
  if uj.2 = 0 then (if uj.1 ∈ ω 0 ∪ ω 1 then ω 2 else ω 0) else if uj.2 = 1 then ω 1 else ω 2

def s132JL (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin 3) :=
  univ.filter fun uj => uj.2 = 0 ∨ (uj.2 = 1 ∧ uj.1 ∉ ω 2) ∨ (uj.2 = 2 ∧ uj.1 ∈ ω 2)

lemma s132_goodL_iff {ω : Fin 3 → Finset (Fin n)} (hd : Disjoint (ω 0) (ω 1) ∧
    Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2)) (x : Fin n × Fin n → Bool) :
    s132GL (ω 0) (ω 1) (ω 2) x ↔ (∀ i ∈ s132AL ω, x i = false) ∧
      ∀ uj ∈ s132JL ω, ∃ i ∈ {uj.1} ×ˢ s132XL ω uj, x i = true := by
  obtain ⟨d01, d02, d12⟩ := hd
  constructor
  · rintro ⟨h0, h1, h2, hS, hC, hT, hT4⟩
    refine ⟨fun i hi => ?_, fun uj huj => ?_⟩
    · simp only [s132AL, mem_union, mem_product] at hi
      rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
      · exact h0 _ a _ b
      · exact h1 _ a _ b
      · exact h2 _ a _ b
    · obtain ⟨u, j⟩ := uj
      simp only [s132JL, mem_filter, mem_univ, true_and] at huj
      have key : ∃ v ∈ s132XL ω (u, j), x (u, v) = true := by
        unfold s132XL
        rcases huj with hj | ⟨hj, hu⟩ | ⟨hj, hu⟩
        · simp only [hj, ite_true]
          by_cases hu : u ∈ ω 0 ∪ ω 1
          · simp only [hu, ite_true]; exact hT u hu
          · simp only [hu, ite_false]; exact hS u hu
        · subst hj; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
          exact hC u hu
        · subst hj
          simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
          exact hT4 u hu
      obtain ⟨v, hv, hx⟩ := key
      exact ⟨(u, v), by simp [hv], hx⟩
  · rintro ⟨hA, hR⟩
    have hR' : ∀ u (j : Fin 3), (j = 0 ∨ (j = 1 ∧ u ∉ ω 2) ∨ (j = 2 ∧ u ∈ ω 2)) →
        ∃ v ∈ s132XL ω (u, j), x (u, v) = true :=
      fun u j h => by
        obtain ⟨i, hi, hx⟩ := hR (u, j) (by simp [s132JL, h])
        simp only [mem_product, mem_singleton] at hi
        exact ⟨i.2, hi.2, by rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx⟩
    refine ⟨fun u hu v hv => hA _ (by simp [s132AL, hu, hv]),
      fun u hu v hv => hA _ (by simp [s132AL, hu, hv]),
      fun u hu v hv => hA _ (by simp [s132AL, hu, hv]), fun u hu => ?_, fun u hu => ?_,
      fun u hu => ?_, fun u hu => ?_⟩
    · have := hR' u 0 (Or.inl rfl)
      simpa [s132XL, hu, s055Sees] using this
    · have := hR' u 1 (Or.inr (Or.inl ⟨rfl, hu⟩))
      simpa [s132XL, s055Sees] using this
    · have := hR' u 0 (Or.inl rfl)
      simpa [s132XL, hu, s055Sees] using this
    · have := hR' u 2 (Or.inr (Or.inr ⟨rfl, hu⟩))
      simpa [s132XL, s055Sees] using this

/-- **The probability of `G_ω` with a looped `t`**, from below: `q^α (1 - q^y)^{2t} e₀^{n-t}`
when `y ≤ k, c`. -/
theorem s132_pr_L_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c y : ℕ} (hyk : y ≤ k) (hyc : y ≤ c)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s132DL n k c y).s) :
    (1 - p) ^ (k ^ 2 + c * k + y * c) * (1 - (1 - p) ^ y) ^ (2 * (k + c + y)) *
      s062e0 (1 - p) (s132DL n k c y).s (s132DL n k c y).rq ^ (n - (k + c + y)) ≤
      pr p ((s132DL n k c y).Good ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s132DL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  set Hs : Fin n × Fin 3 → Finset (Fin n × Fin n) := fun uj => {uj.1} ×ˢ s132XL ω uj
  have hJ : ∀ uj ∈ s132JL ω, uj.2 = 0 ∨ (uj.2 = 1 ∧ uj.1 ∉ ω 2) ∨ (uj.2 = 2 ∧ uj.1 ∈ ω 2) :=
    fun uj h => (mem_filter.1 h).2
  have hpr : pr p ((s132DL n k c y).Good ω) =
      q ^ (s132AL ω).card * ∏ uj ∈ s132JL ω, (1 - q ^ (Hs uj).card) := by
    rw [← pr_req (s132AL ω) (s132JL ω) Hs ?_ ?_]
    · exact pr_congr fun x => s132_goodL_iff ⟨d01, d02, d12⟩ x
    · intro uj huj
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s132XL, mem_product, mem_singleton] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [s132AL, mem_union, mem_product] at h1
      rcases hJ uj huj with hj | ⟨hj, hu⟩ | ⟨hj, hu⟩
      · simp only [hj, ite_true] at h2
        split_ifs at h2 with hu
        · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨-, b1⟩
          · exact Finset.disjoint_left.1 d02 b1 h2
          · exact Finset.disjoint_left.1 d02 b1 h2
          · exact Finset.disjoint_left.1 d12 b1 h2
        · rcases h1 with (⟨a1, -⟩ | ⟨a1, -⟩) | ⟨-, b1⟩
          · exact hu (mem_union_left _ a1)
          · exact hu (mem_union_right _ a1)
          · exact Finset.disjoint_left.1 d01 h2 b1
      · simp only [hj, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true] at h2
        rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨a1, -⟩
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact hu a1
      · simp only [hj, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          ite_false] at h2
        rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨-, b1⟩
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d12 b1 h2
    · rintro ⟨u, j⟩ hu ⟨u', j'⟩ hu' hne
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s132XL, mem_product, mem_singleton] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      have hj : j ≠ j' := fun h => hne (by rw [h])
      have J1 := hJ _ hu
      have J2 := hJ _ hu'
      simp only at J1 J2
      fin_cases j <;> fin_cases j' <;> simp at hj h1 h2 J1 J2 <;>
        (try split_ifs at h1 h2 with hh) <;>
        first
        | exact Finset.disjoint_left.1 d12 h2 h1
        | exact Finset.disjoint_left.1 d01 h1 h2
        | exact Finset.disjoint_left.1 d12 h1 h2
        | exact Finset.disjoint_left.1 d01 h2 h1
        | exact Finset.disjoint_left.1 d02 h1 h2
        | exact Finset.disjoint_left.1 d02 h2 h1
        | exact hh.elim (fun h => Finset.disjoint_left.1 d02 h J2)
            (fun h => Finset.disjoint_left.1 d12 h J2)
        | exact hh.elim (fun h => Finset.disjoint_left.1 d02 h J1)
            (fun h => Finset.disjoint_left.1 d12 h J1)
  rw [hpr, s132_card_AL hω, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  -- split the product into the points of `U` and the others
  set J := s132JL ω
  set f : Fin n × Fin 3 → ℝ := fun uj => 1 - q ^ (Hs uj).card
  have hfy : ∀ uj, 1 - q ^ y ≤ f uj := by
    intro uj
    simp only [f, Hs, card_product, card_singleton, one_mul, s132XL]
    have : y ≤ (if uj.2 = 0 then (if uj.1 ∈ ω 0 ∪ ω 1 then ω 2 else ω 0) else
        if uj.2 = 1 then ω 1 else ω 2).card := by
      split_ifs <;> omega
    have := pow_le_pow_of_le_one hq0 hq1 this
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun uj => uj.1 ∈ s062U ω)]
  have hin : (1 - q ^ y) ^ (2 * (k + c + y)) ≤
      ∏ uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), f uj := by
    have hcard : (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤ 2 * (k + c + y) := by
      calc (J.filter (fun uj => uj.1 ∈ s062U ω)).card
          ≤ (s062U ω ×ˢ (univ : Finset (Fin 2))).card := by
            refine card_le_card_of_injOn
              (fun uj => (uj.1, if uj.2 = 0 then (0 : Fin 2) else 1)) ?_ ?_
            · intro uj h
              simp only [coe_filter, Set.mem_ofPred_eq] at h
              simp [h.2]
            · intro a ha b hb hab
              simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
              simp only [Prod.mk.injEq] at hab
              obtain ⟨e1, e2⟩ := hab
              have Ja := hJ a ha.1
              have Jb := hJ b hb.1
              refine Prod.ext e1 ?_
              rcases Ja with ja | ⟨ja, ua⟩ | ⟨ja, ua⟩ <;>
              rcases Jb with jb | ⟨jb, ub⟩ | ⟨jb, ub⟩
              · rw [ja, jb]
              · simp [ja, jb] at e2
              · simp [ja, jb] at e2
              · simp [ja, jb] at e2
              · rw [ja, jb]
              · exact absurd (e1 ▸ ub) ua
              · simp [ja, jb] at e2
              · exact absurd (e1 ▸ ua) ub
              · rw [ja, jb]
        _ = 2 * (k + c + y) := by
            rw [card_product, s062_card_U hω, card_univ, Fintype.card_fin]
            simp [s132DL, Fin.sum_univ_three]; ring
    have hy0 : 0 ≤ 1 - q ^ y := by have := pow_le_one₀ hq0 hq1 (n := y); linarith
    have hy1 : 1 - q ^ y ≤ 1 := by have := pow_nonneg hq0 y; linarith
    calc (1 - q ^ y) ^ (2 * (k + c + y))
        ≤ (1 - q ^ y) ^ (J.filter (fun uj => uj.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hy0 hy1 hcard
      _ = ∏ _uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), (1 - q ^ y) := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) fun uj _ => hfy uj
  have hout : ∏ uj ∈ J.filter (fun uj => uj.1 ∉ s062U ω), f uj =
      s062e0 q (s132DL n k c y).s (s132DL n k c y).rq ^ (n - (k + c + y)) := by
    have e : J.filter (fun uj => uj.1 ∉ s062U ω) =
        (univ \ s062U ω) ×ˢ ({0, 1} : Finset (Fin 3)) := by
      ext ⟨u, j⟩
      simp only [J, s132JL, mem_filter, mem_univ, true_and, mem_product, mem_sdiff,
        mem_insert, mem_singleton]
      have hT : u ∈ ω 2 → u ∈ s062U ω := fun h => s062_sub_U ω 2 h
      constructor
      · rintro ⟨h | ⟨h, -⟩ | ⟨-, h'⟩, hU⟩
        · exact ⟨hU, Or.inl h⟩
        · exact ⟨hU, Or.inr h⟩
        · exact absurd (hT h') hU
      · rintro ⟨hU, h | h⟩
        · exact ⟨Or.inl h, hU⟩
        · exact ⟨Or.inr (Or.inl ⟨h, fun h' => hU (hT h')⟩), hU⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - (k + c + y) := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]
      simp [s132DL, Fin.sum_univ_three]
    rw [Finset.prod_congr rfl fun u hu => ?_, prod_const, hcardV]
    have hu : u ∉ s062U ω := (mem_sdiff.1 hu).2
    rw [s062_mem_U3] at hu
    push Not at hu
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [f, Hs, s132XL, card_product, card_singleton, one_mul, s062e0, s132DL,
      Fin.prod_univ_two]
    simp [hu.1, hu.2.1, c0, c1]
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (s062e0_nonneg hq0 hq1 _ _) _)

end Modal.Random
