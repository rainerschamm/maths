import Maths.Random.S133Cfg

/-!
# S133, part 2: the probability of one configuration and the shared forbidden arrows

`s133_card_A`: `|A| = k² + ck + tc + yt (+ y² without the loop)`.
`s133_pr_ge`: `Pr(G_ω) ≥ q^α (1 - q^y)^{4(k+c+t+y)} e₀^{n-(k+c+t+y)}` (when `y ≤ k, c, t`), from
the exact product formula `pr_req` (no forbidden arrow is in a slot, the slots are disjoint).
`s133_Lam_le`: `|A ∩ A'| ≤ (|S ∩ S'| + L/2 + 4y) |U ∩ U'|` when `k, c, t ≤ L`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The number of forbidden arrows. -/
def s133α (lp : Bool) (k c t y : ℕ) : ℕ :=
  k ^ 2 + c * k + t * c + y * t + (if lp then 0 else y * y)

lemma s133_card_A {vb lp : Bool} {k c t y : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s133D vb lp n k c t y).s) :
    (s133A vb lp ω).card = s133α lp k c t y := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  simp only [s133D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have D : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  have pl : ∀ X Y Z W : Finset (Fin n), Disjoint X Z → Disjoint (X ×ˢ Y) (Z ×ˢ W) :=
    fun X Y Z W h => Finset.disjoint_product.2 (Or.inl h)
  have pr' : ∀ X Y Z W : Finset (Fin n), Disjoint Y W → Disjoint (X ×ˢ Y) (Z ×ˢ W) :=
    fun X Y Z W h => Finset.disjoint_product.2 (Or.inr h)
  have e1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) := pl _ _ _ _ (D 0 1 (by decide))
  have e2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 2 ×ˢ ω 1) :=
    Finset.disjoint_union_left.2 ⟨pr' _ _ _ _ (D 0 1 (by decide)), pr' _ _ _ _ (D 0 1 (by decide))⟩
  unfold s133A s133α
  rw [← c0, ← c1, ← c2, ← c3]
  cases vb <;> cases lp <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · have e3 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1) (ω 3 ×ˢ ω 2) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨pr' _ _ _ _ (D 0 2 (by decide)),
        pr' _ _ _ _ (D 0 2 (by decide))⟩, pr' _ _ _ _ (D 1 2 (by decide))⟩
    have e4 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1 ∪ ω 3 ×ˢ ω 2) (ω 3 ×ˢ ω 3) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨pr' _ _ _ _ (D 0 3 (by decide)), pr' _ _ _ _ (D 0 3 (by decide))⟩,
        pr' _ _ _ _ (D 1 3 (by decide))⟩, pr' _ _ _ _ (D 2 3 (by decide))⟩
    rw [card_union_of_disjoint e4, card_union_of_disjoint e3, card_union_of_disjoint e2,
      card_union_of_disjoint e1]
    simp only [card_product]; ring
  · have e3 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1) (ω 3 ×ˢ ω 2) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨pr' _ _ _ _ (D 0 2 (by decide)),
        pr' _ _ _ _ (D 0 2 (by decide))⟩, pr' _ _ _ _ (D 1 2 (by decide))⟩
    rw [union_empty, card_union_of_disjoint e3, card_union_of_disjoint e2,
      card_union_of_disjoint e1]
    simp only [card_product]; ring
  · have e3 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1) (ω 2 ×ˢ ω 3) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨pr' _ _ _ _ (D 0 3 (by decide)),
        pr' _ _ _ _ (D 0 3 (by decide))⟩, pr' _ _ _ _ (D 1 3 (by decide))⟩
    have e4 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1 ∪ ω 2 ×ˢ ω 3) (ω 3 ×ˢ ω 3) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨pr' _ _ _ _ (D 0 3 (by decide)), pr' _ _ _ _ (D 0 3 (by decide))⟩,
        pr' _ _ _ _ (D 1 3 (by decide))⟩, pl _ _ _ _ (D 2 3 (by decide))⟩
    rw [card_union_of_disjoint e4, card_union_of_disjoint e3, card_union_of_disjoint e2,
      card_union_of_disjoint e1]
    simp only [card_product]; ring
  · have e3 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1) (ω 2 ×ˢ ω 3) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨pr' _ _ _ _ (D 0 3 (by decide)),
        pr' _ _ _ _ (D 0 3 (by decide))⟩, pr' _ _ _ _ (D 1 3 (by decide))⟩
    rw [union_empty, card_union_of_disjoint e3, card_union_of_disjoint e2,
      card_union_of_disjoint e1]
    simp only [card_product]; ring

/-! ## The slots -/

section slots

variable {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n} {j : Fin 4} {q : Fin 4 × Bool}

/-- The eight kinds of slots. -/
lemma s133_slot_cases (h : s133slot vb lp ω u j = some q) :
    (j = 0 ∧ (u ∈ ω 0 ∨ u ∈ ω 1) ∧ q = (3, true)) ∨
    (j = 0 ∧ u ∉ ω 0 ∧ u ∉ ω 1 ∧ q = (0, true)) ∨
    (j = 1 ∧ u ∈ ω 2 ∧ vb = false ∧ q = (3, true)) ∨
    (j = 1 ∧ u ∉ ω 2 ∧ q = (1, true)) ∨
    (j = 2 ∧ u ∈ ω 3 ∧ vb = false ∧ lp = true ∧ q = (3, true)) ∨
    (j = 2 ∧ (u ∉ ω 3 ∨ vb = true) ∧ q = (2, true)) ∨
    (j = 3 ∧ vb = true ∧ lp = true ∧ u ∈ ω 3 ∧ q = (3, true)) ∨
    (j = 3 ∧ u ∉ s062U ω ∧ q = (2, false)) := by
  fin_cases j <;> simp only [s133slot] at h <;> split_ifs at h with h1 h2 <;>
    simp only [Option.some.injEq] at h <;> subst h <;> (simp_all; try tauto)

/-- Different slots of a point ask for different things. -/
lemma s133_slot_inj {s : Fin 4 → ℕ} (hω : ω ∈ s062Cfg n s) {j' : Fin 4}
    (h : s133slot vb lp ω u j = some q) (h' : s133slot vb lp ω u j' = some q) : j = j' := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  have H := s133_slot_cases h
  have H' := s133_slot_cases h'
  clear h h'
  rcases H with H | H | H | H | H | H | H | H <;>
  rcases H' with H' | H' | H' | H' | H' | H' | H' | H' <;>
  · obtain ⟨rfl, H⟩ := H
    obtain ⟨rfl, H'⟩ := H'
    first
    | rfl
    | (simp_all; done)
    | (rcases H with ⟨H1 | H1, -⟩ <;> simp_all; done)
    | (rcases H' with ⟨H1 | H1, -⟩ <;> simp_all; done)

end slots

/-! ## One configuration -/

/-- A slot asks for no forbidden arrow. -/
lemma s133_A_Hs_disj {s : Fin 4 → ℕ} {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {u v : Fin n} {j a : Fin 4}
    (hs : s133slot vb lp ω u j = some (a, true)) (hA : (u, v) ∈ s133A vb lp ω)
    (hv : v ∈ ω a) : False := by
  have D : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  have H := s133_slot_cases hs
  rw [s133_mem_A] at hA
  simp only [Prod.mk.injEq] at H hA
  simp only [← s059toF_eq_some D] at H hA hv
  rcases H with H | H | H | H | H | H | H | H <;> rcases hA with h | h | h | h | h | h <;>
    simp_all


lemma s133_card_Hp {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (u : Fin n) (q : Fin 4 × Bool) : (s133Hp ω u (some q)).card = s q.1 := by
  obtain ⟨hc, -⟩ := s062_mem_cfg.1 hω
  simp only [s133Hp]
  split_ifs <;> simp [hc]

/-- The arrows of a slot of an outside point are those of its requirement. -/
lemma s133_Hs_out {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n} (hu : u ∉ s062U ω)
    (j : Fin 4) : s133Hs vb lp ω (u, j) = s062H s133rq ω u j := by
  simp only [s133Hs, s133_slot_out hu j, s133Hp, s062H]

/-- **The probability of one configuration**, from below. -/
theorem s133_pr_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {vb lp : Bool} {k c t y : ℕ} (hyk : y ≤ k)
    (hyc : y ≤ c) (hyt : y ≤ t) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s133D vb lp n k c t y).s) :
    (1 - p) ^ s133α lp k c t y * (1 - (1 - p) ^ y) ^ (4 * (k + c + t + y)) *
      s062e0 (1 - p) (s133D vb lp n k c t y).s (s133D vb lp n k c t y).rq ^
        (n - (k + c + t + y)) ≤ pr p ((s133D vb lp n k c t y).Good ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  have D : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  set J := s133J vb lp ω
  set Hs := s133Hs vb lp ω
  -- the slots that ask for an arrow from `T`
  have hfalse : ∀ u j a, s133slot vb lp ω u j = some (a, false) → u ∉ s062U ω := by
    intro u j a h
    rcases s133_slot_cases h with h | h | h | h | h | h | h | h <;>
      first | exact h.2.1 | (simp at h)
  have hHs : ∀ uj ∈ J, ∀ i ∈ Hs uj, ∃ a d, s133slot vb lp ω uj.1 uj.2 = some (a, d) ∧
      ((d = true ∧ i.1 = uj.1 ∧ i.2 ∈ ω a) ∨ (d = false ∧ i.2 = uj.1 ∧ i.1 ∈ ω a)) := by
    intro uj _ i hi
    obtain ⟨⟨a, d⟩, h1, h2⟩ := s133_mem_Hs (u := uj.1) (j := uj.2) hi
    exact ⟨a, d, h1, s133_mem_Hp.1 h2⟩
  have hpr : pr p ((s133D vb lp n k c t y).Good ω) =
      q ^ (s133A vb lp ω).card * ∏ uj ∈ J, (1 - q ^ (Hs uj).card) := by
    refine pr_req (s133A vb lp ω) J Hs ?_ ?_
    · -- no forbidden arrow is in a slot
      intro uj huj
      rw [Finset.disjoint_left]
      intro i hiA hiH
      obtain ⟨a, d, hs, hm⟩ := hHs uj huj i hiH
      have hA := s133_mem_A.1 hiA
      rcases hm with ⟨rfl, e1, e2⟩ | ⟨rfl, e1, -⟩
      · obtain ⟨i1, i2⟩ := i
        simp only at e1 e2 hA
        subst e1
        exact s133_A_Hs_disj hω hs hiA e2
      · have hu := hfalse _ _ _ hs
        have := (s133_valid vb lp k c t y).A_sub ω hω hiA
        rw [mem_product, e1] at this
        exact hu this.2
    · -- the slots are disjoint
      rintro ⟨u, j⟩ huj ⟨u', j'⟩ huj' hne
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨a, d, hs, hm⟩ := hHs _ huj i h1
      obtain ⟨a', d', hs', hm'⟩ := hHs _ huj' i h2
      simp only at hs hs' hm hm'
      rcases hm with ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩ <;>
        rcases hm' with ⟨rfl, e1', e2'⟩ | ⟨rfl, e1', e2'⟩
      · -- both out of the point
        have hu : u = u' := e1.symm.trans e1'
        subst hu
        have ha : a = a' := by
          by_contra hab
          exact Finset.disjoint_left.1 (D a a' hab) e2 e2'
        subst ha
        exact hne (by rw [s133_slot_inj hω hs hs'])
      · exact hfalse _ _ _ hs' (e1' ▸ s062_sub_U ω a e2)
      · exact hfalse _ _ _ hs (e1 ▸ s062_sub_U ω a' e2')
      · have hu : u = u' := e1.symm.trans e1'
        subst hu
        rcases s133_slot_cases hs with h | h | h | h | h | h | h | h <;>
          rcases s133_slot_cases hs' with h' | h' | h' | h' | h' | h' | h' | h' <;>
          first
          | (simp at h; done)
          | (simp at h'; done)
          | exact hne (by rw [h.1, h'.1])
  rw [hpr, s133_card_A hω, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  set f : Fin n × Fin 4 → ℝ := fun uj => 1 - q ^ (Hs uj).card
  have hcardH : ∀ uj ∈ J, ∃ a, (Hs uj).card = (s133D vb lp n k c t y).s a := by
    intro uj huj
    obtain ⟨⟨a, d⟩, h⟩ : ∃ r, s133slot vb lp ω uj.1 uj.2 = some r := by
      simpa [J, s133J, Option.isSome_iff_exists] using huj
    exact ⟨a, by simp only [Hs, s133Hs, h]; exact s133_card_Hp hω _ _⟩
  have hfy : ∀ uj ∈ J, 1 - q ^ y ≤ f uj := by
    intro uj huj
    obtain ⟨a, ha⟩ := hcardH uj huj
    simp only [f, ha]
    have : y ≤ (s133D vb lp n k c t y).s a := by
      fin_cases a <;> simp [s133D] <;> omega
    have := pow_le_pow_of_le_one hq0 hq1 this
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun uj => uj.1 ∈ s062U ω)]
  have hin : (1 - q ^ y) ^ (4 * (k + c + t + y)) ≤
      ∏ uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), f uj := by
    have hcard : (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤ 4 * (k + c + t + y) := by
      calc (J.filter (fun uj => uj.1 ∈ s062U ω)).card
          ≤ (s062U ω ×ˢ (univ : Finset (Fin 4))).card := card_le_card fun uj h => by
              simp only [mem_filter] at h; simp [h.2]
        _ = 4 * (k + c + t + y) := by
            rw [card_product, s062_card_U hω, card_univ, Fintype.card_fin]
            simp [s133D, Fin.sum_univ_four]; ring
    have hy0 : 0 ≤ 1 - q ^ y := by have := pow_le_one₀ hq0 hq1 (n := y); linarith
    have hy1 : 1 - q ^ y ≤ 1 := by have := pow_nonneg hq0 y; linarith
    calc (1 - q ^ y) ^ (4 * (k + c + t + y))
        ≤ (1 - q ^ y) ^ (J.filter (fun uj => uj.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hy0 hy1 hcard
      _ = ∏ _uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), (1 - q ^ y) := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) fun uj h => hfy uj (mem_filter.1 h).1
  have hout : ∏ uj ∈ J.filter (fun uj => uj.1 ∉ s062U ω), f uj =
      s062e0 q (s133D vb lp n k c t y).s (s133D vb lp n k c t y).rq ^ (n - (k + c + t + y)) := by
    have e : J.filter (fun uj => uj.1 ∉ s062U ω) =
        (univ \ s062U ω) ×ˢ (univ : Finset (Fin 4)) := by
      ext ⟨u, j⟩
      simp only [J, mem_filter, mem_product, mem_sdiff, mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨s133_mem_J (s133_slot_out h j), h⟩⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - (k + c + t + y) := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]
      simp [s133D, Fin.sum_univ_four]
    rw [Finset.prod_congr rfl fun u hu => ?_, prod_const, hcardV]
    have hu : u ∉ s062U ω := (mem_sdiff.1 hu).2
    simp only [f, Hs, s133_Hs_out hu]
    unfold s062e0
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [s062_card_H hω]
    rfl
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (s062e0_nonneg hq0 hq1 _ _) _)

end Modal.Random
