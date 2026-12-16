import Maths.Random.S062Asym

/-!
# S062, frame 15831 (Theorem 125): the configuration

The configuration `ω = (S, C, T)` of sizes `(k, c, y)` with the book's event `G_ω`
(`s059G15831`): forbidden arrows `A = S×S ∪ C×S ∪ T×(C ∪ T)`, the outside points must send an
arrow into `S` and into `C`. Here: the data (`s062D15831`), its validity (uniqueness: `C = Z(S) \ S`
and `T = Z(C)`), `Pr(G_ω) ≥ q^α (1 - q^y)^{2t} e₀^{n-t}` (`s062_pr_15831_ge`), and the bound
`|A ∩ A'| ≤ (|S ∩ S'| + 2y) |U ∩ U'|` for the forbidden arrows shared by two configurations
(`s062_Lam_15831`; the book's lemma on coinciding forbidden arrows, in a cruder form).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The forbidden arrows of frame 15831. -/
def s062A15831 (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ (ω 1 ∪ ω 2)

/-- The data of frame 15831. -/
def s062D15831 (n k c y : ℕ) : S062Data n 3 2 where
  s := ![k, c, y]
  a0 := 0
  rq := ![(0, true), (1, true)]
  A := s062A15831
  Good := fun ω x => s059G15831 (ω 0) (ω 1) (ω 2) x

lemma s062_mem_U3 {ω : Fin 3 → Finset (Fin n)} {u : Fin n} :
    u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 := by
  rw [s062_mem_U]
  constructor
  · rintro ⟨a, ha⟩; fin_cases a <;> simp_all
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

lemma s062_cfg3 {s : Fin 3 → ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (ω 0).card = s 0 ∧ (ω 1).card = s 1 ∧ (ω 2).card = s 2 ∧ Disjoint (ω 0) (ω 1) ∧
      Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  exact ⟨hc 0, hc 1, hc 2, hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)⟩

/-- **The configuration of frame 15831 is valid.** -/
theorem s062_valid15831 (k c y : ℕ) : (s062D15831 n k c y).Valid where
  rq_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [s062D15831] at h)
  A_sub := by
    intro ω _ i hi
    simp only [s062D15831, s062A15831, mem_union, mem_product] at hi
    simp only [mem_product, s062_mem_U3]
    rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2 | h2⟩ <;> tauto
  ind_sub := by
    intro ω _ i hi
    simp only [s062D15831, s062A15831, mem_union]
    exact Or.inl (Or.inl hi)
  good_A := by
    intro ω _ x hg i hi
    simp only [s062D15831, s062A15831, mem_union, mem_product] at hi hg
    obtain ⟨h0, h1, h2, h3, -⟩ := hg
    rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩
    · exact h0 _ a _ b
    · exact h1 _ a _ b
    · exact h2 _ a _ b
    · exact h3 _ a _ b
  good_E := by
    intro ω _ x hg v hv r
    simp only [s062D15831] at hg ⊢
    obtain ⟨-, -, -, -, hS, hC, -⟩ := hg
    rw [s062_mem_U3] at hv
    push Not at hv
    fin_cases r
    · obtain ⟨w, hw, hx⟩ := hS v (by simp [hv.1, hv.2.1])
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hC v hv.2.2
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    simp only [s062D15831] at hg hg' h0 hω hω'
    obtain ⟨-, -, -, d01, d02, d12⟩ := s062_cfg3 hω
    obtain ⟨-, -, -, d01', d02', d12'⟩ := s062_cfg3 hω'
    obtain ⟨-, hCS, hTC, -, hSall, hCall, -⟩ := hg
    obtain ⟨-, hCS', hTC', -, hSall', hCall', -⟩ := hg'
    -- `C = Z(S) \ S`
    have hC : ω 1 = ω' 1 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have huS : u ∉ ω 0 := Finset.disjoint_right.1 d01 hu
        rw [h0] at huS
        obtain ⟨v, hv, hx⟩ := hSall' u (by simp [huS, hu'])
        rw [← h0] at hv
        rw [hCS u hu v hv] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have huS : u ∉ ω' 0 := Finset.disjoint_right.1 d01' hu
        rw [← h0] at huS
        obtain ⟨v, hv, hx⟩ := hSall u (by simp [huS, hu'])
        rw [h0] at hv
        rw [hCS' u hu v hv] at hx; exact absurd hx (by decide)
    -- `T = Z(C)`
    have hT : ω 2 = ω' 2 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := hCall' u hu'
        rw [← hC] at hv
        rw [hTC u hu v hv] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := hCall u hu'
        rw [hC] at hv
        rw [hTC' u hu v hv] at hx; exact absurd hx (by decide)
    funext a
    fin_cases a
    · exact h0
    · exact hC
    · exact hT
  close := by
    intro ω hω u hu w hw
    obtain ⟨-, -, -, -, d02, -⟩ := s062_cfg3 hω
    simp only [s062D15831, s062A15831, mem_union, mem_product] at hu hw ⊢
    refine ⟨fun hU => ?_, Or.inr ?_⟩
    · rw [s062_mem_U3] at hU
      push Not at hU
      constructor <;> tauto
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩)
      · exact hu b
      · exact hu b
      · exact Finset.disjoint_left.1 d02 hw a

/-! ## One configuration -/

/-- The sets that the requirements of a point look into (slot `0`: `T` for points of `S ∪ C`,
else `S`; slot `1`: `C`, for points outside `T`). -/
def s062X15831 (ω : Fin 3 → Finset (Fin n)) (uj : Fin n × Fin 2) : Finset (Fin n) :=
  if uj.2 = 0 then (if uj.1 ∈ ω 0 ∪ ω 1 then ω 2 else ω 0) else ω 1

def s062J15831 (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin 2) :=
  univ.filter fun uj => uj.2 = 0 ∨ uj.1 ∉ ω 2

lemma s062_good15831_iff {ω : Fin 3 → Finset (Fin n)} (hd : Disjoint (ω 0) (ω 1) ∧
    Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2)) (x : Fin n × Fin n → Bool) :
    s059G15831 (ω 0) (ω 1) (ω 2) x ↔ (∀ i ∈ s062A15831 ω, x i = false) ∧
      ∀ uj ∈ s062J15831 ω, ∃ i ∈ {uj.1} ×ˢ s062X15831 ω uj, x i = true := by
  obtain ⟨d01, d02, d12⟩ := hd
  constructor
  · rintro ⟨h0, h1, h2, h3, hS, hC, hT⟩
    refine ⟨fun i hi => ?_, fun uj huj => ?_⟩
    · simp only [s062A15831, mem_union, mem_product] at hi
      rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩
      · exact h0 _ a _ b
      · exact h1 _ a _ b
      · exact h2 _ a _ b
      · exact h3 _ a _ b
    · obtain ⟨u, j⟩ := uj
      simp only [s062J15831, mem_filter, mem_univ, true_and] at huj
      have key : ∃ v ∈ s062X15831 ω (u, j), x (u, v) = true := by
        unfold s062X15831
        by_cases hj : j = 0
        · simp only [hj, ite_true]
          by_cases hu : u ∈ ω 0 ∪ ω 1
          · simp only [hu, ite_true]; exact hT u hu
          · simp only [hu, ite_false]; exact hS u hu
        · simp only [hj, ite_false]
          exact hC u (huj.resolve_left hj)
      obtain ⟨v, hv, hx⟩ := key
      exact ⟨(u, v), by simp [hv], hx⟩
  · rintro ⟨hA, hR⟩
    have hR' : ∀ u (j : Fin 2), (j = 0 ∨ u ∉ ω 2) → ∃ v ∈ s062X15831 ω (u, j), x (u, v) = true :=
      fun u j h => by
        obtain ⟨i, hi, hx⟩ := hR (u, j) (by simp [s062J15831, h])
        simp only [mem_product, mem_singleton] at hi
        exact ⟨i.2, hi.2, by rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx⟩
    refine ⟨fun u hu v hv => hA _ (by simp [s062A15831, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A15831, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A15831, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A15831, hu, hv]), fun u hu => ?_, fun u hu => ?_,
      fun u hu => ?_⟩
    · have := hR' u 0 (Or.inl rfl)
      simpa [s062X15831, hu, s055Sees] using this
    · have := hR' u 1 (Or.inr hu)
      simpa [s062X15831, s055Sees] using this
    · have := hR' u 0 (Or.inl rfl)
      simpa [s062X15831, hu, s055Sees] using this

/-- `|A| = k² + c k + y (c + y)`. -/
lemma s062_card_A15831 {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D15831 n k c y).s) :
    (s062A15831 ω).card = k ^ 2 + c * k + y * (c + y) := by
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s062D15831, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  unfold s062A15831
  have e1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) := Finset.disjoint_product.2 (Or.inl d01)
  have e2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 2 ×ˢ (ω 1 ∪ ω 2)) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_product.2 (Or.inl d02),
      Finset.disjoint_product.2 (Or.inl d12)⟩
  rw [card_union_of_disjoint e2, card_union_of_disjoint e1, card_product, card_product,
    card_product, card_union_of_disjoint d12, c0, c1, c2]
  ring

/-- **The probability of `G_ω`**, from below: `q^α (1 - q^y)^{2t} e₀^{n-t}` when `y ≤ k, c`. -/
theorem s062_pr_15831_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c y : ℕ} (hyk : y ≤ k) (hyc : y ≤ c)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s062D15831 n k c y).s) :
    (1 - p) ^ (k ^ 2 + c * k + y * (c + y)) * (1 - (1 - p) ^ y) ^ (2 * (k + c + y)) *
      s062e0 (1 - p) (s062D15831 n k c y).s (s062D15831 n k c y).rq ^ (n - (k + c + y)) ≤
      pr p ((s062D15831 n k c y).Good ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s062D15831, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  set Hs : Fin n × Fin 2 → Finset (Fin n × Fin n) := fun uj => {uj.1} ×ˢ s062X15831 ω uj
  have hpr : pr p ((s062D15831 n k c y).Good ω) =
      q ^ (s062A15831 ω).card * ∏ uj ∈ s062J15831 ω, (1 - q ^ (Hs uj).card) := by
    rw [← pr_req (s062A15831 ω) (s062J15831 ω) Hs ?_ ?_]
    · exact pr_congr fun x => s062_good15831_iff ⟨d01, d02, d12⟩ x
    · intro uj _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s062X15831, mem_product, mem_singleton] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [s062A15831, mem_union, mem_product] at h1
      split_ifs at h2 with hj hu
      · rcases h1 with (⟨a1, b1⟩ | ⟨a1, b1⟩) | ⟨a1, -⟩
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d02 b1 h2
        · simp only [mem_union] at hu
          rcases hu with hu | hu
          · exact Finset.disjoint_left.1 d02 hu a1
          · exact Finset.disjoint_left.1 d12 hu a1
      · rcases h1 with (⟨a1, -⟩ | ⟨a1, -⟩) | ⟨-, b1 | b1⟩
        · exact hu (mem_union_left _ a1)
        · exact hu (mem_union_right _ a1)
        · exact Finset.disjoint_left.1 d01 h2 b1
        · exact Finset.disjoint_left.1 d02 h2 b1
      · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨a1, -⟩
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact Finset.disjoint_left.1 d01 b1 h2
        · have := (mem_filter.1 ‹_ ∈ s062J15831 ω›).2
          simp only [hj, false_or] at this
          exact this a1
    · rintro ⟨u, j⟩ _ ⟨u', j'⟩ _ hne
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s062X15831, mem_product, mem_singleton] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      have hj : j ≠ j' := fun h => hne (by rw [h])
      fin_cases j <;> fin_cases j' <;> simp at hj h1 h2 <;> split_ifs at h1 h2 <;>
        first
        | exact Finset.disjoint_left.1 d12 h2 h1
        | exact Finset.disjoint_left.1 d01 h1 h2
        | exact Finset.disjoint_left.1 d12 h1 h2
        | exact Finset.disjoint_left.1 d01 h2 h1
  rw [hpr, s062_card_A15831 hω, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  -- split the product into the points of `U` and the others
  set J := s062J15831 ω
  set f : Fin n × Fin 2 → ℝ := fun uj => 1 - q ^ (Hs uj).card
  have hf0 : ∀ uj, 0 ≤ f uj := fun uj => by
    have := pow_le_one₀ hq0 hq1 (n := (Hs uj).card); simp only [f]; linarith
  have hfy : ∀ uj, 1 - q ^ y ≤ f uj := by
    intro uj
    simp only [f, Hs, card_product, card_singleton, one_mul, s062X15831]
    have : y ≤ (if uj.2 = 0 then (if uj.1 ∈ ω 0 ∪ ω 1 then ω 2 else ω 0) else ω 1).card := by
      split_ifs <;> omega
    have := pow_le_pow_of_le_one hq0 hq1 this
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun uj => uj.1 ∈ s062U ω)]
  have hin : (1 - q ^ y) ^ (2 * (k + c + y)) ≤
      ∏ uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), f uj := by
    have hcard : (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤ 2 * (k + c + y) := by
      calc (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤ (s062U ω ×ˢ (univ : Finset (Fin 2))).card :=
            card_le_card fun uj h => by
              simp only [mem_filter] at h; simp [h.2]
        _ = 2 * (k + c + y) := by
            rw [card_product, s062_card_U hω, card_univ, Fintype.card_fin]
            simp [s062D15831, Fin.sum_univ_three]; ring
    have hy0 : 0 ≤ 1 - q ^ y := by have := pow_le_one₀ hq0 hq1 (n := y); linarith
    have hy1 : 1 - q ^ y ≤ 1 := by have := pow_nonneg hq0 y; linarith
    calc (1 - q ^ y) ^ (2 * (k + c + y))
        ≤ (1 - q ^ y) ^ (J.filter (fun uj => uj.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hy0 hy1 hcard
      _ = ∏ _uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), (1 - q ^ y) := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) fun uj _ => hfy uj
  have hout : ∏ uj ∈ J.filter (fun uj => uj.1 ∉ s062U ω), f uj =
      s062e0 q (s062D15831 n k c y).s (s062D15831 n k c y).rq ^ (n - (k + c + y)) := by
    have e : J.filter (fun uj => uj.1 ∉ s062U ω) = (univ \ s062U ω) ×ˢ (univ : Finset (Fin 2)) := by
      ext ⟨u, j⟩
      simp only [J, s062J15831, mem_filter, mem_univ, true_and, mem_product, mem_sdiff]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, trivial⟩
      · rintro ⟨h, -⟩
        refine ⟨Or.inr fun h2 => h (s062_sub_U ω 2 h2), h⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - (k + c + y) := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]
      simp [s062D15831, Fin.sum_univ_three]
    rw [Finset.prod_congr rfl fun u hu => ?_, prod_const, hcardV]
    have hu : u ∉ s062U ω := (mem_sdiff.1 hu).2
    rw [s062_mem_U3] at hu
    push Not at hu
    simp only [f, Hs, s062X15831, card_product, card_singleton, one_mul, Fin.prod_univ_two,
      s062e0, s062D15831]
    simp [hu.1, hu.2.1, c0, c1]
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (s062e0_nonneg hq0 hq1 _ _) _)

/-! ## Two configurations: the shared forbidden arrows -/

/-- **The shared forbidden arrows**: `|A ∩ A'| ≤ (|S ∩ S'| + 2y) |U ∩ U'|`. An arrow forbidden
in both starts at a point of `U ∩ U'`; from a point of `(S ∪ C) ∩ (S' ∪ C')` it ends in
`S ∩ S'`, and the other points of `U ∩ U'` lie in `T ∪ T'`. -/
theorem s062_Lam_15831 {k c y : ℕ} {ω ω' : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D15831 n k c y).s) (hω' : ω' ∈ s062Cfg n (s062D15831 n k c y).s) :
    (s062A15831 ω ∩ s062A15831 ω').card ≤
      ((ω 0 ∩ ω' 0).card + 2 * y) * (s062U ω ∩ s062U ω').card := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  obtain ⟨c0', c1', c2', d01', d02', d12'⟩ := s062_cfg3 hω'
  simp only [s062D15831, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c2 c2'
  set I := s062A15831 ω ∩ s062A15831 ω'
  set V := s062U ω ∩ s062U ω'
  set i := (ω 0 ∩ ω' 0).card
  set a := V.card
  have hsub : ∀ e ∈ I, e.1 ∈ V := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    simp only [s062A15831, mem_union, mem_product] at h1 h2
    refine mem_inter.2 ⟨s062_mem_U3.2 ?_, s062_mem_U3.2 ?_⟩ <;> tauto
  rw [card_eq_sum_card_fiberwise hsub]
  have hfib : ∀ u ∈ V, (I.filter fun e => e.1 = u).card ≤
      i + (if u ∈ ω 2 ∪ ω' 2 then a else 0) := by
    intro u hu
    by_cases hT : u ∈ ω 2 ∪ ω' 2
    · simp only [hT, ite_true]
      calc (I.filter fun e => e.1 = u).card ≤ ({u} ×ˢ V).card := card_le_card fun e he => by
            obtain ⟨he1, he2⟩ := mem_filter.1 he
            obtain ⟨h1, h2⟩ := mem_inter.1 he1
            simp only [s062A15831, mem_union, mem_product] at h1 h2
            simp only [mem_product, mem_singleton, he2, true_and, V, mem_inter, s062_mem_U3]
            constructor <;> tauto
        _ = a := by rw [card_product, card_singleton, one_mul]
        _ ≤ i + a := Nat.le_add_left _ _
    · simp only [hT, ite_false, add_zero]
      simp only [mem_union, not_or] at hT
      calc (I.filter fun e => e.1 = u).card ≤ ({u} ×ˢ (ω 0 ∩ ω' 0)).card :=
            card_le_card fun e he => by
              obtain ⟨he1, he2⟩ := mem_filter.1 he
              obtain ⟨h1, h2⟩ := mem_inter.1 he1
              simp only [s062A15831, mem_union, mem_product] at h1 h2
              rw [he2] at h1 h2
              simp only [mem_product, mem_singleton, he2, true_and, mem_inter]
              constructor
              · rcases h1 with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -⟩
                · exact h
                · exact h
                · exact absurd h hT.1
              · rcases h2 with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -⟩
                · exact h
                · exact h
                · exact absurd h hT.2
        _ = i := by rw [card_product, card_singleton, one_mul]
  calc ∑ u ∈ V, (I.filter fun e => e.1 = u).card
      ≤ ∑ u ∈ V, (i + (if u ∈ ω 2 ∪ ω' 2 then a else 0)) := Finset.sum_le_sum hfib
    _ = i * a + a * (V.filter fun u => u ∈ ω 2 ∪ ω' 2).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite,
          Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero]
        ring
    _ ≤ i * a + a * (2 * y) := by
        gcongr
        calc (V.filter fun u => u ∈ ω 2 ∪ ω' 2).card ≤ (ω 2 ∪ ω' 2).card :=
              card_le_card fun u hu => (mem_filter.1 hu).2
          _ ≤ (ω 2).card + (ω' 2).card := card_union_le _ _
          _ = 2 * y := by rw [c2, c2']; ring
    _ = (i + 2 * y) * a := by ring

end Modal.Random
