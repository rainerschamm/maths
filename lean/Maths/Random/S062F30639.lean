import Maths.Random.S062Req

/-!
# S062, frame 30639 (Theorem 62): the configuration

`ω = (S, C, B, P)` of sizes `(k, c, b, j)` with the book's event `G_ω` (`s059G30639`): forbidden
arrows `A = S×S ∪ C×S ∪ B×(C ∪ P)`; an outside point sends an arrow into `S`, `C`, `B`, `P` and
receives one from `B`. Here: the data, validity (`C = Z(S) \ S`, `B = Z(C)`, `P` = the points
outside `S ∪ C ∪ B` that receive no arrow from `B`), the probability of one configuration, and
the book's bound for the shared forbidden arrows (Lemma 63):
`|A ∩ A'| ≤ |S ∩ S'| |U ∩ U'| + ∑ xᵢ yᵢ` with three products of a cell of `B` or `B'` and a
cell of `C ∪ P`, `S`, `C' ∪ P'` or `S'`, all cells different (`s062_Lam_30639`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

def s062A30639 (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ (ω 1 ∪ ω 3)

def s062D30639 (n k c b j : ℕ) : S062Data n 4 5 where
  s := ![k, c, b, j]
  a0 := 0
  rq := ![(0, true), (1, true), (2, true), (3, true), (2, false)]
  A := s062A30639
  Good := fun ω x => s059G30639 (ω 0) (ω 1) (ω 2) (ω 3) x

lemma s062_mem_U4 {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := by
  rw [s062_mem_U]
  constructor
  · rintro ⟨a, ha⟩; fin_cases a <;> simp_all
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

lemma s062_cfg4 {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (ω 0).card = s 0 ∧ (ω 1).card = s 1 ∧ (ω 2).card = s 2 ∧ (ω 3).card = s 3 ∧
      (∀ v, v ∈ ω 0 → v ∉ ω 1) ∧ (∀ v, v ∈ ω 0 → v ∉ ω 2) ∧ (∀ v, v ∈ ω 0 → v ∉ ω 3) ∧
      (∀ v, v ∈ ω 1 → v ∉ ω 2) ∧ (∀ v, v ∈ ω 1 → v ∉ ω 3) ∧ (∀ v, v ∈ ω 2 → v ∉ ω 3) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  refine ⟨hc 0, hc 1, hc 2, hc 3, fun v hv => Finset.disjoint_left.1 (hd 0 1 (by decide)) hv,
    fun v hv => Finset.disjoint_left.1 (hd 0 2 (by decide)) hv,
    fun v hv => Finset.disjoint_left.1 (hd 0 3 (by decide)) hv,
    fun v hv => Finset.disjoint_left.1 (hd 1 2 (by decide)) hv,
    fun v hv => Finset.disjoint_left.1 (hd 1 3 (by decide)) hv,
    fun v hv => Finset.disjoint_left.1 (hd 2 3 (by decide)) hv⟩

/-- **The configuration of frame 30639 is valid.** -/
theorem s062_valid30639 (k c b j : ℕ) : (s062D30639 n k c b j).Valid where
  rq_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [s062D30639] at h)
  A_sub := by
    intro ω _ i hi
    simp only [s062D30639, s062A30639, mem_union, mem_product] at hi
    simp only [mem_product, s062_mem_U4]
    tauto
  ind_sub := by
    intro ω _ i hi
    simp only [s062D30639, s062A30639, mem_union]
    exact Or.inl (Or.inl hi)
  good_A := by
    intro ω _ x hg i hi
    simp only [s062D30639, s062A30639, mem_union, mem_product] at hi hg
    obtain ⟨h0, h1, h2, h3, -⟩ := hg
    rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩
    · exact h0 _ a _ b
    · exact h1 _ a _ b
    · exact h2 _ a _ b
    · exact h3 _ a _ b
  good_E := by
    intro ω _ x hg v hv r
    simp only [s062D30639] at hg ⊢
    obtain ⟨-, -, -, -, hS, hC, hB, hP, hO⟩ := hg
    rw [s062_mem_U4] at hv
    push Not at hv
    fin_cases r
    · obtain ⟨w, hw, hx⟩ := hS v (by simp [hv.1, hv.2.1])
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hC v hv.2.2.1
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hB v
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hP v hv.2.2.1
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hO v (by simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2])
      exact ⟨(w, v), by simp [s062H, hw], hx⟩
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    simp only [s062D30639] at hg hg' h0 hω hω'
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
    obtain ⟨-, -, -, -, d01', d02', d03', d12', d13', d23'⟩ := s062_cfg4 hω'
    obtain ⟨-, hCS, hBC, hBP, hSall, hCall, -, -, hOall⟩ := hg
    obtain ⟨-, hCS', hBC', hBP', hSall', hCall', -, -, hOall'⟩ := hg'
    have hC : ω 1 = ω' 1 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have huS : u ∉ ω' 0 := h0 ▸ fun h => d01 u h hu
        obtain ⟨v, hv, hx⟩ := hSall' u (by simp [huS, hu'])
        rw [← h0] at hv
        rw [hCS u hu v hv] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have huS : u ∉ ω 0 := h0.symm ▸ fun h => d01' u h hu
        obtain ⟨v, hv, hx⟩ := hSall u (by simp [huS, hu'])
        rw [h0] at hv
        rw [hCS' u hu v hv] at hx; exact absurd hx (by decide)
    have hB : ω 2 = ω' 2 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := hCall' u hu'
        rw [← hC] at hv
        rw [hBC u hu v hv] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := hCall u hu'
        rw [hC] at hv
        rw [hBC' u hu v hv] at hx; exact absurd hx (by decide)
    have hP : ω 3 = ω' 3 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω' 0 := h0 ▸ fun h => d03 u h hu
        have h2 : u ∉ ω' 1 := hC ▸ fun h => d13 u h hu
        have h3 : u ∉ ω' 2 := hB ▸ fun h => d23 u h hu
        obtain ⟨v, hv, hx⟩ := hOall' u (by simp [h1, h2, h3, hu'])
        rw [← hB] at hv
        rw [hBP v hv u hu] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω 0 := h0.symm ▸ fun h => d03' u h hu
        have h2 : u ∉ ω 1 := hC.symm ▸ fun h => d13' u h hu
        have h3 : u ∉ ω 2 := hB.symm ▸ fun h => d23' u h hu
        obtain ⟨v, hv, hx⟩ := hOall u (by simp [h1, h2, h3, hu'])
        rw [hB] at hv
        rw [hBP' v hv u hu] at hx; exact absurd hx (by decide)
    funext a
    fin_cases a
    · exact h0
    · exact hC
    · exact hB
    · exact hP
  close := by
    intro ω hω u hu w hw
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
    simp only [s062D30639, s062A30639, mem_union, mem_product] at hu hw ⊢
    refine ⟨fun hU => ?_, Or.inr ?_⟩
    · rw [s062_mem_U4] at hU
      push Not at hU
      constructor <;> tauto
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, -⟩)
      · exact hu b
      · exact hu b
      · exact d02 w hw a

/-! ## One configuration -/

/-- The requirement slots of frame 30639. -/
def s062J30639 (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  univ.filter fun ur => (ur.2 = 0 → ur.1 ∉ ω 0 ∧ ur.1 ∉ ω 1) ∧ (ur.2 = 1 → ur.1 ∉ ω 2) ∧
    (ur.2 = 3 → ur.1 ∉ ω 2) ∧ (ur.2 = 4 → ur.1 ∉ s062U ω)

lemma s062_card_A30639 {k c b j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D30639 n k c b j).s) :
    (s062A30639 ω).card = k ^ 2 + c * k + b * (c + j) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D30639, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  unfold s062A30639
  have e1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) :=
    Finset.disjoint_product.2 (Or.inl (Finset.disjoint_left.2 d01))
  have e2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 2 ×ˢ (ω 1 ∪ ω 3)) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_product.2 (Or.inl (Finset.disjoint_left.2 d02)),
      Finset.disjoint_product.2 (Or.inl (Finset.disjoint_left.2 d12))⟩
  rw [card_union_of_disjoint e2, card_union_of_disjoint e1, card_product, card_product,
    card_product, card_union_of_disjoint (Finset.disjoint_left.2 d13), c0, c1, c2, c3]
  ring

/-- **The probability of one configuration of frame 30639**, from below. -/
theorem s062_pr_30639_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c b j : ℕ}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s062D30639 n k c b j).s) {ε : ℝ}
    (hε : ∀ r, (1 - p) ^ (s062D30639 n k c b j).s ((s062D30639 n k c b j).rq r).1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - p) ^ (k ^ 2 + c * k + b * (c + j)) * (1 - ε) ^ (5 * (k + c + b + j)) *
      s062e0 (1 - p) (s062D30639 n k c b j).s (s062D30639 n k c b j).rq ^ (n - (k + c + b + j)) ≤
      pr p ((s062D30639 n k c b j).Good ω) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have ht : ∑ a, (s062D30639 n k c b j).s a = k + c + b + j := by
    simp [s062D30639, Fin.sum_univ_four]
  have h := s062_pr_good_ge hp hp1 (s062D30639 n k c b j) (s062_valid30639 k c b j).rq_inj hω
    (s062J30639 ω) ?_ ?_ ?_ ?_ hε hε0 hε1
  · rw [ht, show (s062D30639 n k c b j).A ω = s062A30639 ω from rfl, s062_card_A30639 hω] at h
    exact h
  · intro u hu r
    rw [s062_mem_U4] at hu; push Not at hu
    simp only [s062J30639, mem_filter, mem_univ, true_and, s062_mem_U4]
    tauto
  · rintro ⟨u, r⟩ hur hr
    simp only [s062J30639, mem_filter, mem_univ, true_and] at hur
    fin_cases r <;> simp [s062D30639] at hr
    exact hur.2.2.2 rfl
  · rintro ⟨u, r⟩ hur
    simp only [s062J30639, mem_filter, mem_univ, true_and, s062_mem_U4] at hur
    rw [Finset.disjoint_left]
    rintro ⟨a, a'⟩ h1 h2
    simp only [s062D30639, s062A30639, mem_union, mem_product] at h1
    fin_cases r
    · have h2' : a' ∈ ω 0 ∧ u = a := by simpa [s062D30639, s062H] using h2
      have hu : u ∉ ω 0 ∧ u ∉ ω 1 := by simpa using hur.1
      obtain ⟨h2', rfl⟩ := h2'
      rcases h1 with (⟨x1, -⟩ | ⟨x1, -⟩) | ⟨-, x2 | x2⟩
      · exact hu.1 x1
      · exact hu.2 x1
      · exact d01 a' h2' x2
      · exact d03 a' h2' x2
    · have h2' : a' ∈ ω 1 ∧ u = a := by simpa [s062D30639, s062H] using h2
      have hu : u ∉ ω 2 := by simpa using hur.2.1
      obtain ⟨h2', rfl⟩ := h2'
      rcases h1 with (⟨-, x2⟩ | ⟨-, x2⟩) | ⟨x1, -⟩
      · exact d01 a' x2 h2'
      · exact d01 a' x2 h2'
      · exact hu x1
    · have h2' : a' ∈ ω 2 ∧ u = a := by simpa [s062D30639, s062H] using h2
      obtain ⟨h2', rfl⟩ := h2'
      rcases h1 with (⟨-, x2⟩ | ⟨-, x2⟩) | ⟨-, x2 | x2⟩
      · exact d02 a' x2 h2'
      · exact d02 a' x2 h2'
      · exact d12 a' x2 h2'
      · exact d23 a' h2' x2
    · have h2' : a' ∈ ω 3 ∧ u = a := by simpa [s062D30639, s062H] using h2
      have hu : u ∉ ω 2 := by simpa using hur.2.2.1
      obtain ⟨h2', rfl⟩ := h2'
      rcases h1 with (⟨-, x2⟩ | ⟨-, x2⟩) | ⟨x1, -⟩
      · exact d03 a' x2 h2'
      · exact d03 a' x2 h2'
      · exact hu x1
    · have h2' : a ∈ ω 2 ∧ u = a' := by simpa [s062D30639, s062H] using h2
      have hu : ¬ (u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3) := by simpa using hur.2.2.2
      obtain ⟨-, rfl⟩ := h2'
      rcases h1 with (⟨-, x2⟩ | ⟨-, x2⟩) | ⟨-, x2 | x2⟩
      · exact hu (Or.inl x2)
      · exact hu (Or.inl x2)
      · exact hu (Or.inr (Or.inl x2))
      · exact hu (Or.inr (Or.inr (Or.inr x2)))
  · intro x
    simp only [s062D30639]
    constructor
    · rintro ⟨h0, h1, h2, h3, hS, hC, hB, hP, hO⟩
      refine ⟨fun i hi => ?_, fun ur hur => ?_⟩
      · simp only [s062A30639, mem_union, mem_product] at hi
        rcases hi with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩
        exacts [h0 _ a _ b, h1 _ a _ b, h2 _ a _ b, h3 _ a _ b]
      · obtain ⟨u, r⟩ := ur
        simp only [s062J30639, mem_filter, mem_univ, true_and, s062_mem_U4] at hur
        fin_cases r
        · have h := hur.1 rfl
          obtain ⟨w, hw, hx⟩ := hS u (by simp [h.1, h.2])
          exact ⟨(u, w), by simp [s062H, s062D30639, hw], hx⟩
        · obtain ⟨w, hw, hx⟩ := hC u (hur.2.1 rfl)
          exact ⟨(u, w), by simp [s062H, s062D30639, hw], hx⟩
        · obtain ⟨w, hw, hx⟩ := hB u
          exact ⟨(u, w), by simp [s062H, s062D30639, hw], hx⟩
        · obtain ⟨w, hw, hx⟩ := hP u (hur.2.2.1 rfl)
          exact ⟨(u, w), by simp [s062H, s062D30639, hw], hx⟩
        · have h := hur.2.2.2 rfl
          push Not at h
          obtain ⟨w, hw, hx⟩ := hO u (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2])
          exact ⟨(w, u), by simp [s062H, s062D30639, hw], hx⟩
    · rintro ⟨hA, hR⟩
      have hR' : ∀ u (r : Fin 5), (u, r) ∈ s062J30639 ω → ∃ i ∈ s062H
          (s062D30639 n k c b j).rq ω u r, x i = true := fun u r h => hR (u, r) h
      refine ⟨fun u hu v hv => hA _ (by simp [s062A30639, hu, hv]),
        fun u hu v hv => hA _ (by simp [s062A30639, hu, hv]),
        fun u hu v hv => hA _ (by simp [s062A30639, hu, hv]),
        fun u hu v hv => hA _ (by simp [s062A30639, hu, hv]), fun u hu => ?_, fun u hu => ?_,
        fun u => ?_, fun u hu => ?_, fun v hv => ?_⟩
      · simp only [mem_union, not_or] at hu
        obtain ⟨i, hi, hx⟩ := hR' u 0 (by simp [s062J30639, hu.1, hu.2])
        simp [s062H, s062D30639] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
      · obtain ⟨i, hi, hx⟩ := hR' u 1 (by simp [s062J30639, hu])
        simp [s062H, s062D30639] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
      · obtain ⟨i, hi, hx⟩ := hR' u 2 (by simp [s062J30639])
        simp [s062H, s062D30639] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
      · obtain ⟨i, hi, hx⟩ := hR' u 3 (by simp [s062J30639, hu])
        simp [s062H, s062D30639] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
      · simp only [mem_union, not_or] at hv
        obtain ⟨i, hi, hx⟩ := hR' v 4 (by
          simp [s062J30639, s062_mem_U4, hv.1.1.1, hv.1.1.2, hv.1.2, hv.2])
        simp [s062H, s062D30639] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩

/-! ## Two configurations: the shared forbidden arrows (Lemma 63) -/

/-- The cells `|ω a ∩ ω' b|`. -/
def s062cell (ω ω' : Fin 4 → Finset (Fin n)) (a b : Fin 4) : ℕ := (ω a ∩ ω' b).card

/-- `|U ∩ U'| = ∑_{a,b} |ω a ∩ ω' b|`. -/
lemma s062_card_UU_cells {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) :
    (s062U ω ∩ s062U ω').card = ∑ a, ∑ b, s062cell ω ω' a b := by
  rw [inter_comm, s062_card_inter_U hω]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inter_comm, s062_card_inter_U hω']
  rfl

/-- The set that the forbidden arrows from `u` end in. -/
def s062Z30639 (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  if u ∈ ω 0 ∪ ω 1 then ω 0 else if u ∈ ω 2 then ω 1 ∪ ω 3 else ∅

lemma s062_mem_A30639 {ω : Fin 4 → Finset (Fin n)} (hd02 : ∀ v, v ∈ ω 0 → v ∉ ω 2)
    (hd12 : ∀ v, v ∈ ω 1 → v ∉ ω 2) {u v : Fin n} (h : (u, v) ∈ s062A30639 ω) :
    v ∈ s062Z30639 ω u := by
  simp only [s062A30639, mem_union, mem_product] at h
  unfold s062Z30639
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]
  · have : u ∉ ω 0 ∪ ω 1 := by
      simp only [mem_union, not_or]; exact ⟨fun h => hd02 u h h1, fun h => hd12 u h h1⟩
    simp only [this, ite_false, h1, ite_true, mem_union]
    exact h2

/-- **The shared forbidden arrows of frame 30639**, by cells:
`|A ∩ A'| ≤ i a + Y₁ X₁ + Y₂ X₂ + Y₃ X₃` with `X₁ = |B ∩ B'|`, `X₂ = |S ∩ B'| + |C ∩ B'|`,
`X₃ = |B ∩ S'| + |B ∩ C'|`, `Y₁ = |C ∩ C'| + |C ∩ P'| + |P ∩ C'| + |P ∩ P'|`,
`Y₂ = |S ∩ C'| + |S ∩ P'|`, `Y₃ = |C ∩ S'| + |P ∩ S'|`. -/
theorem s062_Lam_30639_cells {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) :
    (s062A30639 ω ∩ s062A30639 ω').card ≤
      s062cell ω ω' 0 0 * (s062U ω ∩ s062U ω').card +
      (s062cell ω ω' 1 1 + s062cell ω ω' 1 3 + s062cell ω ω' 3 1 + s062cell ω ω' 3 3) *
        s062cell ω ω' 2 2 +
      (s062cell ω ω' 0 1 + s062cell ω ω' 0 3) * (s062cell ω ω' 0 2 + s062cell ω ω' 1 2) +
      (s062cell ω ω' 1 0 + s062cell ω ω' 3 0) * (s062cell ω ω' 2 0 + s062cell ω ω' 2 1) := by
  classical
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  obtain ⟨-, -, -, -, d01', d02', d03', d12', d13', d23'⟩ := s062_cfg4 hω'
  set I := s062A30639 ω ∩ s062A30639 ω'
  set V := s062U ω ∩ s062U ω'
  set c := s062cell ω ω'
  have hsub : ∀ e ∈ I, e.1 ∈ V := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    simp only [s062A30639, mem_union, mem_product] at h1 h2
    refine mem_inter.2 ⟨s062_mem_U4.2 ?_, s062_mem_U4.2 ?_⟩ <;> tauto
  rw [card_eq_sum_card_fiberwise hsub]
  -- one fiber
  set Y₁ := c 1 1 + c 1 3 + c 3 1 + c 3 3
  set Y₂ := c 0 1 + c 0 3
  set Y₃ := c 1 0 + c 3 0
  have hcu : ∀ X Y Z : Finset (Fin n), ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card :=
    fun X Y Z => by rw [union_inter_distrib_right]; exact card_union_le _ _
  have hcu' : ∀ X Y Z : Finset (Fin n), (X ∩ (Y ∪ Z)).card ≤ (X ∩ Y).card + (X ∩ Z).card :=
    fun X Y Z => by rw [inter_union_distrib_left]; exact card_union_le _ _
  have hfib : ∀ u, (I.filter fun e => e.1 = u).card ≤
      (if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1 then c 0 0 else 0) +
      (if u ∈ ω 2 ∧ u ∈ ω' 2 then Y₁ else 0) +
      (if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2 then Y₂ else 0) +
      (if u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1 then Y₃ else 0) := by
    intro u
    have hle : (I.filter fun e => e.1 = u).card ≤ (s062Z30639 ω u ∩ s062Z30639 ω' u).card := by
      calc (I.filter fun e => e.1 = u).card
          ≤ ({u} ×ˢ (s062Z30639 ω u ∩ s062Z30639 ω' u)).card := card_le_card fun e he => by
            obtain ⟨he1, rfl⟩ := mem_filter.1 he
            obtain ⟨h1, h2⟩ := mem_inter.1 he1
            simp only [mem_product, mem_singleton, mem_inter, true_and]
            exact ⟨s062_mem_A30639 d02 d12 h1, s062_mem_A30639 d02' d12' h2⟩
        _ = _ := by rw [card_product, card_singleton, one_mul]
    refine hle.trans ?_
    have hA1 : (ω 0 ∩ ω' 0).card = c 0 0 := rfl
    have hA2 : (ω 0 ∩ (ω' 1 ∪ ω' 3)).card ≤ Y₂ := hcu' _ _ _
    have hA3 : ((ω 1 ∪ ω 3) ∩ ω' 0).card ≤ Y₃ := hcu _ _ _
    have hA4 : ((ω 1 ∪ ω 3) ∩ (ω' 1 ∪ ω' 3)).card ≤ Y₁ := by
      refine (hcu _ _ _).trans ?_
      have := hcu' (ω 1) (ω' 1) (ω' 3)
      have := hcu' (ω 3) (ω' 1) (ω' 3)
      simp only [Y₁, c, s062cell]
      omega
    unfold s062Z30639
    by_cases h1 : u ∈ ω 0 ∪ ω 1 <;> by_cases h1' : u ∈ ω' 0 ∪ ω' 1 <;>
      by_cases h2 : u ∈ ω 2 <;> by_cases h2' : u ∈ ω' 2 <;>
      simp only [h1, h1', h2, h2', ite_true, ite_false, and_true, and_false, true_and,
        false_and, inter_empty, empty_inter, card_empty, add_zero, zero_add, le_refl] <;>
      first
      | exact le_rfl
      | exact Nat.zero_le _
      | (simp only [mem_union] at h1 h1'; omega)
      | omega
      | skip
  have hsum : ∀ (P : Fin n → Prop) [DecidablePred P] (K : ℕ),
      ∑ u ∈ V, (if P u then K else 0) = K * (V.filter P).card := by
    intro P _ K
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero, mul_comm]
  calc ∑ u ∈ V, (I.filter fun e => e.1 = u).card
      ≤ ∑ u ∈ V, ((if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1 then c 0 0 else 0) +
          (if u ∈ ω 2 ∧ u ∈ ω' 2 then Y₁ else 0) +
          (if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2 then Y₂ else 0) +
          (if u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1 then Y₃ else 0)) := Finset.sum_le_sum fun u _ => hfib u
    _ = c 0 0 * (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1).card +
        Y₁ * (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 2).card +
        Y₂ * (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2).card +
        Y₃ * (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1).card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum,
        hsum, hsum]
    _ ≤ c 0 0 * V.card + Y₁ * c 2 2 + Y₂ * (c 0 2 + c 1 2) + Y₃ * (c 2 0 + c 2 1) := by
      have e1 : (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1).card ≤ V.card :=
        card_filter_le _ _
      have e2 : (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 2).card ≤ c 2 2 :=
        card_le_card fun u hu => by
          simp only [mem_filter] at hu; exact mem_inter.2 hu.2
      have e3 : (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2).card ≤ c 0 2 + c 1 2 :=
        le_trans (card_le_card fun u hu => by
          simp only [mem_filter] at hu; exact mem_inter.2 hu.2) (hcu _ _ _)
      have e4 : (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1).card ≤ c 2 0 + c 2 1 :=
        le_trans (card_le_card fun u hu => by
          simp only [mem_filter] at hu; exact mem_inter.2 hu.2) (hcu' _ _ _)
      gcongr

/-- `∑ fᵢ gᵢ ≤ AB/(A+B) (∑ f + ∑ g)` (as `s063_products_le`). -/
theorem s062_products_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B a : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ A) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B)
    (ha : ∑ i ∈ s, f i + ∑ i ∈ s, g i ≤ a) :
    ∑ i ∈ s, f i * g i ≤ A * B / (A + B) * a := by
  have h1 : ∑ i ∈ s, f i * g i ≤ B * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hf i hi, hg i hi]
  have h2 : ∑ i ∈ s, f i * g i ≤ A * ∑ i ∈ s, g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hf i hi, hg i hi]
  have hAB : 0 < A + B := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hAB]
  have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ A * B)
  nlinarith

/-- **Lemma 63 for frame 30639**: when `|B| = b ≤ L`, `|C| + |P| ≤ 2L + 1` and `|S| ≤ 2L + 1`,
`|A ∩ A'| ≤ (|S ∩ S'| + ⅔ (L + 1)) |U ∩ U'|`. -/
theorem s062_Lam_30639 {k c b j : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D30639 n k c b j).s)
    (hω' : ω' ∈ s062Cfg n (s062D30639 n k c b j).s) {L : ℝ} (hL : 0 ≤ L) (hb : (b : ℝ) ≤ L)
    (hcj : ((c + j : ℕ) : ℝ) ≤ 2 * L + 1) (hk : (k : ℝ) ≤ 2 * L + 1) :
    ((s062A30639 ω ∩ s062A30639 ω').card : ℝ) ≤
      ((ω 0 ∩ ω' 0).card + 2 / 3 * (L + 1)) * (s062U ω ∩ s062U ω').card := by
  classical
  have h := s062_Lam_30639_cells hω hω'
  have hUU := s062_card_UU_cells hω hω'
  set c' := s062cell ω ω' with hc'
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω'
  simp only [s062D30639, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3 c0' c1' c2' c3'
  -- the row and column sums of the cells
  have hrow : ∀ a, ∑ b', c' a b' ≤ (ω a).card := by
    intro a
    have := s062_card_inter_U hω' (ω a)
    exact (le_of_eq this.symm).trans (card_le_card inter_subset_left)
  have hcol : ∀ b', ∑ a, c' a b' ≤ (ω' b').card := by
    intro b'
    have := s062_card_inter_U hω (ω' b')
    have e : ∑ a, c' a b' = ∑ a, (ω' b' ∩ ω a).card :=
      Finset.sum_congr rfl fun a _ => by simp only [c', s062cell, inter_comm]
    rw [e]; exact (le_of_eq this.symm).trans (card_le_card inter_subset_left)
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have r3 := hrow 3
  have q0 := hcol 0
  have q2 := hcol 2
  simp only [Fin.sum_univ_four] at r0 r1 r2 r3 q0 q2 hUU
  rw [c0] at r0; rw [c1] at r1; rw [c2] at r2; rw [c3] at r3; rw [c0'] at q0; rw [c2'] at q2
  -- the products
  have hL0 : (0 : ℝ) ≤ L := hL
  have hprod := s062_products_le (univ : Finset (Fin 3))
    ![(c' 2 2 : ℝ), (c' 0 2 + c' 1 2 : ℕ), (c' 2 0 + c' 2 1 : ℕ)]
    ![((c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3 : ℕ) : ℝ), (c' 0 1 + c' 0 3 : ℕ), (c' 1 0 + c' 3 0 : ℕ)]
    (A := L + 1) (B := 2 * L + 1) (a := ((s062U ω ∩ s062U ω').card : ℝ)) (by linarith)
    (by linarith) ?_ ?_ ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hprod
    have htt : (L + 1) * (2 * L + 1) / (L + 1 + (2 * L + 1)) ≤ 2 / 3 * (L + 1) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hR : ((s062A30639 ω ∩ s062A30639 ω').card : ℝ) ≤
        (c' 0 0 : ℝ) * (s062U ω ∩ s062U ω').card +
        (((c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3 : ℕ) : ℝ) * (c' 2 2 : ℝ) +
          ((c' 0 1 + c' 0 3 : ℕ) : ℝ) * ((c' 0 2 + c' 1 2 : ℕ) : ℝ) +
          ((c' 1 0 + c' 3 0 : ℕ) : ℝ) * ((c' 2 0 + c' 2 1 : ℕ) : ℝ)) := by
      have h' : ((s062A30639 ω ∩ s062A30639 ω').card : ℝ) ≤
          ((c' 0 0 * (s062U ω ∩ s062U ω').card + (c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3) * c' 2 2 +
            (c' 0 1 + c' 0 3) * (c' 0 2 + c' 1 2) + (c' 1 0 + c' 3 0) * (c' 2 0 + c' 2 1) : ℕ) :
            ℝ) := by exact_mod_cast h
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul] at h'
      linarith
    have ha0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := by positivity
    have hp2 : (c' 2 2 : ℝ) * ((c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3 : ℕ) : ℝ) +
        ((c' 0 2 + c' 1 2 : ℕ) : ℝ) * ((c' 0 1 + c' 0 3 : ℕ) : ℝ) +
        ((c' 2 0 + c' 2 1 : ℕ) : ℝ) * ((c' 1 0 + c' 3 0 : ℕ) : ℝ) ≤
        2 / 3 * (L + 1) * (s062U ω ∩ s062U ω').card :=
      hprod.trans (mul_le_mul_of_nonneg_right htt ha0)
    have e00 : (c' 0 0 : ℝ) = ((ω 0 ∩ ω' 0).card : ℝ) := rfl
    rw [← e00]
    nlinarith
  · intro i _
    have hbL : (b : ℝ) ≤ L + 1 := by linarith
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> refine ⟨by positivity, ?_⟩
    · have : c' 2 2 ≤ b := by omega
      have : (c' 2 2 : ℝ) ≤ b := by exact_mod_cast this
      linarith
    · have : c' 0 2 + c' 1 2 ≤ b := by omega
      have : ((c' 0 2 + c' 1 2 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      linarith
    · have : c' 2 0 + c' 2 1 ≤ b := by omega
      have : ((c' 2 0 + c' 2 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      linarith
  · intro i _
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> refine ⟨by positivity, ?_⟩
    · have : c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3 ≤ c + j := by omega
      have : ((c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3 : ℕ) : ℝ) ≤ ((c + j : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    · have : c' 0 1 + c' 0 3 ≤ k := by omega
      have : ((c' 0 1 + c' 0 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      linarith
    · have : c' 1 0 + c' 3 0 ≤ k := by omega
      have : ((c' 1 0 + c' 3 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have : c' 2 2 + (c' 0 2 + c' 1 2) + (c' 2 0 + c' 2 1) +
        ((c' 1 1 + c' 1 3 + c' 3 1 + c' 3 3) + (c' 0 1 + c' 0 3) + (c' 1 0 + c' 3 0)) ≤
        (s062U ω ∩ s062U ω').card := by
      rw [hUU]; omega
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this ⊢
    linarith

end Modal.Random
