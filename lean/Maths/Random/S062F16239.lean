import Maths.Random.S062A30639

/-!
# S062, frame 16239 (Theorem 62, second frame): the configuration

`ω = (S, C, Q, P)` of sizes `(k, c, r, j)` with the book's event `G_ω` (`s059G16239`):
forbidden arrows `A = S×(S ∪ Q) ∪ C×(S ∪ P)`; an outside point sends an arrow into `S`, `C`,
`Q`, `P` and receives one from `S` and one from `C`. Here: the data, validity
(`C = Z(S) \ S`, `Q` = the points outside `S ∪ C` that receive no arrow from `S`, `P` = the
points outside `S ∪ C ∪ Q` that receive no arrow from `C`), the probability of one
configuration (the block `S × P`, where "every point of `S` sends an arrow into `P`" and
"every point of `P` receives one from `S`" share arrows, is treated on its own:
`Pr ≥ 1 - k q^j - j q^k`), and the book's bound for the shared forbidden arrows (Lemma 63,
collected by the second factors): `|A ∩ A'| ≤ (2|S ∩ S'| + ⅔(L + 1)) |U ∩ U'|`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

def s062A16239 (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ (ω 0 ∪ ω 2) ∪ ω 1 ×ˢ (ω 0 ∪ ω 3)

def s062D16239 (n k c r j : ℕ) : S062Data n 4 6 where
  s := ![k, c, r, j]
  a0 := 0
  rq := ![(0, true), (1, true), (2, true), (3, true), (0, false), (1, false)]
  A := s062A16239
  Good := fun ω x => s059G16239 (ω 0) (ω 1) (ω 2) (ω 3) x

/-- **The configuration of frame 16239 is valid.** -/
theorem s062_valid16239 (k c r j : ℕ) : (s062D16239 n k c r j).Valid where
  rq_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [s062D16239] at h)
  A_sub := by
    intro ω _ i hi
    simp only [s062D16239, s062A16239, mem_union, mem_product] at hi
    simp only [mem_product, s062_mem_U4]
    tauto
  ind_sub := by
    intro ω _ i hi
    simp only [s062D16239, s062A16239, mem_union, mem_product] at hi ⊢
    exact Or.inl ⟨hi.1, Or.inl hi.2⟩
  good_A := by
    intro ω _ x hg i hi
    simp only [s062D16239, s062A16239, mem_union, mem_product] at hi hg
    obtain ⟨h0, h1, h2, h3, -⟩ := hg
    rcases hi with ⟨a, b | b⟩ | ⟨a, b | b⟩
    · exact h0 _ a _ b
    · exact h3 _ a _ b
    · exact h1 _ a _ b
    · exact h2 _ a _ b
  good_E := by
    intro ω _ x hg v hv r
    simp only [s062D16239] at hg ⊢
    obtain ⟨-, -, -, -, hS, hC, hP, hQ, hfS, hfC⟩ := hg
    rw [s062_mem_U4] at hv
    push Not at hv
    fin_cases r
    · obtain ⟨w, hw, hx⟩ := hS v (by simp [hv.1, hv.2.1])
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hC v
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hQ v hv.1
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hP v hv.2.1
      exact ⟨(v, w), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hfS v (by simp [hv.1, hv.2.1, hv.2.2.1])
      exact ⟨(w, v), by simp [s062H, hw], hx⟩
    · obtain ⟨w, hw, hx⟩ := hfC v (by simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2])
      exact ⟨(w, v), by simp [s062H, hw], hx⟩
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    simp only [s062D16239] at hg hg' h0 hω hω'
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
    obtain ⟨-, -, -, -, d01', d02', d03', d12', d13', d23'⟩ := s062_cfg4 hω'
    obtain ⟨-, hCS, hCP, hSQ, hSall, -, -, -, hfS, hfC⟩ := hg
    obtain ⟨-, hCS', hCP', hSQ', hSall', -, -, -, hfS', hfC'⟩ := hg'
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
    have hQ : ω 2 = ω' 2 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω' 0 := h0 ▸ fun h => d02 u h hu
        have h2 : u ∉ ω' 1 := hC ▸ fun h => d12 u h hu
        obtain ⟨v, hv, hx⟩ := hfS' u (by simp [h1, h2, hu'])
        rw [← h0] at hv
        rw [hSQ v hv u hu] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω 0 := h0.symm ▸ fun h => d02' u h hu
        have h2 : u ∉ ω 1 := hC.symm ▸ fun h => d12' u h hu
        obtain ⟨v, hv, hx⟩ := hfS u (by simp [h1, h2, hu'])
        rw [h0] at hv
        rw [hSQ' v hv u hu] at hx; exact absurd hx (by decide)
    have hP : ω 3 = ω' 3 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω' 0 := h0 ▸ fun h => d03 u h hu
        have h2 : u ∉ ω' 1 := hC ▸ fun h => d13 u h hu
        have h3 : u ∉ ω' 2 := hQ ▸ fun h => d23 u h hu
        obtain ⟨v, hv, hx⟩ := hfC' u (by simp [h1, h2, h3, hu'])
        rw [← hC] at hv
        rw [hCP v hv u hu] at hx; exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have h1 : u ∉ ω 0 := h0.symm ▸ fun h => d03' u h hu
        have h2 : u ∉ ω 1 := hC.symm ▸ fun h => d13' u h hu
        have h3 : u ∉ ω 2 := hQ.symm ▸ fun h => d23' u h hu
        obtain ⟨v, hv, hx⟩ := hfC u (by simp [h1, h2, h3, hu'])
        rw [hC] at hv
        rw [hCP' v hv u hu] at hx; exact absurd hx (by decide)
    funext a
    fin_cases a
    · exact h0
    · exact hC
    · exact hQ
    · exact hP
  close := by
    intro ω hω u hu w hw
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
    simp only [s062D16239, s062A16239, mem_union, mem_product] at hu hw ⊢
    refine ⟨fun hU => ?_, ?_⟩
    · rw [s062_mem_U4] at hU
      push Not at hU
      constructor <;> tauto
    · by_cases h1 : u ∈ ω 1
      · refine Or.inr ?_
        rintro (⟨-, b | b⟩ | ⟨a, -⟩)
        · exact hu b
        · exact d12 u h1 b
        · exact d01 w hw a
      · refine Or.inl ?_
        rintro (⟨a, -⟩ | ⟨a, -⟩)
        · exact hu a
        · exact h1 a

/-! ## One configuration -/

/-- The requirement slots without the block `S × P`. -/
def s062J16239 (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 6) :=
  univ.filter fun ur => (ur.2 = 0 → ur.1 ∉ ω 0 ∧ ur.1 ∉ ω 1) ∧ (ur.2 = 2 → ur.1 ∉ ω 0) ∧
    (ur.2 = 3 → ur.1 ∉ ω 0 ∧ ur.1 ∉ ω 1) ∧ (ur.2 = 4 → ur.1 ∉ s062U ω) ∧
    (ur.2 = 5 → ur.1 ∉ s062U ω)

/-- The event without the block. -/
def s062M16239 (rq : Fin 6 → Fin 4 × Bool) (ω : Fin 4 → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s062A16239 ω, x i = false) ∧ ∀ ur ∈ s062J16239 ω, ∃ i ∈ s062H rq ω ur.1 ur.2, x i = true

/-- The block `S × P`. -/
def s062B16239 (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ ω 0, ∃ v ∈ ω 3, x (u, v) = true) ∧ (∀ v ∈ ω 3, ∃ u ∈ ω 0, x (u, v) = true)

lemma s062_card_A16239 {k c r j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s) :
    (s062A16239 ω).card = k * (k + r) + c * (k + j) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D16239, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  unfold s062A16239
  rw [card_union_of_disjoint (Finset.disjoint_product.2 (Or.inl (Finset.disjoint_left.2 d01))),
    card_product, card_product, card_union_of_disjoint (Finset.disjoint_left.2 d02),
    card_union_of_disjoint (Finset.disjoint_left.2 d03), c0, c1, c2, c3]

/-- `G_ω` is the event without the block and the block. -/
lemma s062_good16239_iff {k c r j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s) (x : Fin n × Fin n → Bool) :
    (s062D16239 n k c r j).Good ω x ↔
      s062M16239 (s062D16239 n k c r j).rq ω x ∧ s062B16239 ω x := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D16239, s062M16239, s062B16239]
  constructor
  · rintro ⟨h0, h1, h2, h3, hS, hC, hP, hQ, hfS, hfC⟩
    refine ⟨⟨fun i hi => ?_, fun ur hur => ?_⟩, fun u hu => ?_, fun v hv => ?_⟩
    · simp only [s062A16239, mem_union, mem_product] at hi
      rcases hi with ⟨a, b | b⟩ | ⟨a, b | b⟩
      exacts [h0 _ a _ b, h3 _ a _ b, h1 _ a _ b, h2 _ a _ b]
    · obtain ⟨u, r⟩ := ur
      simp only [s062J16239, mem_filter, mem_univ, true_and, s062_mem_U4] at hur
      fin_cases r
      · have h := hur.1 rfl
        obtain ⟨w, hw, hx⟩ := hS u (by simp [h.1, h.2])
        exact ⟨(u, w), by simp [s062H, hw], hx⟩
      · obtain ⟨w, hw, hx⟩ := hC u
        exact ⟨(u, w), by simp [s062H, hw], hx⟩
      · obtain ⟨w, hw, hx⟩ := hQ u (hur.2.1 rfl)
        exact ⟨(u, w), by simp [s062H, hw], hx⟩
      · obtain ⟨w, hw, hx⟩ := hP u (hur.2.2.1 rfl).2
        exact ⟨(u, w), by simp [s062H, hw], hx⟩
      · have h := hur.2.2.2.1 rfl
        push Not at h
        obtain ⟨w, hw, hx⟩ := hfS u (by simp [h.1, h.2.1, h.2.2.1])
        exact ⟨(w, u), by simp [s062H, hw], hx⟩
      · have h := hur.2.2.2.2 rfl
        push Not at h
        obtain ⟨w, hw, hx⟩ := hfC u (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2])
        exact ⟨(w, u), by simp [s062H, hw], hx⟩
    · exact hP u (fun h => d01 u hu h)
    · have e0 : v ∉ ω 0 := fun h => d03 v h hv
      have e1 : v ∉ ω 1 := fun h => d13 v h hv
      have e2 : v ∉ ω 2 := fun h => d23 v h hv
      exact hfS v (by simp [e0, e1, e2])
  · rintro ⟨⟨hA, hR⟩, hB1, hB2⟩
    have hR' : ∀ u (r : Fin 6), (u, r) ∈ s062J16239 ω → ∃ i ∈ s062H
        (s062D16239 n k c r j).rq ω u r, x i = true := fun u r h => hR (u, r) h
    refine ⟨fun u hu v hv => hA _ (by simp [s062A16239, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A16239, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A16239, hu, hv]),
      fun u hu v hv => hA _ (by simp [s062A16239, hu, hv]), fun u hu => ?_, fun u => ?_,
      fun u hu => ?_, fun u hu => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [mem_union, not_or] at hu
      obtain ⟨i, hi, hx⟩ := hR' u 0 (by simp [s062J16239, hu.1, hu.2])
      simp [s062H, s062D16239] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      exact ⟨w, hw, hx⟩
    · obtain ⟨i, hi, hx⟩ := hR' u 1 (by simp [s062J16239])
      simp [s062H, s062D16239] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      exact ⟨w, hw, hx⟩
    · by_cases hS : u ∈ ω 0
      · exact hB1 u hS
      · obtain ⟨i, hi, hx⟩ := hR' u 3 (by simp [s062J16239, hS, hu])
        simp [s062H, s062D16239] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
    · obtain ⟨i, hi, hx⟩ := hR' u 2 (by simp [s062J16239, hu])
      simp [s062H, s062D16239] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      exact ⟨w, hw, hx⟩
    · simp only [mem_union, not_or] at hv
      by_cases hP : v ∈ ω 3
      · exact hB2 v hP
      · obtain ⟨i, hi, hx⟩ := hR' v 4 (by
          simp [s062J16239, s062_mem_U4, hv.1.1, hv.1.2, hv.2, hP])
        simp [s062H, s062D16239] at hi
        obtain ⟨w, hw, rfl⟩ := hi
        exact ⟨w, hw, hx⟩
    · simp only [mem_union, not_or] at hv
      obtain ⟨i, hi, hx⟩ := hR' v 5 (by
        simp [s062J16239, s062_mem_U4, hv.1.1.1, hv.1.1.2, hv.1.2, hv.2])
      simp [s062H, s062D16239] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      exact ⟨w, hw, hx⟩

/-- The data with the event without the block. -/
def s062D'16239 (n k c r j : ℕ) : S062Data n 4 6 :=
  { s062D16239 n k c r j with Good := fun ω x => s062M16239 (s062D16239 n k c r j).rq ω x }

lemma s062_A_notSP {ω : Fin 4 → Finset (Fin n)} (d01 : ∀ v ∈ ω 0, v ∉ ω 1)
    (d03 : ∀ v ∈ ω 0, v ∉ ω 3) (d23 : ∀ v ∈ ω 2, v ∉ ω 3) :
    ∀ i ∈ s062A16239 ω, i ∉ ω 0 ×ˢ ω 3 := by
  rintro ⟨a, b⟩ hi hSP
  simp only [s062A16239, mem_union, mem_product] at hi hSP
  rcases hi with ⟨-, h | h⟩ | ⟨h, -⟩
  · exact d03 b h hSP.2
  · exact d23 b h hSP.2
  · exact d01 a hSP.1 h

lemma s062_H_notSP {k c r j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (d03 : ∀ v ∈ ω 0, v ∉ ω 3) (d13 : ∀ v ∈ ω 1, v ∉ ω 3) (d23 : ∀ v ∈ ω 2, v ∉ ω 3) :
    ∀ ur ∈ s062J16239 ω, ∀ i ∈ s062H (s062D16239 n k c r j).rq ω ur.1 ur.2,
      i ∉ ω 0 ×ˢ ω 3 := by
  rintro ⟨u, r⟩ hur ⟨a, b⟩ hi hSP
  simp only [s062J16239, mem_filter, mem_univ, true_and, s062_mem_U4] at hur
  simp only [mem_product] at hSP
  obtain ⟨hSa, hPb⟩ := hSP
  fin_cases r <;> simp [s062H, s062D16239] at hi hur
  · exact d03 b hi.1 hPb
  · exact d13 b hi.1 hPb
  · exact d23 b hi.1 hPb
  · exact hur.1 (hi.2 ▸ hSa)
  · exact hur.2.2.2 (hi.2 ▸ hPb)
  · exact hur.2.2.2 (hi.2 ▸ hPb)

lemma s062_AH_disj {k c r j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s) :
    ∀ ur ∈ s062J16239 ω, Disjoint (s062A16239 ω)
      (s062H (s062D16239 n k c r j).rq ω ur.1 ur.2) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  rintro ⟨u, r⟩ hur
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [s062J16239, mem_filter, mem_univ, true_and, s062_mem_U4] at hur
  simp only [s062A16239, mem_union, mem_product] at h1
  fin_cases r <;> simp [s062H, s062D16239] at h2 hur
  · obtain ⟨hb, rfl⟩ := h2
    rcases h1 with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact hur.1 ha
    · exact hur.2 ha
  · obtain ⟨hb, rfl⟩ := h2
    rcases h1 with ⟨-, h | h⟩ | ⟨-, h | h⟩
    · exact d01 b h hb
    · exact d12 b hb h
    · exact d01 b h hb
    · exact d13 b hb h
  · obtain ⟨hb, rfl⟩ := h2
    rcases h1 with ⟨ha, -⟩ | ⟨-, h | h⟩
    · exact hur ha
    · exact d02 b h hb
    · exact d23 b hb h
  · obtain ⟨hb, rfl⟩ := h2
    rcases h1 with ⟨ha, -⟩ | ⟨ha, -⟩
    · exact hur.1 ha
    · exact hur.2 ha
  · obtain ⟨-, rfl⟩ := h2
    rcases h1 with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> tauto
  · obtain ⟨-, rfl⟩ := h2
    rcases h1 with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> tauto

/-- `Pr(block) ≥ 1 - k q^j - j q^k`. -/
lemma s062_pr_block_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin 4 → Finset (Fin n)) :
    1 - ((ω 0).card * (1 - p) ^ (ω 3).card + (ω 3).card * (1 - p) ^ (ω 0).card) ≤
      pr p (s062B16239 ω) := by
  classical
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s062B16239 ω x →
      (∃ u ∈ ω 0, ∀ i ∈ ({u} : Finset (Fin n)) ×ˢ ω 3, x i = false) ∨
      (∃ v ∈ ω 3, ∀ i ∈ ω 0 ×ˢ ({v} : Finset (Fin n)), x i = false) := by
    intro x hx
    unfold s062B16239 at hx
    by_cases h1 : ∀ u ∈ ω 0, ∃ v ∈ ω 3, x (u, v) = true
    · have h2 : ¬ ∀ v ∈ ω 3, ∃ u ∈ ω 0, x (u, v) = true := fun h2 => hx ⟨h1, h2⟩
      push Not at h2
      obtain ⟨v, hv, h⟩ := h2
      refine Or.inr ⟨v, hv, fun i hi => ?_⟩
      simp only [mem_product, mem_singleton] at hi
      have := h i.1 hi.1
      rw [show i = (i.1, v) from Prod.ext rfl hi.2]; simpa using this
    · push Not at h1
      obtain ⟨u, hu, h⟩ := h1
      refine Or.inl ⟨u, hu, fun i hi => ?_⟩
      simp only [mem_product, mem_singleton] at hi
      have := h i.2 hi.2
      rw [show i = (u, i.2) from Prod.ext hi.1 rfl]; simpa using this
  have h1 := (pr_mono hp hp1 hsub).trans (pr_or_le hp hp1 _ _)
  have h2 := pr_exists_le hp hp1 (ω 0)
    (fun u x => ∀ i ∈ ({u} : Finset (Fin n)) ×ˢ ω 3, x i = false)
  have h3 := pr_exists_le hp hp1 (ω 3)
    (fun v x => ∀ i ∈ ω 0 ×ˢ ({v} : Finset (Fin n)), x i = false)
  simp only [pr_allFalse, card_product, card_singleton, one_mul, mul_one, sum_const,
    nsmul_eq_mul] at h2 h3
  have h4 := pr_add_not (p := p) (s062B16239 ω)
  linarith

/-- **The probability of one configuration of frame 16239**, from below. -/
theorem s062_pr_16239_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c r j : ℕ}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s) {ε : ℝ}
    (hε : ∀ r', (1 - p) ^ (s062D16239 n k c r j).s ((s062D16239 n k c r j).rq r').1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - p) ^ (k * (k + r) + c * (k + j)) *
      ((1 - ε) ^ (6 * (k + c + r + j)) * (1 - (k * (1 - p) ^ j + j * (1 - p) ^ k))) *
      s062e0 (1 - p) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^ (n - (k + c + r + j))
      ≤ pr p ((s062D16239 n k c r j).Good ω) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D16239, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have ht : ∑ a, (s062D16239 n k c r j).s a = k + c + r + j := by
    simp [s062D16239, Fin.sum_univ_four]
  have hM := s062_pr_good_ge hp hp1 (s062D'16239 n k c r j)
    (s062_valid16239 (n := n) k c r j).rq_inj hω
    (s062J16239 ω) ?_ ?_ (s062_AH_disj hω) (fun x => Iff.rfl) hε hε0 hε1
  · rw [show ∑ a, (s062D'16239 n k c r j).s a = k + c + r + j from ht,
      show (s062D'16239 n k c r j).A ω = s062A16239 ω from rfl, s062_card_A16239 hω] at hM
    have hB := s062_pr_block_ge hp hp1 ω
    rw [c0, c3] at hB
    -- independence of the block
    have hdepM : DependsOn (s062M16239 (s062D16239 n k c r j).rq ω)
        {i | i ∉ ω 0 ×ˢ ω 3} := by
      intro x y h
      have hAK := s062_A_notSP d01 d03 d23
      have hHK := s062_H_notSP (k := k) (c := c) (r := r) (j := j) d03 d13 d23
      unfold s062M16239
      constructor
      · rintro ⟨hA, hR⟩
        refine ⟨fun i hi => by rw [← h i (hAK i hi)]; exact hA i hi, fun ur hur => ?_⟩
        obtain ⟨i, hi, hx⟩ := hR ur hur
        exact ⟨i, hi, by rw [← h i (hHK ur hur i hi)]; exact hx⟩
      · rintro ⟨hA, hR⟩
        refine ⟨fun i hi => by rw [h i (hAK i hi)]; exact hA i hi, fun ur hur => ?_⟩
        obtain ⟨i, hi, hx⟩ := hR ur hur
        exact ⟨i, hi, by rw [h i (hHK ur hur i hi)]; exact hx⟩
    have hdepB : DependsOn (s062B16239 ω) ↑(ω 0 ×ˢ ω 3) := by
      intro x y h
      unfold s062B16239
      have e : ∀ u ∈ ω 0, ∀ v ∈ ω 3, x (u, v) = y (u, v) := fun u hu v hv =>
        h (u, v) (by simp [hu, hv])
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun u hu => ?_, fun v hv => ?_⟩
        · obtain ⟨v, hv, hx⟩ := h1 u hu
          exact ⟨v, hv, by rw [← e u hu v hv]; exact hx⟩
        · obtain ⟨u, hu, hx⟩ := h2 v hv
          exact ⟨u, hu, by rw [← e u hu v hv]; exact hx⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun u hu => ?_, fun v hv => ?_⟩
        · obtain ⟨v, hv, hx⟩ := h1 u hu
          exact ⟨v, hv, by rw [e u hu v hv]; exact hx⟩
        · obtain ⟨u, hu, hx⟩ := h2 v hv
          exact ⟨u, hu, by rw [e u hu v hv]; exact hx⟩
    have hind := pr_and (p := p) hdepM hdepB (Set.disjoint_left.2 fun i h1 h2 => h1 h2)
    rw [pr_congr (s062_good16239_iff hω), hind]
    have hM0 : 0 ≤ (1 - p) ^ (k * (k + r) + c * (k + j)) * (1 - ε) ^ (6 * (k + c + r + j)) *
        s062e0 (1 - p) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^
          (n - (k + c + r + j)) := by
      have : 0 ≤ 1 - ε := by linarith
      have := s062e0_nonneg (q := 1 - p) (by linarith) (by linarith)
        (s062D16239 n k c r j).s (s062D16239 n k c r j).rq
      have : 0 ≤ (1 - p) := by linarith
      positivity
    have hM' : (1 - p) ^ (k * (k + r) + c * (k + j)) * (1 - ε) ^ (6 * (k + c + r + j)) *
        s062e0 (1 - p) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^
          (n - (k + c + r + j)) ≤ pr p (s062M16239 (s062D16239 n k c r j).rq ω) := hM
    calc (1 - p) ^ (k * (k + r) + c * (k + j)) *
          ((1 - ε) ^ (6 * (k + c + r + j)) * (1 - (k * (1 - p) ^ j + j * (1 - p) ^ k))) *
          s062e0 (1 - p) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^
            (n - (k + c + r + j))
        = ((1 - p) ^ (k * (k + r) + c * (k + j)) * (1 - ε) ^ (6 * (k + c + r + j)) *
          s062e0 (1 - p) (s062D16239 n k c r j).s (s062D16239 n k c r j).rq ^
            (n - (k + c + r + j))) * (1 - (k * (1 - p) ^ j + j * (1 - p) ^ k)) := by ring
      _ ≤ pr p (s062M16239 (s062D16239 n k c r j).rq ω) * pr p (s062B16239 ω) :=
          (mul_le_mul_of_nonneg_left hB hM0).trans
            (mul_le_mul_of_nonneg_right hM' (pr_nonneg hp hp1 _))
  · intro u hu r'
    rw [s062_mem_U4] at hu; push Not at hu
    simp only [s062J16239, mem_filter, mem_univ, true_and, s062_mem_U4]
    tauto
  · rintro ⟨u, r'⟩ hur hr
    simp only [s062J16239, mem_filter, mem_univ, true_and] at hur
    fin_cases r' <;> simp [s062D'16239, s062D16239] at hr
    · exact hur.2.2.2.1 rfl
    · exact hur.2.2.2.2 rfl

/-! ## Two configurations: the shared forbidden arrows (Lemma 63) -/

def s062Z16239 (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  if u ∈ ω 0 then ω 0 ∪ ω 2 else if u ∈ ω 1 then ω 0 ∪ ω 3 else ∅

lemma s062_mem_A16239 {ω : Fin 4 → Finset (Fin n)} (hd01 : ∀ v, v ∈ ω 0 → v ∉ ω 1)
    {u v : Fin n} (h : (u, v) ∈ s062A16239 ω) : v ∈ s062Z16239 ω u := by
  simp only [s062A16239, mem_union, mem_product] at h
  unfold s062Z16239
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ite_true, mem_union]; exact h2
  · have : u ∉ ω 0 := fun h => hd01 u h h1
    simp only [this, ite_false, h1, ite_true, mem_union]; exact h2

/-- **The shared forbidden arrows of frame 16239**, by cells. -/
theorem s062_Lam_16239_cells {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) :
    (s062A16239 ω ∩ s062A16239 ω').card ≤
      s062cell ω ω' 0 0 * (s062U ω ∩ s062U ω').card +
      (s062cell ω ω' 0 0 + s062cell ω ω' 0 3 + s062cell ω ω' 3 0 + s062cell ω ω' 3 3) *
        s062cell ω ω' 1 1 +
      (s062cell ω ω' 0 0 + s062cell ω ω' 0 3 + s062cell ω ω' 2 0 + s062cell ω ω' 2 3) *
        s062cell ω ω' 0 1 +
      (s062cell ω ω' 0 0 + s062cell ω ω' 0 2 + s062cell ω ω' 3 0 + s062cell ω ω' 3 2) *
        s062cell ω ω' 1 0 := by
  classical
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  obtain ⟨-, -, -, -, d01', d02', d03', d12', d13', d23'⟩ := s062_cfg4 hω'
  set I := s062A16239 ω ∩ s062A16239 ω'
  set V := s062U ω ∩ s062U ω'
  set c := s062cell ω ω'
  have hsub : ∀ e ∈ I, e.1 ∈ V := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    simp only [s062A16239, mem_union, mem_product] at h1 h2
    refine mem_inter.2 ⟨s062_mem_U4.2 ?_, s062_mem_U4.2 ?_⟩ <;> tauto
  rw [card_eq_sum_card_fiberwise hsub]
  set Y₁ := c 0 0 + c 0 3 + c 3 0 + c 3 3
  set Y₂ := c 0 0 + c 0 3 + c 2 0 + c 2 3
  set Y₃ := c 0 0 + c 0 2 + c 3 0 + c 3 2
  have hcu : ∀ X Y Z : Finset (Fin n), ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card :=
    fun X Y Z => by rw [union_inter_distrib_right]; exact card_union_le _ _
  have hcu' : ∀ X Y Z : Finset (Fin n), (X ∩ (Y ∪ Z)).card ≤ (X ∩ Y).card + (X ∩ Z).card :=
    fun X Y Z => by rw [inter_union_distrib_left]; exact card_union_le _ _
  have hfib : ∀ u, (I.filter fun e => e.1 = u).card ≤
      (if u ∈ ω 0 ∧ u ∈ ω' 0 then V.card else 0) +
      (if u ∈ ω 1 ∧ u ∈ ω' 1 then Y₁ else 0) +
      (if u ∈ ω 0 ∧ u ∈ ω' 1 then Y₂ else 0) +
      (if u ∈ ω 1 ∧ u ∈ ω' 0 then Y₃ else 0) := by
    intro u
    have hle : (I.filter fun e => e.1 = u).card ≤ (s062Z16239 ω u ∩ s062Z16239 ω' u).card := by
      calc (I.filter fun e => e.1 = u).card
          ≤ ({u} ×ˢ (s062Z16239 ω u ∩ s062Z16239 ω' u)).card := card_le_card fun e he => by
            obtain ⟨he1, rfl⟩ := mem_filter.1 he
            obtain ⟨h1, h2⟩ := mem_inter.1 he1
            simp only [mem_product, mem_singleton, mem_inter, true_and]
            exact ⟨s062_mem_A16239 d01 h1, s062_mem_A16239 d01' h2⟩
        _ = _ := by rw [card_product, card_singleton, one_mul]
    refine hle.trans ?_
    have hA0 : ((ω 0 ∪ ω 2) ∩ (ω' 0 ∪ ω' 2)).card ≤ V.card := card_le_card (by
      intro v hv
      simp only [mem_inter, mem_union] at hv
      refine mem_inter.2 ⟨s062_mem_U4.2 ?_, s062_mem_U4.2 ?_⟩ <;> tauto)
    have hpair : ∀ a a' b b', ((ω a ∪ ω a') ∩ (ω' b ∪ ω' b')).card ≤
        c a b + c a b' + c a' b + c a' b' := by
      intro a a' b b'
      refine (hcu _ _ _).trans ?_
      have := hcu' (ω a) (ω' b) (ω' b')
      have := hcu' (ω a') (ω' b) (ω' b')
      simp only [c, s062cell]
      omega
    have hA1 := hpair 0 3 0 3
    have hA2 := hpair 0 2 0 3
    have hA3 := hpair 0 3 0 2
    unfold s062Z16239
    by_cases h0 : u ∈ ω 0 <;> by_cases h0' : u ∈ ω' 0 <;>
      by_cases h1 : u ∈ ω 1 <;> by_cases h1' : u ∈ ω' 1 <;>
      simp only [h0, h0', h1, h1', ite_true, ite_false, and_true, and_false, true_and,
        false_and, inter_empty, empty_inter, card_empty, add_zero, zero_add] <;>
      first
      | exact Nat.zero_le _
      | omega
  have hsum : ∀ (P : Fin n → Prop) [DecidablePred P] (K : ℕ),
      ∑ u ∈ V, (if P u then K else 0) = K * (V.filter P).card := by
    intro P _ K
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero, mul_comm]
  have hcnt : ∀ a b : Fin 4, (V.filter fun u => u ∈ ω a ∧ u ∈ ω' b).card ≤ c a b :=
    fun a b => card_le_card fun u hu => by simp only [mem_filter] at hu; exact mem_inter.2 hu.2
  calc ∑ u ∈ V, (I.filter fun e => e.1 = u).card
      ≤ ∑ u ∈ V, ((if u ∈ ω 0 ∧ u ∈ ω' 0 then V.card else 0) +
          (if u ∈ ω 1 ∧ u ∈ ω' 1 then Y₁ else 0) +
          (if u ∈ ω 0 ∧ u ∈ ω' 1 then Y₂ else 0) +
          (if u ∈ ω 1 ∧ u ∈ ω' 0 then Y₃ else 0)) := Finset.sum_le_sum fun u _ => hfib u
    _ = V.card * (V.filter fun u => u ∈ ω 0 ∧ u ∈ ω' 0).card +
        Y₁ * (V.filter fun u => u ∈ ω 1 ∧ u ∈ ω' 1).card +
        Y₂ * (V.filter fun u => u ∈ ω 0 ∧ u ∈ ω' 1).card +
        Y₃ * (V.filter fun u => u ∈ ω 1 ∧ u ∈ ω' 0).card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum,
        hsum, hsum]
    _ ≤ c 0 0 * V.card + Y₁ * c 1 1 + Y₂ * c 0 1 + Y₃ * c 1 0 := by
      have := hcnt 0 0
      have := hcnt 1 1
      have := hcnt 0 1
      have := hcnt 1 0
      rw [mul_comm (V.card)]
      gcongr

/-- **Lemma 63 for frame 16239**: when `|C| ≤ L`, `|S| + |P| ≤ 2L + 1`,
`|A ∩ A'| ≤ (2 |S ∩ S'| + ⅔ (L + 1)) |U ∩ U'|`. -/
theorem s062_Lam_16239 {k c r j : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D16239 n k c r j).s)
    (hω' : ω' ∈ s062Cfg n (s062D16239 n k c r j).s) {L : ℝ} (hL : 0 ≤ L) (hc : (c : ℝ) ≤ L)
    (hkj : ((k + j : ℕ) : ℝ) ≤ 2 * L + 1) :
    ((s062A16239 ω ∩ s062A16239 ω').card : ℝ) ≤
      (2 * (ω 0 ∩ ω' 0).card + 2 / 3 * (L + 1)) * (s062U ω ∩ s062U ω').card := by
  classical
  have h := s062_Lam_16239_cells hω hω'
  have hUU := s062_card_UU_cells hω hω'
  set c' := s062cell ω ω' with hc'
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω'
  simp only [s062D16239, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3 c0' c1' c2' c3'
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
  have r3 := hrow 3
  have q0 := hcol 0
  have q1 := hcol 1
  have q3 := hcol 3
  simp only [Fin.sum_univ_four] at r0 r1 r3 q0 q1 q3 hUU
  rw [c0] at r0; rw [c1] at r1; rw [c3] at r3; rw [c0'] at q0; rw [c1'] at q1; rw [c3'] at q3
  -- the products without the cell `S ∩ S'`
  set S := c' 1 1 * (c' 0 3 + c' 3 0 + c' 3 3) + c' 0 1 * (c' 0 3 + c' 2 0 + c' 2 3) +
    c' 1 0 * (c' 0 2 + c' 3 0 + c' 3 2) with hS
  set at' := c' 0 3 + c' 3 0 + c' 3 3 + c' 2 0 + c' 2 3 + c' 0 2 + c' 3 2
  set as := c' 1 1 + c' 0 1 + c' 1 0
  have hS1 : S ≤ c * at' := by
    have e : S = c' 0 3 * (c' 1 1 + c' 0 1) + c' 3 0 * (c' 1 1 + c' 1 0) + c' 3 3 * c' 1 1 +
        c' 2 0 * c' 0 1 + c' 2 3 * c' 0 1 + c' 0 2 * c' 1 0 + c' 3 2 * c' 1 0 := by
      rw [hS]; ring
    have a1 : c' 1 1 + c' 0 1 ≤ c := by omega
    have a2 : c' 1 1 + c' 1 0 ≤ c := by omega
    have a3 : c' 1 1 ≤ c := by omega
    have a4 : c' 0 1 ≤ c := by omega
    have a5 : c' 1 0 ≤ c := by omega
    rw [e]
    calc _ ≤ c' 0 3 * c + c' 3 0 * c + c' 3 3 * c + c' 2 0 * c + c' 2 3 * c + c' 0 2 * c +
          c' 3 2 * c := by gcongr
      _ = c * at' := by ring
  have hS2 : S ≤ (k + j) * as := by
    have b1 : c' 0 3 + c' 3 0 + c' 3 3 ≤ k + j := by omega
    have b2 : c' 0 3 + c' 2 0 + c' 2 3 ≤ k + j := by omega
    have b3 : c' 0 2 + c' 3 0 + c' 3 2 ≤ k + j := by omega
    rw [hS]
    calc _ ≤ c' 1 1 * (k + j) + c' 0 1 * (k + j) + c' 1 0 * (k + j) := by gcongr
      _ = (k + j) * as := by ring
  have hsplit : (s062A16239 ω ∩ s062A16239 ω').card ≤
      c' 0 0 * (s062U ω ∩ s062U ω').card + c' 0 0 * as + S := by
    refine h.trans (le_of_eq ?_)
    rw [hS]; ring
  have has : as + at' + c' 0 0 ≤ (s062U ω ∩ s062U ω').card := by rw [hUU]; omega
  -- reals
  have hS1R : (S : ℝ) ≤ L * at' := by
    have : (S : ℝ) ≤ (c : ℝ) * at' := by exact_mod_cast hS1
    exact this.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hS2R : (S : ℝ) ≤ (2 * L + 1) * as := by
    have : (S : ℝ) ≤ ((k + j : ℕ) : ℝ) * as := by exact_mod_cast hS2
    exact this.trans (mul_le_mul_of_nonneg_right hkj (by positivity))
  have hasR : (as : ℝ) + at' + c' 0 0 ≤ (s062U ω ∩ s062U ω').card := by exact_mod_cast has
  have hsplitR : ((s062A16239 ω ∩ s062A16239 ω').card : ℝ) ≤
      (c' 0 0 : ℝ) * (s062U ω ∩ s062U ω').card + c' 0 0 * as + S := by exact_mod_cast hsplit
  have hcomb : (3 * L + 1) * (S : ℝ) ≤ L * (2 * L + 1) * (as + at') := by nlinarith
  have hS3 : (S : ℝ) ≤ 2 / 3 * (L + 1) * (as + at') := by
    have h3 : L * (2 * L + 1) ≤ 2 / 3 * (L + 1) * (3 * L + 1) := by nlinarith
    have hpos : (0 : ℝ) < 3 * L + 1 := by linarith
    have h0 : (0 : ℝ) ≤ as + at' := by positivity
    rw [← mul_le_mul_iff_of_pos_left hpos]
    nlinarith
  have e00 : (c' 0 0 : ℝ) = ((ω 0 ∩ ω' 0).card : ℝ) := rfl
  rw [← e00]
  have h0 : (0 : ℝ) ≤ c' 0 0 := by positivity
  have has0 : (0 : ℝ) ≤ as := by positivity
  nlinarith

end Modal.Random
