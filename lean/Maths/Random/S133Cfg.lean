import Maths.Random.S062A30639

/-!
# S133, part 1: the configuration of Theorem 133

The setting of Theorem 133 (monograph Theorem A.24, appendix A1; repository statement 133).
A configuration is `ω = (S, C, T, Y) = (ω 0, ω 1, ω 2, ω 3)` of sizes `(k, c, t, y)`. The two
bits are the variant (`vb = true`: variant β, `t ↛ u`; `vb = false`: variant α, `u ↛ t`) and
the loop at `u` (`lp`).

* Forbidden arrows (`s133A`): `S → S`, `C → S`, `T → C`, `T → Y` (β) or `Y → T` (α), and
  `Y → Y` if `u` has no loop.
* Requirements: every point `u` has four *slots* (`s133slot`); a slot asks for an arrow from `u`
  into one of the sets, or (slot 3 of an outside point) from `T` to `u`:
  - slot 0: into `Y` if `u ∈ S ∪ C` (the book's (d4)), else into `S` ((d1));
  - slot 1: if `u ∈ T`: into `Y` in variant α ((d4)), nothing in variant β; else into `C` ((d2));
  - slot 2: if `u ∈ Y` in variant α: into `Y` if `u` has a loop ((d4)), else nothing; otherwise
    into `T` ((d3));
  - slot 3: for `u` outside the configuration, an arrow from `T` to `u` ((d5)); for `u ∈ Y` in
    variant β with a loop, into `Y` ((d4)); else nothing.
  The event `G_ω` (`s133Good`) is: no forbidden arrow, and every slot is met.

**Deviation from the book.** In variant α the book does not ask (d5) (that every outside point
receives an arrow from `T`); here it is asked in both variants, so that both have the same
four requirements of the outside points (`rq = (→S, →C, →T, T→)`). It costs a factor
`(1 - 2^{-t})^n ≥ e^{-4y}` in the first moment and is not used for the partition in variant α.

Here: the data (`s133D`), validity (`S` determines `C = Z(S) \ S`, `T = Z(C)`, and
`Y = Z(T) \ …` (α) or the points outside `S ∪ C ∪ T` that receive no arrow from `T` (β)), the
probability of one configuration (`s133_pr_ge`), and the shared forbidden arrows
(`s133_Lam_le`: `|A ∩ A'| ≤ (|S ∩ S'| + L/2 + 4y) |U ∩ U'|` when `k, c, t ≤ L`; the book's
lemma has `9/10 M` in place of `i + L/2` for `i ≤ 3M/4`; here the far range is `i ≤ L/10`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The forbidden arrows. -/
def s133A (vb lp : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ ω 1 ∪ (if vb then ω 2 ×ˢ ω 3 else ω 3 ×ˢ ω 2) ∪
    (if lp then ∅ else ω 3 ×ˢ ω 3)

/-- A superset of the forbidden arrows of all four variants. -/
def s133Abig (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 2 ×ˢ (ω 1 ∪ ω 3) ∪ ω 3 ×ˢ (ω 2 ∪ ω 3)

/-- The slots of a point. -/
def s133slot (vb lp : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (j : Fin 4) :
    Option (Fin 4 × Bool) :=
  if j = 0 then (if u ∈ ω 0 ∨ u ∈ ω 1 then some (3, true) else some (0, true))
  else if j = 1 then (if u ∈ ω 2 then (if vb then none else some (3, true)) else some (1, true))
  else if j = 2 then
    (if u ∈ ω 3 ∧ vb = false then (if lp then some (3, true) else none) else some (2, true))
  else (if u ∈ s062U ω then (if vb = true ∧ lp = true ∧ u ∈ ω 3 then some (3, true) else none)
    else some (2, false))

/-- The arrows of a slot. -/
def s133Hp (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Option (Fin 4 × Bool) →
    Finset (Fin n × Fin n)
  | some q => if q.2 then {u} ×ˢ ω q.1 else ω q.1 ×ˢ {u}
  | none => ∅

/-- The slots that are present. -/
def s133J (vb lp : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 4) :=
  univ.filter fun uj => (s133slot vb lp ω uj.1 uj.2).isSome

/-- The arrows of a slot, as a function of the slot. -/
def s133Hs (vb lp : Bool) (ω : Fin 4 → Finset (Fin n)) (uj : Fin n × Fin 4) :
    Finset (Fin n × Fin n) :=
  s133Hp ω uj.1 (s133slot vb lp ω uj.1 uj.2)

/-- **The event `G_ω`.** -/
def s133Good (vb lp : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s133A vb lp ω, x i = false) ∧ ∀ uj ∈ s133J vb lp ω, ∃ i ∈ s133Hs vb lp ω uj, x i = true

/-- The requirements of an outside point: into `S`, `C`, `T`, and from `T`. -/
def s133rq : Fin 4 → Fin 4 × Bool := ![(0, true), (1, true), (2, true), (2, false)]

/-- The data. -/
def s133D (vb lp : Bool) (n k c t y : ℕ) : S062Data n 4 4 where
  s := ![k, c, t, y]
  a0 := 0
  rq := s133rq
  A := s133A vb lp
  Good := s133Good vb lp

/-! ## Membership -/

lemma s133_mem_U {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := s062_mem_U4

lemma s133_mem_Hp {ω : Fin 4 → Finset (Fin n)} {u : Fin n} {a : Fin 4} {d : Bool}
    {i : Fin n × Fin n} :
    i ∈ s133Hp ω u (some (a, d)) ↔
      (d = true ∧ i.1 = u ∧ i.2 ∈ ω a) ∨ (d = false ∧ i.2 = u ∧ i.1 ∈ ω a) := by
  obtain ⟨i1, i2⟩ := i
  cases d <;> simp [s133Hp, and_comm, eq_comm]

lemma s133_mem_A {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {i : Fin n × Fin n} :
    i ∈ s133A vb lp ω ↔ (i.1 ∈ ω 0 ∧ i.2 ∈ ω 0) ∨ (i.1 ∈ ω 1 ∧ i.2 ∈ ω 0) ∨
      (i.1 ∈ ω 2 ∧ i.2 ∈ ω 1) ∨ (vb = true ∧ i.1 ∈ ω 2 ∧ i.2 ∈ ω 3) ∨
      (vb = false ∧ i.1 ∈ ω 3 ∧ i.2 ∈ ω 2) ∨ (lp = false ∧ i.1 ∈ ω 3 ∧ i.2 ∈ ω 3) := by
  obtain ⟨i1, i2⟩ := i
  cases vb <;> cases lp <;> simp [s133A, mem_union, mem_product]

lemma s133_A_sub_big {vb lp : Bool} (ω : Fin 4 → Finset (Fin n)) :
    s133A vb lp ω ⊆ s133Abig ω := by
  intro i hi
  rw [s133_mem_A] at hi
  simp only [s133Abig, mem_union, mem_product]
  rcases hi with h | h | h | h | h | h <;> tauto

/-- The facts of a configuration. -/
lemma s133_cfg {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) :
    (ω 0).card = s 0 ∧ (ω 1).card = s 1 ∧ (ω 2).card = s 2 ∧ (ω 3).card = s 3 ∧
      (∀ v, v ∈ ω 0 → v ∉ ω 1) ∧ (∀ v, v ∈ ω 0 → v ∉ ω 2) ∧ (∀ v, v ∈ ω 0 → v ∉ ω 3) ∧
      (∀ v, v ∈ ω 1 → v ∉ ω 2) ∧ (∀ v, v ∈ ω 1 → v ∉ ω 3) ∧ (∀ v, v ∈ ω 2 → v ∉ ω 3) :=
  s062_cfg4 hω

/-- The slot of an outside point is its requirement. -/
lemma s133_slot_out {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n}
    (hu : u ∉ s062U ω) (j : Fin 4) : s133slot vb lp ω u j = some (s133rq j) := by
  rw [s133_mem_U] at hu
  push Not at hu
  obtain ⟨h0, h1, h2, h3⟩ := hu
  have hU : u ∉ s062U ω := by rw [s133_mem_U]; tauto
  fin_cases j <;> simp [s133slot, s133rq, h0, h1, h2, h3, hU]

lemma s133_mem_J {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n} {j : Fin 4}
    {q : Fin 4 × Bool} (h : s133slot vb lp ω u j = some q) : (u, j) ∈ s133J vb lp ω := by
  simp [s133J, h]

/-- A slot that is met gives an arrow. -/
lemma s133_good_slot {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hG : s133Good vb lp ω x) {u : Fin n} {j : Fin 4} {a : Fin 4} {d : Bool}
    (h : s133slot vb lp ω u j = some (a, d)) :
    ∃ i ∈ s133Hp ω u (some (a, d)), x i = true := by
  obtain ⟨i, hi, hx⟩ := hG.2 (u, j) (s133_mem_J h)
  refine ⟨i, ?_, hx⟩
  simpa [s133Hs, h] using hi

/-- An arrow into a set, from a slot. -/
lemma s133_good_into {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hG : s133Good vb lp ω x) {u : Fin n} {j : Fin 4} {a : Fin 4}
    (h : s133slot vb lp ω u j = some (a, true)) : s055Sees x u (ω a) := by
  obtain ⟨i, hi, hx⟩ := s133_good_slot hG h
  rw [s133_mem_Hp] at hi
  rcases hi with ⟨-, h1, h2⟩ | ⟨h1, -⟩
  · obtain ⟨i1, i2⟩ := i
    simp only at h1 h2
    subst h1
    exact ⟨i2, h2, hx⟩
  · exact absurd h1 (by decide)

/-! ## The natural form of `G_ω` -/

section natural

variable {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s133_g_forb (hG : s133Good vb lp ω x) {u v : Fin n} (h : (u, v) ∈ s133A vb lp ω) :
    x (u, v) = false := hG.1 _ h

/-- (d1) -/
lemma s133_g1 (hG : s133Good vb lp ω x) {u : Fin n} (h0 : u ∉ ω 0) (h1 : u ∉ ω 1) :
    s055Sees x u (ω 0) :=
  s133_good_into (j := 0) hG (by simp [s133slot, h0, h1])

/-- (d2) -/
lemma s133_g2 (hG : s133Good vb lp ω x) {u : Fin n} (h2 : u ∉ ω 2) : s055Sees x u (ω 1) :=
  s133_good_into (j := 1) hG (by simp [s133slot, h2])

/-- (d3) -/
lemma s133_g3 (hG : s133Good vb lp ω x) {u : Fin n} (h : vb = true ∨ u ∉ ω 3) :
    s055Sees x u (ω 2) := by
  refine s133_good_into (j := 2) hG ?_
  have : ¬ (u ∈ ω 3 ∧ vb = false) := by
    rintro ⟨h3, hv⟩; rcases h with h | h
    · rw [hv] at h; exact absurd h (by decide)
    · exact h h3
  simp [s133slot, this]

/-- (d4) for `S ∪ C`. -/
lemma s133_g4sc (hG : s133Good vb lp ω x) {u : Fin n} (h : u ∈ ω 0 ∨ u ∈ ω 1) :
    s055Sees x u (ω 3) :=
  s133_good_into (j := 0) hG (by simp [s133slot, h])

/-- (d4) for `T` in variant α. -/
lemma s133_g4t (hG : s133Good vb lp ω x) (hv : vb = false) {u : Fin n} (h : u ∈ ω 2) :
    s055Sees x u (ω 3) :=
  s133_good_into (j := 1) hG (by simp [s133slot, h, hv])

/-- (d4) for `Y` with a loop. -/
lemma s133_g4y (hG : s133Good vb lp ω x) (hl : lp = true) {u : Fin n} (h : u ∈ ω 3) :
    s055Sees x u (ω 3) := by
  cases vb
  · exact s133_good_into (j := 2) hG (by simp [s133slot, h, hl])
  · have hU : u ∈ s062U ω := s062_sub_U ω 3 h
    exact s133_good_into (j := 3) hG (by simp [s133slot, h, hl, hU])

/-- (d5) -/
lemma s133_g5 (hG : s133Good vb lp ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    ∃ w ∈ ω 2, x (w, u) = true := by
  obtain ⟨i, hi, hx⟩ := s133_good_slot (j := 3) hG (s133_slot_out (vb := vb) (lp := lp) hu 3)
  rw [s133_mem_Hp] at hi
  rcases hi with ⟨h1, -⟩ | ⟨-, h1, h2⟩
  · exact absurd h1 (by decide)
  · obtain ⟨i1, i2⟩ := i
    simp only at h1 h2
    subst h1
    exact ⟨i1, h2, hx⟩

end natural

/-! ## Validity -/

/-- Membership in the arrows of a slot. -/
lemma s133_mem_Hs {vb lp : Bool} {ω : Fin 4 → Finset (Fin n)} {u : Fin n} {j : Fin 4}
    {i : Fin n × Fin n} (hi : i ∈ s133Hs vb lp ω (u, j)) :
    ∃ q, s133slot vb lp ω u j = some q ∧ i ∈ s133Hp ω u (some q) := by
  unfold s133Hs at hi
  rcases h : s133slot vb lp ω u j with _ | q
  · rw [h] at hi; simp [s133Hp] at hi
  · rw [h] at hi; exact ⟨q, rfl, hi⟩

/-- **The configuration is valid.** -/
theorem s133_valid (vb lp : Bool) (k c t y : ℕ) : (s133D vb lp n k c t y).Valid where
  rq_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | (simp [s133D, s133rq] at h)
  A_sub := by
    intro ω _ i hi
    simp only [s133D] at hi
    rw [s133_mem_A] at hi
    simp only [mem_product, s133_mem_U]
    rcases hi with h | h | h | h | h | h <;> tauto
  ind_sub := by
    intro ω _ i hi
    simp only [s133D, s133_mem_A]
    exact Or.inl (mem_product.1 hi)
  good_A := fun ω _ x hg i hi => hg.1 i hi
  good_E := by
    intro ω _ x hg v hv r
    obtain ⟨i, hi, hx⟩ := hg.2 (v, r) (s133_mem_J (s133_slot_out hv r))
    refine ⟨i, ?_, hx⟩
    simp only [s133Hs, s133_slot_out hv r] at hi
    simpa [s062H, s133Hp, s133D] using hi
  uniq := by
    intro ω hω ω' hω' x hg hg' h0
    simp only [s133D] at hg hg' h0 hω hω'
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
    obtain ⟨-, -, -, -, d01', d02', d03', d12', d13', d23'⟩ := s133_cfg hω'
    -- `C`
    have hC : ω 1 = ω' 1 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        have huS : u ∉ ω' 0 := h0 ▸ fun h => d01 u h hu
        obtain ⟨v, hv, hx⟩ := s133_g1 hg' huS hu'
        rw [← h0] at hv
        rw [s133_g_forb hg (s133_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))] at hx
        exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        have huS : u ∉ ω 0 := h0.symm ▸ fun h => d01' u h hu
        obtain ⟨v, hv, hx⟩ := s133_g1 hg huS hu'
        rw [h0] at hv
        rw [s133_g_forb hg' (s133_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))] at hx
        exact absurd hx (by decide)
    -- `T`
    have hT : ω 2 = ω' 2 := by
      ext u
      constructor
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := s133_g2 hg' hu'
        rw [← hC] at hv
        rw [s133_g_forb hg (s133_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))] at hx
        exact absurd hx (by decide)
      · intro hu
        by_contra hu'
        obtain ⟨v, hv, hx⟩ := s133_g2 hg hu'
        rw [hC] at hv
        rw [s133_g_forb hg' (s133_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))] at hx
        exact absurd hx (by decide)
    -- `Y`
    have hY : ∀ (ω ω' : Fin 4 → Finset (Fin n)), s133Good vb lp ω x → s133Good vb lp ω' x →
        ω 0 = ω' 0 → ω 1 = ω' 1 → ω 2 = ω' 2 → (∀ v, v ∈ ω 0 → v ∉ ω 3) →
        (∀ v, v ∈ ω 1 → v ∉ ω 3) → (∀ v, v ∈ ω 2 → v ∉ ω 3) → ω 3 ⊆ ω' 3 := by
      intro ω ω' g g' e0 e1 e2 a03 a13 a23 u hu
      by_contra hu'
      cases vb
      · obtain ⟨v, hv, hx⟩ := s133_g3 g' (Or.inr hu')
        rw [← e2] at hv
        rw [s133_g_forb g (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, hu, hv⟩))))))] at hx
        exact absurd hx (by decide)
      · have hU : u ∉ s062U ω' := by
          rw [s133_mem_U, ← e0, ← e1, ← e2]
          exact fun h => by
            rcases h with h | h | h | h
            · exact a03 u h hu
            · exact a13 u h hu
            · exact a23 u h hu
            · exact hu' h
        obtain ⟨w, hw, hx⟩ := s133_g5 g' hU
        rw [← e2] at hw
        rw [s133_g_forb g (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, hw, hu⟩)))))] at hx
        exact absurd hx (by decide)
    have hY' : ω 3 = ω' 3 := Finset.Subset.antisymm
      (hY ω ω' hg hg' h0 hC hT d03 d13 d23)
      (hY ω' ω hg' hg h0.symm hC.symm hT.symm d03' d13' d23')
    funext a
    fin_cases a
    · exact h0
    · exact hC
    · exact hT
    · exact hY'
  close := by
    intro ω hω u hu w hw
    simp only [s133D] at hu hw ⊢
    obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
    have hwu : (w, u) ∉ s133A vb lp ω := by
      intro h
      rw [s133_mem_A] at h
      simp only at h
      rcases h with h | h | h | h | h | h
      · exact hu h.2
      · exact d01 w hw h.1
      · exact d02 w hw h.1
      · exact d02 w hw h.2.1
      · exact d03 w hw h.2.1
      · exact d03 w hw h.2.1
    refine ⟨fun hU => ⟨fun h => ?_, hwu⟩, Or.inr hwu⟩
    rw [s133_mem_A] at h
    rw [s133_mem_U] at hU
    simp only at h
    rcases h with h | h | h | h | h | h <;> tauto

end Modal.Random
