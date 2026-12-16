import Maths.Statements.S179
import Maths.Random.S077BFar

/-!
# S179B, part 1: the good event of Theorem 179 as a `GenSM` specification

Monograph chapter 6, Theorem S179 (`thm:hosted-middle`); statement file
`179-chain-with-a-hosted-middle-point.md`. Frame `ℱ_B = s017codeFrame 6 33817100271`
(`Modal.S179.frameB`).

**Configurations** `ω = (S, C, B, P_w, D)` (`ω 0, …, ω 4`, sizes `s179bsz k c b w d =
(k, c, b, w, 2d)`; the book's `p_w` is `w` here), pairwise disjoint. `L₁ = s179first d D` (the
first `d` points of `D`, as in `Modal.S179.Good179`) and `L₂ = D \ L₁`; these are not classes of
the configuration but sets determined by it, used only as requirement sets.

**The good event** (`s179bSpec d ω`): support `U = S ∪ C ∪ B ∪ P_w ∪ D`, no prescribed present
arrows, the absent arrows `A = S×S ∪ C×S ∪ (B ∪ P_w)×C ∪ B×D` (`s179bA`), and seven
requirements (`s179breq`): into `S` (exempt `S ∪ C`), into `C` (exempt `Z = B ∪ P_w`), into `B`,
into `P_w` (no exemption), from `B` (exempt `U`), into `L₁` and into `L₂` (exempt `B`). This is
exactly "`S` independent and (g1)–(g5)" of the book (`s179b_good`).

Here (all at a fixed `n`):
* `s179b_first_card`: `|L₁| = d` when `|D| ≥ d`;
* `s179b_good`: a good configuration satisfies `Good179`, hence gives an `ℱ_B`-partition;
* `s179b_determined`, `s179b_unique`, **`s179b_mult`** (the book's (1)): `S` determines `C` and
  `Z = B ∪ P_w`, and `S` with `B` determines `D`; so at most `C(b + w, b)` configurations with
  first set `S` are good;
* `s179b_pr_E`: at an outside point `Pr(E_v) = e₀ = (1-q^k)(1-q^c)(1-q^b)²(1-q^w)(1-q^d)²`;
* `s179b_pr_le`, `s179b_pr_ge`: `q^α e₀^{n-t} (1 - 7tε) ≤ Pr(G_ω) ≤ q^α e₀^{n-t}`,
  `α = k² + ck + (b+w)c + 2bd`, `t = k + c + b + w + 2d`;
* `s179b_pair_le`, `s179b_close_le`: the framework's pair and close bounds for this event.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045 Modal.S179

variable {n : ℕ}

/-! ## The first `d` points -/

/-- **`|L₁| = d`.** -/
lemma s179b_first_card {d : ℕ} {D : Finset (Fin n)} (h : d ≤ D.card) :
    (s179first d D).card = d := by
  classical
  set f : Fin n → ℕ := fun v => (D.filter (· < v)).card with hf
  have hmono : ∀ v ∈ D, ∀ w ∈ D, v < w → f v < f w := by
    intro v hv w hw hvw
    apply card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans hvw⟩
    · have h1 : v ∈ D.filter (· < w) := mem_filter.2 ⟨hv, hvw⟩
      have h2 := hsub h1
      simp at h2
  have hinj : Set.InjOn f D := by
    intro v hv w hw he
    rcases lt_trichotomy v w with h | h | h
    · exact absurd he (hmono v hv w hw h).ne
    · exact h
    · exact absurd he.symm (hmono w hw v hv h).ne
  have hlt : ∀ v ∈ D, f v < D.card := fun v hv => card_lt_card
    ⟨filter_subset _ _, fun hs => by have h2 := hs hv; simp at h2⟩
  have himg : D.image f = range D.card := by
    apply eq_of_subset_of_card_le
    · intro i hi; obtain ⟨v, hv, rfl⟩ := mem_image.1 hi; exact mem_range.2 (hlt v hv)
    · rw [card_range, card_image_of_injOn hinj]
  have e1 : s179first d D = D.filter (fun v => f v < d) := rfl
  have e2 : (D.filter fun v => f v < d).image f = (range D.card).filter (· < d) := by
    rw [← himg, filter_image]
  have e3 : (range D.card).filter (· < d) = range d := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [e1, ← card_image_of_injOn (hinj.mono (filter_subset _ _)), e2, e3, card_range]

lemma s179b_second_card {d : ℕ} {D : Finset (Fin n)} (h : D.card = 2 * d) :
    (D \ s179first d D).card = d := by
  rw [card_sdiff_of_subset (s179first_sub d D), s179b_first_card (by omega), h]; omega

/-! ## The specification -/

/-- The sizes `(k, c, b, w, 2d)` of `(S, C, B, P_w, D)`. -/
def s179bsz (k c b w d : ℕ) : Fin 5 → ℕ := ![k, c, b, w, 2 * d]

/-- The forbidden arrows `S×S ∪ C×S ∪ (B ∪ P_w)×C ∪ B×D`. -/
def s179bA (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ (ω 2 ∪ ω 3) ×ˢ ω 1 ∪ ω 2 ×ˢ ω 4

/-- The seven requirements (g1)–(g5). -/
def s179breq (d : ℕ) (ω : Fin 5 → Finset (Fin n)) : Fin 7 → Req n :=
  ![⟨true, ω 0, ω 0 ∪ ω 1⟩, ⟨true, ω 1, ω 2 ∪ ω 3⟩, ⟨true, ω 2, ∅⟩, ⟨true, ω 3, ∅⟩,
    ⟨false, ω 2, ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 ∪ ω 4⟩, ⟨true, s179first d (ω 4), ω 2⟩,
    ⟨true, ω 4 \ s179first d (ω 4), ω 2⟩]

/-- The specification of `G_ω`. -/
def s179bSpec (d : ℕ) (ω : Fin 5 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s179bA ω
  R := 7
  req := s179breq d ω

/-- The class containing the set of requirement `r`: `S, C, B, P_w, B, D, D`. -/
def s179bCls : Fin 7 → Fin 5 := ![0, 1, 2, 3, 2, 4, 4]

/-- The size of the set of requirement `r`: `k, c, b, w, b, d, d`. -/
def s179bXs (k c b w d : ℕ) : Fin 7 → ℕ := ![k, c, b, w, b, d, d]

lemma s179b_X_sub (d : ℕ) (ω : Fin 5 → Finset (Fin n)) (r : Fin 7) :
    (s179breq d ω r).X ⊆ ω (s179bCls r) := by
  fin_cases r <;> simp [s179breq, s179bCls, s179first_sub, sdiff_subset]

lemma s179b_valid (d : ℕ) (ω : Fin 5 → Finset (Fin n)) : (s179bSpec d ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    have h := s062_sub_U ω
    intro i hi
    simp only [s179bSpec, s179bA, mem_union, mem_product] at hi ⊢
    rcases hi with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a | a, b⟩) | ⟨a, b⟩ <;> exact ⟨h _ a, h _ b⟩
  X_sub r := (s179b_X_sub d ω r).trans (s062_sub_U ω _)
  disj := disjoint_empty_left _

/-- The good event. -/
def s179bG (d : ℕ) (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s179bSpec d ω).Holds x

/-- `W`: the number of configurations of the given sizes whose specification holds. -/
noncomputable def s179bW (k c b w d : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s179bsz k c b w d)) (fun _ => 1) (s179bG d) x

section basic

variable {k c b w d : ℕ} {ω : Fin 5 → Finset (Fin n)}

lemma s179b_dj (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {a a' : Fin 5} (h : a ≠ a')
    {u : Fin n} (hu : u ∈ ω a) : u ∉ ω a' :=
  Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a a' h) hu

lemma s179b_card (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (a : Fin 5) :
    (ω a).card = s179bsz k c b w d a := (s062_mem_cfg.1 hω).1 a

lemma s179b_card0 (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 0).card = k := s179b_card hω 0
lemma s179b_card1 (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 1).card = c := s179b_card hω 1
lemma s179b_card2 (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 2).card = b := s179b_card hω 2
lemma s179b_card3 (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 3).card = w := s179b_card hω 3
lemma s179b_card4 (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 4).card = 2 * d :=
  s179b_card hω 4

lemma s179b_cardZ (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) : (ω 2 ∪ ω 3).card = b + w := by
  rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), s179b_card2 hω,
    s179b_card3 hω]

/-- `|X_r| = Xs r`. -/
lemma s179b_card_X (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (r : Fin 7) :
    (s179breq d ω r).X.card = s179bXs k c b w d r := by
  have h4 := s179b_card4 hω
  fin_cases r
  · exact s179b_card0 hω
  · exact s179b_card1 hω
  · exact s179b_card2 hω
  · exact s179b_card3 hω
  · exact s179b_card2 hω
  · exact s179b_first_card (by rw [h4]; omega)
  · exact s179b_second_card h4

lemma s179b_sum_sz : ∑ a, s179bsz k c b w d a = k + c + b + w + 2 * d := by
  simp only [Fin.sum_univ_five, s179bsz]; simp

lemma s179b_sum_sz_real : ∑ a, (s179bsz k c b w d a : ℝ) = (k + c + b + w + 2 * d : ℕ) := by
  rw [← s179b_sum_sz]; push_cast; rfl

lemma s179b_card_U (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) :
    (s062U ω).card = k + c + b + w + 2 * d := by
  rw [s062_card_U hω, s179b_sum_sz]

/-- Membership in the forbidden arrows. -/
lemma s179b_mem_A {u v : Fin n} :
    (u, v) ∈ s179bA ω ↔ (u ∈ ω 0 ∧ v ∈ ω 0) ∨ (u ∈ ω 1 ∧ v ∈ ω 0) ∨
      ((u ∈ ω 2 ∨ u ∈ ω 3) ∧ v ∈ ω 1) ∨ (u ∈ ω 2 ∧ v ∈ ω 4) := by
  simp only [s179bA, mem_union, mem_product]
  tauto

/-- **`|A| = k² + ck + (b + w)c + 2bd`.** -/
lemma s179b_card_A (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) :
    (s179bA ω).card = k * k + c * k + (b + w) * c + b * (2 * d) := by
  have hd := (s062_mem_cfg.1 hω).2
  unfold s179bA
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_product, s179b_cardZ hω, s179b_card0 hω, s179b_card1 hω, s179b_card2 hω,
      s179b_card4 hω]
  · rw [disjoint_product]; exact Or.inl (hd 0 1 (by decide))
  · rw [disjoint_union_left, disjoint_product, disjoint_product]
    exact ⟨Or.inr (hd 0 1 (by decide)), Or.inr (hd 0 1 (by decide))⟩
  · rw [disjoint_union_left, disjoint_union_left, disjoint_product, disjoint_product,
      disjoint_product]
    exact ⟨⟨Or.inr (hd 0 4 (by decide)), Or.inr (hd 0 4 (by decide))⟩,
      Or.inr (hd 1 4 (by decide))⟩

/-- **The requirements never use a forbidden arrow** (where they apply). -/
lemma s179b_H_A (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (v : Fin n) (r : Fin 7)
    (hr : v ∉ (s179breq d ω r).O) : Disjoint ((s179breq d ω r).H v) (s179bA ω) := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s179b_dj hω h hu
  rw [Finset.disjoint_left]
  rintro ⟨u, x⟩ hH hA
  rw [s179b_mem_A] at hA
  have hL1 : ∀ {y}, y ∈ s179first d (ω 4) → y ∈ ω 4 := fun h => s179first_sub d _ h
  fin_cases r <;> simp [s179breq, Req.H] at hH hr
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact hr.1 a1
    · exact hr.2 a1
    · exact dj (by decide) hx a2
    · exact dj (by decide) hx a2
    · exact dj (by decide) hx a2
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact dj (by decide) hx a2
    · exact dj (by decide) hx a2
    · exact hr.1 a1
    · exact hr.2 a1
    · exact dj (by decide) hx a2
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩ <;>
      exact dj (by decide) hx a2
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩ <;>
      exact dj (by decide) hx a2
  · obtain ⟨hu, hvu⟩ := hH; subst hvu
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact dj (by decide) hu a1
    · exact dj (by decide) hu a1
    · exact hr.2.1 a2
    · exact dj (by decide) hu a1
    · exact hr.2.2.2.2 a2
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    have hx4 := hL1 hx
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact hr a1
  · obtain ⟨hx, hvu⟩ := hH; subst hvu
    have hx4 := hx.1
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact dj (by decide) hx4 a2
    · exact hr a1

end basic

/-! ## The good event gives `Good179` -/

lemma s179b_req {d : ℕ} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s179bG d ω x) (r : Fin 7) (v : Fin n) (hv : v ∉ (s179breq d ω r).O) :
    ∃ i ∈ (s179breq d ω r).H v, x i = true :=
  h.2 v r (mem_filter.2 ⟨mem_univ _, hv⟩)

lemma s179b_neg {d : ℕ} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s179bG d ω x) {u v : Fin n} (hi : (u, v) ∈ s179bA ω) : x (u, v) = false :=
  h.1.2 _ hi

/-- **A good configuration satisfies "`S` independent" and (g1)–(g5)** (`Good179`). -/
theorem s179b_good {d : ℕ} {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s179bG d ω x) : Good179 d (ω 0) (ω 1) (ω 2) (ω 3) (ω 4) x := by
  refine ⟨fun u hu v hv => s179b_neg h (by simp [s179bA, hu, hv]),
    fun u hu v hv => s179b_neg h (by simp [s179bA, hu, hv]),
    fun u hS hC => s186_out rfl (s179b_req h 0 u (by simp [s179breq, hS, hC])),
    fun u hu v hv => s179b_neg h (by
      simp only [s179bA, mem_union, mem_product] at hu ⊢; tauto),
    fun u hu => s186_out rfl (s179b_req h 1 u (by simpa [s179breq] using hu)),
    fun u => s186_out rfl (s179b_req h 2 u (by simp [s179breq])),
    fun u => s186_out rfl (s179b_req h 3 u (by simp [s179breq])),
    fun u hu v hv => s179b_neg h (by simp [s179bA, hu, hv]),
    fun v hv => s186_in rfl (s179b_req h 4 v (by simpa [s179breq] using hv)),
    fun u hu => s186_out rfl (s179b_req h 5 u (by simp [s179breq, hu])),
    fun u hu => s186_out rfl (s179b_req h 6 u (by simp [s179breq, hu]))⟩

/-! ## What a seed determines: the multiplicity bound (1) -/

/-- `Z(C)`: the points without an arrow into `C`. -/
def s179bZset (C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ C, x (u, v) = false

/-- `D(S, C, Z, B)`: the points outside `S ∪ C ∪ Z` without an arrow from `B`. -/
def s179bDset (S C Z B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ u ∉ Z ∧ ∀ v ∈ B, x (v, u) = false

/-- **What a seed determines** (the book's paragraph before (1)). -/
theorem s179b_determined {s : Fin 5 → ℕ} {d : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (h : s179bG d ω x) :
    ω 1 = s186Cset (ω 0) x ∧ ω 2 ∪ ω 3 = s179bZset (ω 1) x ∧
      ω 4 = s179bDset (ω 0) (ω 1) (ω 2 ∪ ω 3) (ω 2) x := by
  have hd := (s062_mem_cfg.1 hω).2
  have dj : ∀ a b : Fin 5, a ≠ b → ∀ u, u ∈ ω a → u ∉ ω b :=
    fun a b hab u hu hu' => Finset.disjoint_left.1 (hd a b hab) hu hu'
  obtain ⟨-, hCS, hS1, hZC, hC1, -, -, hBD, hB1, -, -⟩ := s179b_good h
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [s186Cset, mem_filter, mem_univ, true_and]
    constructor
    · intro hu; exact ⟨dj 1 0 (by decide) u hu, fun v hv => hCS u hu v hv⟩
    · rintro ⟨hS, hno⟩
      by_contra hC
      obtain ⟨v, hv, hx⟩ := hS1 u hS hC
      rw [hno v hv] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s179bZset, mem_filter, mem_univ, true_and]
    constructor
    · intro hu v hv; exact hZC u hu v hv
    · intro hno
      by_contra hZ
      obtain ⟨v, hv, hx⟩ := hC1 u hZ
      rw [hno v hv] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s179bDset, mem_filter, mem_univ, true_and, mem_union, not_or]
    constructor
    · intro hu
      exact ⟨dj 4 0 (by decide) u hu, dj 4 1 (by decide) u hu,
        ⟨dj 4 2 (by decide) u hu, dj 4 3 (by decide) u hu⟩, fun v hv => hBD v hv u hu⟩
    · rintro ⟨hS, hC, ⟨hB, hP⟩, hno⟩
      by_contra hD
      obtain ⟨v, hv, hx⟩ := hB1 u (by simp only [mem_union, not_or]; exact ⟨⟨⟨⟨hS, hC⟩, hB⟩,
        hP⟩, hD⟩)
      rw [hno v hv] at hx; exact Bool.noConfusion hx

/-- Two good configurations with the same `S` and `B` are equal. -/
theorem s179b_unique {s : Fin 5 → ℕ} {d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {x : Fin n × Fin n → Bool}
    (h : s179bG d ω x) (h' : s179bG d ω' x) (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2) : ω = ω' := by
  obtain ⟨c1, z1, d1⟩ := s179b_determined hω h
  obtain ⟨c1', z1', d1'⟩ := s179b_determined hω' h'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  have eZ : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3 := by rw [z1, z1', e1]
  have e3 : ω 3 = ω' 3 := by
    have hd := (s062_mem_cfg.1 hω).2 2 3 (by decide)
    have hd' := (s062_mem_cfg.1 hω').2 2 3 (by decide)
    rw [← union_sdiff_cancel_left hd, ← union_sdiff_cancel_left hd', eZ, h2]
  have e4 : ω 4 = ω' 4 := by rw [d1, d1', h0, e1, eZ, h2]
  funext a
  fin_cases a
  · exact h0
  · exact e1
  · exact h2
  · exact e3
  · exact e4

/-- **The multiplicity bound (1)**: at most `C(b + w, b)` good configurations have first set
`S`. -/
theorem s179b_mult {k c b w d : ℕ} (S : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (T : Finset (Fin 5 → Finset (Fin n))) (hT : T ⊆ s062Cfg n (s179bsz k c b w d))
    (hTS : ∀ ω ∈ T, ω 0 = S ∧ s179bG d ω x) : T.card ≤ (b + w).choose b := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hZ : (s179bZset (s186Cset S x) x).card = b + w := by
    obtain ⟨c1, z1, -⟩ := s179b_determined (hT hω₀) (hTS ω₀ hω₀).2
    rw [← (hTS ω₀ hω₀).1, ← c1, ← z1, s179b_cardZ (hT hω₀)]
  calc T.card ≤ (powersetCard b (s179bZset (s186Cset S x) x)).card := by
        refine card_le_card_of_injOn (fun ω => ω 2) (fun ω hω => ?_) fun ω hω ω' hω' he => ?_
        · obtain ⟨c1, z1, -⟩ := s179b_determined (hT hω) (hTS ω hω).2
          rw [mem_coe, mem_powersetCard, ← (hTS ω hω).1, ← c1, ← z1]
          exact ⟨subset_union_left, s179b_card2 (hT hω)⟩
        · exact s179b_unique (hT hω) (hT hω') (hTS ω hω).2 (hTS ω' hω').2
            ((hTS ω hω).1.trans (hTS ω' hω').1.symm) he
    _ = (b + w).choose b := by rw [card_powersetCard, hZ]

/-! ## The outside points -/

/-- `e₀ = (1-q^k)(1-q^c)(1-q^b)(1-q^w)(1-q^b)(1-q^d)(1-q^d)`, `q = 1/2`. -/
noncomputable def s179bE (k c b w d : ℕ) : ℝ :=
  (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2) ^ c) * (1 - (1 - 1 / 2) ^ b) *
    (1 - (1 - 1 / 2) ^ w) * (1 - (1 - 1 / 2) ^ b) * (1 - (1 - 1 / 2) ^ d) *
    (1 - (1 - 1 / 2) ^ d)

lemma s179b_E_bounds (k c b w d : ℕ) : 0 ≤ s179bE k c b w d ∧ s179bE k c b w d ≤ 1 := by
  unfold s179bE
  have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j ∧ 1 - (1 - 1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (1 - 1 / 2 : ℝ) ^ j := by positivity
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := h0 k; obtain ⟨b1, b2⟩ := h0 c; obtain ⟨c1, c2⟩ := h0 b
  obtain ⟨d1, d2⟩ := h0 w; obtain ⟨e1, e2⟩ := h0 d
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (1 : ℝ) * 1 * 1 * 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

lemma s179b_e0_nonneg {k c b w d : ℕ} : 0 ≤ s179bE k c b w d := (s179b_E_bounds k c b w d).1
lemma s179b_e0_le_one {k c b w d : ℕ} : s179bE k c b w d ≤ 1 := (s179b_E_bounds k c b w d).2

/-- At an outside point every requirement is active. -/
lemma s179b_act_out {d : ℕ} {ω : Fin 5 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s179bSpec d ω).act v = univ := by
  have hvU : ∀ a, v ∉ ω a := fun a h => hv (s062_sub_U ω a h)
  ext r
  simp only [Spec.act, mem_filter, mem_univ, true_and, iff_true]
  fin_cases r <;> simp [s179bSpec, s179breq, hvU]

/-- At an outside point the seven requirements are on disjoint arrows: `Pr(E_v) = e₀`. -/
theorem s179b_pr_E {k c b w d : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {v : Fin n} (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s179bSpec d ω).E v) = s179bE k c b w d := by
  have hd := (s062_mem_cfg.1 hω).2
  have hvU : ∀ a, v ∉ ω a := fun a h => hv (s062_sub_U ω a h)
  have hL := s179first_sub d (ω 4)
  rw [gsm_pr_E_eq, s179b_act_out hv]
  · show ∏ r : Fin 7, (1 - (1 - 1 / 2 : ℝ) ^ (s179breq d ω r).X.card) = _
    simp only [s179b_card_X hω, Fin.prod_univ_seven, s179bXs, s179bE]
    simp
  · intro r _ r' _ hrr'
    have hX : v ∉ (s179breq d ω r).X := fun h => hvU _ (s179b_X_sub d ω r h)
    refine gsm_H_disj _ _ hX fun ho => ?_
    have dL : Disjoint (s179first d (ω 4)) (ω 4 \ s179first d (ω 4)) := disjoint_sdiff
    have d4 : ∀ a, a ≠ 4 → Disjoint (ω a) (s179first d (ω 4)) := fun a ha =>
      (hd a 4 ha).mono_right hL
    have d4' : ∀ a, a ≠ 4 → Disjoint (ω a) (ω 4 \ s179first d (ω 4)) := fun a ha =>
      (hd a 4 ha).mono_right sdiff_subset
    fin_cases r <;> fin_cases r' <;> simp [s179bSpec, s179breq] at ho hrr' ⊢ <;>
      first
      | exact hd _ _ (by decide)
      | exact d4 _ (by decide)
      | exact d4' _ (by decide)
      | exact (d4 _ (by decide)).symm
      | exact (d4' _ (by decide)).symm
      | exact dL
      | exact dL.symm

/-! ## One configuration -/

section one

variable {k c b w d : ℕ} {ω : Fin 5 → Finset (Fin n)}

/-- **Upper bound for one configuration**: `Pr(G_ω) ≤ q^α e₀^{n-t}`. -/
theorem s179b_pr_le (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) :
    pr (1 / 2) (s179bG d ω) ≤
      (1 - 1 / 2 : ℝ) ^ (k * k + c * k + (b + w) * c + b * (2 * d)) *
        s179bE k c b w d ^ (n - (k + c + b + w + 2 * d)) := by
  have h1 : pr (1 / 2) (s179bG d ω) ≤ pr (1 / 2) (s179bSpec d ω).Core :=
    pr_mono (by norm_num) (by norm_num) fun x hx => Spec.holds_core hx
  refine h1.trans (le_of_eq ?_)
  rw [gsm_pr_core _ (s179b_valid d ω), show (s179bSpec d ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv => s179b_pr_E hω (mem_sdiff.1 hv).2, Finset.prod_const]
  simp only [s179bSpec, card_empty, pow_zero, one_mul]
  rw [s179b_card_A hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin, s179b_card_U hω]

/-- **Lower bound for one configuration**: `q^α e₀^{n-t} (1 - 7 t ε) ≤ Pr(G_ω)`. -/
theorem s179b_pr_ge (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) :
    (1 - 1 / 2 : ℝ) ^ (k * k + c * k + (b + w) * c + b * (2 * d)) *
        s179bE k c b w d ^ (n - (k + c + b + w + 2 * d)) *
      (1 - 7 * (k + c + b + w + 2 * d : ℕ) * ε) ≤ pr (1 / 2) (s179bG d ω) := by
  have h := gsm_pr_holds_ge (p := 1 / 2) (by norm_num) (by norm_num) (s179bSpec d ω)
    (s179b_valid d ω)
  rw [gsm_pr_core _ (s179b_valid d ω)] at h
  simp only [show (s179bSpec d ω).U = s062U ω from rfl] at h
  rw [Finset.prod_congr rfl fun v hv => s179b_pr_E hω
    (mem_sdiff.1 hv).2, Finset.prod_const] at h
  refine le_trans ?_ h
  simp only [s179bSpec, card_empty, pow_zero, one_mul, empty_union]
  rw [s179b_card_A hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin, s179b_card_U hω]
  have he := s179b_e0_nonneg (k := k) (c := c) (b := b) (w := w) (d := d)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hε0 : 0 ≤ ε := le_trans (by positivity) (hε 0)
  have hsum : ∑ v ∈ s062U ω, ∑ r ∈ (s179bSpec d ω).act v,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v \ s179bA ω).card ≤ ∑ v ∈ s062U ω, 7 * ε := by
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ r ∈ (s179bSpec d ω).act v, (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v \ s179bA ω).card
        ≤ ∑ r ∈ (s179bSpec d ω).act v, ε := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : v ∉ (s179breq d ω (r : Fin 7)).O := (mem_filter.1 hr).2
          have hc : (s179breq d ω (r : Fin 7)).X.card = s179bXs k c b w d r := s179b_card_X hω r
          rw [sdiff_eq_self_of_disjoint (s179b_H_A hω v r hr'), Req.card_H]
          exact (congrArg (fun j => (1 - 1 / 2 : ℝ) ^ j) hc).trans_le (hε r)
      _ = ((s179bSpec d ω).act v).card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 7 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0
          have : ((s179bSpec d ω).act v).card ≤ 7 := by
            have := Finset.card_le_univ ((s179bSpec d ω).act v)
            exact this.trans (le_of_eq (Fintype.card_fin 7))
          exact_mod_cast this
  rw [Finset.sum_const, nsmul_eq_mul, s179b_card_U hω] at hsum
  have hs : (1 : ℝ) - 7 * ((k + c + b + w + 2 * d : ℕ) : ℝ) * ε ≤
      1 - ∑ v ∈ s062U ω, ∑ r ∈ (s179bSpec d ω).act v,
        (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v \ s179bA ω).card := by
    push_cast at hsum ⊢; linarith
  exact hs

end one

/-! ## Two configurations -/

/-- The pair bound of the framework for two configurations. -/
noncomputable def s179bPB (k c b w d : ℕ) (ω ω' : Fin 5 → Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s179bA ω ∪ s179bA ω').card *
    ∏ v ∈ univ \ (s062U ω ∪ s062U ω'), (s179bE k c b w d ^ 2 +
      ∑ r : Fin 7, ∑ r' : Fin 7,
        (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card)

/-- The close bound: one configuration and an independent set `S'`. -/
noncomputable def s179bCB (k c b w d : ℕ) (ω : Fin 5 → Finset (Fin n))
    (S' : Finset (Fin n)) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (s179bA ω ∪ S' ×ˢ S').card *
    s179bE k c b w d ^ (univ \ (s062U ω ∪ S')).card

lemma s179b_pair_le {k c b w d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) :
    pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) ≤ s179bPB k c b w d ω ω' := by
  refine (gsm_pr_pair_le (by norm_num) (by norm_num) _ _ (s179b_valid d ω)
    (s179b_valid d ω')).trans (le_of_eq ?_)
  rw [gsm_pr_pre_pair _ _ (by simp [s179bSpec])]
  unfold s179bPB
  simp only [s179bSpec, union_empty, card_empty, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hvU' : v ∉ s062U ω' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
  have e1 := s179b_pr_E (d := d) hω hvU
  have e2 := s179b_pr_E (d := d) hω' hvU'
  have a1 := s179b_act_out (d := d) hvU
  have a2 := s179b_act_out (d := d) hvU'
  simp only [s179bSpec] at e1 e2 a1 a2
  rw [e1, e2, sq, a1, a2]
  rfl

lemma s179b_close_le {k c b w d : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (S' : Finset (Fin n)) :
    pr (1 / 2) (fun x => s179bG d ω x ∧ Ind S' x) ≤ s179bCB k c b w d ω S' := by
  let σ' : Spec n := ⟨S', ∅, S' ×ˢ S', 0, Fin.elim0⟩
  have hv' : σ'.Valid := ⟨empty_subset _, subset_rfl, fun r => r.elim0, disjoint_empty_left _⟩
  have h1 := gsm_pr_holds_pre_le (p := 1 / 2) (by norm_num) (by norm_num) (s179bSpec d ω) σ'
    (s179b_valid d ω) hv'
  rw [gsm_pr_pre_pair _ _ (by simp [σ', s179bSpec])] at h1
  simp only [show (s179bSpec d ω).U = s062U ω from rfl] at h1
  refine (pr_mono (by norm_num) (by norm_num) fun x ⟨h, h'⟩ => ⟨h, fun i hi =>
    absurd hi (notMem_empty i), h'⟩).trans (h1.trans (le_of_eq ?_))
  rw [Finset.prod_congr rfl fun v hv => s179b_pr_E hω
    (fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)), Finset.prod_const]
  simp [σ', s179bSpec, s179bCB]

end Modal.GenSM
