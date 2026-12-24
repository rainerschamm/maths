import Maths.Random.S079Main

/-!
# S131, part 1: the configurations of Theorem 131 and their second-moment pieces

At `p = 1/2`. A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
of sizes `![k, c, b, y]`: `ω 0 = Q`, `ω 1 = R`, `ω 2 = T`, `ω 3 = V` (the clusters of `q'`, `r`,
`t`, `v`), Theorem 79's indexing (`S079Defs.lean`). `a = true` is type A (`v ↛ t`), `a = false`
type B (`t ↛ v`); `l = true` means that `v` has a loop.

* Forbidden arrows `s131A a l ω = s079A a ω ∪ (V × V if l = false)`: the book's (f) of case (ii)
  (and of case (i) when `l = true`, with `V` in the configuration).
* Requirements of the points (`s131rq`, slots `hit Q`, `hit R`, `hit T`, `receive from T`):
  (d2) a point outside `R ∪ T` hits `Q`; (d1) a point outside `Q` hits `R`; (d3) (A: a point
  outside `V`; B: every point) hits `T`; (d5) a point outside the configuration receives an arrow
  from `T`. There is no requirement into `V` (the book removes (d4)). `s131G` is `G_ω`.
* Stage 1 of step 3 (`s131S1`): every point of `Q ∪ R`, of `T` in type A and of `V` if `v` has a
  loop sends an arrow into `V`. `s131Good = G_ω ∧ stage 1`; the two read disjoint sets of arrows,
  so `Pr(Good) ≥ Pr(G_ω) (1 - 2^{-y})^t` (`s131_pr_ge`).
* `R` determines the configuration (`s131_det`): `Q = Z(R)`, `T = Z(Q) \ R`, and `V = Z(T)`
  (type A) or the points outside `Q ∪ R ∪ T` receiving no arrow from `T` (type B).
* `s131_close_pr`: the near (or swapped) pairs, by uniqueness and the device of Theorem 79.
* `s131_far_Lam`: `|A ∩ A'| ≤ Λ_80 + 2y|U ∩ U'|` with Lemma 80, so `32|A ∩ A'| ≤ 31M|U ∩ U'|`
  when `400 y ≤ M`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- The requirements: hit `Q`, hit `R`, hit `T`, receive from `T`. -/
def s131rq : Fin 4 → Fin 4 × Bool := ![(0, true), (1, true), (2, true), (2, false)]

/-- Which requirements a point has. -/
def s131Req (a : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) : Prop :=
  (r = 0 → u ∉ ω 1 ∧ u ∉ ω 2) ∧ (r = 1 → u ∉ ω 0) ∧ (r = 2 → a = true → u ∉ ω 3) ∧
    (r = 3 → u ∉ s062U ω)

instance (a : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 4) :
    Decidable (s131Req a ω u r) := by unfold s131Req; infer_instance

/-- The requirement slots. -/
def s131J (a : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 4) :=
  univ.filter fun ur => s131Req a ω ur.1 ur.2

/-- The forbidden arrows. -/
def s131A (a l : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  s079A a ω ∪ (if l then ∅ else ω 3 ×ˢ ω 3)

/-- The book's event `G_ω`. -/
def s131G (a l : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s131A a l ω, x i = false) ∧
    ∀ ur ∈ s131J a ω, ∃ i ∈ s062H s131rq ω ur.1 ur.2, x i = true

/-- The points that must send an arrow into `V` (stage 1). -/
def s131src (a l : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) :=
  ω 0 ∪ ω 1 ∪ (if a then ω 2 else ∅) ∪ (if l then ω 3 else ∅)

/-- Stage 1. -/
def s131S1 (a l : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ s131src a l ω, ∃ v ∈ ω 3, x (u, v) = true

/-- The event counted by `W`. -/
def s131Good (a l : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s131G a l ω x ∧ s131S1 a l ω x

/-- The data with `G_ω` alone. -/
def s131DG (a l : Bool) (n k c b y : ℕ) : S062Data n 4 4 where
  s := ![k, c, b, y]
  a0 := 1
  rq := s131rq
  A := s131A a l
  Good := s131G a l

/-- The data: sizes `(|Q|, |R|, |T|, |V|) = (k, c, b, y)`, the event `s131Good`. -/
def s131D (a l : Bool) (n k c b y : ℕ) : S062Data n 4 4 where
  s := ![k, c, b, y]
  a0 := 1
  rq := s131rq
  A := s131A a l
  Good := s131Good a l

/-- The number of forbidden arrows. -/
def s131α (l : Bool) (k c b y : ℕ) : ℕ := 2 * c * k + b * k + b * y + (if l then 0 else y * y)

lemma s131_rq_inj : Function.Injective s131rq := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [s131rq] at h)

lemma s131_mem_J {a : Bool} {ω : Fin 4 → Finset (Fin n)} {ur : Fin n × Fin 4} :
    ur ∈ s131J a ω ↔ s131Req a ω ur.1 ur.2 := by
  unfold s131J; exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
    ⟨mem_univ _, h⟩⟩

lemma s131_mem_A {a l : Bool} {ω : Fin 4 → Finset (Fin n)} {u v : Fin n} :
    (u, v) ∈ s131A a l ω ↔ (u, v) ∈ s079A a ω ∨ (l = false ∧ u ∈ ω 3 ∧ v ∈ ω 3) := by
  cases l <;> simp [s131A, mem_product]

lemma s131_A_sub (a l : Bool) (ω : Fin 4 → Finset (Fin n)) :
    s131A a l ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  rcases s131_mem_A.1 h with h | ⟨-, h1, h2⟩
  · exact s079_A_sub a ω h
  · exact mem_product.2 ⟨s062_mem_U.2 ⟨3, h1⟩, s062_mem_U.2 ⟨3, h2⟩⟩

lemma s131_A79_sub (a l : Bool) (ω : Fin 4 → Finset (Fin n)) : s079A a ω ⊆ s131A a l ω :=
  subset_union_left

/-- `|A| = 2ck + bk + by (+ y² without the loop)`. -/
theorem s131_card_A (a l : Bool) {k c b y : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, b, y]) : (s131A a l ω).card = s131α l k c b y := by
  obtain ⟨-, -, -, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3
  have h79 := s079_card_A a hω
  cases l
  · have hd : Disjoint (s079A a ω) (ω 3 ×ˢ ω 3) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      obtain ⟨hu, hv⟩ := mem_product.1 h2
      rcases s079_mem_A.1 h1 with ⟨x1, -⟩ | ⟨x1, -⟩ | ⟨x1, -⟩ | ⟨-, -, x2⟩ | ⟨-, x1, -⟩
      · exact d13 u x1 hu
      · exact d03 u x1 hu
      · exact d23 u x1 hu
      · exact d23 v x2 hv
      · exact d23 u x1 hu
    simp only [s131A, Bool.false_eq_true, ite_false]
    rw [card_union_of_disjoint hd, h79, card_product, c3]
    simp [s131α]
  · simp [s131A, h79, s131α]

/-! ## The hits -/

section Hits

variable {a l : Bool} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s131_forb (hG : s131G a l ω x) {u v : Fin n} (h : (u, v) ∈ s131A a l ω) :
    x (u, v) = false := hG.1 _ h

lemma s131_forb79 (hG : s131G a l ω x) {u v : Fin n} (h : (u, v) ∈ s079A a ω) :
    x (u, v) = false := hG.1 _ (s131_A79_sub a l ω h)

lemma s131_row (hG : s131G a l ω x) {u : Fin n} {r : Fin 4} (hr : s131Req a ω u r)
    (hb : (s131rq r).2 = true) : ∃ v ∈ ω (s131rq r).1, x (u, v) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, r) (s131_mem_J.2 hr)
  simp only [s062H, hb, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi1
  exact ⟨i2, hi2, hx⟩

lemma s131_hit0 (hG : s131G a l ω x) {u : Fin n} (h1 : u ∉ ω 1) (h2 : u ∉ ω 2) :
    ∃ v ∈ ω 0, x (u, v) = true :=
  s131_row (r := 0) hG (by simp [s131Req, h1, h2]) rfl

lemma s131_hit1 (hG : s131G a l ω x) {u : Fin n} (h0 : u ∉ ω 0) :
    ∃ v ∈ ω 1, x (u, v) = true :=
  s131_row (r := 1) hG (by simp [s131Req, h0]) rfl

lemma s131_hit2 (hG : s131G a l ω x) {u : Fin n} (h3 : a = true → u ∉ ω 3) :
    ∃ v ∈ ω 2, x (u, v) = true :=
  s131_row (r := 2) hG (by simp only [s131Req]; tauto) rfl

lemma s131_recv (hG : s131G a l ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    ∃ w ∈ ω 2, x (w, u) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, 3) (s131_mem_J.2 (by simp [s131Req, hu]))
  simp only [s062H, s131rq, Fin.isValue, Matrix.cons_val, Bool.false_eq_true, ite_false,
    mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi2
  exact ⟨i1, hi1, hx⟩

/-- A good configuration: the outside requirements. -/
lemma s131_good_E (hG : s131G a l ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s131rq ω u x := by
  intro r
  exact hG.2 (u, r) (by
    rw [s131_mem_J]; simp only [s131Req]
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0, fun _ _ => this 3, fun _ => hu⟩)

end Hits

/-! ## `R` determines the configuration -/

section Det

variable {a l : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s131_Z0 (hG : s131G a l ω x) (u : Fin n) :
    u ∈ ω 0 ↔ ∀ v ∈ ω 1, x (u, v) = false := by
  constructor
  · intro hu v hv; exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))
  · intro h
    by_contra hu
    obtain ⟨v, hv, hx⟩ := s131_hit1 hG hu
    rw [h v hv] at hx; exact Bool.false_ne_true hx

lemma s131_Z12 (hG : s131G a l ω x) (u : Fin n) :
    (u ∈ ω 1 ∨ u ∈ ω 2) ↔ ∀ v ∈ ω 0, x (u, v) = false := by
  constructor
  · rintro (hu | hu) v hv
    · exact s131_forb79 hG (s079_mem_A.2 (Or.inl ⟨hu, hv⟩))
    · exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
  · intro h
    by_contra hu
    push Not at hu
    obtain ⟨v, hv, hx⟩ := s131_hit0 hG hu.1 hu.2
    rw [h v hv] at hx; exact Bool.false_ne_true hx

lemma s131_Z3 (hω : ω ∈ s062Cfg n s) (hG : s131G a l ω x) (u : Fin n) :
    u ∈ ω 3 ↔ (a = true ∧ ∀ v ∈ ω 2, x (u, v) = false) ∨
      (a = false ∧ u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧ ∀ w ∈ ω 2, x (w, u) = false) := by
  cases a
  · simp only [Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · intro hu
      refine ⟨s079_d hω (by decide) hu, s079_d hω (by decide) hu, s079_d hω (by decide) hu,
        fun w hw => s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, hw, hu⟩)))))⟩
    · rintro ⟨h0, h1, h2, h⟩
      by_contra h3
      have hU : u ∉ s062U ω := by
        rw [s062_mem_U]; rintro ⟨i, hi⟩
        fin_cases i
        exacts [h0 hi, h1 hi, h2 hi, h3 hi]
      obtain ⟨w, hw, hx⟩ := s131_recv hG hU
      rw [h w hw] at hx; exact Bool.false_ne_true hx
  · simp only [true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · intro hu v hv
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, hv⟩)))))
    · intro h
      by_contra hu
      obtain ⟨v, hv, hx⟩ := s131_hit2 hG (fun _ => hu)
      rw [h v hv] at hx; exact Bool.false_ne_true hx

/-- **`R` determines the configuration.** -/
theorem s131_det {s' : Fin 4 → ℕ} {ω' : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hω' : ω' ∈ s062Cfg n s') (hG : s131G a l ω x) (hG' : s131G a l ω' x)
    (h1 : ω 1 = ω' 1) : ω = ω' := by
  have h0 : ω 0 = ω' 0 := by
    ext u; rw [s131_Z0 hG, s131_Z0 hG', h1]
  have h2 : ω 2 = ω' 2 := by
    ext u
    have e1 := s131_Z12 hG u
    have e2 := s131_Z12 hG' u
    rw [h0] at e1
    have e3 := e1.trans e2.symm
    by_cases hu : u ∈ ω 1
    · have hu' : u ∈ ω' 1 := h1 ▸ hu
      exact ⟨fun h => absurd h (s079_d hω (by decide) hu),
        fun h => absurd h (s079_d hω' (by decide) hu')⟩
    · have hu' : u ∉ ω' 1 := h1 ▸ hu
      simp only [hu, hu', false_or] at e3
      exact e3
  have h3 : ω 3 = ω' 3 := by
    ext u; rw [s131_Z3 hω hG, s131_Z3 hω' hG', h0, h1, h2]
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

end Det

/-! ## The probability of one configuration -/

section Prob

variable {a l : Bool} {k c b y : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The arrows read by `G_ω`. -/
def s131ZG (a l : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  s131A a l ω ∪ (s131J a ω).biUnion fun ur => s062H s131rq ω ur.1 ur.2

lemma s131_dep_G : DependsOn (s131G a l ω) ↑(s131ZG a l ω) := by
  intro x x' hxy
  unfold s131G
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun ur hur => ?_)
  · rw [hxy i (by simp [s131ZG, hi])]
  · exact exists_congr fun i => and_congr_right fun hi => by
      rw [hxy i (Finset.mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨ur, hur, hi⟩)))]

lemma s131_dep_S1 : DependsOn (s131S1 a l ω) ↑(s131src a l ω ×ˢ ω 3) := by
  intro x x' hxy
  unfold s131S1
  refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
  rw [hxy (u, v) (by simp [hu, hv])]

lemma s131_mem_src {u : Fin n} : u ∈ s131src a l ω ↔
    u ∈ ω 0 ∨ u ∈ ω 1 ∨ (a = true ∧ u ∈ ω 2) ∨ (l = true ∧ u ∈ ω 3) := by
  cases a <;> cases l <;> simp [s131src]

lemma s131_src_sub : s131src a l ω ⊆ s062U ω := by
  intro u hu
  rcases s131_mem_src.1 hu with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> exact s062_mem_U.2 ⟨_, h⟩

/-- `G_ω` and stage 1 read disjoint arrows. -/
lemma s131_ZG_disj (hω : ω ∈ s062Cfg n s) :
    Disjoint (s131ZG a l ω) (s131src a l ω ×ˢ ω 3) := by
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ h1 h2
  obtain ⟨hu, hv⟩ := mem_product.1 h2
  have hs := s131_mem_src.1 hu
  simp only [s131ZG, mem_union, mem_biUnion] at h1
  rcases h1 with h1 | ⟨⟨u', r⟩, hur, h1⟩
  · rcases s131_mem_A.1 h1 with h1 | ⟨hl, x1, -⟩
    · rcases s079_mem_A.1 h1 with ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, -, x2⟩ | ⟨ha, x1, -⟩
      · exact d03 v x2 hv
      · exact d13 v x2 hv
      · exact d03 v x2 hv
      · exact d23 v x2 hv
      · rcases hs with h | h | ⟨ha', -⟩ | ⟨-, h⟩
        · exact d02 u h x1
        · exact d12 u h x1
        · rw [ha] at ha'; exact Bool.false_ne_true ha'
        · exact d23 u x1 h
    · rcases hs with h | h | ⟨-, h⟩ | ⟨hl', -⟩
      · exact d03 u h x1
      · exact d13 u h x1
      · exact d23 u h x1
      · rw [hl] at hl'; exact Bool.false_ne_true hl'
  · rw [s131_mem_J] at hur
    fin_cases r
    · simp only [s062H, s131rq] at h1
      simp at h1; exact d03 v h1.1 hv
    · simp only [s062H, s131rq] at h1
      simp at h1; exact d13 v h1.1 hv
    · simp only [s062H, s131rq] at h1
      simp at h1; exact d23 v h1.1 hv
    · simp only [s062H, s131rq] at h1
      simp at h1
      obtain ⟨-, rfl⟩ := h1
      exact hur.2.2.2 rfl (s062_mem_U.2 ⟨3, hv⟩)

/-- `Pr(stage 1) ≥ (1 - 2^{-y})^{k + c + b + y}`. -/
lemma s131_pr_S1 (hω : ω ∈ s062Cfg n ![k, c, b, y]) :
    (1 - (1 / 2 : ℝ) ^ y) ^ (k + c + b + y) ≤ pr (1 / 2) (s131S1 a l ω) := by
  classical
  obtain ⟨-, -, -, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3
  have hU : (s131src a l ω).card ≤ k + c + b + y := by
    have := card_le_card (s131_src_sub (a := a) (l := l) (ω := ω))
    rw [s062_card_U hω, Fin.sum_univ_four] at this; simpa using this
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (s131src a l ω)
    (fun u x => ∃ v ∈ ω 3, x (u, v) = true) (fun u => ↑({u} ×ˢ ω 3)) ?_ ?_
  · unfold s131S1
    rw [h]
    have hone : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ v ∈ ω 3, x (u, v) = true) =
        1 - (1 / 2 : ℝ) ^ y := by
      intro u
      have := pr_someTrue (p := (1 / 2 : ℝ)) ({u} ×ˢ ω 3)
      rw [card_product, card_singleton, one_mul, c3,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
      rw [← this]
      exact pr_congr fun x => by simp
    rw [Finset.prod_congr rfl fun u _ => hone u, prod_const]
    have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by
      have : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h1 : 1 - (1 / 2 : ℝ) ^ y ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ y := by positivity
      linarith
    exact pow_le_pow_of_le_one h0 h1 hU
  · intro u _ x x' hxy
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (by simp [hv])]
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a', a''⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

/-- **`Pr(Good ω)` from below**: `2^{-|A|} (1 - ε)^{4t} e₀^{n-t} (1 - 2^{-y})^t`. -/
theorem s131_pr_ge (hω : ω ∈ s062Cfg n ![k, c, b, y]) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (s131DG a l n k c b y).s ((s131DG a l n k c b y).rq r).1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ s131α l k c b y * (1 - ε) ^ (4 * (k + c + b + y)) *
      s062e0 (1 - 1 / 2) ![k, c, b, y] s131rq ^ (n - (k + c + b + y)) *
        (1 - (1 / 2 : ℝ) ^ y) ^ (k + c + b + y) ≤ pr (1 / 2) (s131Good a l ω) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  have ht : ∑ i, (s131DG a l n k c b y).s i = k + c + b + y := by
    simp [s131DG, Fin.sum_univ_four]
  have h := s062_pr_good_ge (by norm_num) (by norm_num) (s131DG a l n k c b y) s131_rq_inj hω
    (s131J a ω) ?_ ?_ ?_ (fun x => Iff.rfl) hε hε0 hε1
  · rw [ht, show (s131DG a l n k c b y).A ω = s131A a l ω from rfl, s131_card_A a l hω] at h
    have hind := pr_and (p := (1 / 2 : ℝ)) (s131_dep_G (a := a) (l := l) (ω := ω))
      (s131_dep_S1 (a := a) (l := l) (ω := ω))
      (Finset.disjoint_coe.2 (s131_ZG_disj hω))
    unfold s131Good
    rw [hind]
    have h0 : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ y) ^ (k + c + b + y) := by
      have : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) _
    exact mul_le_mul h (s131_pr_S1 hω) h0 (pr_nonneg (by norm_num) (by norm_num) _)
  · intro u hu r
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    rw [s131_mem_J]; simp only [s131Req]
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0, fun _ _ => this 3, fun _ => hu⟩
  · rintro ⟨u, r⟩ hur hr
    rw [s131_mem_J] at hur; simp only [s131Req] at hur
    fin_cases r <;> simp [s131DG, s131rq] at hr
    exact hur.2.2.2 rfl
  · rintro ⟨u, r⟩ hur
    rw [s131_mem_J] at hur; simp only [s131Req] at hur
    obtain ⟨r0, r1, r2, r3⟩ := hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    have hA := s131_A_sub a l ω h1
    rcases s131_mem_A.1 (show (u', v') ∈ s131A a l ω from h1) with h1' | ⟨-, x1, x2⟩
    · have h1' := s079_mem_A.1 h1'
      fin_cases r
      · have h2' : v' ∈ ω 0 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        obtain ⟨hv, rfl⟩ := h2'
        obtain ⟨n1, n2⟩ := r0 rfl
        rcases h1' with ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, -, x2⟩ | ⟨-, -, x2⟩
        · exact n1 x1
        · exact d01 _ hv x2
        · exact n2 x1
        · exact d02 _ hv x2
        · exact d03 _ hv x2
      · have h2' : v' ∈ ω 1 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        obtain ⟨hv, rfl⟩ := h2'
        have n0 := r1 rfl
        rcases h1' with ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨-, -, x2⟩ | ⟨-, -, x2⟩
        · exact d01 _ x2 hv
        · exact n0 x1
        · exact d01 _ x2 hv
        · exact d12 _ hv x2
        · exact d13 _ hv x2
      · have h2' : v' ∈ ω 2 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        obtain ⟨hv, rfl⟩ := h2'
        rcases h1' with ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨ha, x1, -⟩ | ⟨-, -, x2⟩
        · exact d02 _ x2 hv
        · exact d12 _ x2 hv
        · exact d02 _ x2 hv
        · exact r2 rfl ha x1
        · exact d23 _ hv x2
      · have h2' : u' ∈ ω 2 ∧ u = v' := by simpa [s131DG, s131rq, s062H] using h2
        obtain ⟨-, rfl⟩ := h2'
        exact r3 rfl (mem_product.1 hA).2
    · fin_cases r
      · have h2' : v' ∈ ω 0 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        exact d03 _ h2'.1 x2
      · have h2' : v' ∈ ω 1 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        exact d13 _ h2'.1 x2
      · have h2' : v' ∈ ω 2 ∧ u = u' := by simpa [s131DG, s131rq, s062H] using h2
        exact d23 _ h2'.1 x2
      · have h2' : u' ∈ ω 2 ∧ u = v' := by simpa [s131DG, s131rq, s062H] using h2
        exact d23 _ h2'.1 x1

end Prob

/-! ## The near (or swapped) pairs of one configuration -/

section Close

variable {a l : Bool} {k c b y : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The near (or swapped) pairs**: by uniqueness and the device,
`∑_{ω' near X} Pr(Good ω ∧ Good ω') ≤ 2^{-|A|} e₀^{n - t - (c + k)} ∑_{(R', Q')} 2^{-|K \ A|}`. -/
theorem s131_close_pr (hω : ω ∈ s062Cfg n ![k, c, b, y]) {xi : Fin 4} {M : ℕ}
    (hck : k + c + b + y + (c + k) ≤ n) :
    ∑ ω' ∈ (s062Cfg n ![k, c, b, y]).filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s131Good a l ω x ∧ s131Good a l ω' x) ≤
      (1 / 2 : ℝ) ^ (s131A a l ω).card *
        s062e0 (1 - 1 / 2) ![k, c, b, y] s131rq ^ (n - (k + c + b + y) - (c + k)) *
        ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s131A a l ω).card := by
  classical
  set cfg := s062Cfg n ![k, c, b, y]
  set e0 := s062e0 (1 - 1 / 2) ![k, c, b, y] s131rq with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hmaps : ∀ ω' ∈ cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
      (ω' 1, ω' 0) ∈ s079PX ω xi c k M := by
    intro ω' h
    obtain ⟨hω', hn⟩ := mem_filter.1 h
    obtain ⟨c0, c1, -, -, d01, -⟩ := s062_cfg4 hω'
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨by simpa using c1, by simpa using c0⟩, Finset.disjoint_left.2 fun v h1 h0 =>
      d01 v h0 h1, ?_⟩
    rw [inter_comm] at hn ⊢; exact hn
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun RQ hRQ => ?_
  obtain ⟨R', Q'⟩ := RQ
  simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at hRQ
  obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hdisj, -⟩ := hRQ
  have h1 := s062_sum_uniq (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ((cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card)).filter
      (fun ω' => (ω' 1, ω' 0) = (R', Q')))
    (s131Good a l ω) (fun x => ∀ i ∈ s079K R' Q', x i = false) (fun ω' => s131Good a l ω')
    (fun x ω1 h1 ω2 h2 g1 g2 => by
      obtain ⟨h1, e1⟩ := mem_filter.1 h1
      obtain ⟨h2, e2⟩ := mem_filter.1 h2
      have e : ω1 1 = ω2 1 := by
        have := e1.trans e2.symm; simp only [Prod.mk.injEq] at this; exact this.1
      exact s131_det (mem_filter.1 h1).1 (mem_filter.1 h2).1 g1.1 g2.1 e)
    (fun x ω1 h1 g1 => by
      obtain ⟨-, e1⟩ := mem_filter.1 h1
      simp only [Prod.mk.injEq] at e1
      intro i hi
      refine s131_forb79 (ω := ω1) g1.1 ?_
      obtain ⟨u, v⟩ := i
      rw [s079_mem_A]
      simp only [s079K, mem_union, mem_product, ← e1.1, ← e1.2] at hi
      rcases hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩))
  refine h1.trans ?_
  have hK : s079K R' Q' ⊆ (R' ∪ Q') ×ˢ (R' ∪ Q') := by
    intro i hi
    simp only [s079K, mem_union, mem_product] at hi ⊢
    tauto
  have h2 := s079_pr_close_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hω s131_rq_inj
    (s131_A_sub a l ω) (G := s131Good a l ω) (fun x g i hi => g.1.1 i hi)
    (fun x g v hv => s131_good_E g.1 hv) (R' ∪ Q') (s079K R' Q') hK
  refine h2.trans ?_
  have hcardA : (s131A a l ω ∪ s079K R' Q').card =
      (s131A a l ω).card + (s079K R' Q' \ s131A a l ω).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  have hcardO : n - (k + c + b + y) - (c + k) ≤ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h3 := card_union_le (s062U ω) (R' ∪ Q')
    have h4 := card_union_le R' Q'
    have h5 := s062_card_U hω
    rw [Fin.sum_univ_four] at h5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h5
    omega
  have he : e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card ≤ e0 ^ (n - (k + c + b + y) - (c + k)) :=
    pow_le_pow_of_le_one he00 he01 hcardO
  rw [hcardA, pow_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) ^ (s131A a l ω).card * (1 / 2) ^ (s079K R' Q' \ s131A a l ω).card *
        s062e0 (1 / 2) ![k, c, b, y] s131rq ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card
      = (1 / 2 : ℝ) ^ (s131A a l ω).card * (1 / 2) ^ (s079K R' Q' \ s131A a l ω).card *
          e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
        rw [he0]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (s131A a l ω).card * (1 / 2) ^ (s079K R' Q' \ s131A a l ω).card *
          e0 ^ (n - (k + c + b + y) - (c + k)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- The extra arrows `V × V` cost at most `2^{y²}` in the sum of the close pairs. -/
lemma s131_KA_le (hω : ω ∈ s062Cfg n ![k, c, b, y]) (K : Finset (Fin n × Fin n)) :
    (1 / 2 : ℝ) ^ (K \ s131A a l ω).card ≤ 2 ^ (y * y) * (1 / 2 : ℝ) ^ (K \ s079A a ω).card := by
  obtain ⟨-, -, -, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3
  have hsub : K \ s079A a ω ⊆ (K \ s131A a l ω) ∪ ω 3 ×ˢ ω 3 := by
    intro i hi
    obtain ⟨hK, hA⟩ := mem_sdiff.1 hi
    by_cases h : i ∈ s131A a l ω
    · refine mem_union_right _ ?_
      obtain ⟨u, v⟩ := i
      rcases s131_mem_A.1 h with h | ⟨-, h1, h2⟩
      · exact absurd h hA
      · exact mem_product.2 ⟨h1, h2⟩
    · exact mem_union_left _ (mem_sdiff.2 ⟨hK, h⟩)
  have hc : (K \ s079A a ω).card ≤ (K \ s131A a l ω).card + y * y := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, c3] at this; exact this
  have e : (1 / 2 : ℝ) ^ (K \ s131A a l ω).card =
      2 ^ (y * y) * (1 / 2 : ℝ) ^ ((K \ s131A a l ω).card + y * y) := by
    rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ (K \ s131A a l ω).card), ← mul_assoc, ← mul_pow]
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
    (by positivity)

end Close

/-! ## The far pairs -/

section Far

variable {a l : Bool} {s : Fin 4 → ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- `|A ∩ A'| ≤ |A₈₀ ∩ A₈₀'| + 2 y |U ∩ U'|`. -/
lemma s131_card_AA (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) {y : ℕ} (hy : s 3 = y) :
    (s131A a l ω ∩ s131A a l ω').card ≤
      (s079A a ω ∩ s079A a ω').card + 2 * (y * (s062U ω ∩ s062U ω').card) := by
  classical
  have c3 : (ω 3).card = y := by rw [← hy]; exact (s062_mem_cfg.1 hω).1 3
  have c3' : (ω' 3).card = y := by rw [← hy]; exact (s062_mem_cfg.1 hω').1 3
  set I := s062U ω ∩ s062U ω'
  have hsub : s131A a l ω ∩ s131A a l ω' ⊆ (s079A a ω ∩ s079A a ω') ∪
      ((ω 3 ∩ I) ×ˢ (ω 3 ∩ I) ∪ (ω' 3 ∩ I) ×ˢ (ω' 3 ∩ I)) := by
    rintro ⟨u, v⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    have hU := s131_A_sub a l ω h1
    have hU' := s131_A_sub a l ω' h2
    obtain ⟨hu, hv⟩ := mem_product.1 hU
    obtain ⟨hu', hv'⟩ := mem_product.1 hU'
    have huI : u ∈ I := mem_inter.2 ⟨hu, hu'⟩
    have hvI : v ∈ I := mem_inter.2 ⟨hv, hv'⟩
    rcases s131_mem_A.1 h1 with g1 | ⟨-, x1, x2⟩
    · rcases s131_mem_A.1 h2 with g2 | ⟨-, y1, y2⟩
      · exact mem_union_left _ (mem_inter.2 ⟨g1, g2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.2
          ⟨mem_inter.2 ⟨y1, huI⟩, mem_inter.2 ⟨y2, hvI⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.2
        ⟨mem_inter.2 ⟨x1, huI⟩, mem_inter.2 ⟨x2, hvI⟩⟩))
  have hsq : ∀ X : Finset (Fin n), X.card = y →
      ((X ∩ I) ×ˢ (X ∩ I)).card ≤ y * I.card := by
    intro X hX
    rw [card_product]
    exact Nat.mul_le_mul (hX ▸ card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_union_le _ _) _))
  have h1 := hsq (ω 3) c3
  have h2 := hsq (ω' 3) c3'
  omega

/-- **The far pairs**: `32 |A ∩ A'| ≤ 31 M |U ∩ U'|` when `400 y ≤ M` (Lemma 80). -/
theorem s131_far_Lam {k c b y M : ℕ} (hω : ω ∈ s062Cfg n ![k, c, b, y])
    (hω' : ω' ∈ s062Cfg n ![k, c, b, y]) (hk : k ≤ M) (hc : c ≤ M) (hb : b ≤ M)
    (hyM : 400 * y ≤ M)
    (hf1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M) (hf2 : 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M) :
    32 * ((s131A a l ω ∩ s131A a l ω').card : ℝ) ≤ 31 * M * (s062U ω ∩ s062U ω').card := by
  have hM : ∀ i, (![k, c, b, y] : Fin 4 → ℕ) i ≤ M := by
    intro i; fin_cases i
    exacts [hk, hc, hb, by simp; omega]
  have l80 := s079_lemma80_sets a hω hω' hM hf1 hf2
  have hAA := s131_card_AA (a := a) (l := l) hω hω' (y := y) rfl
  have hU : (s062U ω ∩ s062U ω').card ≤ 3 * M + y := by
    have h1 : (s062U ω ∩ s062U ω').card ≤ (s062U ω').card := card_le_card inter_subset_right
    rw [s062_card_U hω', Fin.sum_univ_four] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
    omega
  set Λ := ((s131A a l ω ∩ s131A a l ω').card : ℝ)
  set Λ₀ := ((s079A a ω ∩ s079A a ω').card : ℝ)
  set σ := ((s062U ω ∩ s062U ω').card : ℝ)
  have hAA' : Λ ≤ Λ₀ + 2 * (y * σ) := by
    have h : (((s131A a l ω ∩ s131A a l ω').card : ℕ) : ℝ) ≤
        (((s079A a ω ∩ s079A a ω').card + 2 * (y * (s062U ω ∩ s062U ω').card) : ℕ) : ℝ) := by
      exact_mod_cast hAA
    push_cast at h; exact h
  have hU' : σ ≤ 3 * M + y := by
    have h : (((s062U ω ∩ s062U ω').card : ℕ) : ℝ) ≤ ((3 * M + y : ℕ) : ℝ) := by
      exact_mod_cast hU
    push_cast at h; exact h
  have hyM' : 400 * (y : ℝ) ≤ M := by exact_mod_cast hyM
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hσ0 : (0 : ℝ) ≤ σ := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  rcases l80 with h | h
  · -- `Λ ≤ ¾Mσ + 2yσ`
    have : 64 * (y : ℝ) * σ ≤ 7 * M * σ := by nlinarith
    nlinarith
  · -- `Λ ≤ Mσ - M²/8 + 2yσ`, and `(M + 64y) σ ≤ 4M²`
    have h1 : ((M : ℝ) + 64 * y) * σ ≤ (M + 64 * y) * (3 * M + y) :=
      mul_le_mul_of_nonneg_left hU' (by positivity)
    have h2 : ((M : ℝ) + 64 * y) * (3 * M + y) ≤ 4 * M ^ 2 := by nlinarith
    nlinarith

end Far

end Modal.Random
