import Maths.Random.S062Req
import Maths.Random.S062A30639
import Maths.Random.S093Sets
import Maths.Statements.S017

/-!
# S79, part 1: the configurations of Theorem 79 and their basic properties

At `p = 1/2`. A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
(`s062Cfg`) with `ω 0 = Q`, `ω 1 = R`, `ω 2 = T`, `ω 3 = V` (the clusters of `q'`, `r`, `t`, `w`).
The flag `a : Bool` is the type: `a = true` is type A (frame 46973, the absent arrow `w → t`),
`a = false` type B (frame 40699, the absent arrow `t → w`).

* `s079A a ω`: the forbidden arrows (f): `R → Q`, `Q → R`, `T → Q`, and `V → T` (A) or `T → V` (B).
* The requirements, as in the generic `S062Data` (`s062H`, `s062rq`), with
  `s079rq = (hit Q, hit R, hit T, hit V, receive from T)`: (d2) a point outside `R ∪ T` hits `Q`,
  (d1) a point outside `Q` hits `R`, (d3) (A: a point outside `V`; B: every point) hits `T`,
  (d4) (A: every point; B: a point outside `T`) hits `V`, (d5) a point outside the configuration
  receives an arrow from `T`. The book asks (d5) only in type B; here it is asked in both types
  (it does not affect the partition, and it makes the first moment exactly that of frame 30639).
* `s079Good a ω`: the book's `G_ω`.

Here: `|A| = 2ck + bk + bj` (`s079_card_A`), `Pr(G_ω)` from below (`s079_pr_ge`, from the generic
`s062_pr_good_ge`), `R` determines the configuration (`s079_det`), and the hits.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- The forbidden arrows. -/
def s079A (a : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 1 ×ˢ ω 0 ∪ ω 0 ×ˢ ω 1 ∪ ω 2 ×ˢ ω 0 ∪ (if a then ω 3 ×ˢ ω 2 else ω 2 ×ˢ ω 3)

/-- The requirements: hit `Q`, `R`, `T`, `V`, receive from `T`. -/
def s079rq : Fin 5 → Fin 4 × Bool := ![(0, true), (1, true), (2, true), (3, true), (2, false)]

/-- Which requirements a point has. -/
def s079Req (a : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) : Prop :=
  (r = 0 → u ∉ ω 1 ∧ u ∉ ω 2) ∧ (r = 1 → u ∉ ω 0) ∧ (r = 2 → a = true → u ∉ ω 3) ∧
    (r = 3 → a = false → u ∉ ω 2) ∧ (r = 4 → u ∉ s062U ω)

instance (a : Bool) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 5) :
    Decidable (s079Req a ω u r) := by unfold s079Req; infer_instance

/-- The requirement slots. -/
def s079J (a : Bool) (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  univ.filter fun ur => s079Req a ω ur.1 ur.2

/-- The book's event `G_ω`. -/
def s079Good (a : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s079A a ω, x i = false) ∧
    ∀ ur ∈ s079J a ω, ∃ i ∈ s062H s079rq ω ur.1 ur.2, x i = true

lemma s079_mem_J {a : Bool} {ω : Fin 4 → Finset (Fin n)} {ur : Fin n × Fin 5} :
    ur ∈ s079J a ω ↔ s079Req a ω ur.1 ur.2 := by
  unfold s079J; exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
    ⟨mem_univ _, h⟩⟩

/-- The data: sizes `(k, c, b, j) = (|Q|, |R|, |T|, |V|)`. -/
def s079D (a : Bool) (n k c b j : ℕ) : S062Data n 4 5 where
  s := ![k, c, b, j]
  a0 := 1
  rq := s079rq
  A := s079A a
  Good := s079Good a

lemma s079_rq_inj : Function.Injective s079rq := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [s079rq] at h)

/-! ## Membership -/

section Mem

variable {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s079_d (hω : ω ∈ s062Cfg n s) {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) :
    u ∉ ω j := fun h' => Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 i j h) hu h'

lemma s079_mem_A {a : Bool} {u v : Fin n} :
    (u, v) ∈ s079A a ω ↔ (u ∈ ω 1 ∧ v ∈ ω 0) ∨ (u ∈ ω 0 ∧ v ∈ ω 1) ∨ (u ∈ ω 2 ∧ v ∈ ω 0) ∨
      (a = true ∧ u ∈ ω 3 ∧ v ∈ ω 2) ∨ (a = false ∧ u ∈ ω 2 ∧ v ∈ ω 3) := by
  cases a <;> simp [s079A, mem_product]

lemma s079_A_sub (a : Bool) (ω : Fin 4 → Finset (Fin n)) : s079A a ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  rw [s079_mem_A] at h
  simp only [mem_product]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
    exact ⟨s062_mem_U.2 ⟨_, h1⟩, s062_mem_U.2 ⟨_, h2⟩⟩

/-- `|A| = 2ck + bk + bj`. -/
theorem s079_card_A (a : Bool) {k c b j : ℕ} (hω : ω ∈ s062Cfg n ![k, c, b, j]) :
    (s079A a ω).card = 2 * c * k + b * k + b * j := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have e1 : Disjoint (ω 1 ×ˢ ω 0) (ω 0 ×ˢ ω 1) :=
    Finset.disjoint_left.2 fun x h1 h2 => d01 _ (mem_product.1 h2).1 (mem_product.1 h1).1
  have e2 : Disjoint (ω 1 ×ˢ ω 0 ∪ ω 0 ×ˢ ω 1) (ω 2 ×ˢ ω 0) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_,
      Finset.disjoint_left.2 fun x h1 h2 => ?_⟩
    · exact d12 _ (mem_product.1 h1).1 (mem_product.1 h2).1
    · exact d02 _ (mem_product.1 h1).1 (mem_product.1 h2).1
  have e3 : Disjoint (ω 1 ×ˢ ω 0 ∪ ω 0 ×ˢ ω 1 ∪ ω 2 ×ˢ ω 0)
      (if a then ω 3 ×ˢ ω 2 else ω 2 ×ˢ ω 3) := by
    cases a
    · simp only [Bool.false_eq_true, ite_false]
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_, Finset.disjoint_left.2 fun x h1 h2 => ?_⟩,
        Finset.disjoint_left.2 fun x h1 h2 => ?_⟩
      · exact d12 _ (mem_product.1 h1).1 (mem_product.1 h2).1
      · exact d02 _ (mem_product.1 h1).1 (mem_product.1 h2).1
      · exact d03 _ (mem_product.1 h1).2 (mem_product.1 h2).2
    · simp only [ite_true]
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨Finset.disjoint_left.2 fun x h1 h2 => ?_, Finset.disjoint_left.2 fun x h1 h2 => ?_⟩,
        Finset.disjoint_left.2 fun x h1 h2 => ?_⟩
      · exact d13 _ (mem_product.1 h1).1 (mem_product.1 h2).1
      · exact d03 _ (mem_product.1 h1).1 (mem_product.1 h2).1
      · exact d23 _ (mem_product.1 h1).1 (mem_product.1 h2).1
  unfold s079A
  rw [card_union_of_disjoint e3, card_union_of_disjoint e2, card_union_of_disjoint e1,
    card_product, card_product, card_product, c0, c1, c2]
  cases a <;> simp [card_product, c2, c3] <;> ring

end Mem

/-! ## The hits -/

section Hits

variable {a : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s079_forb (hG : s079Good a ω x) {u v : Fin n} (h : (u, v) ∈ s079A a ω) :
    x (u, v) = false := hG.1 _ h

lemma s079_row (hG : s079Good a ω x) {u : Fin n} {r : Fin 5} (hr : s079Req a ω u r)
    (hb : (s079rq r).2 = true) : ∃ v ∈ ω (s079rq r).1, x (u, v) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, r) (s079_mem_J.2 hr)
  simp only [s062H, hb, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi1
  exact ⟨i2, hi2, hx⟩

lemma s079_hit0 (hG : s079Good a ω x) {u : Fin n} (h1 : u ∉ ω 1) (h2 : u ∉ ω 2) :
    ∃ v ∈ ω 0, x (u, v) = true :=
  s079_row (r := 0) hG (by simp [s079Req, h1, h2]) rfl

lemma s079_hit1 (hG : s079Good a ω x) {u : Fin n} (h0 : u ∉ ω 0) :
    ∃ v ∈ ω 1, x (u, v) = true :=
  s079_row (r := 1) hG (by simp [s079Req, h0]) rfl

lemma s079_hit2 (hG : s079Good a ω x) {u : Fin n} (h3 : a = true → u ∉ ω 3) :
    ∃ v ∈ ω 2, x (u, v) = true :=
  s079_row (r := 2) hG (by simp only [s079Req]; tauto) rfl

lemma s079_hit3 (hG : s079Good a ω x) {u : Fin n} (h2 : a = false → u ∉ ω 2) :
    ∃ v ∈ ω 3, x (u, v) = true :=
  s079_row (r := 3) hG (by simp only [s079Req]; tauto) rfl

lemma s079_recv (hG : s079Good a ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    ∃ w ∈ ω 2, x (w, u) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, 4) (s079_mem_J.2 (by simp [s079Req, hu]))
  simp only [s062H, s079rq, Fin.isValue, Matrix.cons_val, Bool.false_eq_true, ite_false,
    mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi2
  exact ⟨i1, hi1, hx⟩

/-- A good configuration: the outside requirements. -/
lemma s079_good_E (hG : s079Good a ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s079rq ω u x := by
  intro r
  exact hG.2 (u, r) (by
    rw [s079_mem_J]; simp only [s079Req]
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0, fun _ _ => this 3, fun _ _ => this 2,
      fun _ => hu⟩)

end Hits

/-! ## `R` determines the configuration -/

section Det

variable {a : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- `Q` is the set of points that send no arrow into `R`. -/
lemma s079_Z0 (_hω : ω ∈ s062Cfg n s) (hG : s079Good a ω x) (u : Fin n) :
    u ∈ ω 0 ↔ ∀ v ∈ ω 1, x (u, v) = false := by
  constructor
  · intro hu v hv; exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))
  · intro h
    by_contra hu
    obtain ⟨v, hv, hx⟩ := s079_hit1 hG hu
    rw [h v hv] at hx; exact Bool.false_ne_true hx

/-- `R ∪ T` is the set of points that send no arrow into `Q`. -/
lemma s079_Z12 (_hω : ω ∈ s062Cfg n s) (hG : s079Good a ω x) (u : Fin n) :
    (u ∈ ω 1 ∨ u ∈ ω 2) ↔ ∀ v ∈ ω 0, x (u, v) = false := by
  constructor
  · rintro (hu | hu) v hv
    · exact s079_forb hG (s079_mem_A.2 (Or.inl ⟨hu, hv⟩))
    · exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
  · intro h
    by_contra hu
    push Not at hu
    obtain ⟨v, hv, hx⟩ := s079_hit0 hG hu.1 hu.2
    rw [h v hv] at hx; exact Bool.false_ne_true hx

/-- `V` from `T`. -/
lemma s079_Z3 (hω : ω ∈ s062Cfg n s) (hG : s079Good a ω x) (u : Fin n) :
    u ∈ ω 3 ↔ (a = true ∧ ∀ v ∈ ω 2, x (u, v) = false) ∨
      (a = false ∧ u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧ ∀ w ∈ ω 2, x (w, u) = false) := by
  cases a
  · simp only [Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · intro hu
      refine ⟨s079_d hω (by decide) hu, s079_d hω (by decide) hu, s079_d hω (by decide) hu,
        fun w hw => s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, hw, hu⟩)))))⟩
    · rintro ⟨h0, h1, h2, h⟩
      by_contra h3
      have hU : u ∉ s062U ω := by
        rw [s062_mem_U]; rintro ⟨i, hi⟩
        fin_cases i
        exacts [h0 hi, h1 hi, h2 hi, h3 hi]
      obtain ⟨w, hw, hx⟩ := s079_recv hG hU
      rw [h w hw] at hx; exact Bool.false_ne_true hx
  · simp only [true_and, Bool.true_eq_false, false_and, or_false]
    constructor
    · intro hu v hv
      exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, hv⟩)))))
    · intro h
      by_contra hu
      obtain ⟨v, hv, hx⟩ := s079_hit2 hG (fun _ => hu)
      rw [h v hv] at hx; exact Bool.false_ne_true hx

/-- **`R` determines the configuration.** -/
theorem s079_det {s' : Fin 4 → ℕ} {ω' : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hω' : ω' ∈ s062Cfg n s') (hG : s079Good a ω x) (hG' : s079Good a ω' x)
    (h1 : ω 1 = ω' 1) : ω = ω' := by
  have h0 : ω 0 = ω' 0 := by
    ext u; rw [s079_Z0 hω hG, s079_Z0 hω' hG', h1]
  have h2 : ω 2 = ω' 2 := by
    ext u
    have e1 := s079_Z12 hω hG u
    have e2 := s079_Z12 hω' hG' u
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
    ext u; rw [s079_Z3 hω hG, s079_Z3 hω' hG', h0, h1, h2]
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

end Det

/-! ## The probability of one configuration -/

/-- **`Pr(G_ω)` from below**: `2^{-|A|} (1 - ε)^{5t} e₀^{n-t}`. -/
theorem s079_pr_ge (a : Bool) {k c b j : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s079D a n k c b j).s) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (s079D a n k c b j).s ((s079D a n k c b j).rq r).1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (2 * c * k + b * k + b * j) * (1 - ε) ^ (5 * (k + c + b + j)) *
      s062e0 (1 - 1 / 2) (s079D a n k c b j).s (s079D a n k c b j).rq ^ (n - (k + c + b + j))
      ≤ pr (1 / 2) ((s079D a n k c b j).Good ω) := by
  have hω4 : ω ∈ s062Cfg n ![k, c, b, j] := hω
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω4
  have ht : ∑ i, (s079D a n k c b j).s i = k + c + b + j := by
    simp [s079D, Fin.sum_univ_four]
  have h := s062_pr_good_ge (by norm_num) (by norm_num) (s079D a n k c b j) s079_rq_inj hω
    (s079J a ω) ?_ ?_ ?_ (fun x => Iff.rfl) hε hε0 hε1
  · rw [ht, show (s079D a n k c b j).A ω = s079A a ω from rfl, s079_card_A a hω4] at h
    exact h
  · intro u hu r
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    rw [s079_mem_J]; simp only [s079Req]
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0, fun _ _ => this 3, fun _ _ => this 2,
      fun _ => hu⟩
  · rintro ⟨u, r⟩ hur hr
    rw [s079_mem_J] at hur; simp only [s079Req] at hur
    fin_cases r <;> simp [s079D, s079rq] at hr
    exact hur.2.2.2.2 rfl
  · rintro ⟨u, r⟩ hur
    rw [s079_mem_J] at hur; simp only [s079Req] at hur
    obtain ⟨r0, r1, r2, r3, r4⟩ := hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    have h1' := s079_mem_A.1 (show (u', v') ∈ s079A a ω from h1)
    fin_cases r
    · have h2' : v' ∈ ω 0 ∧ u = u' := by simpa [s079D, s079rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      obtain ⟨n1, n2⟩ := r0 rfl
      rcases h1' with ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, -, x2⟩ | ⟨-, -, x2⟩
      · exact n1 x1
      · exact d01 _ hv x2
      · exact n2 x1
      · exact d02 _ hv x2
      · exact d03 _ hv x2
    · have h2' : v' ∈ ω 1 ∧ u = u' := by simpa [s079D, s079rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      have n0 := r1 rfl
      rcases h1' with ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨-, -, x2⟩ | ⟨-, -, x2⟩
      · exact d01 _ x2 hv
      · exact n0 x1
      · exact d01 _ x2 hv
      · exact d12 _ hv x2
      · exact d13 _ hv x2
    · have h2' : v' ∈ ω 2 ∧ u = u' := by simpa [s079D, s079rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      rcases h1' with ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨ha, x1, -⟩ | ⟨-, -, x2⟩
      · exact d02 _ x2 hv
      · exact d12 _ x2 hv
      · exact d02 _ x2 hv
      · exact r2 rfl ha x1
      · exact d23 _ hv x2
    · have h2' : v' ∈ ω 3 ∧ u = u' := by simpa [s079D, s079rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      rcases h1' with ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, x2⟩ | ⟨-, -, x2⟩ | ⟨ha, x1, -⟩
      · exact d03 _ x2 hv
      · exact d13 _ x2 hv
      · exact d03 _ x2 hv
      · exact d23 _ x2 hv
      · exact r3 rfl ha x1
    · have h2' : u' ∈ ω 2 ∧ u = v' := by simpa [s079D, s079rq, s062H] using h2
      obtain ⟨-, rfl⟩ := h2'
      have hU := r4 rfl
      have hv : u ∈ s062U ω := (mem_product.1 (s079_A_sub a ω h1)).2
      exact hU hv

end Modal.Random
