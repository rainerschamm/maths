import Maths.Statements.S199b

/-!
# S199(c), the frames with (F0) and (E2) (monograph Theorem 10.41(c), `thm:simple-share`)

Labelled frames `e : Fin k × Fin k → Bool` (`s198Frame`, central point `none`). The special
points are the points `0, …, s-1` (the book's `u_1, …, u_s`, so `u_j` is the point `j - 1`), the
coordinates the points `0, …, h-1`, `W₀ = {v | s ≤ v}` (`s199cW0`). The *pattern* of `v`
(`s199cPat`) is its row on the coordinates, a map `Fin h → Bool`. For a special index
`1 ≤ i < s` (the book's `j = i + 1`) a pattern lies in `C_{i+1}` (`s199cIn`) if `i ≤ h` and it
has no arrow to the points `0, …, i-1` (the chain), or if `i > h` and it is the pattern `cvB i`
(the second layer). `γ(a)` (`s199cγ`) is the number of special indices `1 ≤ i < s` with `a` in
`C_{i+1}`.

The event `Ω` (`s199cΩ`): (F0) the row of `0` is empty and every special point `1 ≤ u < s` has an
arrow to `0` (`s199cF0`), and (E2) for every `v ∈ W₀` and special `1 ≤ u < s`, if the pattern of
`v` lies in `C_{u+1}` then `u` has no arrow to `v` (`s199cCond`).

* `s199c_pr_gen`: for every predicate `Φ` on points and patterns,
  `pr(F0 ∧ ∀ v ∈ W₀, Cond v ∧ Φ v (pat v))`
  `= 2^{-k} 2^{-(s-1)} ∏_{v ∈ W₀} 2^{-h} ∑_{Φ v a} 2^{-γ(a)}`
  (exactly, at `p = 1/2`), for `h ≤ s ≤ k`, `1 ≤ s`.
* `s199c_pr_Ω`: `pr(Ω) = 2^{-k} 2^{-(s-1)} τ^{k-s}` with `τ = 2^{-h} ∑_a 2^{-γ(a)}` (`s199cτ`).

This is the book's `∑_c |Ω_c| = 2^{k²-k-s+1} τ^{n₀}`, computed point by point (the book's
independence of the patterns under `μ`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k : ℕ}

section defs

variable (s h : ℕ) (cvB : ℕ → Fin h → Bool)

/-- A pattern lies in `C_{i+1}` (book index `j = i + 1`): the chain for `i ≤ h`, the second
layer (the pattern `cvB i`) for `i > h`. -/
def s199cIn (i : ℕ) (a : Fin h → Bool) : Prop :=
  if i ≤ h then ∀ t : Fin h, t.val + 1 ≤ i → a t = false else a = cvB i

open Classical in
/-- `γ(a)`: the number of special indices `1 ≤ i < s` with `a` in `C_{i+1}`. -/
noncomputable def s199cγ (a : Fin h → Bool) : ℕ :=
  ((Ico 1 s).filter fun i => s199cIn h cvB i a).card

/-- `τ = 2^{-h} ∑_a 2^{-γ(a)}`. -/
noncomputable def s199cτ : ℝ :=
  (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool, (1 / 2 : ℝ) ^ s199cγ s h cvB a

/-- The points of `W₀`. -/
def s199cW0 : Finset (Fin k) := univ.filter fun v => s ≤ v.val

/-- The special points other than `u_1`. -/
def s199cSp : Finset (Fin k) := univ.filter fun u => 1 ≤ u.val ∧ u.val < s

/-- The point `u_1` (the point `0`). -/
def s199cZ : Finset (Fin k) := univ.filter fun u => u.val = 0

variable {h} in
/-- The pattern of `v`: its arrows to the coordinates `0, …, h-1`. -/
def s199cPat (hk : h ≤ k) (e : Fin k × Fin k → Bool) (v : Fin k) : Fin h → Bool :=
  fun t => e (v, Fin.castLE hk t)

/-- (F0): the row of `u_1` is empty, and every other special point has an arrow to `u_1`. -/
def s199cF0 (e : Fin k × Fin k → Bool) : Prop :=
  (∀ q ∈ s199cZ ×ˢ (univ : Finset (Fin k)), e q = false) ∧ ∀ q ∈ s199cSp s ×ˢ s199cZ, e q = true

variable {h} in
/-- (E2) at a point `v` of `W₀`: every special point `u` (`1 ≤ u < s`) whose set contains `v`
has no arrow to `v`. -/
def s199cCond (hk : h ≤ k) (v : Fin k) (e : Fin k × Fin k → Bool) : Prop :=
  ∀ u ∈ s199cSp s, s199cIn h cvB u.val (s199cPat hk e v) → e (u, v) = false

variable {h} in
/-- The event `Ω`: (F0) and (E2). -/
def s199cΩ (hk : h ≤ k) (e : Fin k × Fin k → Bool) : Prop :=
  s199cF0 s e ∧ ∀ v ∈ s199cW0 s, s199cCond s cvB hk v e

end defs

/-! ## Cards of sets of points given by their index -/

lemma s199c_card_fin (P : ℕ → Prop) [DecidablePred P] :
    ((univ : Finset (Fin k)).filter fun u => P u.val).card = ((range k).filter P).card := by
  refine card_bij (fun u _ => u.val) (fun u hu => ?_) (fun u _ u' _ h => Fin.ext h)
    (fun i hi => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hu
    simp [hu, u.isLt]
  · simp only [mem_filter, mem_range] at hi
    exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩

lemma s199c_card_Sp {s : ℕ} (hs : s ≤ k) : (s199cSp (k := k) s).card = s - 1 := by
  classical
  unfold s199cSp
  rw [s199c_card_fin (fun i => 1 ≤ i ∧ i < s)]
  have : (range k).filter (fun i => 1 ≤ i ∧ i < s) = Ico 1 s := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma s199c_card_Z (hk : 1 ≤ k) : (s199cZ (k := k)).card = 1 := by
  classical
  unfold s199cZ
  rw [s199c_card_fin (fun i => i = 0)]
  have : (range k).filter (fun i => i = 0) = {0} := by
    ext i; simp only [mem_filter, mem_range, mem_singleton]; omega
  rw [this, card_singleton]

lemma s199c_card_W0 (s : ℕ) : (s199cW0 (k := k) s).card = k - s := by
  classical
  unfold s199cW0
  rw [s199c_card_fin (fun i => s ≤ i)]
  have : (range k).filter (fun i => s ≤ i) = Ico s k := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

/-! ## The probability -/

section prob

variable {s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- The coordinates of the condition at `v`: its row on the coordinates and the arrows from the
special points `1 ≤ u < s` to it. -/
def s199cKv (h s : ℕ) (v : Fin k) : Set (Fin k × Fin k) :=
  {q | q.1 = v ∧ q.2.val < h} ∪ {q | q.2 = v ∧ 1 ≤ q.1.val ∧ q.1.val < s}

lemma s199cPat_congr (hk : h ≤ k) {v : Fin k} {e e' : Fin k × Fin k → Bool}
    (he : ∀ q ∈ s199cKv h s v, e q = e' q) : s199cPat hk e v = s199cPat hk e' v :=
  funext fun t => he _ (Or.inl ⟨rfl, by simp⟩)

lemma s199c_dep (hk : h ≤ k) (v : Fin k) (Φ : (Fin h → Bool) → Prop) :
    Random.DependsOn (fun e => s199cCond s cvB hk v e ∧ Φ (s199cPat hk e v)) (s199cKv h s v) := by
  intro e e' he
  change s199cCond s cvB hk v e ∧ Φ (s199cPat hk e v) ↔
    s199cCond s cvB hk v e' ∧ Φ (s199cPat hk e' v)
  unfold s199cCond
  rw [s199cPat_congr hk he]
  refine and_congr_left fun _ => forall₂_congr fun u hu => imp_congr_right fun _ => ?_
  have hu' := (mem_filter.1 hu).2
  rw [he (u, v) (Or.inr ⟨rfl, hu'.1, hu'.2⟩)]

open Classical in
/-- The probability of the condition at one point of `W₀` with a prescribed property of its
pattern. -/
lemma s199c_pr_point (hk : h ≤ k) {v : Fin k} (hv : s ≤ v.val)
    (Φ : (Fin h → Bool) → Prop) :
    pr (1 / 2) (fun e => s199cCond s cvB hk v e ∧ Φ (s199cPat hk e v)) =
      (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool, if Φ a then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0 := by
  classical
  rw [s199_pr_partition (fun e => s199cPat hk e v), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases hΦ : Φ a
  · simp only [hΦ, ↓reduceIte]
    let J : Finset (Fin k) := (s199cSp s).filter fun u => s199cIn h cvB u.val a
    have hiff : ∀ e : Fin k × Fin k → Bool, (s199cPat hk e v = a ∧ s199cCond s cvB hk v e ∧
        Φ (s199cPat hk e v)) ↔
        ((∀ t ∈ (univ : Finset (Fin h)), e ((fun t => (v, Fin.castLE hk t)) t) = a t) ∧
         ∀ u ∈ J, e ((fun u => (u, v)) u) = (fun _ => false) u) := by
      intro e
      constructor
      · rintro ⟨rfl, hc, -⟩
        exact ⟨fun t _ => rfl, fun u hu => hc u (mem_filter.1 hu).1 (mem_filter.1 hu).2⟩
      · rintro ⟨h1, h2⟩
        have hp : s199cPat hk e v = a := funext fun t => h1 t (mem_univ t)
        refine ⟨hp, fun u hu hin => h2 u (mem_filter.2 ⟨hu, hp ▸ hin⟩), hp ▸ hΦ⟩
    rw [pr_congr hiff, pr_and (K := {q | q.1 = v ∧ q.2.val < h})
      (K' := {q | q.2 = v ∧ 1 ≤ q.1.val ∧ q.1.val < s})]
    · rw [s199_pr_forall_single _ _ ?_ a, s199_pr_forall_single _ _ ?_ (fun _ => false)]
      · congr 2
        · simp
        · unfold s199cγ
          have : J.card = ((range k).filter fun i => (1 ≤ i ∧ i < s) ∧ s199cIn h cvB i a).card := by
            rw [← s199c_card_fin]
            congr 1
            ext u
            simp [J, s199cSp]
          rw [this]
          congr 1
          ext i
          simp only [mem_filter, mem_range, mem_Ico]
          constructor
          · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
      · intro u _ u' _ h; exact (Prod.mk.inj h).1
      · intro t _ t' _ h; exact Fin.castLE_injective hk (Prod.mk.inj h).2
    · intro e e' he
      refine forall₂_congr fun t _ => ?_
      rw [he _ ⟨rfl, by simp⟩]
    · intro e e' he
      refine forall₂_congr fun u hu => ?_
      have hu' := (mem_filter.1 (mem_filter.1 hu).1).2
      rw [he _ ⟨rfl, hu'.1, hu'.2⟩]
    · rw [Set.disjoint_left]
      rintro q ⟨h1, -⟩ ⟨-, -, h3⟩
      rw [h1] at h3
      omega
  · simp only [hΦ, ↓reduceIte, mul_zero]
    rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
      fun e => ⟨fun ⟨h1, _, h3⟩ => hΦ (h1 ▸ h3), False.elim⟩]
    exact pr_false

open Classical in
/-- **The probability of (F0), (E2) and a prescribed property of each pattern**, exactly. -/
theorem s199c_pr_gen (hk : h ≤ k) (hs : s ≤ k) (hs1 : 1 ≤ s)
    (Φ : Fin k → (Fin h → Bool) → Prop) :
    pr (1 / 2) (fun e => s199cF0 s e ∧ ∀ v ∈ s199cW0 s,
        s199cCond s cvB hk v e ∧ Φ v (s199cPat hk e v)) =
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * ∏ v ∈ s199cW0 s,
        ((1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool,
          if Φ v a then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0) := by
  classical
  have hk1 : 1 ≤ k := hs1.trans hs
  let K0 : Set (Fin k × Fin k) := {q | q.1.val = 0}
  let K1 : Set (Fin k × Fin k) := {q | 1 ≤ q.1.val ∧ q.1.val < s ∧ q.2.val = 0}
  let K2 : Set (Fin k × Fin k) := ⋃ v ∈ s199cW0 s, s199cKv h s v
  have hD2 : Random.DependsOn (fun e => ∀ v ∈ s199cW0 s, s199cCond s cvB hk v e ∧
      Φ v (s199cPat hk e v)) K2 :=
    DependsOn.forall_finset _ _ _ fun v _ => s199c_dep hk v (Φ v)
  have hmemK2 : ∀ q ∈ K2, s ≤ q.1.val ∨ (s ≤ q.2.val ∧ 1 ≤ q.1.val ∧ q.1.val < s) := by
    intro q hq
    simp only [K2, Set.mem_iUnion] at hq
    obtain ⟨v, hv, hq⟩ := hq
    have hv' : s ≤ v.val := (mem_filter.1 hv).2
    rcases hq with ⟨rfl, -⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl hv'
    · exact Or.inr ⟨hv', h1, h2⟩
  have hD0 : Random.DependsOn (fun e : Fin k × Fin k → Bool =>
      ∀ q ∈ s199cZ ×ˢ (univ : Finset (Fin k)), e q = false) K0 := by
    intro e e' he
    refine forall₂_congr fun q hq => ?_
    rw [he q (mem_filter.1 (mem_product.1 hq).1).2]
  have hD1 : Random.DependsOn (fun e : Fin k × Fin k → Bool =>
      ∀ q ∈ s199cSp s ×ˢ s199cZ, e q = true) K1 := by
    intro e e' he
    refine forall₂_congr fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have h1 := (mem_filter.1 hq1).2
    have h2 := (mem_filter.1 hq2).2
    rw [he q ⟨h1.1, h1.2, h2⟩]
  have hd12 : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    rintro q hq1 hq
    have hq1' : 1 ≤ q.1.val ∧ q.1.val < s ∧ q.2.val = 0 := hq1
    rcases hmemK2 q hq with h | h <;> omega
  have hd0 : Disjoint K0 (K1 ∪ K2) := by
    rw [Set.disjoint_left]
    rintro q h0 hq
    have h0' : q.1.val = 0 := h0
    rcases hq with hq | hq
    · have hq' : 1 ≤ q.1.val ∧ q.1.val < s ∧ q.2.val = 0 := hq
      omega
    · rcases hmemK2 q hq with h | h <;> omega
  unfold s199cF0
  rw [pr_congr (fun e => and_assoc), pr_and hD0 ((hD1.and hD2).mono ?_) hd0,
    pr_and hD1 hD2 hd12]
  · rw [pr_allFalse, pr_allTrue, mul_assoc]
    congr 1
    · rw [card_product, s199c_card_Z hk1, card_univ, Fintype.card_fin]; norm_num
    · congr 1
      · rw [card_product, s199c_card_Z hk1, s199c_card_Sp hs]; norm_num
      · rw [pr_forall_finset _ _ _ fun v _ => s199c_dep hk v (Φ v)]
        · exact prod_congr rfl fun v hv => s199c_pr_point hk (mem_filter.1 hv).2 (Φ v)
        · intro v hv v' hv' hne
          have h1 := (mem_filter.1 hv).2
          have h2 := (mem_filter.1 hv').2
          rw [Set.disjoint_left]
          rintro q (⟨rfl, hq⟩ | ⟨rfl, -, hq⟩) (⟨hq', hq''⟩ | ⟨hq', -, hq''⟩)
          · exact hne hq'
          · omega
          · omega
          · exact hne hq'
  · exact le_rfl

/-- **`pr(Ω) = 2^{-k} 2^{-(s-1)} τ^{k-s}`.** -/
theorem s199c_pr_Ω (hk : h ≤ k) (hs : s ≤ k) (hs1 : 1 ≤ s) :
    pr (1 / 2) (s199cΩ s cvB hk) =
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * s199cτ s h cvB ^ (k - s) := by
  have := s199c_pr_gen (cvB := cvB) hk hs hs1 (fun _ _ => True)
  simp only [and_true, ite_true] at this
  rw [← s199c_card_W0 (k := k) s, ← prod_const]
  exact this

end prob

end Modal
