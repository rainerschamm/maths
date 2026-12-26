import Maths.Statements.S199cSimple

/-!
# S195(b), the family `ℬ` in labelled frames and the exact probability of `Ω`
(monograph Theorem 10.33(b))

Labelled frames `e : Fin k × Fin k → Bool` (`s198Frame`, central point `none`). The layout:
* the gadget `V`: the points `0, …, 5`, with the arrows `G : Fin 6 → Fin 6 → Bool` among them and
  no arrow to the points `≥ 6`;
* the special points `u_j = j + 5` (`1 ≤ j ≤ s`), the coordinates `u_1, …, u_h` (points
  `6, …, h + 5`);
* `W₀ = {v | s + 6 ≤ v}` (`s199cW0 (s + 6)`).
The *pattern* of `v` (`s195Pat`) is the pair of its rows on `V` and on the coordinates. For a
book index `j` a pattern lies in `C_j` (`s195In`): `j = 1`: `V`-pattern `b 1`; `2 ≤ j ≤ h + 1`:
`V`-pattern `b 0`, arrows to `u_1, …, u_{j-2}` and none to `u_{j-1}`; `j ≥ h + 2`: `V`-pattern
`b 2` and coordinate row `cv j`. `γ(a)` (`s195γ`) is the number of `1 ≤ j ≤ s` with `a` in `C_j`;
(E1) is `s195Al` (at least four ones on `V`).

The event `Ω` (`s195Ω`): (F0) the rows of the gadget points are fixed (`G` on `V`, nothing
outside) and every special point has the `V`-pattern `b 3` (`s195F0`, the coordinates
`s195KF`, `6k + 6s` of them); and for every `v ∈ W₀`, (E1) and (E2): every special `u_j` with the
pattern of `v` in `C_j` has no arrow to `v` (`s195Cond`).

* `s195_pr_gen`: for every predicate `Φ` on points and patterns, exactly,
  `pr(F0 ∧ ∀ v ∈ W₀, Cond v ∧ Φ v (pat v))`
  `= 2^{-(6k+6s)} ∏_{v ∈ W₀} 2^{-(h+6)} ∑_{Φ v a} 2^{-γ(a)}`.
* `s195_pr_Ω`: `pr(Ω) = 2^{-(6k+6s)} τ^{k-s-6}` with `τ = 2^{-(h+6)} ∑_{(E1)} 2^{-γ(a)}`.

This replaces the book's sum over the configurations of `|Ω_c|`: the arrows that (E2) removes are
weighted exactly (the book bounds `∑_j |C_j| ≤ 3n₀/11` on good configurations).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k h : ℕ}

/-- Patterns: the row on `V` and the row on the coordinates. -/
abbrev s195P (h : ℕ) := (Fin 6 → Bool) × (Fin h → Bool)

/-- The points of a pattern: gadget point `i`, coordinate `i` (the point `6 + i`). -/
def s195pt (hk : h + 6 ≤ k) : Fin 6 ⊕ Fin h → Fin k
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨6 + i.val, by omega⟩

lemma s195pt_lt (hk : h + 6 ≤ k) (t : Fin 6 ⊕ Fin h) : (s195pt hk t).val < h + 6 := by
  cases t with
  | inl i => simp only [s195pt]; omega
  | inr i => simp only [s195pt]; omega

lemma s195pt_inj (hk : h + 6 ≤ k) : Function.Injective (s195pt hk) := by
  intro t t' ht
  have hv := congrArg Fin.val ht
  cases t with
  | inl i => cases t' with
    | inl i' => simp only [s195pt] at hv; exact congrArg _ (Fin.ext hv)
    | inr i' => simp only [s195pt] at hv; omega
  | inr i => cases t' with
    | inl i' => simp only [s195pt] at hv; omega
    | inr i' => simp only [s195pt] at hv; exact congrArg _ (Fin.ext (by omega))

/-- The pattern of `v`. -/
def s195Pat (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) (v : Fin k) : s195P h :=
  (fun i => e (v, s195pt hk (.inl i)), fun i => e (v, s195pt hk (.inr i)))

section defs

variable (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool)

/-- A pattern lies in `C_j` (book index `j`). -/
def s195In (j : ℕ) (a : s195P h) : Prop :=
  if j = 1 then a.1 = b 1
  else if j ≤ h + 1 then a.1 = b 0 ∧
    ∀ i : Fin h, (i.val + 2 < j → a.2 i = true) ∧ (i.val + 2 = j → a.2 i = false)
  else a.1 = b 2 ∧ a.2 = cv j

/-- (E1): at least four ones on `V`. -/
def s195Al (a : s195P h) : Prop := 4 ≤ (univ.filter fun i => a.1 i = true).card

open Classical in
/-- `γ(a)`: the number of `1 ≤ j ≤ s` with `a` in `C_j`. -/
noncomputable def s195γ (a : s195P h) : ℕ := ((Icc 1 s).filter fun j => s195In b cv j a).card

open Classical in
/-- `τ = 2^{-(h+6)} ∑_{a with (E1)} 2^{-γ(a)}`. -/
noncomputable def s195τ : ℝ :=
  (1 / 2 : ℝ) ^ (h + 6) * ∑ a : s195P h, if s195Al a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0

/-- The fixed coordinates of (F0): the rows of the gadget points, and the arrows from the special
points to the gadget. -/
def s195KF (k s : ℕ) : Finset (Fin k × Fin k) :=
  (univ.filter fun u : Fin k => u.val < 6) ×ˢ univ ∪
    (univ.filter fun u : Fin k => 6 ≤ u.val ∧ u.val < s + 6) ×ˢ
      (univ.filter fun u : Fin k => u.val < 6)

/-- The values of (F0): `G` among the gadget points, no arrow from the gadget to `W`, and the
`V`-pattern `b 3` for the special points. -/
def s195fv (G : Fin 6 → Fin 6 → Bool) (q : Fin k × Fin k) : Bool :=
  if h2 : q.2.val < 6 then
    (if h1 : q.1.val < 6 then G ⟨q.1.val, h1⟩ ⟨q.2.val, h2⟩ else b 3 ⟨q.2.val, h2⟩)
  else false

/-- (F0). -/
def s195F0 (G : Fin 6 → Fin 6 → Bool) (e : Fin k × Fin k → Bool) : Prop :=
  ∀ q ∈ s195KF k s, e q = s195fv b G q

/-- (E2) at `v`: every special point `u` (`6 ≤ u < s + 6`, book index `u - 5`) whose set
contains the pattern of `v` has no arrow to `v`. -/
def s195Cond (hk : h + 6 ≤ k) (v : Fin k) (e : Fin k × Fin k → Bool) : Prop :=
  ∀ u : Fin k, 6 ≤ u.val → u.val < s + 6 → s195In b cv (u.val - 5) (s195Pat hk e v) →
    e (u, v) = false

/-- The event `Ω`: (F0), and (E1), (E2) at every point of `W₀`. -/
def s195Ω (G : Fin 6 → Fin 6 → Bool) (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) : Prop :=
  s195F0 s b G e ∧ ∀ v ∈ s199cW0 (s + 6), s195Cond s b cv hk v e ∧ s195Al (s195Pat hk e v)

end defs

/-! ## The probability -/

section prob

variable {s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}

lemma s195_card_KF (hs : s + 6 ≤ k) : (s195KF k s).card = 6 * k + 6 * s := by
  classical
  unfold s195KF
  rw [card_union_of_disjoint, card_product, card_product, card_univ, Fintype.card_fin]
  · rw [s199c_card_fin (fun i => i < 6), s199c_card_fin (fun i => 6 ≤ i ∧ i < s + 6)]
    have h1 : (range k).filter (fun i => i < 6) = range 6 := by
      ext i; simp only [mem_filter, mem_range]; omega
    have h2 : (range k).filter (fun i => 6 ≤ i ∧ i < s + 6) = Ico 6 (s + 6) := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [h1, h2, card_range, Nat.card_Ico]
    ring_nf; omega
  · rw [disjoint_left]
    intro q hq hq'
    have := (mem_filter.1 (mem_product.1 hq).1).2
    have := (mem_filter.1 (mem_product.1 hq').1).2
    omega

lemma s195_mem_KF {q : Fin k × Fin k} (hq : q ∈ s195KF k s) :
    q.1.val < 6 ∨ (6 ≤ q.1.val ∧ q.1.val < s + 6 ∧ q.2.val < 6) := by
  rcases mem_union.1 hq with hq | hq
  · exact Or.inl (mem_filter.1 (mem_product.1 hq).1).2
  · obtain ⟨h1, h2⟩ := mem_product.1 hq
    exact Or.inr ⟨(mem_filter.1 h1).2.1, (mem_filter.1 h1).2.2, (mem_filter.1 h2).2⟩

/-- The coordinates of the condition at `v`: its pattern and the arrows from the special points
to it. -/
def s195Kv (h s : ℕ) (v : Fin k) : Set (Fin k × Fin k) :=
  {q | q.1 = v ∧ q.2.val < h + 6} ∪ {q | q.2 = v ∧ 6 ≤ q.1.val ∧ q.1.val < s + 6}

lemma s195Pat_congr (hk : h + 6 ≤ k) {v : Fin k} {e e' : Fin k × Fin k → Bool}
    (he : ∀ t, e (v, s195pt hk t) = e' (v, s195pt hk t)) :
    s195Pat hk e v = s195Pat hk e' v := by
  unfold s195Pat
  rw [Prod.mk.injEq]
  exact ⟨funext fun i => he _, funext fun i => he _⟩

lemma s195_dep (hk : h + 6 ≤ k) (v : Fin k) (Φ : s195P h → Prop) :
    Random.DependsOn (fun e => s195Cond s b cv hk v e ∧ Φ (s195Pat hk e v)) (s195Kv h s v) := by
  intro e e' he
  change s195Cond s b cv hk v e ∧ Φ (s195Pat hk e v) ↔
    s195Cond s b cv hk v e' ∧ Φ (s195Pat hk e' v)
  have hp : s195Pat hk e v = s195Pat hk e' v :=
    s195Pat_congr hk fun t => he _ (Or.inl ⟨rfl, s195pt_lt hk t⟩)
  unfold s195Cond
  rw [hp]
  refine and_congr_left fun _ => forall_congr' fun u => forall₃_congr fun h1 h2 _ => ?_
  rw [he (u, v) (Or.inr ⟨rfl, h1, h2⟩)]

lemma s195_pat_iff (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) (v : Fin k) (a : s195P h) :
    s195Pat hk e v = a ↔ ∀ t ∈ (univ : Finset (Fin 6 ⊕ Fin h)),
      e ((fun t => (v, s195pt hk t)) t) = Sum.elim a.1 a.2 t := by
  constructor
  · rintro rfl t _
    cases t <;> rfl
  · intro H
    unfold s195Pat
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact H (.inl i) (mem_univ _)
    · exact H (.inr i) (mem_univ _)

open Classical in
lemma s195_card_J (a : s195P h) :
    ((univ : Finset (Fin k)).filter fun u =>
        (6 ≤ u.val ∧ u.val < s + 6) ∧ s195In b cv (u.val - 5) a).card ≤ s195γ s b cv a ∧
      (s + 6 ≤ k → ((univ : Finset (Fin k)).filter fun u =>
        (6 ≤ u.val ∧ u.val < s + 6) ∧ s195In b cv (u.val - 5) a).card = s195γ s b cv a) := by
  rw [s199c_card_fin (fun i => (6 ≤ i ∧ i < s + 6) ∧ s195In b cv (i - 5) a)]
  unfold s195γ
  constructor
  · refine card_le_card_of_injOn (fun i => i - 5) (fun i hi => ?_) (fun i hi i' hi' hii => ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hi.2.2⟩
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hi'
      simp only at hii
      omega
  · intro hs
    refine card_nbij' (fun i => i - 5) (fun j => j + 5) (fun i hi => ?_) (fun j hj => ?_)
      (fun i hi => ?_) (fun j hj => ?_)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨by omega, by omega⟩, hi.2.2⟩
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hj
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, Nat.add_sub_cancel]
      exact ⟨by omega, ⟨by omega, by omega⟩, hj.2⟩
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi
      simp only; omega
    · simp

open Classical in
/-- The probability of the condition at one point of `W₀` with a prescribed property of its
pattern. -/
lemma s195_pr_point (hk : h + 6 ≤ k) (hs : s + 6 ≤ k) {v : Fin k} (hv : s + 6 ≤ v.val)
    (Φ : s195P h → Prop) :
    pr (1 / 2) (fun e => s195Cond s b cv hk v e ∧ Φ (s195Pat hk e v)) =
      (1 / 2 : ℝ) ^ (h + 6) *
        ∑ a : s195P h, if Φ a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0 := by
  classical
  rw [s199_pr_partition (fun e => s195Pat hk e v), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases hΦ : Φ a
  · simp only [hΦ, ↓reduceIte]
    let J : Finset (Fin k) := univ.filter fun u =>
      (6 ≤ u.val ∧ u.val < s + 6) ∧ s195In b cv (u.val - 5) a
    have hiff : ∀ e : Fin k × Fin k → Bool, (s195Pat hk e v = a ∧ s195Cond s b cv hk v e ∧
        Φ (s195Pat hk e v)) ↔
        ((∀ t ∈ (univ : Finset (Fin 6 ⊕ Fin h)),
          e ((fun t => (v, s195pt hk t)) t) = Sum.elim a.1 a.2 t) ∧
         ∀ u ∈ J, e ((fun u => (u, v)) u) = (fun _ => false) u) := by
      intro e
      rw [← s195_pat_iff]
      constructor
      · rintro ⟨rfl, hc, -⟩
        exact ⟨rfl, fun u hu => hc u (mem_filter.1 hu).2.1.1 (mem_filter.1 hu).2.1.2
          (mem_filter.1 hu).2.2⟩
      · rintro ⟨hp, h2⟩
        refine ⟨hp, fun u h1 h1' hin => h2 u (mem_filter.2 ⟨mem_univ _, ⟨h1, h1'⟩, hp ▸ hin⟩),
          hp ▸ hΦ⟩
    rw [pr_congr hiff, pr_and (K := {q | q.1 = v ∧ q.2.val < h + 6})
      (K' := {q | q.2 = v ∧ 6 ≤ q.1.val ∧ q.1.val < s + 6})]
    · rw [s199_pr_forall_single _ _ ?_ _, s199_pr_forall_single _ _ ?_ (fun _ => false)]
      · congr 2
        · simp [add_comm]
        · exact (s195_card_J a).2 hs
      · intro u _ u' _ h; exact (Prod.mk.inj h).1
      · intro t _ t' _ h; exact s195pt_inj hk (Prod.mk.inj h).2
    · intro e e' he
      refine forall₂_congr fun t _ => ?_
      rw [he _ ⟨rfl, s195pt_lt hk t⟩]
    · intro e e' he
      refine forall₂_congr fun u hu => ?_
      have hu' := (mem_filter.1 hu).2.1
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
theorem s195_pr_gen (G : Fin 6 → Fin 6 → Bool) (hk : h + 6 ≤ k) (hs : s + 6 ≤ k)
    (Φ : Fin k → s195P h → Prop) :
    pr (1 / 2) (fun e => s195F0 s b G e ∧ ∀ v ∈ s199cW0 (s + 6),
        s195Cond s b cv hk v e ∧ Φ v (s195Pat hk e v)) =
      (1 / 2 : ℝ) ^ (6 * k + 6 * s) * ∏ v ∈ s199cW0 (s + 6),
        ((1 / 2 : ℝ) ^ (h + 6) * ∑ a : s195P h,
          if Φ v a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0) := by
  classical
  let K0 : Set (Fin k × Fin k) := ↑(s195KF k s)
  let K2 : Set (Fin k × Fin k) := ⋃ v ∈ s199cW0 (s + 6), s195Kv h s v
  have hD2 : Random.DependsOn (fun e => ∀ v ∈ s199cW0 (s + 6), s195Cond s b cv hk v e ∧
      Φ v (s195Pat hk e v)) K2 :=
    DependsOn.forall_finset _ _ _ fun v _ => s195_dep hk v (Φ v)
  have hD0 : Random.DependsOn (s195F0 s b G (k := k)) K0 := by
    intro e e' he
    refine forall₂_congr fun q hq => ?_
    rw [he q hq]
  have hd : Disjoint K0 K2 := by
    rw [Set.disjoint_left]
    rintro q h0 hq
    simp only [K2, Set.mem_iUnion] at hq
    obtain ⟨v, hv, hq⟩ := hq
    have hv' : s + 6 ≤ v.val := (mem_filter.1 hv).2
    rcases s195_mem_KF (mem_coe.1 h0) with h1 | h1 <;>
      rcases hq with ⟨rfl, h2⟩ | ⟨rfl, h2, h3⟩ <;> omega
  rw [pr_and hD0 hD2 hd]
  congr 1
  · unfold s195F0
    have := s199_pr_forall_single (ι := Fin k × Fin k) (s195KF k s) id (fun _ _ _ _ h => h)
      (s195fv b G)
    simp only [id] at this
    rw [this, s195_card_KF hs]
  · rw [pr_forall_finset _ _ _ fun v _ => s195_dep hk v (Φ v)]
    · exact prod_congr rfl fun v hv => s195_pr_point hk hs (mem_filter.1 hv).2 (Φ v)
    · intro v hv v' hv' hne
      have h1 := (mem_filter.1 hv).2
      have h2 := (mem_filter.1 hv').2
      rw [Set.disjoint_left]
      rintro q (⟨rfl, hq⟩ | ⟨rfl, -, hq⟩) (⟨hq', hq''⟩ | ⟨hq', -, hq''⟩)
      · exact hne hq'
      · omega
      · omega
      · exact hne hq'

/-- **`pr(Ω) = 2^{-(6k+6s)} τ^{k-s-6}`.** -/
theorem s195_pr_Ω (G : Fin 6 → Fin 6 → Bool) (hk : h + 6 ≤ k) (hs : s + 6 ≤ k) :
    pr (1 / 2) (s195Ω s b cv G hk) =
      (1 / 2 : ℝ) ^ (6 * k + 6 * s) * s195τ s b cv ^ (k - (s + 6)) := by
  classical
  have := s195_pr_gen (b := b) (cv := cv) G hk hs (fun _ a => s195Al a)
  rw [← s199c_card_W0 (k := k) (s + 6), ← prod_const]
  exact this

end prob

end Modal
