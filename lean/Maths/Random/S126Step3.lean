import Maths.Random.S126Prob

/-!
# S126, part 3: the second part of the event (the book's step 3)

`s126_pr_P_ge`: `Pr(s126P) ≥ 1 - s126eps n k c y`. With `N = n - (k + c + y)` outside points,
`a = 2^{-c}`, `b = 2^{-y}` and the means `μ₁ = N a (1 - b)`, `μ₂ = N (1 - a) b`,
`μ₃ = N (1 - a)(1 - b)` of the numbers of outside points that miss `C` but not `T`, miss `T`
but not `C`, and see both:

`s126eps = N 2^{-(c+y)} + 16/μ₁ + 16/μ₂ + 16/μ₃ + n (2^{-3μ₁/4} + 2^{-3μ₂/4} + 2^{-3μ₃/4})`.

The three counts are at least `3/4` of their means outside an event of probability
`16/μ₁ + 16/μ₂ + 16/μ₃` (Chebyshev, `s055_cheb`; the book uses Chernoff); given the three sets
(they depend only on the arrows from outside `U` into `C ∪ T`, `s055_pr_condition_mul`), every
point sees each of them outside an event of probability `n (2^{-3μ₁/4} + …)`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The means (`N` outside points). -/
noncomputable def s126μ1 (N c y : ℕ) : ℝ := N * ((1 / 2 : ℝ) ^ c * (1 - (1 / 2 : ℝ) ^ y))
noncomputable def s126μ2 (N c y : ℕ) : ℝ := N * ((1 - (1 / 2 : ℝ) ^ c) * (1 / 2 : ℝ) ^ y)
noncomputable def s126μ3 (N c y : ℕ) : ℝ := N * ((1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ y))

/-- The failure probability of step 3. -/
noncomputable def s126eps (n k c y : ℕ) : ℝ :=
  ((n - (k + c + y) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (c + y) +
    (16 / s126μ1 (n - (k + c + y)) c y + 16 / s126μ2 (n - (k + c + y)) c y +
      16 / s126μ3 (n - (k + c + y)) c y) +
    n * ((1 / 2 : ℝ) ^ (3 / 4 * s126μ1 (n - (k + c + y)) c y) +
      (1 / 2 : ℝ) ^ (3 / 4 * s126μ2 (n - (k + c + y)) c y) +
      (1 / 2 : ℝ) ^ (3 / 4 * s126μ3 (n - (k + c + y)) c y))

lemma s126_dep_row_false (v : Fin n) (Z : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ w ∈ Z, x (v, w) = false) ↑({v} ×ˢ Z) := by
  intro x y h
  have e : ∀ w ∈ Z, x (v, w) = y (v, w) := fun w hw => h _ (by simp [hw])
  exact ⟨fun hx w hw => by rw [← e w hw]; exact hx w hw,
    fun hy w hw => by rw [e w hw]; exact hy w hw⟩

lemma s126_dep_row_sees (v : Fin n) (Z : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => s055Sees x v Z) ↑({v} ×ˢ Z) := by
  have := (s126_dep_row_false v Z).not
  intro x y h
  have h1 := this x y h
  simp only [s055Sees]
  have e : ∀ x : Fin n × Fin n → Bool, (∃ w ∈ Z, x (v, w) = true) ↔
      ¬ ∀ w ∈ Z, x (v, w) = false := fun x => by
    simp only [not_forall, Bool.not_eq_false, exists_prop]
  rw [e x, e y]; exact h1

lemma s126_pr_sees (v : Fin n) (Z : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => s055Sees x v Z) = 1 - (1 / 2 : ℝ) ^ Z.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x : Fin n × Fin n → Bool => s055Sees x v Z)
  have h2 : pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s055Sees x v Z) =
      (1 / 2 : ℝ) ^ Z.card := by
    rw [show (1 / 2 : ℝ) ^ Z.card = (1 - 1 / 2 : ℝ) ^ Z.card by norm_num, ← s055_pr_noSee v Z]
    refine pr_congr fun x => ?_
    simp only [s055Sees, not_exists, not_and, Bool.not_eq_true]
  linarith

lemma s126_row_disj (v : Fin n) {Y Z : Finset (Fin n)} (h : Disjoint Y Z) :
    Disjoint (↑({v} ×ˢ Y) : Set (Fin n × Fin n)) ↑({v} ×ˢ Z) := by
  rw [Finset.disjoint_coe]
  exact Finset.disjoint_product.2 (Or.inr h)

lemma s126_rows_disj {v w : Fin n} (h : v ≠ w) (Y Z : Finset (Fin n)) :
    Disjoint (↑({v} ×ˢ Y) : Set (Fin n × Fin n)) ↑({w} ×ˢ Z) := by
  rw [Finset.disjoint_coe]
  exact Finset.disjoint_product.2 (Or.inl (Finset.disjoint_singleton.2 h))

/-- Chebyshev for events on the rows of the points of `R` (arrows into `Z`). -/
lemma s126_cheb (R Z : Finset (Fin n)) (A : Fin n → (Fin n × Fin n → Bool) → Prop)
    [∀ u, DecidablePred (A u)] (hdep : ∀ v, DependsOn (A v) ↑({v} ×ˢ Z)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ v, pr (1 / 2) (A v) = t) {s : ℝ} (hs : 0 < s) :
    pr (1 / 2) (fun x => s ≤ |((R.filter fun u => A u x).card : ℝ) - R.card * t|) ≤
      R.card * t / s ^ 2 := by
  refine s055_cheb (by norm_num) (by norm_num) R A ht0 (fun u _ => ht u) ?_ hs
  intro u _ w _ huw
  rw [pr_and (hdep u) (hdep w) (s126_rows_disj huw Z Z), ht u, ht w, sq]

lemma s126_half_pow_le {m : ℕ} {r : ℝ} (h : r ≤ m) : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ r := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h

/-- **Step 3**: `Pr(s126P) ≥ 1 - s126eps`. -/
theorem s126_pr_P_ge {k c y : ℕ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hN : k + c + y < n)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    1 - s126eps n k c y ≤ pr (1 / 2) (s126P ω) := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s126_cfg hω
  set U := s062U ω with hUdef
  set O := Uᶜ with hOdef
  set C := ω 1
  set T := ω 2
  set N := n - (k + c + y) with hNdef
  have hO : O.card = N := by
    rw [hOdef, card_compl, Fintype.card_fin, s062_card_U hω, s126_t]
  -- the probabilities
  have ha0 : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ c ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ = 1 / 2 := by norm_num
  have hb0 : (1 / 2 : ℝ) ^ y ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ y ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hy
      _ = 1 / 2 := by norm_num
  have ha1 : (0 : ℝ) < (1 / 2) ^ c := by positivity
  have hb1 : (0 : ℝ) < (1 / 2) ^ y := by positivity
  set t1 := (1 / 2 : ℝ) ^ c * (1 - (1 / 2 : ℝ) ^ y) with ht1
  set t2 := (1 - (1 / 2 : ℝ) ^ c) * (1 / 2 : ℝ) ^ y with ht2
  set t3 := (1 - (1 / 2 : ℝ) ^ c) * (1 - (1 / 2 : ℝ) ^ y) with ht3
  have ht10 : 0 < t1 := mul_pos ha1 (by linarith)
  have ht20 : 0 < t2 := mul_pos (by linarith) hb1
  have ht30 : 0 < t3 := mul_pos (by linarith) (by linarith)
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set μ1 := s126μ1 N c y with hμ1
  set μ2 := s126μ2 N c y with hμ2
  set μ3 := s126μ3 N c y with hμ3
  have hμ1e : μ1 = O.card * t1 := by rw [hO]; rfl
  have hμ2e : μ2 = O.card * t2 := by rw [hO]; rfl
  have hμ3e : μ3 = O.card * t3 := by rw [hO]; rfl
  have hμ10 : 0 < μ1 := by rw [hμ1e, hO]; positivity
  have hμ20 : 0 < μ2 := by rw [hμ2e, hO]; positivity
  have hμ30 : 0 < μ3 := by rw [hμ3e, hO]; positivity
  -- the row events
  let A1 : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x =>
    (∀ w ∈ C, x (v, w) = false) ∧ s055Sees x v T
  let A2 : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x =>
    s055Sees x v C ∧ ∀ w ∈ T, x (v, w) = false
  let A3 : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x =>
    s055Sees x v C ∧ s055Sees x v T
  have dep : ∀ (v : Fin n) (B1 B2 : (Fin n × Fin n → Bool) → Prop), DependsOn B1 ↑({v} ×ˢ C) →
      DependsOn B2 ↑({v} ×ˢ T) → DependsOn (fun x => B1 x ∧ B2 x) ↑({v} ×ˢ (C ∪ T)) := by
    intro v B1 B2 h1 h2
    refine (h1.and h2).mono ?_
    intro i hi
    simp only [Set.mem_union, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hi ⊢
    rcases hi with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a, mem_union_left _ b⟩
    · exact ⟨a, mem_union_right _ b⟩
  have dA1 : ∀ v : Fin n, DependsOn (A1 v) ↑({v} ×ˢ (C ∪ T)) := fun v =>
    dep v _ _ (s126_dep_row_false v C) (s126_dep_row_sees v T)
  have dA2 : ∀ v : Fin n, DependsOn (A2 v) ↑({v} ×ˢ (C ∪ T)) := fun v =>
    dep v _ _ (s126_dep_row_sees v C) (s126_dep_row_false v T)
  have dA3 : ∀ v : Fin n, DependsOn (A3 v) ↑({v} ×ˢ (C ∪ T)) := fun v =>
    dep v _ _ (s126_dep_row_sees v C) (s126_dep_row_sees v T)
  have pnoSee : ∀ v (Z : Finset (Fin n)),
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w ∈ Z, x (v, w) = false) =
        (1 / 2 : ℝ) ^ Z.card := fun v Z => by
    rw [s055_pr_noSee]; norm_num
  have pA1 : ∀ v, pr (1 / 2) (A1 v) = t1 := fun v => by
    rw [pr_and (s126_dep_row_false v C) (s126_dep_row_sees v T) (s126_row_disj v d12), pnoSee,
      s126_pr_sees, c1, c2]
  have pA2 : ∀ v, pr (1 / 2) (A2 v) = t2 := fun v => by
    rw [pr_and (s126_dep_row_sees v C) (s126_dep_row_false v T) (s126_row_disj v d12), pnoSee,
      s126_pr_sees, c1, c2]
  have pA3 : ∀ v, pr (1 / 2) (A3 v) = t3 := fun v => by
    rw [pr_and (s126_dep_row_sees v C) (s126_dep_row_sees v T) (s126_row_disj v d12),
      s126_pr_sees, s126_pr_sees, c1, c2]
  -- the failure events
  let E0 : (Fin n × Fin n → Bool) → Prop := fun x => ∃ v ∈ O, ∀ w ∈ C ∪ T, x (v, w) = false
  let E1 : (Fin n × Fin n → Bool) → Prop := fun x =>
    O.card * t1 / 4 ≤ |((O.filter fun u => A1 u x).card : ℝ) - O.card * t1|
  let E2 : (Fin n × Fin n → Bool) → Prop := fun x =>
    O.card * t2 / 4 ≤ |((O.filter fun u => A2 u x).card : ℝ) - O.card * t2|
  let E3 : (Fin n × Fin n → Bool) → Prop := fun x =>
    O.card * t3 / 4 ≤ |((O.filter fun u => A3 u x).card : ℝ) - O.card * t3|
  let g : (Fin n × Fin n → Bool) → Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
    fun x => (O.filter fun u => A1 u x, O.filter fun u => A2 u x, O.filter fun u => A3 u x)
  let Gd : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Prop := fun a =>
    a.1 ⊆ O ∧ a.2.1 ⊆ O ∧ a.2.2 ⊆ O ∧ 3 / 4 * μ1 < a.1.card ∧ 3 / 4 * μ2 < a.2.1.card ∧
      3 / 4 * μ3 < a.2.2.card
  let F : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop :=
    fun a x => ∃ u ∈ (univ : Finset (Fin n)), (∀ w ∈ a.1, x (u, w) = false) ∨
      (∀ w ∈ a.2.1, x (u, w) = false) ∨ (∀ w ∈ a.2.2, x (u, w) = false)
  let E4 : (Fin n × Fin n → Bool) → Prop := fun x => True ∧ Gd (g x) ∧ F (g x) x
  -- the implication
  have himp : ∀ x, ¬ s126P ω x → E0 x ∨ E1 x ∨ E2 x ∨ E3 x ∨ E4 x := by
    intro x hP
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n0, n1, n2, n3, n4⟩ := hno
    apply hP
    have big : ∀ (m μ : ℝ), ¬ μ / 4 ≤ |m - μ| → 3 / 4 * μ < m := fun m μ h => by
      push Not at h
      have := neg_abs_le (m - μ)
      linarith
    have hG : Gd (g x) := by
      refine ⟨filter_subset _ _, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩
      · rw [hμ1e]; exact big _ _ n1
      · rw [hμ2e]; exact big _ _ n2
      · rw [hμ3e]; exact big _ _ n3
    have hF : ¬ F (g x) x := fun h => n4 ⟨trivial, hG, h⟩
    have sees_of : ∀ u (X Y : Finset (Fin n)), X ⊆ Y → ¬ (∀ w ∈ X, x (u, w) = false) →
        s055Sees x u Y := by
      intro u X Y hXY h
      push Not at h
      obtain ⟨w, hw, hx⟩ := h
      exact ⟨w, hXY hw, by simpa using hx⟩
    refine ⟨fun v hv => ?_, fun u => ?_⟩
    · have : ¬ ∀ w ∈ C ∪ T, x (v, w) = false := fun h => n0 ⟨v, mem_compl.2 hv, h⟩
      push Not at this
      obtain ⟨w, hw, hx⟩ := this
      rcases mem_union.1 hw with h | h
      · exact Or.inl ⟨w, h, by simpa using hx⟩
      · exact Or.inr ⟨w, h, by simpa using hx⟩
    · simp only [F, not_exists, not_or, mem_univ, true_and] at hF
      obtain ⟨f1, f2, f3⟩ := hF u
      refine ⟨sees_of u _ _ ?_ f1, sees_of u _ _ ?_ f2, sees_of u _ _ ?_ f3⟩
      · intro v hv
        simp only [g, mem_filter, A1] at hv
        simp only [s126V1, mem_filter]
        exact ⟨hv.1, hv.2.1⟩
      · intro v hv
        simp only [g, mem_filter, A2] at hv
        simp only [s126V2, mem_filter]
        exact ⟨hv.1, hv.2.2⟩
      · intro v hv
        simp only [g, mem_filter, A3] at hv
        simp only [s126Ar, mem_filter]
        exact ⟨hv.1, hv.2⟩
  -- the bounds
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have b0 : pr (1 / 2) E0 ≤ N * (1 / 2 : ℝ) ^ (c + y) := by
    refine (pr_exists_le hp0 hp1 O _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun v _ => pnoSee v (C ∪ T), sum_const, hO, nsmul_eq_mul,
      card_union_of_disjoint d12, c1, c2]
  have b1 : pr (1 / 2) E1 ≤ 16 / μ1 := by
    have hpos : (0 : ℝ) < O.card * t1 / 4 := by rw [hO]; positivity
    refine (s126_cheb O (C ∪ T) A1 dA1 ht10.le pA1 hpos).trans (le_of_eq ?_)
    rw [hμ1e]
    have : (0 : ℝ) < O.card * t1 := by linarith
    field_simp; ring
  have b2 : pr (1 / 2) E2 ≤ 16 / μ2 := by
    have hpos : (0 : ℝ) < O.card * t2 / 4 := by rw [hO]; positivity
    refine (s126_cheb O (C ∪ T) A2 dA2 ht20.le pA2 hpos).trans (le_of_eq ?_)
    rw [hμ2e]
    have : (0 : ℝ) < O.card * t2 := by linarith
    field_simp; ring
  have b3 : pr (1 / 2) E3 ≤ 16 / μ3 := by
    have hpos : (0 : ℝ) < O.card * t3 / 4 := by rw [hO]; positivity
    refine (s126_cheb O (C ∪ T) A3 dA3 ht30.le pA3 hpos).trans (le_of_eq ?_)
    rw [hμ3e]
    have : (0 : ℝ) < O.card * t3 := by linarith
    field_simp; ring
  -- the conditioning
  set K : Set (Fin n × Fin n) := {i | i.1 ∈ O ∧ (i.2 ∈ C ∨ i.2 ∈ T)} with hK
  have b4 : pr (1 / 2) E4 ≤ n * ((1 / 2 : ℝ) ^ (3 / 4 * μ1) + (1 / 2 : ℝ) ^ (3 / 4 * μ2) +
      (1 / 2 : ℝ) ^ (3 / 4 * μ3)) := by
    have h := s055_pr_condition_mul hp0 hp1 (K := K) (fun _ => True) (fun _ _ _ => Iff.rfl) g
      ?_ Gd F ?_ (ε := n * ((1 / 2 : ℝ) ^ (3 / 4 * μ1) + (1 / 2 : ℝ) ^ (3 / 4 * μ2) +
      (1 / 2 : ℝ) ^ (3 / 4 * μ3))) (by positivity) ?_
    · rw [pr_true, one_mul] at h; exact h
    · -- `g` depends on the arrows from `O` into `C ∪ T`
      intro x y hxy
      have e : ∀ v ∈ O, ∀ w, (w ∈ C ∨ w ∈ T) → x (v, w) = y (v, w) := fun v hv w hw =>
        hxy (v, w) ⟨hv, hw⟩
      have eF : ∀ v ∈ O, ∀ Z : Finset (Fin n), (Z = C ∨ Z = T) →
          ((∀ w ∈ Z, x (v, w) = false) ↔ ∀ w ∈ Z, y (v, w) = false) := by
        intro v hv Z hZ
        have e' : ∀ w ∈ Z, x (v, w) = y (v, w) := fun w hw => e v hv w (by
          rcases hZ with rfl | rfl
          · exact Or.inl hw
          · exact Or.inr hw)
        exact ⟨fun h w hw => by rw [← e' w hw]; exact h w hw,
          fun h w hw => by rw [e' w hw]; exact h w hw⟩
      have eS : ∀ v ∈ O, ∀ Z : Finset (Fin n), (Z = C ∨ Z = T) →
          (s055Sees x v Z ↔ s055Sees y v Z) := by
        intro v hv Z hZ
        have := eF v hv Z hZ
        simp only [s055Sees]
        constructor
        · intro h; by_contra h'; push Not at h'
          have : ∀ w ∈ Z, x (v, w) = false := (eF v hv Z hZ).2 (by simpa using h')
          obtain ⟨w, hw, hx⟩ := h; rw [this w hw] at hx; exact Bool.false_ne_true hx
        · intro h; by_contra h'; push Not at h'
          have : ∀ w ∈ Z, y (v, w) = false := (eF v hv Z hZ).1 (by simpa using h')
          obtain ⟨w, hw, hx⟩ := h; rw [this w hw] at hx; exact Bool.false_ne_true hx
      simp only [g, Prod.mk.injEq]
      refine ⟨Finset.filter_congr fun v hv => ?_, Finset.filter_congr fun v hv => ?_,
        Finset.filter_congr fun v hv => ?_⟩
      · exact and_congr (eF v hv C (Or.inl rfl)) (eS v hv T (Or.inr rfl))
      · exact and_congr (eS v hv C (Or.inl rfl)) (eF v hv T (Or.inr rfl))
      · exact and_congr (eS v hv C (Or.inl rfl)) (eS v hv T (Or.inr rfl))
    · -- `F a` depends on arrows that end in `O`
      intro a ha x y hxy
      obtain ⟨s1, s2, s3, -, -, -⟩ := ha
      have hU : ∀ w ∈ O, w ∉ C ∧ w ∉ T := fun w hw =>
        ⟨fun h => (mem_compl.1 hw) (s062_sub_U ω 1 h), fun h => (mem_compl.1 hw) (s062_sub_U ω 2 h)⟩
      have e : ∀ u, ∀ w ∈ O, x (u, w) = y (u, w) := fun u w hw => hxy (u, w) (by
        intro hK'
        rcases hK'.2 with h | h
        · exact (hU w hw).1 h
        · exact (hU w hw).2 h)
      have eF : ∀ u (Z : Finset (Fin n)), Z ⊆ O →
          ((∀ w ∈ Z, x (u, w) = false) ↔ ∀ w ∈ Z, y (u, w) = false) := fun u Z hZ =>
        ⟨fun h w hw => by rw [← e u w (hZ hw)]; exact h w hw,
          fun h w hw => by rw [e u w (hZ hw)]; exact h w hw⟩
      simp only [F]
      exact exists_congr fun u => and_congr Iff.rfl
        (or_congr (eF u _ s1) (or_congr (eF u _ s2) (eF u _ s3)))
    · -- the bound for a fixed value
      intro a ha
      obtain ⟨-, -, -, h1, h2, h3⟩ := ha
      refine (pr_exists_le hp0 hp1 univ _).trans ?_
      calc ∑ u : Fin n, pr (1 / 2) (fun x => (∀ w ∈ a.1, x (u, w) = false) ∨
            (∀ w ∈ a.2.1, x (u, w) = false) ∨ (∀ w ∈ a.2.2, x (u, w) = false))
          ≤ ∑ _u : Fin n, ((1 / 2 : ℝ) ^ (3 / 4 * μ1) + (1 / 2 : ℝ) ^ (3 / 4 * μ2) +
              (1 / 2 : ℝ) ^ (3 / 4 * μ3)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            refine (pr_or_le hp0 hp1 _ _).trans ?_
            rw [add_assoc]
            refine add_le_add ?_ ((pr_or_le hp0 hp1 _ _).trans (add_le_add ?_ ?_))
            · rw [pnoSee]; exact s126_half_pow_le h1.le
            · rw [pnoSee]; exact s126_half_pow_le h2.le
            · rw [pnoSee]; exact s126_half_pow_le h3.le
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- assemble
  have hnot : pr (1 / 2) (fun x => ¬ s126P ω x) ≤ s126eps n k c y := by
    calc pr (1 / 2) (fun x => ¬ s126P ω x)
        ≤ pr (1 / 2) (fun x => E0 x ∨ E1 x ∨ E2 x ∨ E3 x ∨ E4 x) := pr_mono hp0 hp1 himp
      _ ≤ pr (1 / 2) E0 + (pr (1 / 2) E1 + (pr (1 / 2) E2 + (pr (1 / 2) E3 + pr (1 / 2) E4))) := by
          refine (pr_or_le hp0 hp1 _ _).trans (add_le_add le_rfl ?_)
          refine (pr_or_le hp0 hp1 _ _).trans (add_le_add le_rfl ?_)
          refine (pr_or_le hp0 hp1 _ _).trans (add_le_add le_rfl ?_)
          exact pr_or_le hp0 hp1 _ _
      _ ≤ s126eps n k c y := by
          unfold s126eps
          rw [← hNdef]
          linarith
  have := pr_add_not (p := (1 / 2 : ℝ)) (s126P ω)
  linarith

end Modal.Random
