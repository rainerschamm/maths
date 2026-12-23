import Maths.Random.S126Frame

/-!
# S126, part 2: the probability of the good event of one configuration

* `s126_pr_good`: `Pr(good) = Pr(s126G) Pr(s126P)`, since the two parts depend on disjoint sets
  of arrows (`s126G` on arrows that end in `U` and do not go from outside `U` into `C ∪ T`;
  `s126P` on the arrows from outside `U` into `C ∪ T` and the arrows that end outside `U`).
* `s126_pr_G_ge`: `Pr(s126G) ≥ 2^{-α} (1 - 2^{-y})^{2t} (1 - 2^{-k})^{n-t}` when `y ≤ k, c`
  (`α = k² + ck + y(c + y)`, `t = k + c + y`).
* `s126_pr_P_ge`: `Pr(s126P) ≥ 1 - s126eps n k c y`, the book's step 3 with Chebyshev in place of
  Chernoff: the counts of the outside points that miss `C` but not `T`, miss `T` but not `C`,
  and see both, are at least `3/4` of their means `μ₁, μ₂, μ₃` except with probability
  `16/μ₁ + 16/μ₂ + 16/μ₃`; given these sets (they depend only on the arrows from outside `U`
  into `C ∪ T`), every point sees each of them except with probability
  `n (2^{-3μ₁/4} + 2^{-3μ₂/4} + 2^{-3μ₃/4})`; and an outside point misses `C ∪ T` with
  probability `2^{-(c+y)}`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-! ## The two parts are independent -/

/-- The arrows of `s126G`. -/
def s126K1 (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ s062U ω ∧ (i.1 ∈ s062U ω ∨ i.2 ∈ ω 0)}

/-- The arrows of `s126P`. -/
def s126K2 (ω : Fin 3 → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∉ s062U ω ∨ (i.1 ∉ s062U ω ∧ (i.2 ∈ ω 1 ∨ i.2 ∈ ω 2))}

lemma s126_K_disj {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) : Disjoint (s126K1 ω) (s126K2 ω) := by
  obtain ⟨-, -, -, d01, d02, -⟩ := s126_cfg hω
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ ⟨h1, h2⟩ h3
  simp only [s126K2, Set.mem_ofPred_eq] at h3
  rcases h3 with h3 | ⟨h3, h4⟩
  · exact h3 h1
  · rcases h2 with h2 | h2
    · exact h3 h2
    · rcases h4 with h4 | h4
      · exact Finset.disjoint_left.1 d01 h2 h4
      · exact Finset.disjoint_left.1 d02 h2 h4

lemma s126_G_dep (ω : Fin 3 → Finset (Fin n)) : DependsOn (s126G ω) (s126K1 ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s126K1 ω, x i = y i) →
      s126G ω x → s126G ω y := by
    intro x y h ⟨h1, h2, h3, h4⟩
    have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
    have tr : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, (u, w) ∈ s126K1 ω) → s055Sees x u X →
        s055Sees y u X := by
      rintro u X hX ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h _ (hX w hw)]; exact hx⟩
    refine ⟨fun i hi => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have hiU : i ∈ s062U ω ×ˢ s062U ω := (s126_valid (n := n) 0 0 0).A_sub ω hi
      rw [mem_product] at hiU
      rw [← h i ⟨hiU.2, Or.inl hiU.1⟩]; exact h1 i hi
    · exact tr v _ (fun w hw => ⟨sU 0 hw, Or.inr hw⟩) (h2 v hv)
    · have hvU : v ∈ s062U ω := by
        rcases mem_union.1 hv with h | h
        · exact sU 0 h
        · exact sU 1 h
      exact ⟨tr v _ (fun w hw => ⟨sU 1 hw, Or.inl hvU⟩) (h3 v hv).1,
        tr v _ (fun w hw => ⟨sU 2 hw, Or.inl hvU⟩) (h3 v hv).2⟩
    · exact tr v _ (fun w hw => ⟨sU 0 hw, Or.inr hw⟩) (h4 v hv)
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

lemma s126_P_dep (ω : Fin 3 → Finset (Fin n)) : DependsOn (s126P ω) (s126K2 ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s126K2 ω, x i = y i) →
      s126P ω x → s126P ω y := by
    intro x y h ⟨h1, h2⟩
    have hCT : ∀ v, v ∉ s062U ω → ∀ a : Fin 3, a ≠ 0 → ∀ w ∈ ω a, x (v, w) = y (v, w) := by
      intro v hv a ha w hw
      refine h _ (Or.inr ⟨hv, ?_⟩)
      fin_cases a
      · exact absurd rfl ha
      · exact Or.inl hw
      · exact Or.inr hw
    have eS : ∀ v, v ∉ s062U ω → ∀ a : Fin 3, a ≠ 0 →
        (s055Sees x v (ω a) ↔ s055Sees y v (ω a)) := by
      intro v hv a ha
      constructor
      · rintro ⟨w, hw, hx⟩; exact ⟨w, hw, by rw [← hCT v hv a ha w hw]; exact hx⟩
      · rintro ⟨w, hw, hx⟩; exact ⟨w, hw, by rw [hCT v hv a ha w hw]; exact hx⟩
    have eF : ∀ v, v ∉ s062U ω → ∀ a : Fin 3, a ≠ 0 →
        ((∀ w ∈ ω a, x (v, w) = false) ↔ (∀ w ∈ ω a, y (v, w) = false)) := by
      intro v hv a ha
      constructor
      · intro hx w hw; rw [← hCT v hv a ha w hw]; exact hx w hw
      · intro hy w hw; rw [hCT v hv a ha w hw]; exact hy w hw
    have e1 : s126V1 ω x = s126V1 ω y := by
      ext v; simp only [s126V1, mem_filter, mem_compl]
      exact and_congr_right fun hv => eF v hv 1 (by decide)
    have e2 : s126V2 ω x = s126V2 ω y := by
      ext v; simp only [s126V2, mem_filter, mem_compl]
      exact and_congr_right fun hv => eF v hv 2 (by decide)
    have e3 : s126Ar ω x = s126Ar ω y := by
      ext v; simp only [s126Ar, mem_filter, mem_compl]
      exact and_congr_right fun hv => and_congr (eS v hv 1 (by decide)) (eS v hv 2 (by decide))
    have out : ∀ u (X : Finset (Fin n)), X ⊆ (s062U ω)ᶜ → s055Sees x u X → s055Sees y u X := by
      rintro u X hX ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h _ (Or.inl (Finset.mem_compl.1 (hX hw)))]; exact hx⟩
    refine ⟨fun v hv => ?_, fun u => ?_⟩
    · rcases h1 v hv with h | h
      · exact Or.inl ((eS v hv 1 (by decide)).1 h)
      · exact Or.inr ((eS v hv 2 (by decide)).1 h)
    · obtain ⟨a1, a2, a3⟩ := h2 u
      rw [← e1, ← e2, ← e3]
      exact ⟨out u _ (fun w hw => (mem_filter.1 hw).1) a1,
        out u _ (fun w hw => (mem_filter.1 hw).1) a2, out u _ (fun w hw => by
          simp only [s126Ar, mem_filter] at hw; exact hw.1) a3⟩
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

/-- **The two parts are independent.** -/
theorem s126_pr_good {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    pr (1 / 2) (s126Good ω) = pr (1 / 2) (s126G ω) * pr (1 / 2) (s126P ω) :=
  pr_and (s126_G_dep ω) (s126_P_dep ω) (s126_K_disj hω)

/-! ## The first part -/

/-- The sets that the requirements of a point look into (slot `0`: `C` for points of `S ∪ C`,
else `S`; slot `1`: `T`, for points of `S ∪ C`). -/
def s126X (ω : Fin 3 → Finset (Fin n)) (uj : Fin n × Fin 2) : Finset (Fin n) :=
  if uj.1 ∈ ω 0 ∪ ω 1 then (if uj.2 = 0 then ω 1 else ω 2) else ω 0

def s126J (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin 2) :=
  univ.filter fun uj => uj.2 = 0 ∨ uj.1 ∈ ω 0 ∪ ω 1

lemma s126_G_iff {ω : Fin 3 → Finset (Fin n)} (d02 : Disjoint (ω 0) (ω 2))
    (d12 : Disjoint (ω 1) (ω 2)) (x : Fin n × Fin n → Bool) :
    s126G ω x ↔ (∀ i ∈ s062A15831 ω, x i = false) ∧
      ∀ uj ∈ s126J ω, ∃ i ∈ {uj.1} ×ˢ s126X ω uj, x i = true := by
  have hsee : ∀ u (X : Finset (Fin n)), s055Sees x u X ↔ ∃ i ∈ {u} ×ˢ X, x i = true := by
    intro u X
    constructor
    · rintro ⟨w, hw, hx⟩; exact ⟨(u, w), by simp [hw], hx⟩
    · rintro ⟨⟨a, b⟩, hi, hx⟩
      simp only [mem_product, mem_singleton] at hi
      obtain ⟨rfl, hb⟩ := hi
      exact ⟨b, hb, hx⟩
  have hU : ∀ v, v ∉ s062U ω ↔ v ∉ ω 0 ∪ ω 1 ∧ v ∉ ω 2 := fun v => by
    rw [s062_mem_U3]; simp only [mem_union]; tauto
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun ⟨u, j⟩ huj => ?_⟩
    simp only [s126J, mem_filter, mem_univ, true_and] at huj
    rw [← hsee]
    simp only [s126X]
    by_cases hu : u ∈ ω 0 ∪ ω 1
    · simp only [hu, ite_true]
      split_ifs
      · exact (h3 u hu).1
      · exact (h3 u hu).2
    · simp only [hu, ite_false]
      by_cases hT : u ∈ ω 2
      · exact h4 u hT
      · exact h2 u ((hU u).2 ⟨hu, hT⟩)
  · rintro ⟨h1, h2⟩
    have g : ∀ u (j : Fin 2), (j = 0 ∨ u ∈ ω 0 ∪ ω 1) → s055Sees x u (s126X ω (u, j)) :=
      fun u j h => (hsee u _).2
        (h2 (u, j) (by simp only [s126J, mem_filter, mem_univ, true_and]; exact h))
    refine ⟨h1, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have := g v 0 (Or.inl rfl)
      simpa [s126X, ((hU v).1 hv).1] using this
    · have a := g v 0 (Or.inr hv)
      have b := g v 1 (Or.inr hv)
      simp only [s126X, hv, ite_true] at a b
      exact ⟨a, b⟩
    · have hv' : v ∉ ω 0 ∪ ω 1 := fun h => by
        rcases mem_union.1 h with h | h
        · exact Finset.disjoint_left.1 d02 h hv
        · exact Finset.disjoint_left.1 d12 h hv
      have := g v 0 (Or.inl rfl)
      simpa [s126X, hv'] using this

lemma s126_e0 (n k c y : ℕ) :
    s062e0 (1 - 1 / 2) (s126D n k c y).s (s126D n k c y).rq = 1 - (1 - 1 / 2 : ℝ) ^ k := by
  simp [s062e0, s126D]

lemma s126_t (n k c y : ℕ) : ∑ a, (s126D n k c y).s a = k + c + y := by
  simp [s126D, Fin.sum_univ_three]

lemma s126_card_A {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    (s062A15831 ω).card = k ^ 2 + c * k + y * (c + y) :=
  s062_card_A15831 (s126_cfg15831 hω)

/-- **The probability of the first part**, from below. -/
theorem s126_pr_G_ge {k c y : ℕ} (hyk : y ≤ k) (hyc : y ≤ c) {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    (1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * (c + y)) *
      (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * (k + c + y)) *
      (1 - (1 - 1 / 2 : ℝ) ^ k) ^ (n - (k + c + y)) ≤ pr (1 / 2) (s126G ω) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 ≤ q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s126_cfg hω
  set Hs : Fin n × Fin 2 → Finset (Fin n × Fin n) := fun uj => {uj.1} ×ˢ s126X ω uj
  have hpr : pr (1 / 2) (s126G ω) =
      q ^ (s062A15831 ω).card * ∏ uj ∈ s126J ω, (1 - q ^ (Hs uj).card) := by
    rw [← pr_req (s062A15831 ω) (s126J ω) Hs ?_ ?_]
    · exact pr_congr fun x => s126_G_iff d02 d12 x
    · intro uj huj
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s126X, mem_product, mem_singleton] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [s062A15831, mem_union, mem_product] at h1
      split_ifs at h2 with hu hj
      · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨a1, -⟩
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact Finset.disjoint_left.1 d01 b1 h2
        · rcases mem_union.1 hu with hu | hu
          · exact Finset.disjoint_left.1 d02 hu a1
          · exact Finset.disjoint_left.1 d12 hu a1
      · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨a1, -⟩
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d02 b1 h2
        · rcases mem_union.1 hu with hu | hu
          · exact Finset.disjoint_left.1 d02 hu a1
          · exact Finset.disjoint_left.1 d12 hu a1
      · rcases h1 with (⟨a1, -⟩ | ⟨a1, -⟩) | ⟨-, b1 | b1⟩
        · exact hu (mem_union_left _ a1)
        · exact hu (mem_union_right _ a1)
        · exact Finset.disjoint_left.1 d01 h2 b1
        · exact Finset.disjoint_left.1 d02 h2 b1
    · rintro ⟨u, j⟩ h ⟨u', j'⟩ h' hne
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s126X, mem_product, mem_singleton] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      have hj : j ≠ j' := fun e => hne (by rw [e])
      simp only [s126J, mem_filter, mem_univ, true_and] at h h'
      by_cases hu : a ∈ ω 0 ∪ ω 1
      · simp only [hu, ite_true] at h1 h2
        fin_cases j <;> fin_cases j' <;> simp at hj h1 h2
        · exact Finset.disjoint_left.1 d12 h1 h2
        · exact Finset.disjoint_left.1 d12 h2 h1
      · simp only [hu, or_false] at h h'
        exact hj (h.trans h'.symm)
  rw [hpr, s126_card_A hω, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  set J := s126J ω
  set f : Fin n × Fin 2 → ℝ := fun uj => 1 - q ^ (Hs uj).card
  have hfy : ∀ uj, 1 - q ^ y ≤ f uj := by
    intro uj
    simp only [f, Hs, card_product, card_singleton, one_mul, s126X]
    have : y ≤ (if uj.1 ∈ ω 0 ∪ ω 1 then (if uj.2 = 0 then ω 1 else ω 2) else ω 0).card := by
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
            rw [card_product, s062_card_U hω, card_univ, Fintype.card_fin, s126_t]; ring
    have hy0 : 0 ≤ 1 - q ^ y := by have := pow_le_one₀ hq0 hq1 (n := y); linarith
    have hy1 : 1 - q ^ y ≤ 1 := by have := pow_nonneg hq0 y; linarith
    calc (1 - q ^ y) ^ (2 * (k + c + y))
        ≤ (1 - q ^ y) ^ (J.filter (fun uj => uj.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hy0 hy1 hcard
      _ = ∏ _uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), (1 - q ^ y) := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) fun uj _ => hfy uj
  have hout : ∏ uj ∈ J.filter (fun uj => uj.1 ∉ s062U ω), f uj =
      (1 - q ^ k) ^ (n - (k + c + y)) := by
    have hU : ∀ u, u ∉ s062U ω → u ∉ ω 0 ∪ ω 1 := fun u hu h => by
      rcases mem_union.1 h with h | h
      · exact hu (s062_sub_U ω 0 h)
      · exact hu (s062_sub_U ω 1 h)
    have e : J.filter (fun uj => uj.1 ∉ s062U ω) = (univ \ s062U ω) ×ˢ {(0 : Fin 2)} := by
      ext ⟨u, j⟩
      simp only [J, s126J, mem_filter, mem_univ, true_and, mem_product, mem_sdiff,
        mem_singleton]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨hu, h.resolve_right (hU u hu)⟩
      · rintro ⟨hu, rfl⟩
        exact ⟨Or.inl rfl, hu⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - (k + c + y) := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω, s126_t]
    rw [Finset.prod_congr rfl fun u hu => ?_, prod_const, hcardV]
    have hu : u ∉ s062U ω := (mem_sdiff.1 hu).2
    simp only [f, Hs, s126X, card_product, card_singleton, one_mul, prod_singleton, hU u hu,
      ite_false, c0]
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (by
    have := pow_le_one₀ hq0 hq1 (n := k); linarith) _)

end Modal.Random
