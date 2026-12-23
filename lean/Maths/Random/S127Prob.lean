import Maths.Random.S127Frame

/-!
# S127, part 2: the probability of the good event of one configuration

* `s127_pr_good`: `Pr(good) = Pr(s127G) Pr(s126P)`: `s127G` depends on arrows that end in `U`
  and do not go from outside `U` into `C ∪ T` (the set `s126K1` of Theorem 126), `s126P` on the
  others (`s126K2`).
* `s127_pr_G_ge`: `Pr(s127G) ≥ 2^{-α} (1 - 2^{-y})^{2t} (1 - 2^{-k})^{n-t}` when `y ≤ k, c`
  (`α = k² + ck + y(c + y)`, `t = k + c + y`), as for Theorem 126.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

lemma s127_G_dep (ω : Fin 3 → Finset (Fin n)) : DependsOn (s127G ω) (s126K1 ω) := by
  have key : ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ s126K1 ω, x i = y i) →
      s127G ω x → s127G ω y := by
    intro x y h ⟨h1, h2, h3, h4, h5⟩
    have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
    have tr : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, (u, w) ∈ s126K1 ω) → s055Sees x u X →
        s055Sees y u X := by
      rintro u X hX ⟨w, hw, hx⟩
      exact ⟨w, hw, by rw [← h _ (hX w hw)]; exact hx⟩
    refine ⟨fun i hi => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have hiU := mem_product.1 (s127_A_sub ω hi)
      rw [← h i ⟨hiU.2, Or.inl hiU.1⟩]; exact h1 i hi
    · exact tr v _ (fun w hw => ⟨sU 0 hw, Or.inr hw⟩) (h2 v hv)
    · exact tr v _ (fun w hw => ⟨sU 1 hw, Or.inl hv⟩) (h3 v hv)
    · exact tr v _ (fun w hw => ⟨sU 2 hw, Or.inl (sU 0 hv)⟩) (h4 v hv)
    · exact tr v _ (fun w hw => ⟨sU 0 hw, Or.inr hw⟩) (h5 v hv)
  intro x y h
  exact ⟨key x y h, key y x fun i hi => (h i hi).symm⟩

/-- **The two parts are independent.** -/
theorem s127_pr_good {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s127D n k c y).s) :
    pr (1 / 2) (s127Good ω) = pr (1 / 2) (s127G ω) * pr (1 / 2) (s126P ω) :=
  pr_and (s127_G_dep ω) (s126_P_dep ω) (s126_K_disj (s127_cfg126 hω))

/-! ## The first part -/

/-- The sets that the requirements of a point look into (slot `0`: `C` for points of `U`, else
`S`; slot `1`: `T` for points of `S`, else `S`, used for the points of `T`). -/
def s127X (ω : Fin 3 → Finset (Fin n)) (uj : Fin n × Fin 2) : Finset (Fin n) :=
  if uj.2 = 0 then (if uj.1 ∈ s062U ω then ω 1 else ω 0) else
    (if uj.1 ∈ ω 0 then ω 2 else ω 0)

def s127J (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin 2) :=
  univ.filter fun uj => uj.2 = 0 ∨ uj.1 ∈ ω 0 ∪ ω 2

lemma s127_G_iff {ω : Fin 3 → Finset (Fin n)} (d02 : Disjoint (ω 0) (ω 2))
    (x : Fin n × Fin n → Bool) :
    s127G ω x ↔ (∀ i ∈ s127A ω, x i = false) ∧
      ∀ uj ∈ s127J ω, ∃ i ∈ {uj.1} ×ˢ s127X ω uj, x i = true := by
  have hsee : ∀ u (X : Finset (Fin n)), s055Sees x u X ↔ ∃ i ∈ {u} ×ˢ X, x i = true := by
    intro u X
    constructor
    · rintro ⟨w, hw, hx⟩; exact ⟨(u, w), by simp [hw], hx⟩
    · rintro ⟨⟨a, b⟩, hi, hx⟩
      simp only [mem_product, mem_singleton] at hi
      obtain ⟨rfl, hb⟩ := hi
      exact ⟨b, hb, hx⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun ⟨u, j⟩ huj => ?_⟩
    simp only [s127J, mem_filter, mem_univ, true_and] at huj
    rw [← hsee]
    simp only [s127X]
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      split_ifs with hu
      · exact h3 u hu
      · exact h2 u hu
    · simp only [hj, ite_false]
      have hu : u ∈ ω 0 ∪ ω 2 := huj.resolve_left hj
      split_ifs with hS
      · exact h4 u hS
      · exact h5 u ((mem_union.1 hu).resolve_left hS)
  · rintro ⟨h1, h2⟩
    have g : ∀ u (j : Fin 2), (j = 0 ∨ u ∈ ω 0 ∪ ω 2) → s055Sees x u (s127X ω (u, j)) :=
      fun u j h => (hsee u _).2
        (h2 (u, j) (by simp only [s127J, mem_filter, mem_univ, true_and]; exact h))
    refine ⟨h1, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · have := g v 0 (Or.inl rfl)
      simpa [s127X, hv] using this
    · have := g v 0 (Or.inl rfl)
      simpa [s127X, hv] using this
    · have := g v 1 (Or.inr (mem_union_left _ hv))
      simpa [s127X, hv] using this
    · have := g v 1 (Or.inr (mem_union_right _ hv))
      have hS : v ∉ ω 0 := fun h => Finset.disjoint_left.1 d02 h hv
      simpa [s127X, hS] using this

/-- **The probability of the first part**, from below. -/
theorem s127_pr_G_ge {k c y : ℕ} (hyk : y ≤ k) (hyc : y ≤ c) {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s127D n k c y).s) :
    (1 - 1 / 2 : ℝ) ^ (k ^ 2 + c * k + y * (c + y)) *
      (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * (k + c + y)) *
      (1 - (1 - 1 / 2 : ℝ) ^ k) ^ (n - (k + c + y)) ≤ pr (1 / 2) (s127G ω) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 ≤ q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s127_cfg hω
  have hUc : (s062U ω).card = k + c + y := by rw [s062_card_U (s127_cfg126 hω), s126_t]
  set Hs : Fin n × Fin 2 → Finset (Fin n × Fin n) := fun uj => {uj.1} ×ˢ s127X ω uj
  have hpr : pr (1 / 2) (s127G ω) =
      q ^ (s127A ω).card * ∏ uj ∈ s127J ω, (1 - q ^ (Hs uj).card) := by
    rw [← pr_req (s127A ω) (s127J ω) Hs ?_ ?_]
    · exact pr_congr fun x => s127_G_iff d02 x
    · intro uj huj
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hU := mem_product.1 (s127_A_sub ω h1)
      simp only [Hs, s127X, mem_product, mem_singleton] at h2
      obtain ⟨rfl, h2⟩ := h2
      simp only [s127A, mem_union, mem_product] at h1
      simp only [s127J, mem_filter, mem_univ, true_and] at huj
      split_ifs at h2 with hj hu hS
      · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨-, b1⟩
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact Finset.disjoint_left.1 d01 b1 h2
        · exact Finset.disjoint_left.1 d12 h2 b1
      · exact hu hU.1
      · rcases h1 with (⟨-, b1⟩ | ⟨-, b1⟩) | ⟨a1 | a1, -⟩
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d02 b1 h2
        · exact Finset.disjoint_left.1 d01 hS a1
        · exact Finset.disjoint_left.1 d02 hS a1
      · rcases h1 with (⟨a1, -⟩ | ⟨a1, -⟩) | ⟨-, b1⟩
        · exact hS a1
        · have hT : uj.1 ∈ ω 2 := ((mem_union.1 (huj.resolve_left hj)).resolve_left hS)
          exact Finset.disjoint_left.1 d12 a1 hT
        · exact Finset.disjoint_left.1 d02 h2 b1
    · rintro ⟨u, j⟩ h ⟨u', j'⟩ h' hne
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Hs, s127X, mem_product, mem_singleton] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      have hj : j ≠ j' := fun e => hne (by rw [e])
      simp only [s127J, mem_filter, mem_univ, true_and] at h h'
      have hU : a ∈ ω 0 ∪ ω 2 → a ∈ s062U ω := fun h => by
        rcases mem_union.1 h with h | h
        · exact s062_sub_U ω 0 h
        · exact s062_sub_U ω 2 h
      fin_cases j <;> fin_cases j' <;> simp at hj h1 h2 h h'
      · have hu := hU (mem_union.2 h')
        simp only [hu, ite_true] at h1
        split_ifs at h2 with hS
        · exact Finset.disjoint_left.1 d12 h1 h2
        · exact Finset.disjoint_left.1 d01 h2 h1
      · have hu := hU (mem_union.2 h)
        simp only [hu, ite_true] at h2
        split_ifs at h1 with hS
        · exact Finset.disjoint_left.1 d12 h2 h1
        · exact Finset.disjoint_left.1 d01 h1 h2
  rw [hpr, s127_card_A hω, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  set J := s127J ω
  set f : Fin n × Fin 2 → ℝ := fun uj => 1 - q ^ (Hs uj).card
  have hfy : ∀ uj, 1 - q ^ y ≤ f uj := by
    intro uj
    simp only [f, Hs, card_product, card_singleton, one_mul, s127X]
    have : y ≤ (if uj.2 = 0 then (if uj.1 ∈ s062U ω then ω 1 else ω 0) else
        (if uj.1 ∈ ω 0 then ω 2 else ω 0)).card := by
      split_ifs <;> omega
    have := pow_le_pow_of_le_one hq0 hq1 this
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun uj => uj.1 ∈ s062U ω)]
  have hin : (1 - q ^ y) ^ (2 * (k + c + y)) ≤
      ∏ uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), f uj := by
    have hcard : (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤ 2 * (k + c + y) := by
      calc (J.filter (fun uj => uj.1 ∈ s062U ω)).card ≤
            (s062U ω ×ˢ (univ : Finset (Fin 2))).card :=
            card_le_card fun uj h => by
              simp only [mem_filter] at h; simp [h.2]
        _ = 2 * (k + c + y) := by
            rw [card_product, hUc, card_univ, Fintype.card_fin]; ring
    have hy0 : 0 ≤ 1 - q ^ y := by have := pow_le_one₀ hq0 hq1 (n := y); linarith
    have hy1 : 1 - q ^ y ≤ 1 := by have := pow_nonneg hq0 y; linarith
    calc (1 - q ^ y) ^ (2 * (k + c + y))
        ≤ (1 - q ^ y) ^ (J.filter (fun uj => uj.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hy0 hy1 hcard
      _ = ∏ _uj ∈ J.filter (fun uj => uj.1 ∈ s062U ω), (1 - q ^ y) := by rw [prod_const]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hy0) fun uj _ => hfy uj
  have hout : ∏ uj ∈ J.filter (fun uj => uj.1 ∉ s062U ω), f uj =
      (1 - q ^ k) ^ (n - (k + c + y)) := by
    have hU : ∀ u, u ∉ s062U ω → u ∉ ω 0 ∪ ω 2 := fun u hu h => by
      rcases mem_union.1 h with h | h
      · exact hu (s062_sub_U ω 0 h)
      · exact hu (s062_sub_U ω 2 h)
    have e : J.filter (fun uj => uj.1 ∉ s062U ω) = (univ \ s062U ω) ×ˢ {(0 : Fin 2)} := by
      ext ⟨u, j⟩
      simp only [J, s127J, mem_filter, mem_univ, true_and, mem_product, mem_sdiff,
        mem_singleton]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨hu, h.resolve_right (hU u hu)⟩
      · rintro ⟨hu, rfl⟩
        exact ⟨Or.inl rfl, hu⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - (k + c + y) := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hUc]
    rw [Finset.prod_congr rfl fun u hu => ?_, prod_const, hcardV]
    have hu : u ∉ s062U ω := (mem_sdiff.1 hu).2
    simp only [f, Hs, s127X, card_product, card_singleton, one_mul, prod_singleton, hu,
      ite_true, ite_false, c0]
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (by
    have := pow_le_one₀ hq0 hq1 (n := k); linarith) _)

end Modal.Random
