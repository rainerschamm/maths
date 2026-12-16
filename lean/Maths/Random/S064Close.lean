import Maths.Random.S064Cfg

/-!
# S64, part 3: the pairs with a large common seed

For a configuration `ω = (S, C, {v})` the second configurations `ω' = (S', C', {v'})` with
`|S ∩ S'| ≥ i₀` contribute at most `Pr(G_ω) Cl` to `∑_{ω'} Pr(G_ω ∧ G_ω')`
(`s064_close`), where

  `Cl = 1 + n 2^{-k} + n κ · 2ρ`,  `κ = ((1 - 2^{-k})(1 - 2^{-c}))^{-k}`,
  `ρ = k ((k + c + 1) 2^{-i₀} + n 2^{-2 i₀})`  (if `ρ ≤ 1/2`).

The proof (the book's ranges II and III, simplified because the far pairs reach up to
`|S ∩ S'| ≈ (31/32) L`):

* given `x` and `S'`, the class is determined, `C' = Z(S') \ S'` (`s064_class_eq`), so for each
  `(S', v')` at most one `ω'` has `G_ω'`;
* `S' = S`, `v' = v`: the diagonal, `Pr(G_ω)`;
* `S' = S`, `v' ≠ v`: then `C' = C`, `v' ∉ S ∪ C ∪ {v}`, and the `k` arrows `S → v'` are
  prescribed by `G_ω'` and not read by `G_ω`: at most `Pr(G_ω) 2^{-k}` (`s064_pr_other_anchor`);
* `S' ≠ S`: `S'` is independent, and `Pr(G_ω ∧ S' independent) ≤ Pr(G_ω) κ 2^{-cost}`, with the
  book's cost arrows (`s062_card_close`): `i` for each point of `S' \ S` in `U`, `2i` for the
  others (`s064_pr_ind`); summed over `S'` by `m = |S' \ S|` and the elementary symmetric bound,
  `∑_{S'} 2^{-cost} ≤ ∑_{m ≥ 1} ρ^m ≤ 2ρ` (`s064_sum_cost`); and `n` choices of `v'`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-! ## Three independent pieces -/

/-- Prescribed arrows `K`, points of `W₁` sending an arrow into `X₁`, points of `W₂` sending an
arrow into `X₂`. -/
theorem s064_pr_three (K : Finset (Fin n × Fin n)) (g : Fin n × Fin n → Bool)
    (W₁ X₁ W₂ X₂ : Finset (Fin n)) (hX : Disjoint X₁ X₂) (hK₁ : ∀ i ∈ K, i.1 ∈ W₁ → i.2 ∉ X₁)
    (hK₂ : ∀ i ∈ K, i.1 ∈ W₂ → i.2 ∉ X₂) :
    pr (1 / 2 : ℝ) (fun x => (∀ i ∈ K, x i = g i) ∧ (∀ u ∈ W₁, ∃ w ∈ X₁, x (u, w) = true) ∧
        ∀ u ∈ W₂, ∃ w ∈ X₂, x (u, w) = true) =
      (1 / 2 : ℝ) ^ K.card * (1 - (1 / 2 : ℝ) ^ X₁.card) ^ W₁.card *
        (1 - (1 / 2 : ℝ) ^ X₂.card) ^ W₂.card := by
  classical
  have dep1 : DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = g i) ↑K :=
    fun x y h => forall₂_congr fun i hi => by rw [h i hi]
  have dep2 := DependsOn.forall_finset W₁ (fun u x => ∃ w ∈ X₁, x (u, w) = true)
    (fun u => {i | i.1 = u ∧ i.2 ∈ X₁}) (fun u _ => s064_dep_some u X₁)
  have dep3 := DependsOn.forall_finset W₂ (fun u x => ∃ w ∈ X₂, x (u, w) = true)
    (fun u => {i | i.1 = u ∧ i.2 ∈ X₂}) (fun u _ => s064_dep_some u X₂)
  have hd23 : Disjoint (⋃ u ∈ W₁, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ X₁})
      (⋃ u ∈ W₂, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ X₂}) := by
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hi hi'
    obtain ⟨_, _, _, hi⟩ := hi
    obtain ⟨_, _, _, hi'⟩ := hi'
    exact Finset.disjoint_left.1 hX hi hi'
  have hd1 : Disjoint (↑K : Set (Fin n × Fin n))
      ((⋃ u ∈ W₁, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ X₁}) ∪
        ⋃ u ∈ W₂, {i : Fin n × Fin n | i.1 = u ∧ i.2 ∈ X₂}) := by
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hi'
    rcases hi' with ⟨u, hu, rfl, hw⟩ | ⟨u, hu, rfl, hw⟩
    · exact hK₁ _ hi hu hw
    · exact hK₂ _ hi hu hw
  rw [pr_and dep1 (dep2.and dep3) hd1, pr_and dep2 dep3 hd23, s064_pr_all_some,
    s064_pr_all_some, pr_allEq]
  rw [Finset.prod_congr rfl fun i _ => (by cases g i <;> norm_num [af] :
    af (1 / 2 : ℝ) (g i) = 1 / 2), Finset.prod_const]
  ring

section Close

variable {b₁ b₂ ℓ : Bool} {k c : ℕ} {ω : Fin 3 → Finset (Fin n)}

/-! ## What `G_ω` determines -/

/-- **The class is determined by the seed**: `C' = Z(S') \ S'`. -/
lemma s064_class_eq {ω' : Fin 3 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n (s064s k c))
    {x : Fin n × Fin n → Bool} (hG : s064Good b₁ b₂ ℓ ω' x) :
    ω' 1 = univ.filter (fun u => u ∉ ω' 0 ∧ ∀ w ∈ ω' 0, x (u, w) = false) := by
  obtain ⟨-, -, -, d01, -, -⟩ := s064_cfg hω'
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    refine ⟨fun h => Finset.disjoint_left.1 d01 h hu, fun w hw => ?_⟩
    have hA : (u, w) ∈ s064A ω' := by
      simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨Or.inr hu, Or.inl hw⟩
    rw [hG.1 _ hA]; simp [s064val, hw]
  · rintro ⟨hu0, hu⟩
    by_contra hu1
    obtain ⟨w, hw, hx⟩ := hG.2.1 u (by simp [hu0, hu1])
    rw [hu w hw] at hx; exact Bool.false_ne_true hx

/-- `G_ω'` makes `S'` independent. -/
lemma s064_ind {ω' : Fin 3 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hG : s064Good b₁ b₂ ℓ ω' x) : Ind (ω' 0) x := by
  rintro ⟨a, w⟩ hi
  simp only [mem_product] at hi
  have hA : (a, w) ∈ s064A ω' := by
    simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨Or.inl hi.1, Or.inl hi.2⟩
  rw [hG.1 _ hA]; simp [s064val, hi.2]

/-- **Uniqueness**: two good configurations with the same seed and anchor are equal. -/
lemma s064_uniq {ω₁ ω₂ : Fin 3 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s064s k c))
    (h₂ : ω₂ ∈ s062Cfg n (s064s k c)) {x : Fin n × Fin n → Bool}
    (hG₁ : s064Good b₁ b₂ ℓ ω₁ x) (hG₂ : s064Good b₁ b₂ ℓ ω₂ x) (e0 : ω₁ 0 = ω₂ 0)
    (e2 : ω₁ 2 = ω₂ 2) : ω₁ = ω₂ := by
  funext a
  fin_cases a
  · exact e0
  · show ω₁ 1 = ω₂ 1
    rw [s064_class_eq h₁ hG₁, s064_class_eq h₂ hG₂, e0]
  · exact e2

/-! ## The three kinds of pairs -/

/-- **The same seed, another anchor**: `Pr(G_ω ∧ S → v' as prescribed) ≤ Pr(G_ω) 2^{-k}`. -/
theorem s064_pr_other_anchor (hω : ω ∈ s062Cfg n (s064s k c)) {v' : Fin n}
    (hv' : v' ∉ s062U ω) :
    pr (1 / 2 : ℝ) (fun x => s064Good b₁ b₂ ℓ ω x ∧ ∀ u ∈ ω 0, x (u, v') = b₁) ≤
      pr (1 / 2 : ℝ) (s064Good b₁ b₂ ℓ ω) * (1 / 2 : ℝ) ^ k := by
  classical
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  rw [s064_U] at hv'
  simp only [mem_union, not_or] at hv'
  obtain ⟨⟨hv0, hv1⟩, hv2⟩ := hv'
  set K := s064A ω ∪ ω 0 ×ˢ {v'} with hK
  set g : Fin n × Fin n → Bool := fun i => if i ∈ s064A ω then s064val b₁ b₂ ℓ ω i else b₁
  have hdisj : Disjoint (s064A ω) (ω 0 ×ˢ {v'}) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, w⟩ h1' h2'
    simp only [s064A, mem_union, mem_product, mem_singleton] at h1' h2'
    rw [h2'.2] at h1'
    tauto
  have hKc : K.card = (k + c) * (k + 1) + 1 + k := by
    rw [hK, card_union_of_disjoint hdisj, s064_card_A hω, card_product, card_singleton, h0,
      mul_one]
  have hmono : pr (1 / 2 : ℝ) (fun x => s064Good b₁ b₂ ℓ ω x ∧ ∀ u ∈ ω 0, x (u, v') = b₁) ≤
      pr (1 / 2 : ℝ) (fun x => (∀ i ∈ K, x i = g i) ∧
        (∀ u ∈ (ω 0 ∪ ω 1)ᶜ, ∃ w ∈ ω 0, x (u, w) = true) ∧
        ∀ u ∈ (univ : Finset (Fin n)), ∃ w ∈ ω 1, x (u, w) = true) := by
    refine pr_mono (by norm_num) (by norm_num) fun x ⟨hG, hS⟩ => ⟨fun i hi => ?_,
      fun u hu => hG.2.1 u (mem_compl.1 hu), fun u _ => hG.2.2 u⟩
    by_cases hiA : i ∈ s064A ω
    · simp only [g, hiA, ↓reduceIte]; exact hG.1 i hiA
    · have hi' : i ∈ ω 0 ×ˢ {v'} := (mem_union.1 hi).resolve_left hiA
      simp only [mem_product, mem_singleton] at hi'
      simp only [g, hiA, ↓reduceIte]
      rw [show i = (i.1, v') from Prod.ext rfl hi'.2]
      exact hS _ hi'.1
  refine hmono.trans (le_of_eq ?_)
  rw [s064_pr_three, s064_pr_good b₁ b₂ ℓ hω, hKc, card_compl, card_union_of_disjoint d01, h0,
    h1, card_univ, Fintype.card_fin, pow_add]
  · ring
  · exact d01
  · intro i hi hu
    simp only [mem_compl, mem_union, not_or] at hu
    rcases mem_union.1 hi with hi | hi
    · simp only [s064A, mem_union, mem_product] at hi
      rcases hi with ⟨h, -⟩ | ⟨-, h⟩
      · tauto
      · exact fun h' => Finset.disjoint_left.1 d02 h' h
    · simp only [mem_product] at hi; exact absurd hi.1 hu.1
  · intro i hi _
    rcases mem_union.1 hi with hi | hi
    · simp only [s064A, mem_union, mem_product] at hi
      rcases hi with ⟨-, h | h⟩ | ⟨-, h⟩
      · exact fun h' => Finset.disjoint_left.1 d01 h h'
      · exact fun h' => Finset.disjoint_left.1 d12 h' h
      · exact fun h' => Finset.disjoint_left.1 d12 h' h
    · simp only [mem_product, mem_singleton] at hi
      rw [hi.2]; exact hv1

/-- The cost of `S'`: `i = |S ∩ S'|` for each point of `S' \ S` in `U`, `2i` for the others. -/
def s064cost (S U S' : Finset (Fin n)) : ℕ :=
  ∑ u ∈ S' \ S, (if u ∈ U then (S ∩ S').card else 2 * (S ∩ S').card)

/-- `κ = ((1 - 2^{-k})(1 - 2^{-c}))^{-k}`. -/
noncomputable def s064κ (k c : ℕ) : ℝ :=
  ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c))⁻¹ ^ k

lemma s064_κ_nonneg (k c : ℕ) : 0 ≤ s064κ k c := by
  unfold s064κ
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) := mul_nonneg (by linarith)
    (by linarith)
  positivity

/-- **Another seed**: `Pr(G_ω ∧ S' independent) ≤ Pr(G_ω) κ 2^{-cost}`. -/
theorem s064_pr_ind (hω : ω ∈ s062Cfg n (s064s k c)) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hn : 2 * k + c ≤ n) {S' : Finset (Fin n)} (hS' : S'.card = k) :
    pr (1 / 2 : ℝ) (fun x => s064Good b₁ b₂ ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2 : ℝ) (s064Good b₁ b₂ ℓ ω) * s064κ k c *
        (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' := by
  classical
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  set K := s064A ω ∪ S' ×ˢ S' with hK
  set g : Fin n × Fin n → Bool := fun i => if i ∈ s064A ω then s064val b₁ b₂ ℓ ω i else false
  have hmono : pr (1 / 2 : ℝ) (fun x => s064Good b₁ b₂ ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2 : ℝ) (fun x => (∀ i ∈ K, x i = g i) ∧
        (∀ u ∈ (ω 0 ∪ ω 1 ∪ S')ᶜ, ∃ w ∈ ω 0, x (u, w) = true) ∧
        ∀ u ∈ S'ᶜ, ∃ w ∈ ω 1, x (u, w) = true) := by
    refine pr_mono (by norm_num) (by norm_num) fun x ⟨hG, hI⟩ => ⟨fun i hi => ?_,
      fun u hu => hG.2.1 u (by simp only [mem_compl, mem_union, not_or] at hu ⊢; tauto),
      fun u _ => hG.2.2 u⟩
    by_cases hiA : i ∈ s064A ω
    · simp only [g, hiA, ↓reduceIte]; exact hG.1 i hiA
    · simp only [g, hiA, ↓reduceIte]
      exact hI i ((mem_union.1 hi).resolve_left hiA)
  -- the cost arrows
  have hcl := s062_card_close (A := s064A ω) (S := ω 0) (U := s062U ω) (S' := S') (by
    intro u hu w hw
    rw [s064_U]
    simp only [s064A, mem_union, mem_product, not_or]
    have hw2 : w ∉ ω 2 := fun h => Finset.disjoint_left.1 d02 hw h
    constructor
    · intro hU
      tauto
    · by_cases hu1 : u ∈ ω 1
      · right
        have hu2 : u ∉ ω 2 := fun h => Finset.disjoint_left.1 d12 hu1 h
        tauto
      · left; tauto)
  rw [← hK] at hcl
  have hKc : (s064A ω).card + s064cost (ω 0) (s062U ω) S' ≤ K.card := hcl
  -- the sizes of the row sets
  have hW1 : n - (k + c) - k ≤ (ω 0 ∪ ω 1 ∪ S')ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le (ω 0 ∪ ω 1) S'
    rw [card_union_of_disjoint d01, h0, h1, hS'] at this
    omega
  have hW2 : (S'ᶜ).card = n - k := by rw [card_compl, Fintype.card_fin, hS']
  set a := 1 - (1 / 2 : ℝ) ^ k with ha
  set b := 1 - (1 / 2 : ℝ) ^ c with hb
  have ha0 : 0 < a := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 2 := by norm_num
    linarith
  have hb0 : 0 < b := by
    have : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ c ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
        _ = 1 / 2 := by norm_num
    linarith
  have ha1 : a ≤ 1 := by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k; linarith
  have hb1 : b ≤ 1 := by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) c; linarith
  refine hmono.trans ?_
  rw [s064_pr_three, s064_pr_good b₁ b₂ ℓ hω, h0, h1, hW2, ← s064_card_A hω]
  · -- the arithmetic
    have e1 : (1 / 2 : ℝ) ^ K.card ≤
        (1 / 2 : ℝ) ^ (s064A ω).card * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKc
    have e2 : a ^ (ω 0 ∪ ω 1 ∪ S')ᶜ.card ≤ a ^ (n - (k + c) - k) :=
      pow_le_pow_of_le_one ha0.le ha1 hW1
    have e3 : a ^ (n - (k + c)) = a ^ (n - (k + c) - k) * a ^ k := by
      rw [← pow_add]; congr 1; omega
    have e4 : b ^ n = b ^ (n - k) * b ^ k := by
      rw [← pow_add]; congr 1; omega
    have hκ : s064κ k c * (a ^ k * b ^ k) = 1 := by
      unfold s064κ
      rw [← ha, ← hb, inv_pow, ← mul_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ (mul_pos ha0 hb0).ne')
    rw [e3, e4]
    have hX : 0 ≤ (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' := by positivity
    calc (1 / 2 : ℝ) ^ K.card * a ^ (ω 0 ∪ ω 1 ∪ S')ᶜ.card * b ^ (n - k)
        ≤ (1 / 2 : ℝ) ^ (s064A ω).card * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' *
            a ^ (n - (k + c) - k) * b ^ (n - k) := by gcongr
      _ = (1 / 2 : ℝ) ^ (s064A ω).card * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' *
            a ^ (n - (k + c) - k) * b ^ (n - k) * (s064κ k c * (a ^ k * b ^ k)) := by
          rw [hκ, mul_one]
      _ = _ := by ring
  · exact d01
  · intro i hi hu
    simp only [mem_compl, mem_union, not_or] at hu
    rcases mem_union.1 hi with hi | hi
    · simp only [s064A, mem_union, mem_product] at hi
      rcases hi with ⟨h, -⟩ | ⟨-, h⟩
      · tauto
      · exact fun h' => Finset.disjoint_left.1 d02 h' h
    · simp only [mem_product] at hi; exact absurd hi.1 hu.2
  · intro i hi hu
    rcases mem_union.1 hi with hi | hi
    · simp only [s064A, mem_union, mem_product] at hi
      rcases hi with ⟨-, h | h⟩ | ⟨-, h⟩
      · exact fun h' => Finset.disjoint_left.1 d01 h h'
      · exact fun h' => Finset.disjoint_left.1 d12 h' h
      · exact fun h' => Finset.disjoint_left.1 d12 h' h
    · simp only [mem_product] at hi; exact absurd hi.1 (mem_compl.1 hu)

/-! ## The sum over the seeds -/

/-- `ρ = k ((k + c + 1) 2^{-i₀} + n 2^{-2 i₀})`. -/
noncomputable def s064ρ (n k c i₀ : ℕ) : ℝ :=
  k * ((k + c + 1) * (1 / 2 : ℝ) ^ i₀ + n * (1 / 2 : ℝ) ^ (2 * i₀))

lemma s064_ρ_nonneg (n k c i₀ : ℕ) : 0 ≤ s064ρ n k c i₀ := by unfold s064ρ; positivity

/-- **The seeds with a large overlap**: `∑_{S' ≠ S, |S ∩ S'| ≥ i₀} 2^{-cost} ≤ 2ρ`. -/
theorem s064_sum_cost {S U : Finset (Fin n)} (hS : S.card = k)
    (hU : U.card ≤ k + c + 1) (i₀ : ℕ) (hρ : s064ρ n k c i₀ ≤ 1 / 2) :
    ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
        (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card), (1 / 2 : ℝ) ^ s064cost S U S' ≤
      2 * s064ρ n k c i₀ := by
  classical
  set F := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card) with hF
  set ρ := s064ρ n k c i₀ with hρdef
  have hρ0 : 0 ≤ ρ := s064_ρ_nonneg n k c i₀
  -- the sizes
  have hsize : ∀ S' ∈ F, 1 ≤ (S' \ S).card ∧ (S' \ S).card ≤ k ∧
      (S ∩ S').card = k - (S' \ S).card ∧ i₀ ≤ k - (S' \ S).card := by
    intro S' hS'
    obtain ⟨hS'1, hne, hi⟩ := by simpa [hF, mem_filter, mem_powersetCard] using hS'
    have e := card_sdiff_add_card_inter S' S
    rw [inter_comm] at e
    have hpos : 1 ≤ (S' \ S).card := by
      by_contra h0
      have h0' : S' \ S = ∅ := card_eq_zero.1 (by omega)
      have hsub : S' ⊆ S := sdiff_eq_empty_iff_subset.1 h0'
      exact hne (eq_of_subset_of_card_le hsub (by rw [hS, hS'1]))
    refine ⟨hpos, by omega, by omega, by omega⟩
  have hmaps : ∀ S' ∈ F, (S' \ S).card ∈ Icc 1 k := fun S' hS' => by
    obtain ⟨h1, h2, -⟩ := hsize S' hS'
    exact mem_Icc.2 ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_le_sum fun m hm => ?_).trans (s073_geom hρ0 hρ k)
  -- one value of `m`
  obtain ⟨hm1, hmk⟩ := mem_Icc.1 hm
  set i := k - m with hidef
  set ψ : Fin n → ℝ := fun u => if u ∈ S then 1 else if u ∈ U then (1 / 2 : ℝ) ^ i
    else (1 / 2 : ℝ) ^ (2 * i) with hψ
  have hψ0 : ∀ u, 0 ≤ ψ u := fun u => by simp only [hψ]; split_ifs <;> positivity
  by_cases hi₀ : i₀ ≤ i
  swap
  · -- no seed with this `m`
    have : F.filter (fun S' => (S' \ S).card = m) = ∅ := by
      refine filter_eq_empty_iff.2 fun S' hS' hm' => hi₀ ?_
      have := (hsize S' hS').2.2.2; rw [hm'] at this; exact this
    rw [this, sum_empty]; positivity
  have hterm : ∀ S' ∈ F.filter (fun S' => (S' \ S).card = m),
      (1 / 2 : ℝ) ^ s064cost S U S' = ∏ u ∈ S', ψ u := by
    intro S' hS'
    obtain ⟨hS'F, hm'⟩ := mem_filter.1 hS'
    have hint : (S ∩ S').card = i := by rw [(hsize S' hS'F).2.2.1, hm']
    rw [s064cost, ← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_subset (sdiff_subset (s := S') (t := S)) (fun u hu hu' => by
      have : u ∈ S := by by_contra h; exact hu' (mem_sdiff.2 ⟨hu, h⟩)
      simp only [hψ, this, ↓reduceIte])]
    refine Finset.prod_congr rfl fun u hu => ?_
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    simp only [hψ, huS, ↓reduceIte, hint]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl hterm]
  calc ∑ S' ∈ F.filter (fun S' => (S' \ S).card = m), ∏ u ∈ S', ψ u
      ≤ ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
          (fun S' => (S' \ S).card = m), ∏ u ∈ S', ψ u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S' _ _ =>
          Finset.prod_nonneg fun u _ => hψ0 u
        intro S' hS'
        obtain ⟨hS'F, hm'⟩ := mem_filter.1 hS'
        exact mem_filter.2 ⟨(mem_filter.1 hS'F).1, hm'⟩
    _ ≤ (∑ A ∈ S.powersetCard (k - m), ∏ u ∈ A, ψ u) *
          ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u := s073_split S k m ψ hψ0
    _ ≤ (k : ℝ) ^ m * ((k + c + 1) * (1 / 2 : ℝ) ^ i₀ + n * (1 / 2 : ℝ) ^ (2 * i₀)) ^ m := by
        have h1 : ∑ A ∈ S.powersetCard (k - m), ∏ u ∈ A, ψ u ≤ (k : ℝ) ^ m := by
          rw [Finset.sum_congr rfl fun A hA => Finset.prod_eq_one fun u hu => by
            simp only [hψ, (mem_powersetCard.1 hA).1 hu, ↓reduceIte], Finset.sum_const,
            card_powersetCard, hS, nsmul_eq_mul, mul_one, Nat.choose_symm hmk]
          exact_mod_cast Nat.choose_le_pow k m
        have h2 : ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u ≤
            ((k + c + 1) * (1 / 2 : ℝ) ^ i₀ + n * (1 / 2 : ℝ) ^ (2 * i₀)) ^ m := by
          refine (esymm_le ψ hψ0 Sᶜ m).trans ?_
          have hsum : ∑ u ∈ Sᶜ, ψ u ≤ (k + c + 1) * (1 / 2 : ℝ) ^ i₀ +
              n * (1 / 2 : ℝ) ^ (2 * i₀) := by
            have hpi : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i₀ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hi₀
            have hpi2 : (1 / 2 : ℝ) ^ (2 * i) ≤ (1 / 2 : ℝ) ^ (2 * i₀) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            calc ∑ u ∈ Sᶜ, ψ u ≤ ∑ u : Fin n, ((if u ∈ U then (1 / 2 : ℝ) ^ i₀ else 0) +
                  (1 / 2 : ℝ) ^ (2 * i₀)) := by
                  refine (Finset.sum_le_sum fun u hu => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by
                      positivity)
                  have huS : u ∉ S := mem_compl.1 hu
                  simp only [hψ, huS, ↓reduceIte]
                  split_ifs
                  · linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * i₀)]
                  · linarith
              _ = U.card * (1 / 2 : ℝ) ^ i₀ + n * (1 / 2 : ℝ) ^ (2 * i₀) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_const,
                    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
              _ ≤ _ := by
                  have : (U.card : ℝ) ≤ k + c + 1 := by exact_mod_cast hU
                  gcongr
          have hs0 : 0 ≤ ∑ u ∈ Sᶜ, ψ u := Finset.sum_nonneg fun u _ => hψ0 u
          calc (∑ u ∈ Sᶜ, ψ u) ^ m / (m.factorial : ℝ) ≤ (∑ u ∈ Sᶜ, ψ u) ^ m :=
                div_le_self (by positivity) (by
                  have := Nat.factorial_pos m; exact_mod_cast this)
            _ ≤ _ := pow_le_pow_left₀ hs0 hsum m
        have h0 : 0 ≤ ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u :=
          Finset.sum_nonneg fun B _ => Finset.prod_nonneg fun u _ => hψ0 u
        calc _ ≤ (k : ℝ) ^ m * ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u :=
              mul_le_mul_of_nonneg_right h1 h0
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ρ ^ m := by rw [hρdef, s064ρ, mul_pow]

/-! ## The close pairs -/

/-- `Cl = 1 + n 2^{-k} + n κ · 2ρ`. -/
noncomputable def s064Cl (n k c i₀ : ℕ) : ℝ :=
  1 + n * (1 / 2 : ℝ) ^ k + n * s064κ k c * (2 * s064ρ n k c i₀)

/-- The event that dominates the good second configurations with seed `S'` and anchor set
`V'`. -/
def s064Dom (b₁ : Bool) (ω : Fin 3 → Finset (Fin n)) (S' V' : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  if S' = ω 0 then (if V' = ω 2 then True else
    (∀ v' ∈ V', v' ∉ s062U ω) ∧ ∀ v' ∈ V', ∀ u ∈ ω 0, x (u, v') = b₁) else Ind S' x

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(G_ω ∧ G_ω') ≤ Pr(G_ω) Cl`. -/
theorem s064_close (hω : ω ∈ s062Cfg n (s064s k c)) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hn : 2 * k + c ≤ n) (i₀ : ℕ) (hρ : s064ρ n k c i₀ ≤ 1 / 2) :
    ∑ ω' ∈ (s062Cfg n (s064s k c)).filter (fun ω' => i₀ ≤ (ω 0 ∩ ω' 0).card),
        pr (1 / 2 : ℝ) (fun x => s064Good b₁ b₂ ℓ ω x ∧ s064Good b₁ b₂ ℓ ω' x) ≤
      pr (1 / 2 : ℝ) (s064Good b₁ b₂ ℓ ω) * s064Cl n k c i₀ := by
  classical
  obtain ⟨h0, h1, h2, d01, d02, d12⟩ := s064_cfg hω
  set G := s064Good b₁ b₂ ℓ (n := n) with hG
  set s := (s062Cfg n (s064s k c)).filter (fun ω' => i₀ ≤ (ω 0 ∩ ω' 0).card) with hs
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
  set tV := (univ : Finset (Fin n)).powersetCard 1
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  have hπ0 : 0 ≤ π := pr_nonneg (by norm_num) (by norm_num) _
  have hmaps : ∀ ω' ∈ s, (ω' 0, ω' 2) ∈ tS ×ˢ tV := by
    intro ω' hω'
    obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
    obtain ⟨h0', -, h2', -⟩ := s064_cfg hω'c
    simp only [tS, tV, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨⟨h0', hi⟩, h2'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  -- each fibre
  have hfib : ∀ S' ∈ tS, ∀ V' ∈ tV,
      ∑ ω' ∈ s with (ω' 0, ω' 2) = (S', V'), pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) ≤
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ s064Dom b₁ ω S' V' x) := by
    intro S' _ V' hV'
    have e : ∀ ω' ∈ s.filter (fun ω' => (ω' 0, ω' 2) = (S', V')),
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) =
          pr (1 / 2 : ℝ) (fun x => G ω x ∧ (G ω x ∧ G ω' x)) := fun ω' _ =>
      pr_congr fun x => by tauto
    rw [Finset.sum_congr rfl e]
    refine s062_sum_uniq (by norm_num) (by norm_num) _ (G ω) (s064Dom b₁ ω S' V')
      (fun ω' x => G ω x ∧ G ω' x) ?_ ?_
    · intro x j hj j' hj' hb hb'
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      obtain ⟨hj1', hj2'⟩ := mem_filter.1 hj'
      simp only [Prod.mk.injEq] at hj2 hj2'
      exact s064_uniq (mem_filter.1 hj1).1 (mem_filter.1 hj1').1 hb.2 hb'.2
        (hj2.1.trans hj2'.1.symm) (hj2.2.trans hj2'.2.symm)
    · intro x j hj hb
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      simp only [Prod.mk.injEq] at hj2
      have hjc := (mem_filter.1 hj1).1
      obtain ⟨-, -, hj2c, -, dj02, dj12⟩ := s064_cfg hjc
      unfold s064Dom
      by_cases hS : S' = ω 0
      · simp only [hS, ↓reduceIte]
        by_cases hV : V' = ω 2
        · simp only [hV, ↓reduceIte]
        · simp only [hV, ↓reduceIte]
          have e0 : j 0 = ω 0 := hj2.1.trans hS
          have e1 : j 1 = ω 1 := by
            rw [s064_class_eq hjc hb.2, s064_class_eq hω hb.1, e0]
          refine ⟨fun v' hv' => ?_, fun v' hv' u hu => ?_⟩
          · rw [← hj2.2] at hv'
            rw [s064_U]
            simp only [mem_union, not_or]
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
            · rw [← e0] at h; exact Finset.disjoint_left.1 dj02 h hv'
            · rw [← e1] at h; exact Finset.disjoint_left.1 dj12 h hv'
            · obtain ⟨w, hw⟩ := card_eq_one.1 h2
              obtain ⟨w', hw'⟩ := card_eq_one.1 hj2c
              rw [hw] at h; rw [hw'] at hv'
              rw [mem_singleton] at h hv'
              exact hV (by rw [← hj2.2, hw', hw, ← hv', h])
          · rw [← hj2.2] at hv'
            rw [← e0] at hu
            have hA : (u, v') ∈ s064A j := by
              simp only [s064A, mem_union, mem_product]; exact Or.inl ⟨Or.inl hu, Or.inr hv'⟩
            rw [hb.2.1 _ hA]
            have hv0 : v' ∉ j 0 := fun h => Finset.disjoint_left.1 dj02 h hv'
            simp [s064val, hv0, hu]
      · simp only [hS, ↓reduceIte]
        rw [← hj2.1]; exact s064_ind hb.2
  -- the bound for each `(S', V')`
  have hbound : ∀ S' ∈ tS, ∀ V' ∈ tV,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s064Dom b₁ ω S' V' x) ≤
        if S' = ω 0 then (if V' = ω 2 then π else π * (1 / 2 : ℝ) ^ k)
          else π * s064κ k c * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' := by
    intro S' hS' V' hV'
    obtain ⟨hS'c, -⟩ := mem_filter.1 hS'
    have hS'k := (mem_powersetCard.1 hS'c).2
    unfold s064Dom
    by_cases hS : S' = ω 0
    · simp only [hS, ↓reduceIte]
      by_cases hV : V' = ω 2
      · simp only [hV, ↓reduceIte]
        exact le_of_eq (pr_congr fun x => by simp)
      · simp only [hV, ↓reduceIte]
        obtain ⟨v', rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hV').2
        by_cases hvU : v' ∈ s062U ω
        · have : pr (1 / 2 : ℝ) (fun x => G ω x ∧ (∀ w ∈ ({v'} : Finset (Fin n)),
              w ∉ s062U ω) ∧ ∀ w ∈ ({v'} : Finset (Fin n)), ∀ u ∈ ω 0, x (u, w) = b₁) = 0 :=
            (pr_congr fun x => by simp [hvU]).trans pr_false
          rw [this]; positivity
        · refine le_trans (le_of_eq (pr_congr fun x => ?_)) (s064_pr_other_anchor hω hvU)
          simp [hvU, hG]
    · simp only [hS, ↓reduceIte]
      exact s064_pr_ind hω hk hc hn hS'k
  -- summing
  calc ∑ S' ∈ tS, ∑ V' ∈ tV, ∑ ω' ∈ s with (ω' 0, ω' 2) = (S', V'),
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x)
      ≤ ∑ S' ∈ tS, ∑ V' ∈ tV, (if S' = ω 0 then (if V' = ω 2 then π else π * (1 / 2 : ℝ) ^ k)
          else π * s064κ k c * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S') :=
        Finset.sum_le_sum fun S' hS' => Finset.sum_le_sum fun V' hV' =>
          (hfib S' hS' V' hV').trans (hbound S' hS' V' hV')
    _ = ∑ S' ∈ tS.filter (· = ω 0), ∑ V' ∈ tV, (if V' = ω 2 then π else π * (1 / 2 : ℝ) ^ k) +
        ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0), ∑ _V' ∈ tV,
          π * s064κ k c * (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S' := by
        rw [← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
        congr 1
        · exact Finset.sum_congr rfl fun S' hS' => by
            rw [(mem_filter.1 hS').2]; simp
        · exact Finset.sum_congr rfl fun S' hS' => by
            simp [(mem_filter.1 hS').2]
    _ ≤ π * (1 + n * (1 / 2 : ℝ) ^ k) + π * (n * s064κ k c * (2 * s064ρ n k c i₀)) := by
        have htV : tV.card = n := by
          simp [tV, card_powersetCard]
        gcongr
        · -- the seed `S`
          have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
            mem_singleton.2 (mem_filter.1 hS').2
          have hnn : ∀ S' ∈ ({ω 0} : Finset (Finset (Fin n))), S' ∉ tS.filter (· = ω 0) →
              0 ≤ ∑ V' ∈ tV, (if V' = ω 2 then π else π * (1 / 2 : ℝ) ^ k) :=
            fun _ _ _ => Finset.sum_nonneg fun V' _ => by split_ifs <;> positivity
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
          rw [Finset.sum_singleton]
          calc ∑ V' ∈ tV, (if V' = ω 2 then π else π * (1 / 2 : ℝ) ^ k)
              ≤ ∑ V' ∈ tV, ((if V' = ω 2 then π else 0) + π * (1 / 2 : ℝ) ^ k) :=
                Finset.sum_le_sum fun V' _ => by split_ifs <;> simp [hπ0]
            _ = (if ω 2 ∈ tV then π else 0) + n * (π * (1 / 2 : ℝ) ^ k) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, htV,
                  nsmul_eq_mul]
            _ ≤ π * (1 + n * (1 / 2 : ℝ) ^ k) := by
                have : (if ω 2 ∈ tV then π else 0) ≤ π := by split_ifs <;> simp [hπ0]
                nlinarith
        · -- the other seeds
          rw [Finset.sum_congr rfl fun S' _ => by rw [Finset.sum_const, htV, nsmul_eq_mul]]
          have hF : tS.filter (fun S' => ¬ S' = ω 0) =
              ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
            rw [Finset.filter_filter]; congr 1; ext S'; tauto
          rw [hF, ← Finset.mul_sum, ← Finset.mul_sum]
          have hU : (s062U ω).card ≤ k + c + 1 := by
            rw [s062_card_U hω, s064_sum_s]
          have := s064_sum_cost (n := n) (k := k) (c := c) h0 hU i₀ hρ
          have hκ := s064_κ_nonneg k c
          calc (n : ℝ) * (π * s064κ k c * ∑ S' ∈ _, (1 / 2 : ℝ) ^ s064cost (ω 0) (s062U ω) S')
              ≤ (n : ℝ) * (π * s064κ k c * (2 * s064ρ n k c i₀)) := by gcongr
            _ = _ := by ring
    _ = π * s064Cl n k c i₀ := by unfold s064Cl; ring

end Close

end Modal.Random
