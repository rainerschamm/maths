import Maths.Random.S079Pair

/-!
# S79, part 5: the near and swapped pairs

For a configuration `ω = (Q, R, T, V)` with `G_ω` and a second one `ω'` with `G_ω'`, there are no
arrows between `R'` and `Q'` in either direction (the set `K(R', Q')`). With `X = R, Y = Q`
(*near* pairs: `4|R ∩ R'| > 3M`) or `X = Q, Y = R` (*swapped* pairs: `4|Q ∩ R'| > 3M`), and
`B₀ = R' ∩ X`, `M' = R' \ X`, `K₀ = Q' ∩ Y`, `J' = Q' \ Y`, the arrows of `K(R', Q')` that `ω` does
not forbid include (`s079_card_KA`) those from `K₀` to `M'`, from `M' \ T` to `K₀`, from `B₀` to
`J'`, and, for the points of `J'` outside the configuration (`O`), from them to `B₀` and between
them and `M'` in both directions (the book's (N1), (N2), (W1), (W2); for a point of `M'` in `T`
only one direction counts, as in the book).

* `s079_KA_le`: `2^{-|K \ A|} ≤ ∏_{z ∈ M'} f(z) ∏_{y ∈ J'} g(y)` with
  `f(z) = 2^{-k} (1 or 2^{-k})` (`z ∈ T` or not) and `g(y) = 8^{m₁} 2^{-c}` (`y ∈ U`) or
  `4^{m₁} 4^{-c}` (`y ∈ O`), when `|M'| ≤ m₁` (the factors `4^{|J'||M'|}` of the book are moved
  onto the points of `J'`, as in S093).
* `s079_close_sum`: by uniqueness (`R'` determines `ω'`), the device
  `Pr(G_ω ∧ no arrow of K) ≤ 2^{-|A|} 2^{-|K \ A|} e₀^{n - t - |R' ∪ Q'|}`, and the sums over
  `R'` and `Q'` (`s093_sum_sets_le`, `s093_geom_le`): the near (or swapped) pairs of `ω`
  contribute at most `Pr(G_ω) ι⁻¹ e₀^{-(c+k)} · 4M` when `M W_f ≤ 1/2` and `M W_g ≤ 1/2`,
  `W_f = b 2^{-k} + n 4^{-k}`, `W_g = 4M 8^{m₁} 2^{-c} + n 4^{m₁} 4^{-c}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The arrows between `R'` and `Q'`. -/
def s079K (R' Q' : Finset (Fin n)) : Finset (Fin n × Fin n) := R' ×ˢ Q' ∪ Q' ×ˢ R'

/-! ## The arrows that `ω` does not forbid -/

section Card

variable {a : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The arrows of `K(R', Q')` not forbidden by `ω`.** -/
theorem s079_card_KA (hω : ω ∈ s062Cfg n s) {xi yi : Fin 4}
    (hxy : (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1)) {R' Q' : Finset (Fin n)}
    (hRQ : Disjoint R' Q') :
    (Q' ∩ ω yi).card * (R' \ ω xi).card + ((R' \ ω xi) \ ω 2).card * (Q' ∩ ω yi).card +
        (R' ∩ ω xi).card * (Q' \ ω yi).card +
        ((Q' \ ω yi) \ s062U ω).card * (R' ∩ ω xi).card +
        (R' \ ω xi).card * ((Q' \ ω yi) \ s062U ω).card +
        ((Q' \ ω yi) \ s062U ω).card * (R' \ ω xi).card ≤
      (s079K R' Q' \ s079A a ω).card := by
  classical
  obtain ⟨-, -, -, -, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  set M' := R' \ ω xi
  set B0 := R' ∩ ω xi
  set K0 := Q' ∩ ω yi
  set J' := Q' \ ω yi
  set JO := J' \ s062U ω
  set B1 := K0 ×ˢ M'
  set B2 := (M' \ ω 2) ×ˢ K0
  set B3 := B0 ×ˢ J'
  set B4 := JO ×ˢ B0
  set B5 := M' ×ˢ JO
  set B6 := JO ×ˢ M'
  have hU : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u => s062_mem_U4
  have hAU := s079_A_sub a ω
  -- memberships
  have mM : ∀ u ∈ M', u ∈ R' ∧ u ∉ ω xi := fun u h => mem_sdiff.1 h
  have mB : ∀ u ∈ B0, u ∈ R' ∧ u ∈ ω xi := fun u h => mem_inter.1 h
  have mK : ∀ u ∈ K0, u ∈ Q' ∧ u ∈ ω yi := fun u h => mem_inter.1 h
  have mJ : ∀ u ∈ J', u ∈ Q' ∧ u ∉ ω yi := fun u h => mem_sdiff.1 h
  have mO : ∀ u ∈ JO, u ∈ J' ∧ u ∉ s062U ω := fun u h => mem_sdiff.1 h
  have nRQ : ∀ u, u ∈ R' → u ∉ Q' := fun u h1 h2 => Finset.disjoint_left.1 hRQ h1 h2
  -- not forbidden
  have nA_O1 : ∀ u v, u ∉ s062U ω → (u, v) ∉ s079A a ω := fun u v hu h =>
    hu (mem_product.1 (hAU h)).1
  have nA_O2 : ∀ u v, v ∉ s062U ω → (u, v) ∉ s079A a ω := fun u v hv h =>
    hv (mem_product.1 (hAU h)).2
  have nA1 : ∀ i ∈ B1, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h hA
    obtain ⟨hu, hv⟩ := mem_product.1 h
    have hu' := (mK u hu).2; have hv' := (mM v hv).2
    rcases s079_mem_A.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact hv' ‹_› | exact d01 u hu' h1 | exact d01 u h1 hu' | exact d02 u hu' h1
      | exact d12 u hu' h1 | exact d03 u hu' h1 | exact d13 u hu' h1
  have nA2 : ∀ i ∈ B2, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h hA
    obtain ⟨hu, hv⟩ := mem_product.1 h
    obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
    have hu' := (mM u hu1).2; have hv' := (mK v hv).2
    rcases s079_mem_A.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, -, h2⟩ | ⟨-, h1, -⟩ <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact hu' ‹_› | exact hu2 h1 | exact d01 v hv' h2 | exact d01 v h2 hv'
      | exact d02 v hv' h2 | exact d12 v hv' h2
  have nA3 : ∀ i ∈ B3, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h hA
    obtain ⟨hu, hv⟩ := mem_product.1 h
    have hu' := (mB u hu).2; have hv' := (mJ v hv).2
    rcases s079_mem_A.1 hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact hv' ‹_› | exact d01 u hu' h1 | exact d01 u h1 hu' | exact d02 u hu' h1
      | exact d12 u hu' h1 | exact d03 u hu' h1 | exact d13 u hu' h1
  have nA4 : ∀ i ∈ B4, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h; exact nA_O1 u v (mO u (mem_product.1 h).1).2
  have nA5 : ∀ i ∈ B5, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h; exact nA_O2 u v (mO v (mem_product.1 h).2).2
  have nA6 : ∀ i ∈ B6, i ∉ s079A a ω := by
    rintro ⟨u, v⟩ h; exact nA_O1 u v (mO u (mem_product.1 h).1).2
  -- inside `K`
  have sK1 : B1 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_right _ (mem_product.2 ⟨(mK _ hu).1, (mM _ hv).1⟩)
  have sK2 : B2 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_left _ (mem_product.2 ⟨(mM _ (mem_sdiff.1 hu).1).1, (mK _ hv).1⟩)
  have sK3 : B3 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_left _ (mem_product.2 ⟨(mB _ hu).1, (mJ _ hv).1⟩)
  have sK4 : B4 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_right _ (mem_product.2 ⟨(mJ _ (mO _ hu).1).1, (mB _ hv).1⟩)
  have sK5 : B5 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_left _ (mem_product.2 ⟨(mM _ hu).1, (mJ _ (mO _ hv).1).1⟩)
  have sK6 : B6 ⊆ s079K R' Q' := fun i h => by
    obtain ⟨hu, hv⟩ := mem_product.1 h
    exact mem_union_right _ (mem_product.2 ⟨(mJ _ (mO _ hu).1).1, (mM _ hv).1⟩)
  -- disjoint
  have hKJ : ∀ u, u ∈ K0 → u ∉ J' := fun u h1 h2 => (mJ u h2).2 (mK u h1).2
  have hBM : ∀ u, u ∈ B0 → u ∉ M' := fun u h1 h2 => (mM u h2).2 (mB u h1).2
  have dj : ∀ (P P' : Finset (Fin n × Fin n)),
      (∀ u v, (u, v) ∈ P → (u, v) ∈ P' → False) → Disjoint P P' := fun P P' h =>
    Finset.disjoint_left.2 fun ⟨u, v⟩ h1 h2 => h u v h1 h2
  have d12' : Disjoint B1 B2 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_sdiff.1 (mem_product.1 h2).1).1).1 (mK u (mem_product.1 h1).1).1
  have d13' : Disjoint B1 B3 := dj _ _ fun u v h1 h2 =>
    nRQ u (mB u (mem_product.1 h2).1).1 (mK u (mem_product.1 h1).1).1
  have d14' : Disjoint B1 B4 := dj _ _ fun u v h1 h2 =>
    hKJ u (mem_product.1 h1).1 (mO u (mem_product.1 h2).1).1
  have d15' : Disjoint B1 B5 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_product.1 h2).1).1 (mK u (mem_product.1 h1).1).1
  have d16' : Disjoint B1 B6 := dj _ _ fun u v h1 h2 =>
    hKJ u (mem_product.1 h1).1 (mO u (mem_product.1 h2).1).1
  have d23' : Disjoint B2 B3 := dj _ _ fun u v h1 h2 =>
    hBM u (mem_product.1 h2).1 (mem_sdiff.1 (mem_product.1 h1).1).1
  have d24' : Disjoint B2 B4 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_sdiff.1 (mem_product.1 h1).1).1).1 (mJ u (mO u (mem_product.1 h2).1).1).1
  have d25' : Disjoint B2 B5 := dj _ _ fun u v h1 h2 =>
    hKJ v (mem_product.1 h1).2 (mO v (mem_product.1 h2).2).1
  have d26' : Disjoint B2 B6 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_sdiff.1 (mem_product.1 h1).1).1).1 (mJ u (mO u (mem_product.1 h2).1).1).1
  have d34' : Disjoint B3 B4 := dj _ _ fun u v h1 h2 =>
    nRQ u (mB u (mem_product.1 h1).1).1 (mJ u (mO u (mem_product.1 h2).1).1).1
  have d35' : Disjoint B3 B5 := dj _ _ fun u v h1 h2 =>
    hBM u (mem_product.1 h1).1 (mem_product.1 h2).1
  have d36' : Disjoint B3 B6 := dj _ _ fun u v h1 h2 =>
    nRQ u (mB u (mem_product.1 h1).1).1 (mJ u (mO u (mem_product.1 h2).1).1).1
  have d45' : Disjoint B4 B5 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_product.1 h2).1).1 (mJ u (mO u (mem_product.1 h1).1).1).1
  have d46' : Disjoint B4 B6 := dj _ _ fun u v h1 h2 =>
    hBM v (mem_product.1 h1).2 (mem_product.1 h2).2
  have d56' : Disjoint B5 B6 := dj _ _ fun u v h1 h2 =>
    nRQ u (mM u (mem_product.1 h1).1).1 (mJ u (mO u (mem_product.1 h2).1).1).1
  have hsub : B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ⊆ s079K R' Q' \ s079A a ω := by
    intro i hi
    simp only [mem_union] at hi
    rw [mem_sdiff]
    rcases hi with ((((h | h) | h) | h) | h) | h
    exacts [⟨sK1 h, nA1 i h⟩, ⟨sK2 h, nA2 i h⟩, ⟨sK3 h, nA3 i h⟩, ⟨sK4 h, nA4 i h⟩,
      ⟨sK5 h, nA5 i h⟩, ⟨sK6 h, nA6 i h⟩]
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d16', d26'⟩, d36'⟩, d46'⟩,
      d56'⟩),
    card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨d15', d25'⟩, d35'⟩, d45'⟩),
    card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨d14', d24'⟩, d34'⟩),
    card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d13', d23'⟩),
    card_union_of_disjoint d12'] at hc
  simp only [B1, B2, B3, B4, B5, B6, card_product] at hc
  exact hc

end Card

/-! ## The weights -/

/-- The weight of a point of `M'`. -/
noncomputable def s079f (T : Finset (Fin n)) (k : ℕ) (z : Fin n) : ℝ :=
  (1 / 2 : ℝ) ^ k * (if z ∈ T then 1 else (1 / 2 : ℝ) ^ k)

/-- The weight of a point of `J'`. -/
noncomputable def s079g (U : Finset (Fin n)) (c m₁ : ℕ) (y : Fin n) : ℝ :=
  if y ∈ U then 8 ^ m₁ * (1 / 2 : ℝ) ^ c else 4 ^ m₁ * (1 / 4 : ℝ) ^ c

lemma s079f_nonneg (T : Finset (Fin n)) (k : ℕ) (z : Fin n) : 0 ≤ s079f T k z := by
  unfold s079f; split_ifs <;> positivity

lemma s079g_nonneg (U : Finset (Fin n)) (c m₁ : ℕ) (y : Fin n) : 0 ≤ s079g U c m₁ y := by
  unfold s079g; split_ifs <;> positivity

lemma s079_prod_f (T M' : Finset (Fin n)) (k : ℕ) :
    ∏ z ∈ M', s079f T k z = (1 / 2 : ℝ) ^ (k * M'.card) * (1 / 2 : ℝ) ^ (k * (M' \ T).card) := by
  classical
  unfold s079f
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const_one,
    one_mul, Finset.prod_const, ← pow_mul, ← pow_mul, ← sdiff_eq_filter]

lemma s079_prod_g (U J' : Finset (Fin n)) (c m₁ : ℕ) :
    ∏ y ∈ J', s079g U c m₁ y =
      (8 ^ m₁ * (1 / 2 : ℝ) ^ c) ^ (J' ∩ U).card * (4 ^ m₁ * (1 / 4 : ℝ) ^ c) ^ (J' \ U).card := by
  classical
  unfold s079g
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    ← sdiff_eq_filter]

section Weights

variable {a : Bool} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The weights bound `2^{-|K \ A|}`.** -/
theorem s079_KA_le (hω : ω ∈ s062Cfg n s) {xi yi : Fin 4}
    (hxy : (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1)) {R' Q' : Finset (Fin n)}
    (hRQ : Disjoint R' Q') {c k m₁ : ℕ} (hR' : R'.card = c) (hQ' : Q'.card = k)
    (hm : (R' \ ω xi).card ≤ m₁) :
    (1 / 2 : ℝ) ^ (s079K R' Q' \ s079A a ω).card ≤
      (∏ z ∈ R' \ ω xi, s079f (ω 2) k z) * ∏ y ∈ Q' \ ω yi, s079g (s062U ω) c m₁ y := by
  have hK := s079_card_KA (a := a) hω hxy hRQ
  rw [s079_prod_f, s079_prod_g]
  set m := (R' \ ω xi).card
  set mT := ((R' \ ω xi) \ ω 2).card
  set kk := (Q' ∩ ω yi).card
  set bb := (R' ∩ ω xi).card
  set i := (Q' \ ω yi).card
  set iO := ((Q' \ ω yi) \ s062U ω).card
  set iU := ((Q' \ ω yi) ∩ s062U ω).card
  have hk : kk + i = k := by rw [← hQ']; exact card_inter_add_card_sdiff Q' (ω yi)
  have hc : bb + m = c := by rw [← hR']; exact card_inter_add_card_sdiff R' (ω xi)
  have hi : iU + iO = i := card_inter_add_card_sdiff _ _
  have hmT : mT ≤ m := card_le_card sdiff_subset
  set E := kk * m + mT * kk + bb * i + iO * bb + m * iO + iO * m
  have hE : (1 / 2 : ℝ) ^ (s079K R' Q' \ s079A a ω).card ≤ (1 / 2 : ℝ) ^ E :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  set P := k * m + k * mT + c * iU + 2 * c * iO
  set Qx := 3 * m₁ * iU + 2 * m₁ * iO
  have hPQ : P ≤ E + Qx := by
    have h1 := Nat.mul_le_mul_left iU hm
    have h2 := Nat.mul_le_mul_left iU (hmT.trans hm)
    have h3 := Nat.mul_le_mul_left iO hm
    have h4 := Nat.mul_le_mul_left iO (hmT.trans hm)
    simp only [P, E, Qx, ← hk, ← hc, ← hi]
    nlinarith
  have hR : (1 / 2 : ℝ) ^ (k * m) * (1 / 2 : ℝ) ^ (k * mT) *
      ((8 ^ m₁ * (1 / 2 : ℝ) ^ c) ^ iU * (4 ^ m₁ * (1 / 4 : ℝ) ^ c) ^ iO) =
      (1 / 2 : ℝ) ^ P * 2 ^ Qx := by
    have e8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    have e4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have e14 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [e14, e8, e4]
    simp only [P, Qx]
    generalize (2 : ℝ) = t
    ring
  rw [hR]
  clear_value E P Qx
  refine hE.trans ?_
  have : (1 / 2 : ℝ) ^ E = (1 / 2 : ℝ) ^ (E + Qx) * 2 ^ Qx := by
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hPQ)
    (by positivity)

end Weights

/-! ## The sums over `R'` and `Q'` -/

section Sums

variable {a : Bool} {k c b j : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The pairs `(R', Q')` near `X = ω xi`. -/
def s079PX (ω : Fin 4 → Finset (Fin n)) (xi : Fin 4) (c k M : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((powersetCard c (univ : Finset (Fin n))) ×ˢ (powersetCard k (univ : Finset (Fin n)))).filter
    fun RQ => Disjoint RQ.1 RQ.2 ∧ 3 * M < 4 * (ω xi ∩ RQ.1).card

lemma s079_sum_f_le (X T : Finset (Fin n)) (k : ℕ) :
    ∑ z ∈ univ \ X, s079f T k z ≤ T.card * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k := by
  classical
  calc ∑ z ∈ univ \ X, s079f T k z ≤ ∑ z, s079f T k z :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => s079f_nonneg _ _ _
    _ = ∑ z ∈ T, (1 / 2 : ℝ) ^ k + ∑ z ∈ univ.filter (fun z => z ∉ T), (1 / 4 : ℝ) ^ k := by
        unfold s079f
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun z => z ∈ T)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun z hz => by simp [hz]
        · refine Finset.sum_congr rfl fun z hz => ?_
          simp only [mem_filter] at hz
          simp only [hz.2, ite_false, ← mul_pow]; norm_num
    _ ≤ T.card * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have := card_filter_le (univ : Finset (Fin n)) (fun z => z ∉ T)
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this

lemma s079_sum_g_le (Y U : Finset (Fin n)) (c m₁ : ℕ) :
    ∑ y ∈ univ \ Y, s079g U c m₁ y ≤
      U.card * (8 ^ m₁ * (1 / 2 : ℝ) ^ c) + n * (4 ^ m₁ * (1 / 4 : ℝ) ^ c) := by
  classical
  calc ∑ y ∈ univ \ Y, s079g U c m₁ y ≤ ∑ y, s079g U c m₁ y :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => s079g_nonneg _ _ _ _
    _ = ∑ y ∈ U, 8 ^ m₁ * (1 / 2 : ℝ) ^ c +
          ∑ y ∈ univ.filter (fun z => z ∉ U), 4 ^ m₁ * (1 / 4 : ℝ) ^ c := by
        unfold s079g
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have := card_filter_le (univ : Finset (Fin n)) (fun z => z ∉ U)
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this

/-- **The sum of `2^{-|K \ A|}` over the near (or swapped) pairs `(R', Q')`.** -/
theorem s079_sum_RQ (hω : ω ∈ s062Cfg n ![k, c, b, j]) {xi yi : Fin 4}
    (hxy : (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1)) {M : ℕ} (hM1 : 1 ≤ M) (hkc : k + 1 = c)
    (hcM : c ≤ M) (hbM : b ≤ M) (hjM : j ≤ M)
    (hWf : (M : ℝ) * (b * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k) ≤ 1 / 2)
    (hWg : (M : ℝ) * (4 * M * (8 ^ (M / 4) * (1 / 2 : ℝ) ^ c) +
      n * (4 ^ (M / 4) * (1 / 4 : ℝ) ^ c)) ≤ 1 / 2) :
    ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card ≤ 4 * M := by
  classical
  obtain ⟨c0, c1, c2, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hX : (ω xi).card ≤ c ∧ (ω yi).card ≤ k + 1 := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  set F : Finset (Fin n) → ℝ := fun R' => ∏ z ∈ R' \ ω xi, s079f (ω 2) k z
  set G : Finset (Fin n) → ℝ := fun Q' => ∏ y ∈ Q' \ ω yi, s079g (s062U ω) c (M / 4) y
  set PR := (powersetCard c (univ : Finset (Fin n))).filter
    (fun R' => 0 ≤ (R' \ ω xi).card ∧ (R' \ ω xi).card ≤ M / 4)
  set PQ := (powersetCard k (univ : Finset (Fin n))).filter
    (fun Q' => 0 ≤ (Q' \ ω yi).card ∧ (Q' \ ω yi).card ≤ k)
  have hF0 : ∀ R', 0 ≤ F R' := fun R' => Finset.prod_nonneg fun z _ => s079f_nonneg _ _ _
  have hG0 : ∀ Q', 0 ≤ G Q' := fun Q' => Finset.prod_nonneg fun z _ => s079g_nonneg _ _ _ _
  -- one pair
  have hone : ∀ RQ ∈ s079PX ω xi c k M,
      (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card ≤ F RQ.1 * G RQ.2 := by
    rintro ⟨R', Q'⟩ h
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at h
    obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hRQ, hnear⟩ := h
    have hm : (R' \ ω xi).card ≤ M / 4 := by
      have := card_inter_add_card_sdiff R' (ω xi)
      rw [inter_comm] at hnear
      omega
    exact s079_KA_le hω hxy hRQ hR' hQ' hm
  -- the sums
  have hsub : s079PX ω xi c k M ⊆ PR ×ˢ PQ := by
    rintro ⟨R', Q'⟩ h
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at h
    obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hRQ, hnear⟩ := h
    simp only [PR, PQ, mem_product, mem_filter, mem_powersetCard, subset_univ, true_and,
      Nat.zero_le]
    refine ⟨⟨hR', ?_⟩, ⟨hQ', ?_⟩⟩
    · have := card_inter_add_card_sdiff R' (ω xi)
      rw [inter_comm] at hnear
      omega
    · rw [← hQ']; exact card_le_card sdiff_subset
  have hFs : ∑ R' ∈ PR, F R' ≤ 2 := by
    have h1 := s093_sum_sets_le (ω xi) c 0 0 (M / 4) M (s079f (ω 2) k)
      (fun z => s079f_nonneg _ _ _) (by omega) (by omega) hM1
    have hW := s079_sum_f_le (ω xi) (ω 2) k
    rw [c2] at hW
    have hW0 : 0 ≤ ∑ z ∈ univ \ ω xi, s079f (ω 2) k z :=
      Finset.sum_nonneg fun z _ => s079f_nonneg _ _ _
    have hMW : (M : ℝ) * ∑ z ∈ univ \ ω xi, s079f (ω 2) k z ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW (by positivity)).trans hWf
    have h2 := s093_geom_le (by positivity) hW0 hMW 0 (M / 4) 0
    simp only [add_zero, pow_zero, mul_one] at h1 h2
    exact h1.trans h2
  have hGs : ∑ Q' ∈ PQ, G Q' ≤ 2 * M := by
    have h1 := s093_sum_sets_le (ω yi) k 1 0 k M (s079g (s062U ω) c (M / 4))
      (fun z => s079g_nonneg _ _ _ _) hX.2 (by omega) hM1
    have hW := s079_sum_g_le (ω yi) (s062U ω) c (M / 4)
    have hU : ((s062U ω).card : ℝ) ≤ 4 * M := by
      rw [s062_card_U hω, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have : k + c + b + j ≤ 4 * M := by omega
      exact_mod_cast this
    have hW' : ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y ≤
        4 * M * (8 ^ (M / 4) * (1 / 2 : ℝ) ^ c) + n * (4 ^ (M / 4) * (1 / 4 : ℝ) ^ c) :=
      hW.trans (add_le_add (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl)
    have hW0 : 0 ≤ ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y :=
      Finset.sum_nonneg fun z _ => s079g_nonneg _ _ _ _
    have hMW : (M : ℝ) * ∑ y ∈ univ \ ω yi, s079g (s062U ω) c (M / 4) y ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW' (by positivity)).trans hWg
    have h2 := s093_geom_le (by positivity) hW0 hMW 0 k 1
    simp only [pow_zero, mul_one, pow_one] at h1 h2
    exact h1.trans h2
  calc ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card
      ≤ ∑ RQ ∈ s079PX ω xi c k M, F RQ.1 * G RQ.2 := Finset.sum_le_sum hone
    _ ≤ ∑ RQ ∈ PR ×ˢ PQ, F RQ.1 * G RQ.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun RQ _ _ => mul_nonneg (hF0 _) (hG0 _)
    _ = (∑ R' ∈ PR, F R') * ∑ Q' ∈ PQ, G Q' := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 2 * (2 * M) := mul_le_mul hFs hGs (Finset.sum_nonneg fun Q' _ => hG0 Q') (by norm_num)
    _ = 4 * M := by ring

end Sums

/-! ## The near (or swapped) pairs of one configuration -/

section Close

variable {a : Bool} {k c b j : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The near (or swapped) pairs**: by uniqueness and the device,
`∑_{ω' near X} Pr(G_ω ∧ G_ω') ≤ 2^{-α} e₀^{n - t - (c + k)} ∑_{(R', Q')} 2^{-|K \ A|}`. -/
theorem s079_close_pr (hω : ω ∈ s062Cfg n (s079D a n k c b j).s) {xi : Fin 4} {M : ℕ}
    (hck : k + c + b + j + (c + k) ≤ n) :
    ∑ ω' ∈ (s062Cfg n (s079D a n k c b j).s).filter
        (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s079Good a ω x ∧ s079Good a ω' x) ≤
      (1 / 2 : ℝ) ^ (s079A a ω).card *
        s062e0 (1 - 1 / 2) ![k, c, b, j] s079rq ^ (n - (k + c + b + j) - (c + k)) *
        ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card := by
  classical
  have hω4 : ω ∈ s062Cfg n ![k, c, b, j] := hω
  set cfg := s062Cfg n (s079D a n k c b j).s
  set e0 := s062e0 (1 - 1 / 2) ![k, c, b, j] s079rq with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hmaps : ∀ ω' ∈ cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
      (ω' 1, ω' 0) ∈ s079PX ω xi c k M := by
    intro ω' h
    obtain ⟨hω', hn⟩ := mem_filter.1 h
    have hω'4 : ω' ∈ s062Cfg n ![k, c, b, j] := hω'
    obtain ⟨c0, c1, -, -, d01, -⟩ := s062_cfg4 hω'4
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨by simpa using c1, by simpa using c0⟩, Finset.disjoint_left.2 fun v h1 h0 =>
      d01 v h0 h1, ?_⟩
    rw [inter_comm] at hn ⊢; exact hn
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun RQ hRQ => ?_
  obtain ⟨R', Q'⟩ := RQ
  simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at hRQ
  obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hdisj, -⟩ := hRQ
  -- uniqueness
  have h1 := s062_sum_uniq (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ((cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card)).filter
      (fun ω' => (ω' 1, ω' 0) = (R', Q')))
    (s079Good a ω) (fun x => ∀ i ∈ s079K R' Q', x i = false) (fun ω' => s079Good a ω')
    (fun x ω1 h1 ω2 h2 g1 g2 => by
      obtain ⟨h1, e1⟩ := mem_filter.1 h1
      obtain ⟨h2, e2⟩ := mem_filter.1 h2
      have e : ω1 1 = ω2 1 := by
        have := e1.trans e2.symm; simp only [Prod.mk.injEq] at this; exact this.1
      exact s079_det (mem_filter.1 h1).1 (mem_filter.1 h2).1 g1 g2 e)
    (fun x ω1 h1 g1 => by
      obtain ⟨-, e1⟩ := mem_filter.1 h1
      simp only [Prod.mk.injEq] at e1
      intro i hi
      refine s079_forb (a := a) (ω := ω1) g1 ?_
      obtain ⟨u, v⟩ := i
      rw [s079_mem_A]
      simp only [s079K, mem_union, mem_product, ← e1.1, ← e1.2] at hi
      rcases hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩))
  refine h1.trans ?_
  -- the device
  have hK : s079K R' Q' ⊆ (R' ∪ Q') ×ˢ (R' ∪ Q') := by
    intro i hi
    simp only [s079K, mem_union, mem_product] at hi ⊢
    tauto
  have h2 := s079_pr_close_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hω s079_rq_inj
    (s079_A_sub a ω) (G := s079Good a ω) (fun x g i hi => s079_forb g hi)
    (fun x g v hv => s079_good_E g hv) (R' ∪ Q') (s079K R' Q') hK
  refine h2.trans ?_
  have hcardA : (s079A a ω ∪ s079K R' Q').card =
      (s079A a ω).card + (s079K R' Q' \ s079A a ω).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  have hcardO : n - (k + c + b + j) - (c + k) ≤ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h3 := card_union_le (s062U ω) (R' ∪ Q')
    have h4 := card_union_le R' Q'
    have h5 := s062_card_U hω4
    rw [Fin.sum_univ_four] at h5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h5
    omega
  have he : e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card ≤ e0 ^ (n - (k + c + b + j) - (c + k)) :=
    pow_le_pow_of_le_one he00 he01 hcardO
  rw [hcardA, pow_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have : (0 : ℝ) ≤ (1 / 2) ^ (s079K R' Q' \ s079A a ω).card := by positivity
  calc (1 / 2 : ℝ) ^ (s079A a ω).card * (1 / 2) ^ (s079K R' Q' \ s079A a ω).card *
        s062e0 (1 / 2) (s079D a n k c b j).s (s079D a n k c b j).rq ^
          (univ \ (s062U ω ∪ (R' ∪ Q'))).card
      = (1 / 2 : ℝ) ^ (s079A a ω).card * (1 / 2) ^ (s079K R' Q' \ s079A a ω).card *
          e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
        rw [he0]; norm_num; rfl
    _ ≤ (1 / 2 : ℝ) ^ (s079A a ω).card * (1 / 2) ^ (s079K R' Q' \ s079A a ω).card *
          e0 ^ (n - (k + c + b + j) - (c + k)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end Close

end Modal.Random
