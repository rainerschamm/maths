import Maths.Random.S149T1Pair
import Maths.Random.S073Inner

/-!
# S149, `t = 1`, part 3: the close pairs

Theorem 149 (monograph Theorem A.27), the case `t = 1`, at `p = 1/2`. For a configuration
`ω = (S, C, T, Q)`, the second configurations `ω'` with `|S ∩ S'| ≥ i₀` contribute at most
`Pr(Good ω) Cl` to `∑_{ω'} Pr(Good ω ∧ Good ω')` (`s149t_close`), where (`t = k + c + 3 + e`)

  `Cl = 1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m`,
  `ρ_m = k (64/49) (32/49)^{k-m} (t + n 2^{-k})`.

* the good event of `ω'` determines `C' = {u ∉ S' : no arrow into S'}`,
  `T' = {u : no arrow into C'}` and the pool `Q'` from `S'` (`s149t_C_eq`, `s149t_T_eq`,
  `s149t_Q_eq`), so for each `S'` at most one `ω'` is good (`s149t_uniq`);
* `S' = S`: at most `Pr(Good ω)`;
* `S' ≠ S`: `S'` is independent; with `W = S' \ S`, `m = |W|`, `i = k - m`, `a = |W ∩ U|`, the
  arrows `(S ∩ S') × (W \ Q)`, `(W \ (C ∪ T)) × (S ∩ S')` and the arrows among `W` with an end
  outside `U` are not prescribed by `ω` and are read only by the requirements of the points of
  `S'`: dropping those (each factor at least `49/64` when `e₀ ≥ 7/8`) costs `(64/49)^k`, and
  the arrows are at least `i a + (2 i + m)(m - a)` (`s149t_pr_ind`):
  `Pr(Good ω ∧ Ind S') ≤ Pr(Good ω) ∏_{w ∈ W} ψ(w)` with `ψ = (64/49)(32/49)^i` on `U` and
  `(64/49)(32/49)^i 2^{-k}` outside. Summed over `S'` with the elementary symmetric bound
  (`s149t_sum_cost`). This is the book's ranges III and IV with the far pairs reaching up to
  `i₀`, with a cruder constant.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

section Uniq

variable {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s149t_mem_A {a b : Fin 4} (hp : (a, b) ∈ s149tForb η ℓ) {u v : Fin n} (hu : u ∈ ω a)
    (hv : v ∈ ω b) : (u, v) ∈ s149tA η ℓ ω :=
  mem_biUnion.2 ⟨(a, b), hp, mem_product.2 ⟨hu, hv⟩⟩

lemma s149t_hit_in (hω : ω ∈ s062Cfg n (s149tS k c e)) (hG : s149tGood η ℓ ω x) {u : Fin n}
    {a : Fin 4} (hu : u ∈ ω a) {r : Fin 5} (hr : r ∈ s149tReqIn η ℓ a) :
    ∃ v ∈ ω (s149tTg r), x (u, v) = true := by
  have hr' : r ∈ s149tReq η ℓ ω u := by rw [s149t_req_in hω hu]; exact hr
  have hj : (u, r) ∈ s149tJ η ℓ ω := by
    simp only [s149tJ, mem_filter, mem_product, mem_univ, true_and]; exact hr'
  obtain ⟨i, hi, hx⟩ := hG.2 _ hj
  rw [s149t_H_in hω hr' (s062_sub_U ω a hu)] at hi
  obtain ⟨h1, h2⟩ := mem_product.1 hi
  rw [mem_singleton] at h1
  exact ⟨i.2, h2, by rw [← h1]; exact hx⟩

lemma s149t_hit_out (hG : s149tGood η ℓ ω x) {u : Fin n} (hu : u ∉ s062U ω) {r : Fin 5}
    (hr : r ∈ s149tReqOut) : ∃ i ∈ s149tH η ω u r, x i = true := by
  have hj : (u, r) ∈ s149tJ η ℓ ω := by
    simp only [s149tJ, mem_filter, mem_product, mem_univ, true_and]
    rw [s149t_req_out η ℓ hu]; exact hr
  exact hG.2 _ hj

lemma s149t_f7 : ∀ η ℓ : Bool, (0 : Fin 5) ∈ s149tReqIn η ℓ 2 ∧ (0 : Fin 5) ∈ s149tReqIn η ℓ 3 ∧
    (1 : Fin 5) ∈ s149tReqIn η ℓ 0 ∧ (1 : Fin 5) ∈ s149tReqIn η ℓ 1 ∧
    (1 : Fin 5) ∈ s149tReqIn η ℓ 3 ∧ ((0, 0) : Fin 4 × Fin 4) ∈ s149tForb η ℓ ∧
    ((1, 0) : Fin 4 × Fin 4) ∈ s149tForb η ℓ ∧ ((2, 1) : Fin 4 × Fin 4) ∈ s149tForb η ℓ ∧
    ((0, 3) : Fin 4 × Fin 4) ∈ s149tForb η ℓ ∧
    (η = true → ((3, 2) : Fin 4 × Fin 4) ∈ s149tForb η ℓ) ∧
    (η = false → ((2, 3) : Fin 4 × Fin 4) ∈ s149tForb η ℓ) := by decide

lemma s149t_out_of {u : Fin n} (h0 : u ∉ ω 0)
    (h1 : u ∉ ω 1) (h2 : u ∉ ω 2) (h3 : u ∉ ω 3) : u ∉ s062U ω := by
  intro hu
  obtain ⟨a, ha⟩ := s062_mem_U.1 hu
  fin_cases a
  · exact h0 ha
  · exact h1 ha
  · exact h2 ha
  · exact h3 ha

lemma s149t_disj (hω : ω ∈ s062Cfg n (s149tS k c e)) {a b : Fin 4} (hab : a ≠ b) {u : Fin n}
    (ha : u ∈ ω a) : u ∉ ω b := fun hb => hab (s149t_key hω ha hb)

/-- **`C = {u ∉ S : no arrow into S}`.** -/
lemma s149t_C_eq (hω : ω ∈ s062Cfg n (s149tS k c e)) (hG : s149tGood η ℓ ω x) :
    ω 1 = univ.filter (fun u => u ∉ ω 0 ∧ ∀ w ∈ ω 0, x (u, w) = false) := by
  obtain ⟨f1, f2, -, -, -, -, f7, -⟩ := s149t_f7 η ℓ
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    exact ⟨s149t_disj hω (by decide) hu, fun w hw => hG.1 _ (s149t_mem_A f7 hu hw)⟩
  · rintro ⟨hu0, hu⟩
    by_contra hu1
    have hno : ∀ v ∈ ω 0, x (u, v) = true → False := fun v hv hx => by
      rw [hu v hv] at hx; exact Bool.false_ne_true hx
    by_cases hu2 : u ∈ ω 2
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG hu2 f1; exact hno v hv hx
    by_cases hu3 : u ∈ ω 3
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG hu3 f2; exact hno v hv hx
    obtain ⟨i, hi, hx⟩ := s149t_hit_out hG (s149t_out_of hu0 hu1 hu2 hu3)
      (r := 0) (by decide)
    simp only [s149tH, show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte, mem_product,
      mem_singleton] at hi
    obtain ⟨i1, i2⟩ := i
    simp only at hi
    rw [hi.1] at hx
    exact hno i2 hi.2 hx

/-- **`T = {u : no arrow into C}`.** -/
lemma s149t_T_eq (hω : ω ∈ s062Cfg n (s149tS k c e)) (hG : s149tGood η ℓ ω x) :
    ω 2 = univ.filter (fun u => ∀ w ∈ ω 1, x (u, w) = false) := by
  obtain ⟨-, -, f3, f4, f5, -, -, f8, -⟩ := s149t_f7 η ℓ
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu w hw
    exact hG.1 _ (s149t_mem_A f8 hu hw)
  · intro hu
    by_contra hu2
    have hno : ∀ v ∈ ω 1, x (u, v) = true → False := fun v hv hx => by
      rw [hu v hv] at hx; exact Bool.false_ne_true hx
    by_cases hu0 : u ∈ ω 0
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG hu0 f3; exact hno v hv hx
    by_cases hu1 : u ∈ ω 1
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG hu1 f4; exact hno v hv hx
    by_cases hu3 : u ∈ ω 3
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG hu3 f5; exact hno v hv hx
    obtain ⟨i, hi, hx⟩ := s149t_hit_out hG (s149t_out_of hu0 hu1 hu2 hu3)
      (r := 1) (by decide)
    simp only [s149tH, show (1 : Fin 5) ≠ 4 by decide, ↓reduceIte, mem_product,
      mem_singleton] at hi
    obtain ⟨i1, i2⟩ := i
    simp only at hi
    rw [hi.1] at hx
    exact hno i2 hi.2 hx

/-- The pool arrow of `u` and `w ∈ T`. -/
def s149tPa (η : Bool) (u w : Fin n) : Fin n × Fin n := if η then (u, w) else (w, u)

/-- **The pool `Q` is determined by `S`, `C`, `T`.** -/
lemma s149t_Q_eq (hω : ω ∈ s062Cfg n (s149tS k c e)) (hG : s149tGood η ℓ ω x) :
    ω 3 = univ.filter (fun u => u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧
      (∀ w ∈ ω 0, x (w, u) = false) ∧ ∀ w ∈ ω 2, x (s149tPa η u w) = false) := by
  obtain ⟨-, -, -, -, -, -, -, -, f9, f10, f11⟩ := s149t_f7 η ℓ
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    refine ⟨s149t_disj hω (by decide) hu, s149t_disj hω (by decide) hu,
      s149t_disj hω (by decide) hu, fun w hw => hG.1 _ (s149t_mem_A f9 hw hu), fun w hw => ?_⟩
    cases η
    · exact hG.1 _ (s149t_mem_A (f11 rfl) hw hu)
    · exact hG.1 _ (s149t_mem_A (f10 rfl) hu hw)
  · rintro ⟨hu0, hu1, hu2, hS, hT⟩
    by_contra hu3
    obtain ⟨i, hi, hx⟩ := s149t_hit_out hG (s149t_out_of hu0 hu1 hu2 hu3)
      (r := 4) (by decide)
    obtain ⟨i1, i2⟩ := i
    rw [s149t_mem_H] at hi
    rcases hi with ⟨h4, -⟩ | ⟨-, ⟨h1, rfl⟩ | ⟨hη, rfl, h2⟩ | ⟨hη, h1, rfl⟩⟩
    · exact h4 rfl
    · rw [hS i1 h1] at hx; exact Bool.false_ne_true hx
    · have := hT i2 h2
      simp only [s149tPa, hη, ↓reduceIte] at this
      rw [this] at hx; exact Bool.false_ne_true hx
    · have := hT i1 h1
      simp only [s149tPa, hη, Bool.false_eq_true, ↓reduceIte] at this
      rw [this] at hx; exact Bool.false_ne_true hx

/-- **Uniqueness**: two good configurations with the same `S` are equal. -/
lemma s149t_uniq {ω₁ ω₂ : Fin 4 → Finset (Fin n)} (h₁ : ω₁ ∈ s062Cfg n (s149tS k c e))
    (h₂ : ω₂ ∈ s062Cfg n (s149tS k c e)) (hG₁ : s149tGood η ℓ ω₁ x)
    (hG₂ : s149tGood η ℓ ω₂ x) (e0 : ω₁ 0 = ω₂ 0) : ω₁ = ω₂ := by
  have e1 : ω₁ 1 = ω₂ 1 := by rw [s149t_C_eq h₁ hG₁, s149t_C_eq h₂ hG₂, e0]
  have e2 : ω₁ 2 = ω₂ 2 := by rw [s149t_T_eq h₁ hG₁, s149t_T_eq h₂ hG₂, e1]
  funext a
  fin_cases a
  · exact e0
  · exact e1
  · exact e2
  · show ω₁ 3 = ω₂ 3
    rw [s149t_Q_eq h₁ hG₁, s149t_Q_eq h₂ hG₂, e0, e1, e2]

/-- A good configuration has an independent `S`. -/
lemma s149t_ind (hG : s149tGood η ℓ ω x) : Ind (ω 0) x := by
  obtain ⟨f, -⟩ := (s149t_f7 η ℓ).2.2.2.2.2
  rintro ⟨a, w⟩ hi
  rw [mem_product] at hi
  exact hG.1 _ (s149t_mem_A f hi.1 hi.2)

end Uniq

/-! ## Another `S'` -/

section Ind

variable {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The cost of a point of `S' \ S`. -/
noncomputable def s149tψ (U : Finset (Fin n)) (k i : ℕ) (u : Fin n) : ℝ :=
  if u ∈ U then 64 / 49 * (32 / 49 : ℝ) ^ i else 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k

lemma s149t_H_end {u p q : Fin n} {r : Fin 5} (h : (p, q) ∈ s149tH η ω u r) : p = u ∨ q = u := by
  rw [s149t_mem_H] at h
  rcases h with ⟨-, h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inr h

lemma s149t_g_ge (hω : ω ∈ s062Cfg n (s149tS k c e)) (he0 : 7 / 8 ≤ s149tE0 k c e) (u : Fin n) :
    49 / 64 ≤ s149tg η ℓ ω u ∧ s149tg η ℓ ω u ≤ 1 := by
  by_cases hu : u ∈ s062U ω
  · obtain ⟨h1, h2⟩ := s149t_g_in_ge (η := η) (ℓ := ℓ) hω hu
    exact ⟨by nlinarith, h2⟩
  · rw [s149t_g_out hω hu]
    exact ⟨by linarith, s149t_E0_le k c e⟩

lemma s149t_f12 : ∀ η ℓ : Bool, ∀ b : Fin 4, (0, b) ∈ s149tForb η ℓ → b = 0 ∨ b = 3 := by decide

lemma s149t_f13 : ∀ η ℓ : Bool, ∀ a : Fin 4, (a, 0) ∈ s149tForb η ℓ → a = 0 ∨ a = 1 := by decide

/-- The arithmetic of the cost. -/
lemma s149t_cost_arith {i m a b G k : ℕ} (hm : 1 ≤ m) (hab : a + b = m) (hk : k = i + m)
    (hG : i * a + (2 * i + m) * b ≤ G) :
    (1 / 2 : ℝ) ^ G * (64 / 49) ^ k ≤
      (64 / 49 * (32 / 49 : ℝ) ^ i) ^ a * (64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) ^ b := by
  set X : ℝ := 64 / 49
  set Y : ℝ := 1 / 2
  have h32 : (32 / 49 : ℝ) = X * Y := by norm_num [X, Y]
  rw [h32]
  have e1 : (X * (X * Y) ^ i) ^ a * (X * (X * Y) ^ i * Y ^ k) ^ b =
      X ^ (m + i * m) * Y ^ (i * m + k * b) := by
    rw [mul_pow (X * (X * Y) ^ i), ← mul_assoc, ← pow_add, hab, mul_pow X, ← pow_mul, mul_pow X Y,
      pow_add, pow_add]
    ring
  rw [e1]
  have hexp : i * m + k * b ≤ G := by
    have : i * m + k * b = i * a + (2 * i + m) * b := by rw [hk, ← hab]; ring
    omega
  have h1 : Y ^ G ≤ Y ^ (i * m + k * b) :=
    pow_le_pow_of_le_one (by norm_num [Y]) (by norm_num [Y]) hexp
  have h2 : X ^ k ≤ X ^ (m + i * m) :=
    pow_le_pow_right₀ (by norm_num [X]) (by rw [hk]; have := Nat.le_mul_of_pos_right i hm; omega)
  calc Y ^ G * X ^ k ≤ Y ^ (i * m + k * b) * X ^ (m + i * m) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Another `S'`**: `Pr(Good ω ∧ Ind S') ≤ Pr(Good ω) ∏_{w ∈ S' \ S} ψ(w)`. -/
theorem s149t_pr_ind (hω : ω ∈ s062Cfg n (s149tS k c e)) (he0 : 7 / 8 ≤ s149tE0 k c e)
    {S' : Finset (Fin n)} (hS' : S'.card = k) (hne : S' ≠ ω 0) :
    pr (1 / 2) (fun x => s149tGood η ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2) (s149tGood η ℓ ω) *
        ∏ w ∈ S' \ ω 0, s149tψ (s062U ω) k (ω 0 ∩ S').card w := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set U := s062U ω with hUdef
  set W := S' \ ω 0 with hW
  set I := ω 0 ∩ S' with hI
  set G1 := I ×ˢ (W \ ω 3) with hG1
  set G2 := (W \ (ω 1 ∪ ω 2)) ×ˢ I with hG2
  set G3 := (W ×ˢ W) \ ((W ∩ U) ×ˢ (W ∩ U)) with hG3
  set Gn := G1 ∪ G2 ∪ G3 with hGn
  set A := s149tA η ℓ ω with hA
  set J := s149tJ η ℓ ω with hJ
  set Jk := J.filter (fun j => j.1 ∉ S') with hJk
  set f := fun j : Fin n × Fin 5 => 1 - (1 / 2 : ℝ) ^ (s149tH η ω j.1 j.2).card with hf
  have hWS : ∀ w ∈ W, w ∉ ω 0 := fun w hw => (mem_sdiff.1 hw).2
  have hWS' : W ⊆ S' := sdiff_subset
  have hIS : I ⊆ ω 0 := inter_subset_left
  have hIS' : I ⊆ S' := inter_subset_right
  -- the gain arrows lie in `S'`
  have hGnS : Gn ⊆ S' ×ˢ S' := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact product_subset_product hIS' (sdiff_subset.trans hWS')
    · exact product_subset_product (sdiff_subset.trans hWS') hIS'
    · exact sdiff_subset.trans (product_subset_product hWS' hWS')
  -- the gain arrows are not prescribed
  have hGnA : Disjoint Gn A := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hpq hA'
    obtain ⟨⟨a, b⟩, hab, hpq'⟩ := mem_biUnion.1 hA'
    rw [mem_product] at hpq'
    rcases mem_union.1 hpq with h | h
    · rcases mem_union.1 h with h | h
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have ha : a = 0 := s149t_key hω hpq'.1 (hIS h1)
        subst ha
        rcases s149t_f12 η ℓ b hab with rfl | rfl
        · exact hWS q (mem_sdiff.1 h2).1 hpq'.2
        · exact (mem_sdiff.1 h2).2 hpq'.2
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have hb : b = 0 := s149t_key hω hpq'.2 (hIS h2)
        subst hb
        rcases s149t_f13 η ℓ a hab with rfl | rfl
        · exact hWS p (mem_sdiff.1 h1).1 hpq'.1
        · exact (mem_sdiff.1 h1).2 (mem_union_left _ hpq'.1)
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      obtain ⟨hpW, hqW⟩ := mem_product.1 h1
      exact h2 (mem_product.2 ⟨mem_inter.2 ⟨hpW, s062_sub_U ω a hpq'.1⟩,
        mem_inter.2 ⟨hqW, s062_sub_U ω b hpq'.2⟩⟩)
  -- the kept requirements avoid the gain arrows
  have hJkG : ∀ j ∈ Jk, Disjoint (s149tH η ω j.1 j.2) (A ∪ Gn) := by
    intro j hj
    have hj1 : j.1 ∉ S' := (mem_filter.1 hj).2
    have hjJ : j.2 ∈ s149tReq η ℓ ω j.1 := (mem_filter.1 (mem_filter.1 hj).1).2
    refine disjoint_union_right.2 ⟨s149t_H_disj_A hω hjJ, ?_⟩
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    have := mem_product.1 (hGnS h2)
    rcases s149t_H_end h1 with h | h
    · exact hj1 (h ▸ this.1)
    · exact hj1 (h ▸ this.2)
  have hdisjJ : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
      Disjoint (s149tH η ω j.1 j.2) (s149tH η ω j'.1 j'.2) := fun j hj j' hj' h =>
    s149t_H_disj hω (mem_filter.1 hj).2 (mem_filter.1 hj').2 h
  -- the two probabilities
  have hmono : pr (1 / 2) (fun x => s149tGood η ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2) (fun x => (∀ i ∈ A ∪ Gn, x i = false) ∧
        ∀ j ∈ Jk, ∃ i ∈ s149tH η ω j.1 j.2, x i = true) := by
    refine pr_mono hp hp1 fun x ⟨hG, hInd⟩ => ⟨fun i hi => ?_, fun j hj => hG.2 j
      (mem_filter.1 hj).1⟩
    rcases mem_union.1 hi with h | h
    · exact hG.1 i h
    · exact hInd i (hGnS h)
  have heq1 := s149t_pr_hit_eq (A ∪ Gn) Jk (fun j => s149tH η ω j.1 j.2) hJkG
    (fun j hj j' hj' h => hdisjJ j (mem_filter.1 hj).1 j' (mem_filter.1 hj').1 h)
  replace hmono := hmono.trans_eq heq1
  have hπ : pr (1 / 2) (s149tGood η ℓ ω) = (1 / 2 : ℝ) ^ A.card * ∏ j ∈ J, f j :=
    s149t_pr_hit_eq A J (fun j => s149tH η ω j.1 j.2) (fun j hj => s149t_H_disj_A hω
      (mem_filter.1 hj).2) hdisjJ
  have hsplitJ : ∏ j ∈ J, f j = (∏ j ∈ Jk, f j) * ∏ u ∈ S', s149tg η ℓ ω u := by
    rw [← prod_filter_mul_prod_filter_not J (fun j => j.1 ∉ S')]
    congr 1
    have hfil : J.filter (fun j => ¬ j.1 ∉ S') =
        (S' ×ˢ univ).filter (fun j => j.2 ∈ s149tReq η ℓ ω j.1) := by
      ext j; simp [hJ, s149tJ, and_comm]
    rw [hfil, prod_filter, prod_product]
    refine prod_congr rfl fun u _ => ?_
    simp only [hf, s149tg]
    rw [prod_ite_mem, univ_inter]
  -- the dropped requirements
  have hdrop : (49 / 64 : ℝ) ^ k ≤ ∏ u ∈ S', s149tg η ℓ ω u := by
    rw [← hS', ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun u _ => (s149t_g_ge hω he0 u).1
  have hfk0 : 0 ≤ ∏ j ∈ Jk, f j :=
    prod_nonneg fun j _ => (s149t_one_sub_le _).1
  -- the number of gain arrows
  set m := W.card with hm
  set i := I.card with hi
  set a := (W.filter (· ∈ U)).card with ha
  set b := (W.filter (· ∉ U)).card with hb
  have hab : a + b = m := card_filter_add_card_filter_not _
  have hk : k = i + m := by
    have := card_sdiff_add_card_inter S' (ω 0)
    rw [inter_comm, ← hW, ← hI, ← hm, ← hi, hS'] at this
    omega
  have hm1 : 1 ≤ m := by
    by_contra h0
    have h0' : W = ∅ := card_eq_zero.1 (by omega)
    have hsub : S' ⊆ ω 0 := sdiff_eq_empty_iff_subset.1 h0'
    exact hne (eq_of_subset_of_card_le hsub (by rw [s149t_card hω 0, hS']; rfl))
  have hGcard : i * a + (2 * i + m) * b ≤ Gn.card := by
    have d12 : Disjoint G1 G2 := disjoint_product.2 (Or.inl (Finset.disjoint_left.2
      fun p h1 h2 => hWS p (mem_sdiff.1 h2).1 (hIS h1)))
    have d13 : Disjoint G1 G3 := Finset.disjoint_left.2 fun pq h1 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.1 (hIS (mem_product.1 h1).1)
    have d23 : Disjoint G2 G3 := Finset.disjoint_left.2 fun pq h2 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.2 (hIS (mem_product.1 h2).2)
    have c12 : (G1 ∪ G2).card = G1.card + G2.card := card_union_of_disjoint d12
    have c123 : Gn.card = G1.card + G2.card + G3.card := by
      rw [hGn, card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩), c12]
    have cG1 : G1.card = i * (W \ ω 3).card := card_product _ _
    have cG2 : G2.card = (W \ (ω 1 ∪ ω 2)).card * i := card_product _ _
    have hWU : (W ∩ U) = W.filter (· ∈ U) := by ext; simp
    have cG3 : G3.card + a * a = m * m := by
      rw [hG3, card_sdiff_of_subset (product_subset_product inter_subset_left inter_subset_left),
        card_product, card_product, hWU, ← ha, ← hm]
      have : a * a ≤ m * m := Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
      exact Nat.sub_add_cancel this
    -- `|W \ Q| + |W \ (C ∪ T)| ≥ m + b`
    have hXY : m + b ≤ (W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card := by
      have hu : (W \ ω 3) ∪ (W \ (ω 1 ∪ ω 2)) = W := by
        ext w
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact h.1
        · intro hw
          by_cases h3 : w ∈ ω 3
          · exact Or.inr ⟨hw, by
              rintro (h | h)
              · exact s149t_disj hω (by decide) h h3
              · exact s149t_disj hω (by decide) h h3⟩
          · exact Or.inl ⟨hw, h3⟩
      have hint : W.filter (· ∉ U) ⊆ (W \ ω 3) ∩ (W \ (ω 1 ∪ ω 2)) := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        simp only [mem_inter, mem_sdiff, mem_union]
        have := fun a => fun h => hw2 (s062_sub_U ω a h)
        exact ⟨⟨hw1, this 3⟩, hw1, fun h => h.elim (this 1) (this 2)⟩
      have := card_union_add_card_inter (W \ ω 3) (W \ (ω 1 ∪ ω 2))
      rw [hu] at this
      have := card_le_card hint
      omega
    have e1 : i * (W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card * i =
        i * ((W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card) := by ring
    have h1 : i * (m + b) ≤ i * ((W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card) :=
      Nat.mul_le_mul_left _ hXY
    have h2 : (a + b) * (a + b) = m * m := by rw [hab]
    nlinarith
  -- the product of the costs
  have hψ : ∏ w ∈ W, s149tψ U k i w =
      (64 / 49 * (32 / 49 : ℝ) ^ i) ^ a * (64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) ^ b := by
    rw [← prod_filter_mul_prod_filter_not W (· ∈ U)]
    congr 1
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i), prod_const]
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k), prod_const]
  have harith := s149t_cost_arith hm1 hab hk hGcard
  rw [← hψ] at harith
  have hπ0 : 0 ≤ (1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j := by positivity
  have hcardAG : (A ∪ Gn).card = A.card + Gn.card := by
    rw [union_comm, card_union_of_disjoint hGnA]; ring
  rw [hcardAG, pow_add] at hmono
  rw [hπ, hsplitJ]
  have hpos : (0 : ℝ) < (49 / 64) ^ k := by positivity
  have hinv : (64 / 49 : ℝ) ^ k * (49 / 64) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc pr (1 / 2) (fun x => s149tGood η ℓ ω x ∧ Ind S' x)
      ≤ (1 / 2 : ℝ) ^ A.card * (1 / 2) ^ Gn.card * ∏ j ∈ Jk, f j := hmono
    _ = ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (49 / 64) ^ k *
          ((1 / 2) ^ Gn.card * (64 / 49) ^ k) := by
        rw [show ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (49 / 64) ^ k *
          ((1 / 2) ^ Gn.card * (64 / 49) ^ k) = (1 / 2 : ℝ) ^ A.card * (1 / 2) ^ Gn.card *
            (∏ j ∈ Jk, f j) * ((64 / 49) ^ k * (49 / 64) ^ k) by ring, hinv, mul_one]
    _ ≤ ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (∏ u ∈ S', s149tg η ℓ ω u) *
          ∏ w ∈ W, s149tψ U k i w := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdrop hπ0) harith (by positivity) ?_
        exact mul_nonneg hπ0 (prod_nonneg fun u _ => by
          have := (s149t_g_ge (η := η) (ℓ := ℓ) hω he0 u).1; linarith)
    _ = _ := by ring

end Ind

/-! ## The sum over `S'` -/

/-- `ρ_m = k (64/49)(32/49)^{k-m} (t + n 2^{-k})`. -/
noncomputable def s149tρ' (n k t m : ℕ) : ℝ :=
  k * (64 / 49 * (32 / 49 : ℝ) ^ (k - m) * (t + n * (1 / 2 : ℝ) ^ k))

/-- **The `S'` with a large overlap**:
`∑_{S' ≠ S, |S ∩ S'| ≥ i₀} ∏_{w ∈ S' \ S} ψ(w) ≤ ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m`. -/
theorem s149t_sum_cost {k t : ℕ} {S U : Finset (Fin n)} (hS : S.card = k) (hU : U.card = t)
    (i₀ : ℕ) :
    ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
        (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card),
        ∏ u ∈ S' \ S, s149tψ U k (S ∩ S').card u ≤
      ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s149tρ' n k t m ^ m := by
  classical
  set F := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun S' => S' ≠ S ∧ i₀ ≤ (S ∩ S').card) with hF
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
  have hmaps : ∀ S' ∈ F, (S' \ S).card ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m) := by
    intro S' hS'
    obtain ⟨h1, h2, -, h4⟩ := hsize S' hS'
    exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h4⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hm', -⟩ := mem_filter.1 hm
  obtain ⟨hm1, hmk⟩ := mem_Icc.1 hm'
  set i := k - m with hidef
  set ψ : Fin n → ℝ := fun u => if u ∈ S then 1 else s149tψ U k i u with hψ
  have hψ0 : ∀ u, 0 ≤ ψ u := fun u => by
    simp only [hψ, s149tψ]; split_ifs <;> positivity
  have hterm : ∀ S' ∈ F.filter (fun S' => (S' \ S).card = m),
      ∏ u ∈ S' \ S, s149tψ U k (S ∩ S').card u = ∏ u ∈ S', ψ u := by
    intro S' hS'
    obtain ⟨hS'F, hm'⟩ := mem_filter.1 hS'
    have hint : (S ∩ S').card = i := by rw [(hsize S' hS'F).2.2.1, hm']
    rw [hint]
    rw [← Finset.prod_subset (sdiff_subset (s := S') (t := S)) (fun u hu hu' => by
      have : u ∈ S := by by_contra h; exact hu' (mem_sdiff.2 ⟨hu, h⟩)
      simp only [hψ, this, ↓reduceIte])]
    refine Finset.prod_congr rfl fun u hu => ?_
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    simp only [hψ, huS, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  set B := 64 / 49 * (32 / 49 : ℝ) ^ i * (t + n * (1 / 2 : ℝ) ^ k) with hBdef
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
    _ ≤ (k : ℝ) ^ m * B ^ m := by
        have h1 : ∑ A ∈ S.powersetCard (k - m), ∏ u ∈ A, ψ u ≤ (k : ℝ) ^ m := by
          rw [Finset.sum_congr rfl fun A hA => Finset.prod_eq_one fun u hu => by
            simp only [hψ, (mem_powersetCard.1 hA).1 hu, ↓reduceIte], Finset.sum_const,
            card_powersetCard, hS, nsmul_eq_mul, mul_one, Nat.choose_symm hmk]
          exact_mod_cast Nat.choose_le_pow k m
        have h2 : ∑ B ∈ Sᶜ.powersetCard m, ∏ u ∈ B, ψ u ≤ B ^ m := by
          refine (esymm_le ψ hψ0 Sᶜ m).trans ?_
          have hsum : ∑ u ∈ Sᶜ, ψ u ≤ B := by
            have hc0 : (0 : ℝ) ≤ 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k := by positivity
            calc ∑ u ∈ Sᶜ, ψ u ≤ ∑ u : Fin n, ((if u ∈ U then 64 / 49 * (32 / 49 : ℝ) ^ i
                  else 0) + 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) := by
                  refine (Finset.sum_le_sum fun u hu => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by
                      split_ifs <;> positivity)
                  have huS : u ∉ S := mem_compl.1 hu
                  simp only [hψ, huS, ↓reduceIte, s149tψ]
                  have : (0 : ℝ) ≤ 64 / 49 * (32 / 49 : ℝ) ^ i := by positivity
                  split_ifs <;> nlinarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    (by norm_num)]
              _ = U.card * (64 / 49 * (32 / 49 : ℝ) ^ i) +
                    n * (64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_const,
                    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
              _ = B := by rw [hU, hBdef]; ring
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
    _ = s149tρ' n k t m ^ m := by rw [← mul_pow, s149tρ', hBdef, hidef]

/-! ## The close pairs -/

/-- `Cl = 1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m`. -/
noncomputable def s149tCl (n k t i₀ : ℕ) : ℝ :=
  1 + ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s149tρ' n k t m ^ m

/-- The event that dominates the good second configurations with `S'`. -/
def s149tDom (ω : Fin 4 → Finset (Fin n)) (S' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  if S' = ω 0 then True else Ind S' x

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(Good ω ∧ Good ω') ≤ Pr(Good ω) Cl`. -/
theorem s149t_close {η ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s149tS k c e)) (he0 : 7 / 8 ≤ s149tE0 k c e) (i₀ : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s149tS k c e)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀),
        pr (1 / 2 : ℝ) (fun x => s149tGood η ℓ ω x ∧ s149tGood η ℓ ω' x) ≤
      pr (1 / 2 : ℝ) (s149tGood η ℓ ω) * s149tCl n k (k + c + 3 + e) i₀ := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set G := s149tGood η ℓ (n := n) with hG
  set s := (s062Cfg n (s149tS k c e)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀) with hs
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  set U := s062U ω with hUdef
  have hπ0 : 0 ≤ π := pr_nonneg hp hp1 _
  have h0 : (ω 0).card = k := s149t_card hω 0
  have hUc : U.card = k + c + 3 + e := by rw [hUdef, s062_card_U hω, s149t_sum_s]
  have hmaps : ∀ ω' ∈ s, ω' 0 ∈ tS := by
    intro ω' hω'
    obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
    simp only [tS, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨s149t_card hω'c 0, not_lt.1 hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- each fibre
  have hfib : ∀ S' ∈ tS,
      ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) ≤
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ s149tDom ω S' x) := by
    intro S' _
    have e : ∀ ω' ∈ s.filter (fun ω' => ω' 0 = S'),
        pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) =
          pr (1 / 2 : ℝ) (fun x => G ω x ∧ (G ω x ∧ G ω' x)) := fun ω' _ =>
      pr_congr fun x => by tauto
    rw [Finset.sum_congr rfl e]
    refine s062_sum_uniq hp hp1 _ (G ω) (s149tDom ω S')
      (fun ω' x => G ω x ∧ G ω' x) ?_ ?_
    · intro x j hj j' hj' hb hb'
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      obtain ⟨hj1', hj2'⟩ := mem_filter.1 hj'
      exact s149t_uniq (mem_filter.1 hj1).1 (mem_filter.1 hj1').1 hb.2 hb'.2
        (hj2.trans hj2'.symm)
    · intro x j hj hb
      obtain ⟨-, hj2⟩ := mem_filter.1 hj
      unfold s149tDom
      by_cases hS : S' = ω 0
      · simp only [hS, ↓reduceIte]
      · simp only [hS, ↓reduceIte]
        rw [← hj2]; exact s149t_ind hb.2
  -- the bound for each `S'`
  have hbound : ∀ S' ∈ tS,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s149tDom ω S' x) ≤
        if S' = ω 0 then π else π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u := by
    intro S' hS'
    unfold s149tDom
    by_cases hS : S' = ω 0
    · simp only [hS, ↓reduceIte]
      exact le_of_eq (pr_congr fun x => by simp)
    · simp only [hS, ↓reduceIte]
      exact s149t_pr_ind hω he0 (mem_powersetCard.1 (mem_filter.1 hS').1).2 hS
  calc ∑ S' ∈ tS, ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x)
      ≤ ∑ S' ∈ tS, (if S' = ω 0 then π else
          π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u) :=
        Finset.sum_le_sum fun S' hS' => (hfib S' hS').trans (hbound S' hS')
    _ = ∑ S' ∈ tS.filter (· = ω 0), π +
        ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0),
          π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u := by
        rw [← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
        congr 1
        · exact Finset.sum_congr rfl fun S' hS' => by rw [(mem_filter.1 hS').2]; simp
        · exact Finset.sum_congr rfl fun S' hS' => by simp [(mem_filter.1 hS').2]
    _ ≤ π * 1 + π * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
          s149tρ' n k (k + c + 3 + e) m ^ m := by
        gcongr
        · have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
            mem_singleton.2 (mem_filter.1 hS').2
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hπ0).trans ?_
          rw [Finset.sum_singleton, mul_one]
        · rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hπ0
          have hF : tS.filter (fun S' => ¬ S' = ω 0) =
              ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
            rw [Finset.filter_filter]; congr 1; ext S'; tauto
          rw [hF]
          exact s149t_sum_cost h0 hUc i₀
    _ = π * s149tCl n k (k + c + 3 + e) i₀ := by unfold s149tCl; ring

end Modal.Random
