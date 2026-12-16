import Maths.Random.GenSM30191
import Maths.Random.S062Ratio

/-!
# S077B, part 1: one configuration and two configurations of frame 30191

Frame 30191 (Theorem 77; Theorem 186 for this frame), at `p = 1/2`, in the notation of
`Maths/Random/GenSM30191.lean`: configurations `ω = (S, C, P, Q, D)` with sizes
`s186sz k c m b d`, forbidden arrows `A = s186A ω`, the six requirements `s186req ω`.

Here, at a fixed `n`:
* `s077b_card_A`: `|A| = k² + ck + cb + md`;
* `s077b_pr_le`, `s077b_pr_ge`: `q^α e₀^{n-t} (1 - 6 t ε) ≤ Pr(G_ω) ≤ q^α e₀^{n-t}` when every
  `q^{|X|}` is at most `ε` (the requirements of the points of the configuration never use a
  forbidden arrow, `s077b_H_A`);
* `s077b_pow_HH`: at an outside point, `q^{|H ∪ H'|} ≤ q^{|X|} q^{|X'|} 2^{|X ∩ X'|}`;
* `s077b_far_pair`: the pair bound `s186PB` in the shape of `s062_far_pair`
  (`q^{2α} e₀^{2(n-2t)} (D₁ θ^{|U∩U'|} + D₂ θ'^{-(x₀+1)} (θθ')^{|U∩U'|})`) when
  `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`;
* `s077b_far_sum`: summed over all second configurations with the elementary symmetric bound.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ}

section basic

variable {k c m b d : ℕ} {ω : Fin 5 → Finset (Fin n)}

lemma s077b_dj (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {a a' : Fin 5} (h : a ≠ a')
    {u : Fin n} (hu : u ∈ ω a) : u ∉ ω a' :=
  Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a a' h) hu

lemma s077b_card (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (a : Fin 5) :
    (ω a).card = s186sz k c m b d a := (s062_mem_cfg.1 hω).1 a

lemma s077b_card0 (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : (ω 0).card = k :=
  s077b_card hω 0
lemma s077b_card1 (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : (ω 1).card = c :=
  s077b_card hω 1
lemma s077b_card2 (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : (ω 2).card = m :=
  s077b_card hω 2
lemma s077b_card3 (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : (ω 3).card = b - m :=
  s077b_card hω 3
lemma s077b_card4 (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : (ω 4).card = d :=
  s077b_card hω 4

lemma s077b_sum_sz (hmb : m ≤ b) : ∑ a, s186sz k c m b d a = k + c + b + d := by
  simp only [Fin.sum_univ_five, s186sz]
  simp; omega

lemma s077b_sum_sz_real (hmb : m ≤ b) :
    ∑ a, (s186sz k c m b d a : ℝ) = (k + c + b + d : ℕ) := by
  rw [← s077b_sum_sz hmb]; push_cast; rfl

lemma s077b_card_U (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) :
    (s062U ω).card = k + c + b + d := by
  rw [s062_card_U hω, s077b_sum_sz hmb]

/-- **`|A| = k² + ck + cb + md`.** -/
lemma s077b_card_A (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) :
    (s186A ω).card = k * k + c * k + c * b + m * d := by
  have hd := (s062_mem_cfg.1 hω).2
  have c0 := s077b_card0 hω
  have c1 := s077b_card1 hω
  have c2 := s077b_card2 hω
  have c3 := s077b_card3 hω
  have c4 := s077b_card4 hω
  unfold s186A
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_product, card_union_of_disjoint (hd 2 3 (by decide)), c0, c1, c2, c3, c4]
    have : m + (b - m) = b := by omega
    rw [this]
  · rw [disjoint_product]; exact Or.inl (hd 0 1 (by decide))
  · rw [disjoint_union_left, disjoint_product, disjoint_product, disjoint_union_right]
    exact ⟨Or.inl (hd 0 1 (by decide)), Or.inr ⟨hd 0 2 (by decide), hd 0 3 (by decide)⟩⟩
  · rw [disjoint_union_left, disjoint_union_left, disjoint_product, disjoint_product,
      disjoint_product]
    exact ⟨⟨Or.inl (hd 0 2 (by decide)), Or.inl (hd 1 2 (by decide))⟩,
      Or.inl (hd 1 2 (by decide))⟩

/-- Membership in the forbidden arrows. -/
lemma s077b_mem_A {u w : Fin n} :
    (u, w) ∈ s186A ω ↔ (u ∈ ω 0 ∧ w ∈ ω 0) ∨ (u ∈ ω 1 ∧ w ∈ ω 0) ∨
      (u ∈ ω 1 ∧ (w ∈ ω 2 ∨ w ∈ ω 3)) ∨ (u ∈ ω 2 ∧ w ∈ ω 4) := by
  simp only [s186A, mem_union, mem_product]
  tauto

/-- **The requirements never use a forbidden arrow** (where they apply). -/
lemma s077b_H_A (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (v : Fin n) (r : Fin 6)
    (hr : v ∉ (s186req ω r).O) : Disjoint ((s186req ω r).H v) (s186A ω) := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s077b_dj hω h hu
  rw [Finset.disjoint_left]
  rintro ⟨u, w⟩ hH hA
  rw [s077b_mem_A] at hA
  fin_cases r <;> simp [s186req, Req.H] at hH hr <;> obtain ⟨hw, rfl⟩ := hH <;>
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2 | a2⟩ | ⟨a1, a2⟩ <;>
    first
    | exact dj (by decide) hw a1 | exact dj (by decide) hw a2
    | simp_all

/-- The class of the set of requirement `r`: `S, C, C, P, P, D`. -/
def s077bCls : Fin 6 → Fin 5 := ![0, 1, 1, 2, 2, 4]

lemma s077b_X (r : Fin 6) : (s186req ω r).X = ω (s077bCls r) := by
  fin_cases r <;> rfl

/-- The `e₀` of the configurations. -/
noncomputable abbrev s077bE (k c m d : ℕ) : ℝ := s186e0 (1 - 1 / 2) k c m d

/-- **Upper bound for one configuration**: `Pr(G_ω) ≤ q^α e₀^{n-t}`. -/
theorem s077b_pr_le (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) :
    pr (1 / 2) (s186G ω) ≤
      (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) *
        s077bE k c m d ^ (n - (k + c + b + d)) := by
  have h1 : pr (1 / 2) (s186G ω) ≤ pr (1 / 2) (s186Spec ω).Core :=
    pr_mono (by norm_num) (by norm_num) fun x hx => Spec.holds_core hx
  refine h1.trans (le_of_eq ?_)
  rw [gsm_pr_core _ (s186_valid ω), show (s186Spec ω).U = s062U ω from rfl,
    Finset.prod_congr rfl fun v hv =>
    s186_pr_E (p := 1 / 2) hω (mem_sdiff.1 hv).2, Finset.prod_const]
  simp only [s186Spec, card_empty, pow_zero, one_mul]
  rw [s077b_card_A hmb hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
    s077b_card_U hmb hω]

/-- **Lower bound for one configuration**: `q^α e₀^{n-t} (1 - 6 t ε) ≤ Pr(G_ω)`. -/
theorem s077b_pr_ge (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε) :
    (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * s077bE k c m d ^ (n - (k + c + b + d)) *
      (1 - 6 * (k + c + b + d : ℕ) * ε) ≤ pr (1 / 2) (s186G ω) := by
  refine le_trans ?_ (s186_pr_ge (by norm_num) (by norm_num) hω)
  unfold s186Pi
  rw [s077b_card_A hmb hω, card_sdiff, inter_univ, card_univ, Fintype.card_fin,
    s077b_card_U hmb hω]
  have he : 0 ≤ s077bE k c m d := by
    unfold s077bE s186e0
    have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j := fun j => by
      have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have := h0 k; have := h0 c; have := h0 m; have := h0 d
    positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum : ∑ v ∈ s062U ω, ∑ r ∈ (s186Spec ω).act v,
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v \ s186A ω).card ≤
      ∑ v ∈ s062U ω, 6 * ε := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hε0 : 0 ≤ ε := le_trans (by positivity) (hε 0)
    calc ∑ r ∈ (s186Spec ω).act v, (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v \ s186A ω).card
        ≤ ∑ r ∈ (s186Spec ω).act v, ε := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : v ∉ (s186req ω (r : Fin 6)).O := (mem_filter.1 hr).2
          rw [sdiff_eq_self_of_disjoint (s077b_H_A hω v r hr'), Req.card_H,
            s077b_X (ω := ω) (r : Fin 6), s077b_card hω]
          exact hε r
      _ = ((s186Spec ω).act v).card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε0
          have : ((s186Spec ω).act v).card ≤ 6 := by
            have := Finset.card_le_univ ((s186Spec ω).act v)
            exact this.trans (le_of_eq (Fintype.card_fin 6))
          exact_mod_cast this
  rw [Finset.sum_const, nsmul_eq_mul, s077b_card_U hmb hω] at hsum
  linarith

end basic

/-! ## Two configurations -/

section pair

variable {k c m b d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}

lemma s077b_card_HH (ρ ρ' : Req n) {v : Fin n} (hv : v ∉ ρ.X) :
    (ρ.H v ∩ ρ'.H v).card ≤ (ρ.X ∩ ρ'.X).card := by
  have hX : ρ.X ∩ {v} = ∅ := by
    ext w; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro hw rfl; exact hv hw
  unfold Req.H
  split_ifs with h1 h2 h2
  · rw [product_inter_product, inter_self, card_product, card_singleton, one_mul]
  · rw [product_inter_product, card_product, hX, card_empty, mul_zero]; exact Nat.zero_le _
  · rw [product_inter_product, card_product, hX, card_empty, zero_mul]; exact Nat.zero_le _
  · rw [product_inter_product, inter_self, card_product, card_singleton, mul_one]

/-- At an outside point: `q^{|H ∪ H'|} ≤ q^{|X|} q^{|X'|} 2^{|X ∩ X'|}`. -/
lemma s077b_pow_HH (ρ ρ' : Req n) {v : Fin n} (hv : v ∉ ρ.X) :
    (1 - 1 / 2 : ℝ) ^ (ρ.H v ∪ ρ'.H v).card ≤
      (1 - 1 / 2) ^ ρ.X.card * (1 - 1 / 2) ^ ρ'.X.card * 2 ^ (ρ.X ∩ ρ'.X).card := by
  have e := card_union_add_card_inter (ρ.H v) (ρ'.H v)
  rw [Req.card_H, Req.card_H] at e
  have h := s077b_card_HH ρ ρ' hv
  have := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (ρ.H v ∪ ρ'.H v).card) (b := ρ.X.card + ρ'.X.card) (d := (ρ.X ∩ ρ'.X).card)
    (by omega)
  rwa [pow_add, show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

lemma s077b_pow_H_le (ρ ρ' : Req n) (v : Fin n) :
    (1 - 1 / 2 : ℝ) ^ (ρ.H v ∪ ρ'.H v).card ≤ (1 - 1 / 2) ^ ρ.X.card := by
  rw [← Req.card_H ρ v]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card subset_union_left)

/-- `q^{|A ∪ A'|} ≤ q^{2α} 2^{|A ∩ A'|}`. -/
lemma s077b_AA (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) :
    (1 - 1 / 2 : ℝ) ^ (s186A ω ∪ s186A ω').card ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
        2 ^ (s186A ω ∩ s186A ω').card := by
  have e := card_union_add_card_inter (s186A ω) (s186A ω')
  rw [s077b_card_A hmb hω, s077b_card_A hmb hω'] at e
  have := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s186A ω ∪ s186A ω').card) (b := 2 * (k * k + c * k + c * b + m * d))
    (d := (s186A ω ∩ s186A ω').card) (by omega)
  rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

lemma s077b_e0_le_one : s077bE k c m d ≤ 1 := by
  unfold s077bE s186e0
  have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j ∧ 1 - (1 - 1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ (1 - 1 / 2 : ℝ) ^ j := by positivity
    constructor <;> linarith
  obtain ⟨a1, a2⟩ := h0 k; obtain ⟨b1, b2⟩ := h0 c; obtain ⟨c1, c2⟩ := h0 m
  obtain ⟨d1, d2⟩ := h0 d
  calc (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2) ^ c) * (1 - (1 - 1 / 2) ^ c) *
        (1 - (1 - 1 / 2) ^ m) * (1 - (1 - 1 / 2) ^ m) * (1 - (1 - 1 / 2) ^ d)
      ≤ 1 * 1 * 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-- The outside points of a pair. -/
lemma s077b_card_out (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) :
    n - 2 * (k + c + b + d) ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have h2 := card_union_le (s062U ω) (s062U ω')
  rw [s077b_card_U hmb hω, s077b_card_U hmb hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **A far pair**, in the shape of `s062_far_pair`. -/
theorem s077b_far_pair (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s077bE k c m d)
    (hΛ : (2 : ℝ) ^ (s186A ω ∩ s186A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    s186PB (1 / 2) k c m d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
        s077bE k c m d ^ (2 * (n - 2 * (k + c + b + d))) *
        (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) (s077bE k c m d) * θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl 6 n ε (s077bE k c m d) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  set e0 := s077bE k c m d with he0def
  have he1 : e0 ≤ 1 := s077b_e0_le_one
  set α := k * k + c * k + c * b + m * d
  set t := k + c + b + d
  set a := (s062U ω ∩ s062U ω').card with ha
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := s077b_card_out hmb hω hω'
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hAA : q ^ (s186A ω ∪ s186A ω').card ≤ q ^ (2 * α) * θ ^ a :=
    (s077b_AA hmb hω hω').trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
  set f : Fin n → Fin 6 × Fin 6 → ℝ := fun v rs =>
    q ^ ((s186req ω rs.1).H v ∪ (s186req ω' rs.2).H v).card with hf
  have hf0 : ∀ v rs, 0 ≤ f v rs := fun _ _ => by positivity
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin 6 × Fin 6, f v rs ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) → f v rs ≤ ε ^ 2 * 2 ^ x₀) := by
    intro v hv rs
    have hX : v ∉ (s186req ω rs.1).X := by
      rw [s077b_X]; exact fun h => hVout v hv (s062_sub_U ω _ h)
    have c1 : (1 - 1 / 2 : ℝ) ^ (s186req ω rs.1).X.card ≤ ε := by
      rw [s077b_X, s077b_card hω]; exact hε _
    have c2 : (1 - 1 / 2 : ℝ) ^ (s186req ω' rs.2).X.card ≤ ε := by
      rw [s077b_X, s077b_card hω']; exact hε _
    constructor
    · exact (s077b_pow_H_le _ _ v).trans c1
    · intro hsm
      refine (s077b_pow_HH _ _ hX).trans ?_
      have hi : ((s186req ω rs.1).X ∩ (s186req ω' rs.2).X).card ≤ x₀ := by
        rw [s077b_X, s077b_X]; exact hsm _ _
      have h2 : (2 : ℝ) ^ ((s186req ω rs.1).X ∩ (s186req ω' rs.2).X).card ≤ 2 ^ x₀ :=
        pow_le_pow_right₀ (by norm_num) hi
      rw [sq]
      exact mul_le_mul (mul_le_mul c1 c2 (by positivity) hε0) h2 (by positivity)
        (by positivity)
  have hprod : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 6, ∑ r' : Fin 6,
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card) =
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 6 × Fin 6, f v rs) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    exact (Fintype.sum_prod_type' (fun r r' => (1 - 1 / 2 : ℝ) ^
      ((s186req ω r).H v ∪ (s186req ω' r').H v).card)).symm
  have hPB : s186PB (1 / 2) k c m d ω ω' =
      q ^ (s186A ω ∪ s186A ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 6 × Fin 6, f v rs) := by
    rw [← hprod]; rfl
  rw [hPB]
  have hD1 := s062Dl_nonneg 6 n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg 6 n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  have hpos : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 6 × Fin 6, f v rs) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin 6 × Fin 6))) => hf0 v rs
      positivity
  have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard f hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    calc q ^ (s186A ω ∪ s186A ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 6 × Fin 6, f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a) := by
          ring
      _ ≤ _ := by
          have : 0 ≤ s062Dl 6 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this) h0
  · have hP := s062_prod_out he0 he1 hε0 hVcard f hf0 (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    calc q ^ (s186A ω ∪ s186A ω').card * ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 6 × Fin 6, f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl 6 n ε e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl 6 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl 6 n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl 6 n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have : s062Dl 6 n ε e0 * θ ^ a ≤ s062Dl 6 n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          calc q ^ (2 * α) * θ ^ a * (e0 ^ (2 * (n - 2 * t)) * s062Dl 6 n ε e0)
              = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl 6 n ε e0 * θ ^ a) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this h0
      _ ≤ _ := by
          have : 0 ≤ s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left this) h0

end pair

end Modal.GenSM
