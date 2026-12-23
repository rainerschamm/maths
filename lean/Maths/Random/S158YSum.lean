import Maths.Random.S158YPair

/-!
# S158, stage 2 (Lemma 157), part 2: counting completions and summing the far pairs

Lemma 157 of the book, at a fixed `n` (pure counting and real inequalities):

* `s158y_card_comp`: the number of completions is `C(|R|, y) C(|O|, a) C(|O| - a, m)`.
* `s158y_sum_cfg`: the elementary-symmetric bound (`esymm_le`) for a sum over the completions
  `τ' = (T', B', V')` of `A α^{|B∩B'|} β^{|V∩B'|} γ^{|B∩V'|} δ^{|V∩V'|}`: at most
  `A C(|R|, y) (|O| + aα + mβ)^a/a! (|O| + aγ + mδ)^m/m!` (the per-point weights of the plan).
* `s158y_gexp`: `exp(γ 2^{t-m}) ≤ exp(γ 2^{-⌈m/2⌉}) exp(2γ/m)^t` for `t ≤ m`.
* `s158y_term_le`: for a far pair (`j + D ≤ y`) the factor `2^{b(j+w)} exp(K nΔ)` of
  `s158y_pair_le` is at most `A₁ α^b β^z β^u (2^{b₀}β)^w + A₂ λ^{-(b₀+1)} (λα)^b (2^a)^w`
  (`α = 2^{y-D}`): the first term covers `b ≤ b₀`, the second `b > b₀` (the plan's split; the
  book splits at `b ≤ L/2` in the same way but sums over the cells instead of points).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-! ## Counting -/

lemma s158y_card_comp (R O : Finset (Fin n)) (y a m : ℕ) :
    (s158Comp R O y a m).card =
      R.card.choose y * (O.card.choose a * (O.card - a).choose m) := by
  classical
  unfold s158Comp
  rw [show ((R.powersetCard y) ×ˢ (O.powersetCard a) ×ˢ (O.powersetCard m)).filter
      (fun τ => Disjoint τ.2.1 τ.2.2) = (R.powersetCard y) ×ˢ
        (((O.powersetCard a) ×ˢ (O.powersetCard m)).filter fun x => Disjoint x.1 x.2) from
      filter_product_right (fun x : Finset (Fin n) × Finset (Fin n) => Disjoint x.1 x.2),
    card_product, card_powersetCard]
  congr 1
  rw [card_filter, sum_product]
  have h : ∀ B' ∈ O.powersetCard a,
      ∑ V' ∈ O.powersetCard m, (if Disjoint B' V' then 1 else 0) = (O.card - a).choose m := by
    intro B' hB'
    rw [mem_powersetCard] at hB'
    rw [← card_filter]
    have e : (O.powersetCard m).filter (fun V' => Disjoint B' V') = (O \ B').powersetCard m := by
      ext V'
      simp only [mem_filter, mem_powersetCard, subset_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, disjoint_comm.1 h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, disjoint_comm.1 h3⟩
    rw [e, card_powersetCard, card_sdiff_of_subset hB'.1, hB'.2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, smul_eq_mul]

/-! ## Per-point weights -/

/-- The weight of a point of `B'` or `V'`: `α` on `B`, `β` on `V`. -/
noncomputable def s158yW (B V : Finset (Fin n)) (α β : ℝ) (v : Fin n) : ℝ :=
  α ^ (if v ∈ B then 1 else 0) * β ^ (if v ∈ V then 1 else 0)

lemma s158y_prod_W (B V X : Finset (Fin n)) (α β : ℝ) :
    ∏ v ∈ X, s158yW B V α β v = α ^ (B ∩ X).card * β ^ (V ∩ X).card := by
  classical
  unfold s158yW
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  congr 2
  · rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm]
  · rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm]

lemma s158y_W_nonneg {B V : Finset (Fin n)} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (v : Fin n) :
    0 ≤ s158yW B V α β v := by
  unfold s158yW; positivity

lemma s158y_sum_W {O B V : Finset (Fin n)} (hB : B ⊆ O) (hV : V ⊆ O) (hBV : Disjoint B V)
    {α β : ℝ} (_hα : 0 ≤ α) (_hβ : 0 ≤ β) :
    ∑ v ∈ O, s158yW B V α β v ≤ O.card + B.card * α + V.card * β := by
  classical
  have hle : ∀ v ∈ O, s158yW B V α β v ≤
      1 + (if v ∈ B then α else 0) + (if v ∈ V then β else 0) := by
    intro v _
    unfold s158yW
    by_cases h1 : v ∈ B
    · have h2 : v ∉ V := fun h => Finset.disjoint_left.1 hBV h1 h
      simp [h1, h2]
    · by_cases h2 : v ∈ V
      · simp [h1, h2]
      · simp [h1, h2]
  refine (sum_le_sum hle).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, sum_const, sum_const,
    sum_const, inter_eq_right.2 hB, inter_eq_right.2 hV]
  simp

/-- **The sum over the completions** of a product of per-point weights. -/
theorem s158y_sum_cfg {R O B V : Finset (Fin n)} {y a m : ℕ} (hB : B ⊆ O) (hV : V ⊆ O)
    (hBV : Disjoint B V) (hBc : B.card = a) (hVc : V.card = m) {A α β γ δ : ℝ} (hA : 0 ≤ A)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    ∑ τ ∈ s158Comp R O y a m, A * (α ^ (B ∩ τ.2.1).card * β ^ (V ∩ τ.2.1).card *
      (γ ^ (B ∩ τ.2.2).card * δ ^ (V ∩ τ.2.2).card)) ≤
      A * R.card.choose y * ((O.card + a * α + m * β) ^ a / a.factorial *
        ((O.card + a * γ + m * δ) ^ m / m.factorial)) := by
  have hsub : s158Comp R O y a m ⊆ (R.powersetCard y) ×ˢ (O.powersetCard a) ×ˢ
      (O.powersetCard m) := filter_subset _ _
  have hnn : ∀ τ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
      0 ≤ A * (α ^ (B ∩ τ.2.1).card * β ^ (V ∩ τ.2.1).card *
        (γ ^ (B ∩ τ.2.2).card * δ ^ (V ∩ τ.2.2).card)) := fun τ => by positivity
  refine (sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ => hnn τ).trans ?_
  rw [sum_product]
  dsimp only
  rw [sum_const, card_powersetCard, nsmul_eq_mul, sum_product]
  dsimp only
  have e : ∑ x ∈ O.powersetCard a, ∑ y ∈ O.powersetCard m,
      A * (α ^ (B ∩ x).card * β ^ (V ∩ x).card * (γ ^ (B ∩ y).card * δ ^ (V ∩ y).card)) =
      A * ((∑ x ∈ O.powersetCard a, ∏ v ∈ x, s158yW B V α β v) *
        ∑ y ∈ O.powersetCard m, ∏ v ∈ y, s158yW B V γ δ v) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [s158y_prod_W, s158y_prod_W]
  rw [e]
  have h1 := esymm_le (s158yW B V α β) (s158y_W_nonneg hα hβ) O a
  have h2 := esymm_le (s158yW B V γ δ) (s158y_W_nonneg hγ hδ) O m
  have s1 := s158y_sum_W hB hV hBV hα hβ
  have s2 := s158y_sum_W hB hV hBV hγ hδ
  rw [hBc, hVc] at s1 s2
  have hS1 : 0 ≤ ∑ v ∈ O, s158yW B V α β v := sum_nonneg fun v _ => s158y_W_nonneg hα hβ v
  have hS2 : 0 ≤ ∑ v ∈ O, s158yW B V γ δ v := sum_nonneg fun v _ => s158y_W_nonneg hγ hδ v
  have h1' : ∑ x ∈ O.powersetCard a, ∏ v ∈ x, s158yW B V α β v ≤
      (O.card + a * α + m * β) ^ a / a.factorial :=
    h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hS1 s1 a) (by positivity))
  have h2' : ∑ x ∈ O.powersetCard m, ∏ v ∈ x, s158yW B V γ δ v ≤
      (O.card + a * γ + m * δ) ^ m / m.factorial :=
    h2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hS2 s2 m) (by positivity))
  have p1 : 0 ≤ ∑ x ∈ O.powersetCard a, ∏ v ∈ x, s158yW B V α β v :=
    sum_nonneg fun x _ => prod_nonneg fun v _ => s158y_W_nonneg hα hβ v
  have p2 : 0 ≤ ∑ x ∈ O.powersetCard m, ∏ v ∈ x, s158yW B V γ δ v :=
    sum_nonneg fun x _ => prod_nonneg fun v _ => s158y_W_nonneg hγ hδ v
  calc (R.card.choose y : ℝ) * (A * ((∑ x ∈ O.powersetCard a, ∏ v ∈ x, s158yW B V α β v) *
        ∑ y ∈ O.powersetCard m, ∏ v ∈ y, s158yW B V γ δ v))
      ≤ (R.card.choose y : ℝ) * (A * ((O.card + a * α + m * β) ^ a / a.factorial *
        ((O.card + a * γ + m * δ) ^ m / m.factorial))) := by gcongr
    _ = _ := by ring

/-! ## The term of a far pair -/

lemma s158y_gexp {γ : ℝ} (hγ : 0 ≤ γ) {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    Real.exp (γ * (1 / 2 : ℝ) ^ (m - t)) ≤
      Real.exp (γ * (1 / 2 : ℝ) ^ (m - m / 2)) * Real.exp (2 * γ / m) ^ t := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : 2 * t ≤ m
  · have h1 : m - m / 2 ≤ m - t := by omega
    have h2 : (1 / 2 : ℝ) ^ (m - t) ≤ (1 / 2 : ℝ) ^ (m - m / 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    have h3 : 1 ≤ Real.exp (2 * γ / m) ^ t := one_le_pow₀ (Real.one_le_exp (by positivity))
    calc Real.exp (γ * (1 / 2 : ℝ) ^ (m - t)) ≤ Real.exp (γ * (1 / 2 : ℝ) ^ (m - m / 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hγ)
      _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le h3
  · have h1 : (1 / 2 : ℝ) ^ (m - t) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : γ ≤ 2 * γ / m * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      have : (m : ℝ) + 1 ≤ 2 * t := by exact_mod_cast (by omega : m + 1 ≤ 2 * t)
      nlinarith
    have h3 : 1 ≤ Real.exp (γ * (1 / 2 : ℝ) ^ (m - m / 2)) := Real.one_le_exp (by positivity)
    calc Real.exp (γ * (1 / 2 : ℝ) ^ (m - t)) ≤ Real.exp (2 * γ / m * t) :=
          Real.exp_le_exp.2 ((mul_le_of_le_one_right hγ h1).trans h2)
      _ = Real.exp (2 * γ / m) ^ t := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h3

/-- `2^{-(a+m)} 2^t = 2^{-a} 2^{-(m-t)}` for `t ≤ m`. -/
lemma s158y_pow_shift (a m t : ℕ) (ht : t ≤ m) :
    (1 / 2 : ℝ) ^ (a + m) * 2 ^ t = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (m - t) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + t := ⟨m - t, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, pow_add]
  have : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ a * ((1 / 2) ^ r * (1 / 2) ^ t) * 2 ^ t
      = (1 / 2 : ℝ) ^ a * (1 / 2) ^ r * ((1 / 2) ^ t * 2 ^ t) := by ring
    _ = _ := by rw [this, mul_one]

/-- The constant of the first case. -/
noncomputable def s158yA1 (n y a m D b0 : ℕ) (K : ℝ) : ℝ :=
  Real.exp (K * (n * (1 / 2 : ℝ) ^ (y + D) + 4 * n * (1 / 2 : ℝ) ^ (y + a) +
    2 * n * (1 / 2 : ℝ) ^ (y + m) + 4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b0 +
    4 * n * (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (m - m / 2) +
    n * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m - m / 2)))

/-- The constant of the second case. -/
noncomputable def s158yA2 (n y a m D : ℕ) (K : ℝ) : ℝ :=
  Real.exp (K * (n * (1 / 2 : ℝ) ^ (y + D) + 4 * n * (1 / 2 : ℝ) ^ (y + a) +
    2 * n * (1 / 2 : ℝ) ^ (y + m) + 8 * n * (1 / 2 : ℝ) ^ a + n * (1 / 2 : ℝ) ^ m))

/-- `β = exp(4K n 2^{-a}/m)`. -/
noncomputable def s158yβ (n a m : ℕ) (K : ℝ) : ℝ := Real.exp (4 * K * (n * (1 / 2 : ℝ) ^ a) / m)

lemma s158y_qj {n y D j : ℕ} (hjD : j + D ≤ y) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (2 * y) * 2 ^ j ≤ n * (1 / 2 : ℝ) ^ (y + D) := by
  have e : (1 / 2 : ℝ) ^ (2 * y) * 2 ^ (y - D) = (1 / 2 : ℝ) ^ (y + D) := by
    rw [show 2 * y = (y + D) + (y - D) by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
  have h : (2 : ℝ) ^ j ≤ 2 ^ (y - D) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_assoc, ← e]
  gcongr

/-- The exponential factor, first case (`b ≤ b₀`). -/
lemma s158y_exp1 {y a m D b0 j b u z w : ℕ} {K : ℝ} (hK : 0 ≤ K) (hm : 1 ≤ m) (ham : a ≤ m)
    (hjD : j + D ≤ y) (hb : b ≤ b0) (hu : u ≤ m) (hz : z ≤ m) (hw : w ≤ m) :
    Real.exp (n * s158yΔ y a m j b u z w * K) ≤
      s158yA1 n y a m D b0 K * s158yβ n a m K ^ z * s158yβ n a m K ^ u *
        s158yβ n a m K ^ w := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hqa : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ a := by positivity
  have hqm : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
  have hmq : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ n * (1 / 2 : ℝ) ^ a :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ham) hn
  have g1 := s158y_gexp (γ := 2 * K * (n * (1 / 2 : ℝ) ^ a)) (by positivity) hm hu
  have g2 := s158y_gexp (γ := 2 * K * (n * (1 / 2 : ℝ) ^ a)) (by positivity) hm hz
  have g3 := s158y_gexp (γ := K * (n * (1 / 2 : ℝ) ^ m)) (by positivity) hm hw
  have eβ : Real.exp (2 * (2 * K * (n * (1 / 2 : ℝ) ^ a)) / m) = s158yβ n a m K := by
    unfold s158yβ; congr 1; ring
  have hβ3 : Real.exp (2 * (K * (n * (1 / 2 : ℝ) ^ m)) / m) ≤ s158yβ n a m K := by
    unfold s158yβ
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith
  rw [eβ] at g1 g2
  have g3' : Real.exp (K * (n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (m - w)) ≤
      Real.exp (K * (n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (m - m / 2)) * s158yβ n a m K ^ w :=
    g3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hβ3 w)
      (Real.exp_pos _).le)
  have hb2 : (2 : ℝ) ^ b ≤ 2 ^ b0 := pow_le_pow_right₀ (by norm_num) hb
  have hj := s158y_qj (n := n) hjD
  have e1 : (n : ℝ) * s158yΔ y a m j b u z w * K =
      K * (n * (1 / 2 : ℝ) ^ (2 * y) * 2 ^ j + 4 * n * (1 / 2 : ℝ) ^ (y + a) + 2 * n *
          (1 / 2 : ℝ) ^ (y + m) +
        4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b) + 2 * K * (n * (1 / 2 : ℝ) ^ a) *
            (1 / 2 : ℝ) ^ (m - u) +
        2 * K * (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - z) + K * (n * (1 / 2 : ℝ) ^ m) *
            (1 / 2 : ℝ) ^ (m - w) := by
    unfold s158yΔ
    have s1 := s158y_pow_shift a m u hu
    have s2 := s158y_pow_shift a m z hz
    have s3 := s158y_pow_shift m m w hw
    rw [show 2 * m = m + m by ring, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
    rw [show (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (a + m) * 2 ^ u) =
      2 * n * ((1 / 2 : ℝ) ^ (a + m) * 2 ^ u) by ring, s1,
      show (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (a + m) * 2 ^ z) =
      2 * n * ((1 / 2 : ℝ) ^ (a + m) * 2 ^ z) by ring, s2,
      show (n : ℝ) * ((1 / 2 : ℝ) ^ (m + m) * 2 ^ w) =
      n * ((1 / 2 : ℝ) ^ (m + m) * 2 ^ w) by ring, s3]
    ring
  rw [e1, Real.exp_add, Real.exp_add, Real.exp_add]
  have hA : Real.exp (K * (n * (1 / 2 : ℝ) ^ (2 * y) * 2 ^ j + 4 * n * (1 / 2 : ℝ) ^ (y + a) +
      2 * n * (1 / 2 : ℝ) ^ (y + m) + 4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b)) ≤
      Real.exp (K * (n * (1 / 2 : ℝ) ^ (y + D) + 4 * n * (1 / 2 : ℝ) ^ (y + a) + 2 * n *
          (1 / 2 : ℝ) ^ (y + m) +
        4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b0)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hK)
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b ≤ n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b0 :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    linarith
  have eA1 : s158yA1 n y a m D b0 K = Real.exp (K * (n * (1 / 2 : ℝ) ^ (y + D) + 4 * n *
      (1 / 2 : ℝ) ^ (y + a) +
      2 * n * (1 / 2 : ℝ) ^ (y + m) + 4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b0)) *
      Real.exp (2 * K * (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - m / 2)) * Real.exp (2 * K *
          (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - m / 2)) *
      Real.exp (K * (n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (m - m / 2)) := by
    unfold s158yA1
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [eA1]
  simp only [s158yβ] at g1 g2 g3' ⊢
  calc Real.exp (K * (n * (1 / 2 : ℝ) ^ (2 * y) * 2 ^ j + 4 * n * (1 / 2 : ℝ) ^ (y + a) + 2 * n *
      (1 / 2 : ℝ) ^ (y + m) +
          4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b)) * Real.exp (2 * K * (n * (1 / 2 : ℝ) ^ a) *
              (1 / 2 : ℝ) ^ (m - u)) *
        Real.exp (2 * K * (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - z)) *
        Real.exp (K * (n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (m - w))
      ≤ Real.exp (K * (n * (1 / 2 : ℝ) ^ (y + D) + 4 * n * (1 / 2 : ℝ) ^ (y + a) + 2 * n *
          (1 / 2 : ℝ) ^ (y + m) +
          4 * n * (1 / 2 : ℝ) ^ (2 * a) * 2 ^ b0)) *
        (Real.exp (2 * K * (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - m / 2)) * Real.exp (4 * K *
            (n * (1 / 2 : ℝ) ^ a) / m) ^ u) *
        (Real.exp (2 * K * (n * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (m - m / 2)) * Real.exp (4 * K *
            (n * (1 / 2 : ℝ) ^ a) / m) ^ z) *
        (Real.exp (K * (n * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ (m - m / 2)) * Real.exp (4 * K * (n *
            (1 / 2 : ℝ) ^ a) / m) ^ w) := by
        gcongr
    _ = _ := by ring

/-- The exponential factor, any `b ≤ a`. -/
lemma s158y_exp2 {y a m D j b u z w : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hjD : j + D ≤ y) (hba : b ≤ a) (hu : u ≤ m) (hz : z ≤ m) (hw : w ≤ m) :
    Real.exp (n * s158yΔ y a m j b u z w * K) ≤ s158yA2 n y a m D K := by
  set q : ℝ := 1 / 2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj := s158y_qj (n := n) hjD
  have s0 := s158y_pow_shift a a b hba
  have s1 := s158y_pow_shift a m u hu
  have s2 := s158y_pow_shift a m z hz
  have s3 := s158y_pow_shift m m w hw
  have le1 : ∀ k : ℕ, q ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have t0 : (n : ℝ) * (q ^ (a + a) * 2 ^ b) ≤ n * q ^ a := by
    rw [s0]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (le1 _)) hn
  have t1 : (n : ℝ) * (q ^ (a + m) * 2 ^ u) ≤ n * q ^ a := by
    rw [s1]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (le1 _)) hn
  have t2 : (n : ℝ) * (q ^ (a + m) * 2 ^ z) ≤ n * q ^ a := by
    rw [s2]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (le1 _)) hn
  have t3 : (n : ℝ) * (q ^ (m + m) * 2 ^ w) ≤ n * q ^ m := by
    rw [s3]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (le1 _)) hn
  unfold s158yA2
  refine Real.exp_le_exp.2 ?_
  rw [mul_comm _ K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  unfold s158yΔ
  simp only [q] at hj t0 t1 t2 t3
  rw [show 2 * a = a + a by ring, show 2 * m = m + m by ring]
  nlinarith

set_option maxHeartbeats 800000 in
-- many nonlinear real-arithmetic steps (nlinarith, positivity) in one proof
/-- **The term of a far pair.** -/
theorem s158y_term_le {y a m D b0 j b u z w : ℕ} {K lam : ℝ} (hK : 0 ≤ K) (hlam : 1 ≤ lam)
    (hm : 1 ≤ m) (ham : a ≤ m) (hjD : j + D ≤ y) (hba : b ≤ a) (hu : u ≤ m) (hz : z ≤ m)
    (hw : w ≤ m) :
    (2 : ℝ) ^ (b * (j + w)) * Real.exp (n * s158yΔ y a m j b u z w * K) ≤
      s158yA1 n y a m D b0 K * ((2 : ℝ) ^ (y - D)) ^ b * s158yβ n a m K ^ z *
          s158yβ n a m K ^ u * ((2 : ℝ) ^ b0 * s158yβ n a m K) ^ w +
        s158yA2 n y a m D K * (lam ^ (b0 + 1))⁻¹ * (lam * (2 : ℝ) ^ (y - D)) ^ b *
          ((2 : ℝ) ^ a) ^ w := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set β := s158yβ n a m K
  have hβ1 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hA1 : 0 ≤ s158yA1 n y a m D b0 K := (Real.exp_pos _).le
  have hA2 : 0 ≤ s158yA2 n y a m D K := (Real.exp_pos _).le
  have hlam0 : 0 < lam := by linarith
  have hT1 : 0 ≤ s158yA1 n y a m D b0 K * ((2 : ℝ) ^ (y - D)) ^ b * β ^ z * β ^ u *
      ((2 : ℝ) ^ b0 * β) ^ w := by positivity
  have hT2 : 0 ≤ s158yA2 n y a m D K * (lam ^ (b0 + 1))⁻¹ * (lam * (2 : ℝ) ^ (y - D)) ^ b *
      ((2 : ℝ) ^ a) ^ w := by positivity
  have hbj : (2 : ℝ) ^ (b * j) ≤ ((2 : ℝ) ^ (y - D)) ^ b := by
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  rw [mul_add, pow_add]
  by_cases hb : b ≤ b0
  · refine le_add_of_le_of_nonneg ?_ hT2
    have hbw : (2 : ℝ) ^ (b * w) ≤ ((2 : ℝ) ^ b0) ^ w := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hb)
    have he := s158y_exp1 (n := n) (D := D) hK hm ham hjD hb hu hz hw
    calc (2 : ℝ) ^ (b * j) * 2 ^ (b * w) * Real.exp (n * s158yΔ y a m j b u z w * K)
        ≤ ((2 : ℝ) ^ (y - D)) ^ b * ((2 : ℝ) ^ b0) ^ w *
          (s158yA1 n y a m D b0 K * β ^ z * β ^ u * β ^ w) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · refine le_add_of_nonneg_of_le hT1 ?_
    push Not at hb
    have hbw : (2 : ℝ) ^ (b * w) ≤ ((2 : ℝ) ^ a) ^ w := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hba)
    have he := s158y_exp2 (n := n) hK hjD hba hu hz hw
    have hl : ((2 : ℝ) ^ (y - D)) ^ b ≤ (lam ^ (b0 + 1))⁻¹ * (lam * (2 : ℝ) ^ (y - D)) ^ b := by
      rw [mul_pow, ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_right₀ hlam (by omega)
    calc (2 : ℝ) ^ (b * j) * 2 ^ (b * w) * Real.exp (n * s158yΔ y a m j b u z w * K)
        ≤ ((lam ^ (b0 + 1))⁻¹ * (lam * (2 : ℝ) ^ (y - D)) ^ b) * ((2 : ℝ) ^ a) ^ w *
          s158yA2 n y a m D K := by
          gcongr
          exact hbj.trans hl
      _ = _ := by ring

end Modal.Random
