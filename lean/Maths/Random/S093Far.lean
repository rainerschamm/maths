import Maths.Random.S093Lam
import Maths.Random.S062Ratio

/-!
# S93, part 5: the far pairs

A pair is *far* (`s093Far M ω ω'`) if `4|R ∩ R'| ≤ 3M` and `4|Q ∩ R'| ≤ 3M`. For far pairs Lemma B
and Lemma 80 give `Pr(H_ω ∧ H_ω') ≤ π π' K_h ∑_k c_k y_k^σ` with `σ = |S ∩ S'|` and four pure
exponentials (the two cases of Lemma 80, times the two cases `2σ ≤ q`, `2σ > q` of the factor
`(1 + 2δ)^n`). The sum over the configurations `ω'` of `y^σ` is bounded by the elementary
symmetric bound (`s093_sum_pow_inter`):
`∑_{ω'} y^{|S ∩ S'|} ≤ |Cfg| ((n + (y-1) B)/(n - B))^B / (1 - B²/n)` for `|S|, |S'| ≤ B`.
So (`s093_far_sum`) the far pairs with a given `ω` and `|T'| = t'` contribute at most
`π_t π_{t'} |Cfg_{t'}| Φ`, `Φ = s093Phi n q M` explicit.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The far pairs. -/
def s093Far (M : ℕ) (ω ω' : Fin 4 → Finset (Fin n)) : Prop :=
  4 * (ω 1 ∩ ω' 1).card ≤ 3 * M ∧ 4 * (ω 2 ∩ ω' 1).card ≤ 3 * M

instance (M : ℕ) (ω ω' : Fin 4 → Finset (Fin n)) : Decidable (s093Far M ω ω') := by
  unfold s093Far; infer_instance

/-- The ratio of the generating function to the number of configurations. -/
noncomputable def s093Rg (n B : ℕ) (y : ℝ) : ℝ :=
  (((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B)) ^ B / (1 - (B : ℝ) ^ 2 / n)

/-! ## The generating function -/

/-- `∏_a C(n, s_a) ≥ (n - ∑ s)^{∑ s} / ∏ s_a!`. -/
lemma s093_prod_choose_ge (s : Fin 4 → ℕ) (hs : ∑ a, s a < n) :
    ((n : ℝ) - ∑ a, s a) ^ (∑ a, s a) / ∏ a, ((s a).factorial : ℝ) ≤
      ∏ a, (n.choose (s a) : ℝ) := by
  rw [div_le_iff₀ (by positivity), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_
  · have : (s a : ℝ) ≤ ∑ b, (s b : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ a)
    have : (∑ b, (s b : ℝ)) < n := by exact_mod_cast hs
    push_cast
    exact pow_nonneg (by linarith) _
  · have hc := s062_choose_ge n (s a)
    have hsa : s a ≤ ∑ b, s b := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
    have hcast : ((n : ℝ) - ∑ b, s b) ≤ ((n + 1 - s a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      have : (s a : ℝ) ≤ ∑ b, (s b : ℝ) := by exact_mod_cast hsa
      linarith
    have h0 : (0 : ℝ) ≤ (n : ℝ) - ((∑ b, s b : ℕ) : ℝ) := by
      have : ((∑ b, s b : ℕ) : ℝ) < n := Nat.cast_lt.2 hs
      linarith
    have hp := pow_le_pow_left₀ h0 hcast (s a)
    rw [div_le_iff₀ (by positivity)] at hc
    exact hp.trans hc

/-- **The sum of `y^{|S ∩ S'|}` over the configurations.** -/
theorem s093_sum_pow_inter (S : Finset (Fin n)) (s : Fin 4 → ℕ) {y : ℝ} (hy : 1 ≤ y) {B : ℕ}
    (hS : S.card ≤ B) (hs : ∑ a, s a ≤ B) (hBn : (B : ℝ) ^ 2 < n) :
    ∑ ω' ∈ s062Cfg n s, y ^ (S ∩ s062U ω').card ≤
      ((s062Cfg n s).card : ℝ) * s093Rg n B y := by
  set N := ∑ a, s a with hN
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hBn
  have hB1 : (B : ℝ) ≤ (B : ℝ) ^ 2 ∨ B = 0 := by
    rcases Nat.eq_zero_or_pos B with h | h
    · right; exact h
    · left; have : (1 : ℝ) ≤ B := by exact_mod_cast h
      nlinarith
  have hBn' : (B : ℝ) < n := by
    rcases hB1 with h | h
    · linarith
    · rw [h]; simpa using hn0
  have hNB : (N : ℝ) ≤ B := by exact_mod_cast hs
  have hNn : N < n := by
    have : (N : ℝ) < n := lt_of_le_of_lt hNB hBn'
    exact_mod_cast this
  -- the upper bound
  have hup : ∑ ω' ∈ s062Cfg n s, y ^ (S ∩ s062U ω').card ≤
      ((n : ℝ) + (y - 1) * S.card) ^ N / ∏ a, ((s a).factorial : ℝ) := by
    have e : ∀ ω' ∈ s062Cfg n s, y ^ (S ∩ s062U ω').card =
        ∏ a, ∏ v ∈ ω' a, (if v ∈ S then y else 1) := fun ω' hω' => s062_pow_inter hω' S y
    rw [Finset.sum_congr rfl e]
    refine (s062_sum_cfg_le s _ fun v => by split_ifs <;> linarith).trans (le_of_eq ?_)
    have hz : ∑ v : Fin n, (if v ∈ S then y else 1) = n + (y - 1) * S.card := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
        Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have : (univ.filter fun v => v ∉ S).card = n - S.card := s093_card_compl S
      rw [this, Nat.cast_sub (by simpa using card_le_univ S)]
      ring
    rw [hz, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  -- the lower bound for the number of configurations
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hn0)
  have hlow := s062_card_cfg_ge (n := n) s hn1
  have hch := s093_prod_choose_ge s hNn
  set F := ∏ a, ((s a).factorial : ℝ) with hF
  have hF0 : 0 < F := Finset.prod_pos fun a _ => by exact_mod_cast Nat.factorial_pos _
  have hN2 : (N : ℝ) ^ 2 / n ≤ (B : ℝ) ^ 2 / n :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hNB 2) hn0.le
  have hfac : 0 < 1 - (B : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one hn0]; exact hBn
  rw [← Nat.cast_sum, ← hN] at hlow
  rw [← hN] at hch
  -- `|Cfg| ≥ (n - N)^N / F · (1 - B²/n)`
  have hcfg : ((n : ℝ) - N) ^ N / F * (1 - (B : ℝ) ^ 2 / n) ≤ (s062Cfg n s).card := by
    refine le_trans ?_ hlow
    refine mul_le_mul hch (by linarith) hfac.le (Finset.prod_nonneg fun a _ => by positivity)
  have hnN : (0 : ℝ) < (n : ℝ) - N := by linarith
  have hnB : (0 : ℝ) < (n : ℝ) - B := by linarith
  have hS' : ((S.card : ℕ) : ℝ) ≤ B := by exact_mod_cast hS
  -- the ratio
  have hbase : ((n : ℝ) + (y - 1) * S.card) / ((n : ℝ) - N) ≤
      ((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B) := by
    rw [div_le_div_iff₀ hnN hnB]
    have h1 : ((n : ℝ) + (y - 1) * S.card) ≤ (n + (y - 1) * B) :=
      by nlinarith
    have h2 : (n : ℝ) - B ≤ n - N := by linarith
    have h3 : (0 : ℝ) ≤ n + (y - 1) * S.card := by
      have : (0 : ℝ) ≤ (y - 1) * S.card := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have hb1 : 1 ≤ ((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B) := by
    rw [le_div_iff₀ hnB]
    have : (0 : ℝ) ≤ (y - 1) * B := mul_nonneg (by linarith) (by positivity)
    linarith
  have hpowr : (((n : ℝ) + (y - 1) * S.card) / ((n : ℝ) - N)) ^ N ≤
      (((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B)) ^ B := by
    calc (((n : ℝ) + (y - 1) * S.card) / ((n : ℝ) - N)) ^ N
        ≤ (((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B)) ^ N :=
          pow_le_pow_left₀ (div_nonneg (by
            have : (0 : ℝ) ≤ (y - 1) * S.card := mul_nonneg (by linarith) (by positivity)
            linarith) hnN.le) hbase N
      _ ≤ _ := pow_le_pow_right₀ hb1 hs
  calc ∑ ω' ∈ s062Cfg n s, y ^ (S ∩ s062U ω').card
      ≤ ((n : ℝ) + (y - 1) * S.card) ^ N / F := hup
    _ = ((n : ℝ) - N) ^ N / F * (1 - (B : ℝ) ^ 2 / n) *
          ((((n : ℝ) + (y - 1) * S.card) / ((n : ℝ) - N)) ^ N / (1 - (B : ℝ) ^ 2 / n)) := by
        rw [div_pow]; field_simp
    _ ≤ (s062Cfg n s).card * ((((n : ℝ) + (y - 1) * B) / ((n : ℝ) - B)) ^ B /
          (1 - (B : ℝ) ^ 2 / n)) := by
        refine mul_le_mul hcfg ?_ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right hpowr hfac.le
    _ = _ := rfl

end Modal.Random

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## The factor `(1 + 2δ)^n` -/

section Delta

variable {q t t' : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s093_X_card_ge (hω : ω ∈ s062Cfg n (s093sz q t)) (ht : q ≤ t) (i : Fin 3) :
    q ≤ (s093X ω i).card := by
  fin_cases i
  · show q ≤ (ω 1).card; rw [s093_card hω]; simp [s093sz]
  · show q ≤ (ω 2).card; rw [s093_card hω]; simp [s093sz]
  · show q ≤ (ω 3).card; rw [s093_card hω]; simpa [s093sz] using ht

lemma s093_X_sub (ω : Fin 4 → Finset (Fin n)) (i : Fin 3) : s093X ω i ⊆ s062U ω := by
  intro u hu
  fin_cases i <;> exact s093_mem_S hu

/-- `δ ≤ 9 · 2^{-q}`. -/
lemma s093_δ_le_one (hω : ω ∈ s062Cfg n (s093sz q t)) (ht : q ≤ t) :
    s093δ ω ω' ≤ 9 * (1 / 2 : ℝ) ^ q := by
  have h : ∀ i j : Fin 3, (1 / 2 : ℝ) ^ (s093X ω i ∪ s093X ω' j).card ≤ (1 / 2 : ℝ) ^ q :=
    fun i j => pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((s093_X_card_ge hω ht i).trans (card_le_card subset_union_left))
  calc s093δ ω ω' ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (1 / 2 : ℝ) ^ q :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

/-- `δ ≤ 9 · 2^{-2q} 2^σ`. -/
lemma s093_δ_le_two (hω : ω ∈ s062Cfg n (s093sz q t)) (hω' : ω' ∈ s062Cfg n (s093sz q t'))
    (ht : q ≤ t) (ht' : q ≤ t') :
    s093δ ω ω' ≤ 9 * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (s062U ω ∩ s062U ω').card := by
  have h : ∀ i j : Fin 3, (1 / 2 : ℝ) ^ (s093X ω i ∪ s093X ω' j).card ≤
      (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (s062U ω ∩ s062U ω').card := by
    intro i j
    have hu := card_union_add_card_inter (s093X ω i) (s093X ω' j)
    have hi : (s093X ω i ∩ s093X ω' j).card ≤ (s062U ω ∩ s062U ω').card :=
      card_le_card (inter_subset_inter (s093_X_sub ω i) (s093_X_sub ω' j))
    have h1 := s093_X_card_ge hω ht i
    have h2 := s093_X_card_ge hω' ht' j
    have e : (1 / 2 : ℝ) ^ (s093X ω i ∪ s093X ω' j).card =
        (1 / 2 : ℝ) ^ ((s093X ω i).card + (s093X ω' j).card) *
          2 ^ (s093X ω i ∩ s093X ω' j).card := by
      rw [← hu, pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [e]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by positivity)
  calc s093δ ω ω' ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
        (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (s062U ω ∩ s062U ω').card :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

lemma s093_δ_nonneg (ω ω' : Fin 4 → Finset (Fin n)) : 0 ≤ s093δ ω ω' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- `(1 + 2δ)^n ≤ D₀ + D₁ (z²)^σ / z^q`. -/
lemma s093_onePlus_le (hω : ω ∈ s062Cfg n (s093sz q t)) (hω' : ω' ∈ s062Cfg n (s093sz q t'))
    (ht : q ≤ t) (ht' : q ≤ t') {z : ℝ} (hz : 1 ≤ z) :
    (1 + 2 * s093δ ω ω') ^ n ≤
      Real.exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) +
        Real.exp (18 * n * (1 / 2 : ℝ) ^ q) * (z ^ 2) ^ (s062U ω ∩ s062U ω').card / z ^ q := by
  set σ := (s062U ω ∩ s062U ω').card
  have hδ0 := s093_δ_nonneg ω ω'
  have hexp : (1 + 2 * s093δ ω ω') ^ n ≤ Real.exp (2 * n * s093δ ω ω') := by
    calc (1 + 2 * s093δ ω ω') ^ n ≤ Real.exp (2 * s093δ ω ω') ^ n := by
          refine pow_le_pow_left₀ (by linarith) ?_ n
          have := Real.add_one_le_exp (2 * s093δ ω ω'); linarith
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hz0 : 0 < z := by linarith
  have hpos1 : 0 ≤ Real.exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ Real.exp (18 * n * (1 / 2 : ℝ) ^ q) * (z ^ 2) ^ σ / z ^ q := by positivity
  by_cases hσ : 2 * σ ≤ q
  · have h2 : (2 : ℝ) ^ σ ≤ 2 ^ (q / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hδ := s093_δ_le_two hω hω' ht ht'
    have : 2 * n * s093δ ω ω' ≤ 18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2) := by
      have h3 : s093δ ω ω' ≤ 9 * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2) :=
        hδ.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      nlinarith
    linarith [Real.exp_le_exp.2 this]
  · have hδ := s093_δ_le_one hω (ω' := ω') ht
    have : 2 * n * s093δ ω ω' ≤ 18 * n * (1 / 2 : ℝ) ^ q := by nlinarith
    have hzq : z ^ q ≤ (z ^ 2) ^ σ := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hz (by omega)
    have h1 : Real.exp (18 * n * (1 / 2 : ℝ) ^ q) ≤
        Real.exp (18 * n * (1 / 2 : ℝ) ^ q) * (z ^ 2) ^ σ / z ^ q := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hzq (Real.exp_pos _).le
    linarith [Real.exp_le_exp.2 this]

end Delta

/-! ## The sum over the far pairs -/

/-- The factor of the far pairs. -/
noncomputable def s093Phi (n q M : ℕ) (z : ℝ) : ℝ :=
  ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * (2 * q + 2 + M)) *
    (Real.exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) *
        (s093Rg n (2 * q + 2 + M) (2 ^ ((3 * M + 11) / 4)) +
          s093Rg n (2 * q + 2 + M) (2 ^ (M + 2)) / 2 ^ (M * M / 8)) +
      Real.exp (18 * n * (1 / 2 : ℝ) ^ q) / z ^ q *
        (s093Rg n (2 * q + 2 + M) (2 ^ ((3 * M + 11) / 4) * z ^ 2) +
          s093Rg n (2 * q + 2 + M) (2 ^ (M + 2) * z ^ 2) / 2 ^ (M * M / 8)))

/-- **The far pairs.** -/
theorem s093_far_sum (β : Fin 4 → Bool) {q t t' M : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s093sz q t)) (hq : 4 ≤ q) (ht : q ≤ t) (ht' : q ≤ t') (htM : t ≤ M)
    (ht'M : t' ≤ M) (hqM : q + 1 ≤ M) (hBn : ((2 * q + 2 + M : ℕ) : ℝ) ^ 2 < n) {z : ℝ}
    (hz : 1 ≤ z) :
    ∑ ω' ∈ (s062Cfg n (s093sz q t')).filter (s093Far M ω),
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) ≤
      s093pi n q t * s093pi n q t' * ((s062Cfg n (s093sz q t')).card * s093Phi n q M z) := by
  set B := 2 * q + 2 + M with hB
  set h₀ := (1 - (1 / 2 : ℝ) ^ q) ^ 3 with hh₀
  set Kh := ((h₀ ^ 2)⁻¹) ^ (2 * B) with hKh
  set D0 := Real.exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) with hD0
  set D1 := Real.exp (18 * n * (1 / 2 : ℝ) ^ q) with hD1
  set A := (3 * M + 11) / 4 with hA
  set Mq := M * M / 8 with hMq
  set C := s062Cfg n (s093sz q t') with hC
  have hq16 : (1 / 2 : ℝ) ^ q ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ q ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = 1 / 16 := by norm_num
  have hh₀pos : 0 < h₀ := by rw [hh₀]; have : (0 : ℝ) < 1 - (1 / 2) ^ q := by linarith
                             positivity
  have hh₀le : h₀ ≤ 1 := by
    rw [hh₀]; refine pow_le_one₀ (by linarith) ?_
    have : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
    linarith
  have hinv1 : 1 ≤ (h₀ ^ 2)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]; nlinarith
  have hπ := s093pi_nonneg n q t
  have hπ' := s093pi_nonneg n q t'
  have hz0 : 0 < z := by linarith
  have hS : (s062U ω).card ≤ B := by rw [s093_card_S hω]; omega
  have hsB : ∑ a, s093sz q t' a ≤ B := by
    rw [Fin.sum_univ_four]; simp only [s093sz, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue]; omega
  -- one pair
  have hpair : ∀ ω' ∈ C.filter (s093Far M ω),
      pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) ≤
        s093pi n q t * s093pi n q t' * (Kh *
          (D0 * (((2 : ℝ) ^ A) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2)) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq) +
          D1 / z ^ q * ((2 ^ A * z ^ 2) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq))) := by
    intro ω' hω'f
    obtain ⟨hω', hfar⟩ := mem_filter.1 hω'f
    set σ := (s062U ω ∩ s062U ω').card
    have hp := s093_pr_pair_le β hω hω' hq ht ht' le_rfl (s093_δ_nonneg ω ω')
    rw [← hh₀] at hp
    have hpow := s093_far_pow_le hω hω' rfl rfl (M := M) (by simp [s093sz]; omega)
      (by simp [s093sz]; omega) (by simpa [s093sz] using htM) hfar.1 hfar.2
    have hD : (s062U ω ∪ s062U ω').card ≤ 2 * B := by
      have := card_union_le (s062U ω) (s062U ω')
      rw [s093_card_S hω, s093_card_S hω'] at this; omega
    have hKh' : ((h₀ ^ 2)⁻¹) ^ (s062U ω ∪ s062U ω').card ≤ Kh :=
      pow_le_pow_right₀ hinv1 hD
    have hon := s093_onePlus_le hω hω' ht ht' hz
    have e1 : (2 ^ A * z ^ 2 : ℝ) ^ σ = ((2 : ℝ) ^ A) ^ σ * (z ^ 2) ^ σ := mul_pow _ _ _
    have e2 : ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ σ = ((2 : ℝ) ^ (M + 2)) ^ σ * (z ^ 2) ^ σ :=
      mul_pow _ _ _
    refine hp.trans ?_
    rw [mul_assoc (s093pi n q t * s093pi n q t'), mul_assoc (s093pi n q t * s093pi n q t')]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hπ hπ')
    have hP0 : (0 : ℝ) ≤ 2 ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) := by positivity
    have hQ0 : (0 : ℝ) ≤ (1 + 2 * s093δ ω ω') ^ n := by
      have := s093_δ_nonneg ω ω'; positivity
    calc (2 : ℝ) ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) *
          ((h₀ ^ 2)⁻¹) ^ (s062U ω ∪ s062U ω').card * (1 + 2 * s093δ ω ω') ^ n
        = (2 : ℝ) ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) *
          (((h₀ ^ 2)⁻¹) ^ (s062U ω ∪ s062U ω').card * (1 + 2 * s093δ ω ω') ^ n) := by ring
      _ ≤ (((2 : ℝ) ^ A) ^ σ + ((2 : ℝ) ^ (M + 2)) ^ σ / 2 ^ Mq) *
          (Kh * (D0 + D1 * (z ^ 2) ^ σ / z ^ q)) := by
          refine mul_le_mul hpow (mul_le_mul hKh' hon hQ0 (by positivity)) (by positivity)
            (by positivity)
      _ = Kh * (D0 * (((2 : ℝ) ^ A) ^ σ + ((2 : ℝ) ^ (M + 2)) ^ σ / 2 ^ Mq) +
          D1 / z ^ q * ((2 ^ A * z ^ 2) ^ σ + ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ σ / 2 ^ Mq)) := by
          rw [e1, e2]; ring
  calc ∑ ω' ∈ C.filter (s093Far M ω), pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x)
      ≤ ∑ ω' ∈ C.filter (s093Far M ω), s093pi n q t * s093pi n q t' * (Kh *
          (D0 * (((2 : ℝ) ^ A) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2)) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq) +
          D1 / z ^ q * ((2 ^ A * z ^ 2) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq))) :=
        Finset.sum_le_sum hpair
    _ ≤ ∑ ω' ∈ C, s093pi n q t * s093pi n q t' * (Kh *
          (D0 * (((2 : ℝ) ^ A) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2)) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq) +
          D1 / z ^ q * ((2 ^ A * z ^ 2) ^ (s062U ω ∩ s062U ω').card +
            ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ (s062U ω ∩ s062U ω').card / 2 ^ Mq))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = s093pi n q t * s093pi n q t' * (Kh *
          (D0 * (∑ ω' ∈ C, ((2 : ℝ) ^ A) ^ (s062U ω ∩ s062U ω').card +
            (∑ ω' ∈ C, ((2 : ℝ) ^ (M + 2)) ^ (s062U ω ∩ s062U ω').card) / 2 ^ Mq) +
          D1 / z ^ q * (∑ ω' ∈ C, (2 ^ A * z ^ 2) ^ (s062U ω ∩ s062U ω').card +
            (∑ ω' ∈ C, ((2 : ℝ) ^ (M + 2) * z ^ 2) ^ (s062U ω ∩ s062U ω').card) / 2 ^ Mq))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ s093pi n q t * s093pi n q t' * (Kh *
          (D0 * (C.card * s093Rg n B (2 ^ A) + C.card * s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq) +
          D1 / z ^ q * (C.card * s093Rg n B (2 ^ A * z ^ 2) +
            C.card * s093Rg n B (2 ^ (M + 2) * z ^ 2) / 2 ^ Mq))) := by
        have g := fun (y : ℝ) (hy : 1 ≤ y) => s093_sum_pow_inter (s062U ω) (s093sz q t') hy hS
          hsB hBn
        have y1 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
        have y3 : (1 : ℝ) ≤ 2 ^ (M + 2) := one_le_pow₀ (by norm_num)
        have z2 : (1 : ℝ) ≤ z ^ 2 := one_le_pow₀ hz
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (mul_nonneg hπ hπ')
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (g _ y1) ?_) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add (g _ (one_le_mul_of_one_le_of_one_le y1 z2))
            ?_) (by positivity))
        · exact div_le_div_of_nonneg_right (g _ y3) (by positivity)
        · exact div_le_div_of_nonneg_right (g _ (one_le_mul_of_one_le_of_one_le y3 z2))
            (by positivity)
    _ = _ := by rw [s093Phi]; ring

end Modal.Random
