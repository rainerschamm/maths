import Maths.Random.S233Moment
import Maths.Random.S233Asym

/-!
# S233, part 6: the moments in the window `k 2^k ≤ n < (k+1) 2^{k+1}`

Throughout (`s233_Par`): `k ≥ 1024`, `16 k⁴ ≤ 2^k`, `l = ⌊log₂ k⌋` (so `2^l ≤ k < 2^{l+1}`),
`m = k + 3l` (so `n 2^{-m} = O(1/k²)`: the book's window `|E| ≥ log n + log k`, here one size,
`log n + 2 log k` up to a constant), `i₀ = k - 2l`, and `k 2^k ≤ n < (k+1) 2^{k+1}` (so
`θ = n 2^{-k}/k ∈ [1, 2.1]`; every `n` has such a `k`). With `N` the number of configurations
and `π` the probability of the core of `F_ω`:

* `s233_first`: `N π ≥ (6/5)^k/(1296 k⁶)` (Lemma 2(a) as a lower bound: exponentially large);
* `s233_cZ`: the factor of `E[Z]` is at least `1 - 3/k`;
* `s233_a_le`, `s233_b_le`, `s233_KF_le`: the terms of `s233_second` are at most `101/k`,
  `114 k⁷` and `N e^{2112/k}/(1 - 1/k)⁶`;
* `s233_Z_ge`: `P(Z ≠ 0) ≥ s233_g k`, and `s233_g_tendsto`: `s233_g k → 1`.
-/

namespace Modal.S233

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B

/-! ## Counting -/

section count

variable {t : Bool} {k m n : ℕ}

lemma s233_sum_sz (hk : 1 ≤ k) (hm : 1 ≤ m) : ∑ a, s233_sz t k m a = k + m + 1 := by
  rw [Fin.sum_univ_four]
  cases t <;> simp [s233_sz] <;> omega

/-- The product of the factorials of the sizes. -/
noncomputable def s233_F (t : Bool) (k m : ℕ) : ℝ := ∏ a, ((s233_sz t k m a).factorial : ℝ)

lemma s233_F_pos : 0 < s233_F t k m :=
  Finset.prod_pos fun a _ => by exact_mod_cast Nat.factorial_pos _

lemma s233_F_le : s233_F t k m ≤ (k.factorial : ℝ) * m.factorial := by
  unfold s233_F
  rw [Fin.prod_univ_four]
  have h1 : ((k - 1).factorial : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k 1)
  have h2 : ((m - 1).factorial : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le m 1)
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hm0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  cases t
  · simp only [s233_sz, Bool.false_eq_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Nat.factorial_one, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_left h2 hk0.le
  · simp only [s233_sz, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Nat.factorial_one, Nat.cast_one, mul_one]
    exact mul_le_mul_of_nonneg_right h1 hm0.le

/-- `P(z) = (n + S z)^S / ∏ (s a)!` with `S = k + m + 1`. -/
lemma s233_P_eq (hk : 1 ≤ k) (hm : 1 ≤ m) (z : ℝ) :
    s062P n (s233_sz t k m) z =
      ((n : ℝ) + ((k : ℝ) + m + 1) * z) ^ (k + m + 1) / s233_F t k m := by
  have hs : ∑ b, (s233_sz t k m b : ℝ) = (k : ℝ) + m + 1 := by
    have := s233_sum_sz (t := t) hk hm
    rw [← Nat.cast_sum, this]; push_cast; ring
  unfold s062P s233_F
  rw [hs, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, s233_sum_sz hk hm]

/-- **The number of configurations**: `N ≥ n^S (1 - τ)^5 / ∏ (s a)!` when `S²/n ≤ τ ≤ 1`. -/
lemma s233_card_lower (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) {τ : ℝ}
    (hτ : ((k : ℝ) + m + 1) ^ 2 / n ≤ τ) (hτ1 : τ ≤ 1) :
    (n : ℝ) ^ (k + m + 1) * (1 - τ) ^ 5 / s233_F t k m ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := s233_sum_sz (t := t) hk hm
  have hsr : ∑ b, (s233_sz t k m b : ℝ) = (k : ℝ) + m + 1 := by
    rw [← Nat.cast_sum, hs]; push_cast; ring
  have hle : ∀ a, s233_sz t k m a ≤ k + m + 1 := fun a => by
    rw [← hs]
    exact Finset.single_le_sum (f := s233_sz t k m) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hSn : ((k : ℝ) + m + 1) ^ 2 ≤ n := by
    rw [div_le_iff₀ hn0] at hτ; nlinarith
  have hS1 : (1 : ℝ) ≤ (k : ℝ) + m + 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) + m := by positivity
    linarith
  have hch : ∀ a, (n : ℝ) ^ (s233_sz t k m a) * (1 - τ) / (s233_sz t k m a).factorial ≤
      (n.choose (s233_sz t k m a) : ℝ) := by
    intro a
    have h1 : ((s233_sz t k m a : ℕ) : ℝ) ≤ (k : ℝ) + m + 1 := by exact_mod_cast hle a
    have h0 : (0 : ℝ) ≤ ((s233_sz t k m a : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s233_sz t k m a : ℕ) : ℝ) ^ 2 ≤ ((k : ℝ) + m + 1) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have h3 : s233_sz t k m a ≤ n := by
      have : ((s233_sz t k m a : ℕ) : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    exact s229b_choose_lower h3 hn ((div_le_div_of_nonneg_right h2 hn0.le).trans hτ)
  have hcard := s062_card_cfg_ge (n := n) (s233_sz t k m) hn
  rw [hsr] at hcard
  refine le_trans ?_ hcard
  have hprod : ∏ a, ((n : ℝ) ^ (s233_sz t k m a) * (1 - τ) / (s233_sz t k m a).factorial) =
      (n : ℝ) ^ (k + m + 1) * (1 - τ) ^ 4 / s233_F t k m := by
    unfold s233_F
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1τ : 0 ≤ 1 - τ := by linarith
  calc (n : ℝ) ^ (k + m + 1) * (1 - τ) ^ 5 / s233_F t k m
      = ((n : ℝ) ^ (k + m + 1) * (1 - τ) ^ 4 / s233_F t k m) * (1 - τ) := by ring
    _ = (∏ a, ((n : ℝ) ^ (s233_sz t k m a) * (1 - τ) / (s233_sz t k m a).factorial)) *
          (1 - τ) := by rw [hprod]
    _ ≤ (∏ a, (n.choose (s233_sz t k m a) : ℝ)) * (1 - ((k : ℝ) + m + 1) ^ 2 / n) := by
        refine mul_le_mul ?_ (by linarith) h1τ (Finset.prod_nonneg fun a _ => Nat.cast_nonneg _)
        exact Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => hch a

end count

/-! ## The parameters -/

/-- The standing hypotheses. -/
structure s233_Par (k l m i0 n : ℕ) : Prop where
  hk : 1024 ≤ k
  hbig : 16 * k ^ 4 ≤ 2 ^ k
  hl1 : 2 ^ l ≤ k
  hl2 : k < 2 ^ (l + 1)
  hm : m = k + 3 * l
  hi0 : i0 + 2 * l = k
  hlo : k * 2 ^ k ≤ n
  hhi : n < (k + 1) * 2 ^ (k + 1)

lemma s233_nine_sq (l : ℕ) (hl : 10 ≤ l) : 9 * l ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h1 : 9 * (l + 1) ^ 2 ≤ 2 * (9 * l ^ 2) := by nlinarith
    calc 9 * (l + 1) ^ 2 ≤ 2 * (9 * l ^ 2) := h1
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

section par

variable {k l m i0 n : ℕ} (P : s233_Par k l m i0 n)
include P

lemma s233_Par.l10 : 10 ≤ l := by
  have h1 : 2 ^ 10 < 2 ^ (l + 1) := lt_of_le_of_lt (by norm_num; exact P.hk) P.hl2
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  omega

lemma s233_Par.dk : (3 * l) ^ 2 ≤ k := by
  have := s233_nine_sq l P.l10
  calc (3 * l) ^ 2 = 9 * l ^ 2 := by ring
    _ ≤ 2 ^ l := this
    _ ≤ k := P.hl1

lemma s233_Par.l3k : 3 * l ≤ k := by
  have h := P.dk
  have h10 := P.l10
  nlinarith

lemma s233_Par.m_le : m ≤ 2 * k := by
  have := P.l3k; have := P.hm; omega

lemma s233_Par.K : (1024 : ℝ) ≤ k := by exact_mod_cast P.hk

lemma s233_Par.T : 16 * (k : ℝ) ^ 4 ≤ 2 ^ k := by exact_mod_cast P.hbig

lemma s233_Par.nlo : (k : ℝ) * 2 ^ k ≤ n := by exact_mod_cast P.hlo

lemma s233_Par.nhi : (n : ℝ) ≤ 21 / 10 * k * 2 ^ k := by
  have h : (n : ℝ) ≤ ((k : ℝ) + 1) * 2 ^ (k + 1) := by exact_mod_cast P.hhi.le
  have hK := P.K
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [pow_succ] at h
  nlinarith

/-- `u = n 2^{-k} ≥ k`. -/
lemma s233_Par.ulo : (k : ℝ) ≤ n * (1 / 2 : ℝ) ^ k := by
  have h := P.nlo
  have e : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  calc (k : ℝ) = k * 2 ^ k * (1 / 2 : ℝ) ^ k := by rw [mul_assoc, e, mul_one]
    _ ≤ n * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h hp.le

/-- `u = n 2^{-k} ≤ 2.1 k`. -/
lemma s233_Par.uhi : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 21 / 10 * k := by
  have h := P.nhi
  have e : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  calc (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 21 / 10 * k * 2 ^ k * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h hp.le
    _ = 21 / 10 * k := by rw [mul_assoc, e, mul_one]

/-- `2^{-l} ≤ 2/k`. -/
lemma s233_Par.h : (1 / 2 : ℝ) ^ l ≤ 2 / k := by
  have hK := P.K
  have h1 : (k : ℝ) ≤ 2 * 2 ^ l := by
    have : k ≤ 2 * 2 ^ l := by have := P.hl2; rw [pow_succ] at this; omega
    exact_mod_cast this
  have e : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `2^{-l} ≥ 1/k`. -/
lemma s233_Par.h' : 1 / (k : ℝ) ≤ (1 / 2 : ℝ) ^ l := by
  have hK := P.K
  have h1 : (2 : ℝ) ^ l ≤ k := by exact_mod_cast P.hl1
  have e : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `n 2^{-m} ≤ 17/k²`. -/
lemma s233_Par.nxm : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ 17 / (k : ℝ) ^ 2 := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hu := P.uhi
  have hh := P.h
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
  have h3 : ((1 / 2 : ℝ) ^ l) ^ 3 ≤ (2 / (k : ℝ)) ^ 3 := pow_le_pow_left₀ hp hh 3
  have e : (n : ℝ) * (1 / 2 : ℝ) ^ m = (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 3 := by
    rw [P.hm, pow_add, pow_mul' (1 / 2 : ℝ) 3 l]; ring
  rw [e]
  calc (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 3
      ≤ (21 / 10 * k) * (2 / (k : ℝ)) ^ 3 :=
        mul_le_mul hu h3 (by positivity) (by positivity)
    _ = 84 / 5 / (k : ℝ) ^ 2 := by field_simp; ring
    _ ≤ 17 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

omit P in
/-- `ε^N ≥ 1 - N 2^{-k}`. -/
lemma s233_eps_pow_ge (k N : ℕ) :
    1 - (N : ℝ) * (1 / 2 : ℝ) ^ k ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N := by
  have hb := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ k)) (by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) N
  have e : (1 : ℝ) + -((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ k := by ring
  rw [e] at hb
  linarith

/-- `2^{-k} ≤ 1/(16 k⁴)`. -/
lemma s233_Par.xk : (1 / 2 : ℝ) ^ k ≤ 1 / (16 * (k : ℝ) ^ 4) := by
  have hK := P.K
  have hT := P.T
  have hK4 : (0 : ℝ) < 16 * (k : ℝ) ^ 4 := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hK4 hT

/-- `ε^N ≥ 1/2` for `N ≤ 8k`. -/
lemma s233_Par.eps_half {N : ℕ} (hN : N ≤ 8 * k) : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hx := P.xk
  have hN' : (N : ℝ) ≤ 8 * k := by exact_mod_cast hN
  refine le_trans ?_ (s233_eps_pow_ge k N)
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h1 : (N : ℝ) * (1 / 2 : ℝ) ^ k ≤ 8 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
    mul_le_mul hN' hx hx0 (by positivity)
  have h2 : 8 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 4)]
  linarith

/-! ## The first moment -/

/-- **`π` from below.** -/
lemma s233_pi_lower (t : Bool) :
    (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + 2) * exp (-(n * (1 / 2 : ℝ) ^ k + 1)) ≤
      s233_pi t n k m := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hx := P.xk
  have hu := P.uhi
  unfold s233_pi
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    cases t <;> simp <;> omega
  · obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
    rw [← hxdef] at hx hu ⊢
    have hx0 : 0 < x := by rw [hxdef]; positivity
    have hK4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hx16 : x ≤ 1 / 16 := by
      refine hx.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hxlt : x < 1 := by linarith
    have h1 := s229b_pow_ge_exp hxlt n
    have h2 : (1 - x) ^ n ≤ (1 - x) ^ (n - (k + m + 1)) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
    refine le_trans (exp_le_exp.2 ?_) (h1.trans h2)
    rw [neg_le_neg_iff]
    -- `n x/(1 - x) ≤ n x + 1`
    have h3 : (n : ℝ) * x * x ≤ 1 - x := by
      have : (n : ℝ) * x * x ≤ 21 / 10 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
        mul_le_mul hu hx hx0.le (by positivity)
      have h4 : 21 / 10 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 4)]
      linarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith

/-- **The first moment**: `N π ≥ (6/5)^k/(1296 k⁶)`. -/
theorem s233_first (t : Bool) :
    (6 / 5 : ℝ) ^ k / (1296 * (k : ℝ) ^ 6) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) * s233_pi t n k m := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.hm; omega
  have hmk := P.m_le
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnlo := P.nlo
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hK4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- the number of configurations
  have hτ : ((k : ℝ) + m + 1) ^ 2 / n ≤ 1 / k := by
    rw [div_le_div_iff₀ hn0 hK0]
    have h1 : ((k : ℝ) + m + 1) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * (k : ℝ) ^ 2 * k ≤ k * 2 ^ k := by nlinarith
    nlinarith
  have hτ1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hK0]; linarith
  have hN := s233_card_lower (t := t) hk1 hm1 hn1 hτ hτ1
  have hF := s233_F_le (t := t) (k := k) (m := m)
  have hF0 := s233_F_pos (t := t) (k := k) (m := m)
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h15 : (1 / 2 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ 5 := by
    have hb := one_add_mul_le_pow (a := -(1 / (k : ℝ))) (by linarith) 5
    have : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hK
    have e : (1 : ℝ) + -(1 / (k : ℝ)) = 1 - 1 / k := by ring
    rw [e] at hb
    push_cast at hb
    linarith
  have hN' : (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) := by
    refine le_trans ?_ hN
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h15 (by positivity)) hF0 hF
  have hπ := s233_pi_lower P t
  -- the core estimate
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = n * (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  have hu1 : (k : ℝ) ≤ u := by rw [hu]; exact P.ulo
  have hu2 : u ≤ 21 / 10 * k := by rw [hu]; exact P.uhi
  have hcore := s233_first_core (u := u) (k := k) (d := 3 * l) hk1 P.dk hu1 hu2
  have hmeq : k + 3 * l = m := P.hm.symm
  have hmr : (k : ℝ) + ((3 * l : ℕ) : ℝ) = m := by exact_mod_cast hmeq
  rw [hmr, hmeq] at hcore
  rw [← hu] at hπ
  -- combine
  have hprod := mul_le_mul hN' hπ (by positivity) (Nat.cast_nonneg _)
  refine le_trans ?_ hprod
  have e1 : (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) *
      ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + 2) * exp (-(u + 1))) =
      1 / 8 * exp (-1) * n *
        (u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) := by
    have e2 : (n : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ ((k + m) * k) = n * u ^ (k + m) := by
      rw [hu, mul_pow, pow_succ, ← pow_mul, mul_comm k (k + m)]; ring
    have e3 : (1 / 2 : ℝ) ^ (2 * m) = (1 / 4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have e4 : exp (-(u + 1)) = exp (-u) * exp (-1) := by rw [← exp_add]; congr 1; ring
    rw [pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m), pow_add (1 / 2 : ℝ) ((k + m) * k), e3, e4]
    calc (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) *
          ((1 / 2 : ℝ) ^ ((k + m) * k) * (1 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ 2 *
            (exp (-u) * exp (-1)))
        = 1 / 8 * exp (-1) * ((n : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ ((k + m) * k)) *
            ((1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) := by ring
      _ = _ := by rw [e2]; ring
  rw [e1]
  have hstep : 1 / 8 * exp (-1) * (k * 2 ^ k) *
      ((6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (3 * l) /
        (exp 1 ^ 3 * (√(k : ℝ) * √(m : ℝ)))) ≤
      1 / 8 * exp (-1) * n *
        (u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnlo (by positivity)) hcore (by positivity)
      (by positivity)
  refine le_trans ?_ hstep
  -- simplify the left-hand side
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hK0
  have hsqm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith)
  have hsq : √(k : ℝ) * √(m : ℝ) ≤ 2 * k := by
    have h1 : √(k : ℝ) ≤ √(2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(m : ℝ) ≤ √(2 * (k : ℝ)) := Real.sqrt_le_sqrt hmk'
    have h3 : √(2 * (k : ℝ)) * √(2 * (k : ℝ)) = 2 * k := Real.mul_self_sqrt (by positivity)
    calc √(k : ℝ) * √(m : ℝ) ≤ √(2 * (k : ℝ)) * √(2 * (k : ℝ)) :=
          mul_le_mul h1 h2 hsqm.le (Real.sqrt_nonneg _)
      _ = 2 * k := h3
  have h4d : (1 / (k : ℝ)) ^ 6 ≤ (1 / 4 : ℝ) ^ (3 * l) := by
    have e : (1 / 4 : ℝ) ^ (3 * l) = ((1 / 2 : ℝ) ^ l) ^ 6 := by
      rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul]
      congr 1; ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) P.h' 6
  have he3 : exp 1 ^ 3 * exp 1 ≤ 81 := by
    have := Real.exp_one_lt_d9
    have h0 : 0 < exp 1 := exp_pos 1
    have h3 : exp 1 ≤ 3 := by linarith
    calc exp 1 ^ 3 * exp 1 = exp 1 ^ 4 := by ring
      _ ≤ 3 ^ 4 := pow_le_pow_left₀ h0.le h3 4
      _ = 81 := by norm_num
  have e2k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have elhs : 1 / 8 * exp (-1) * (k * 2 ^ k) *
      ((6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (3 * l) /
        (exp 1 ^ 3 * (√(k : ℝ) * √(m : ℝ)))) =
      (6 / 5 : ℝ) ^ k * (k * (1 / 4 : ℝ) ^ (3 * l)) /
        (8 * (exp 1 ^ 3 * exp 1) * (√(k : ℝ) * √(m : ℝ))) := by
    have h0 : exp 1 ≠ 0 := (exp_pos 1).ne'
    have e5 : ((k : ℝ) * 2 ^ k) * ((6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (3 * l)) =
        (6 / 5 : ℝ) ^ k * (k * (1 / 4 : ℝ) ^ (3 * l)) := by
      linear_combination (6 / 5 : ℝ) ^ k * (k : ℝ) * (1 / 4 : ℝ) ^ (3 * l) * e2k
    calc 1 / 8 * exp (-1) * (k * 2 ^ k) *
          ((6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (3 * l) /
            (exp 1 ^ 3 * (√(k : ℝ) * √(m : ℝ))))
        = 1 / 8 * exp (-1) * (((k : ℝ) * 2 ^ k) *
            ((6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ (3 * l))) /
            (exp 1 ^ 3 * (√(k : ℝ) * √(m : ℝ))) := by ring
      _ = 1 / 8 * exp (-1) * ((6 / 5 : ℝ) ^ k * (k * (1 / 4 : ℝ) ^ (3 * l))) /
            (exp 1 ^ 3 * (√(k : ℝ) * √(m : ℝ))) := by rw [e5]
      _ = _ := by rw [exp_neg]; field_simp
  rw [elhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq0 : (0 : ℝ) ≤ (6 / 5 : ℝ) ^ k := by positivity
  have hA : 8 * (exp 1 ^ 3 * exp 1) * (√(k : ℝ) * √(m : ℝ)) ≤ 1296 * (k : ℝ) := by
    calc 8 * (exp 1 ^ 3 * exp 1) * (√(k : ℝ) * √(m : ℝ)) ≤ 8 * 81 * (2 * k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he3 (by norm_num)) hsq (by positivity)
            (by norm_num)
      _ = 1296 * (k : ℝ) := by ring
  have hB : (k : ℝ) ≤ (k * (1 / 4 : ℝ) ^ (3 * l)) * (k : ℝ) ^ 6 := by
    have e : (k : ℝ) = (k * (1 / (k : ℝ)) ^ 6) * (k : ℝ) ^ 6 := by field_simp
    calc (k : ℝ) = (k * (1 / (k : ℝ)) ^ 6) * (k : ℝ) ^ 6 := e
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4d hK0.le) (by positivity)
  calc (6 / 5 : ℝ) ^ k * (8 * (exp 1 ^ 3 * exp 1) * (√(k : ℝ) * √(m : ℝ)))
      ≤ (6 / 5 : ℝ) ^ k * (1296 * (k : ℝ)) := mul_le_mul_of_nonneg_left hA hq0
    _ = (6 / 5 : ℝ) ^ k * 1296 * k := by ring
    _ ≤ (6 / 5 : ℝ) ^ k * 1296 * ((k * (1 / 4 : ℝ) ^ (3 * l)) * (k : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-! ## The terms of the second moment -/

/-- **The factor of `E[Z]`** is at least `1 - 3/k`. -/
theorem s233_cZ :
    1 - 3 / (k : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m + 1)) *
      (1 - (k * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1))) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hnx := P.nxm
  have hxk := P.xk
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hkn : (k : ℝ) ≤ n := le_trans (by nlinarith) P.nlo
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
  rw [← hxdef] at hnx ⊢
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hx1 : x ≤ 1 := by rw [hxdef]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 1024 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) hK
  have h17 : 17 / (k : ℝ) ^ 2 ≤ y := by
    rw [hy, div_le_div_iff₀ (by positivity) hK0]; nlinarith
  have hnx' : (n : ℝ) * x ≤ y := hnx.trans h17
  -- the first factor
  have hb := one_add_mul_le_pow (a := -x) (by linarith) (n - (k + m + 1))
  have hN : ((n - (k + m + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have h1 : 1 - y ≤ (1 - x) ^ (n - (k + m + 1)) := by
    have : ((n - (k + m + 1) : ℕ) : ℝ) * x ≤ n * x := mul_le_mul_of_nonneg_right hN hx0
    have e : (1 : ℝ) + -x = 1 - x := by ring
    rw [e] at hb; linarith
  -- the second factor
  have hkx : (k : ℝ) * x ≤ y := (mul_le_mul_of_nonneg_right hkn hx0).trans hnx'
  have h4 : 2 * (1 / 2 : ℝ) ^ (k - 1) ≤ y := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : 2 * (1 / 2 : ℝ) ^ (j + 1 - 1) = 4 * (1 / 2 : ℝ) ^ (j + 1) := by
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [e, hy]
    calc 4 * (1 / 2 : ℝ) ^ (j + 1) ≤ 4 * (1 / (16 * ((j + 1 : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hxk (by norm_num)
      _ ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hK0]
          nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))
            (by norm_num : 1 ≤ 4)]
  have h2 : 1 - 2 * y ≤ 1 - (k * x + 2 * (1 / 2 : ℝ) ^ (k - 1)) := by linarith
  have e3 : 3 / (k : ℝ) = 3 * y := by rw [hy]; ring
  rw [e3]
  calc 1 - 3 * y ≤ (1 - y) * (1 - 2 * y) := by nlinarith
    _ ≤ _ := mul_le_mul h1 h2 (by linarith) (by positivity)

/-- **The pairs with the same `D`**: at most `102/k`. -/
theorem s233_a_le :
    ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) ≤ 102 / (k : ℝ) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hnx := P.nxm
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
  have hε := P.eps_half (N := 1) (by have := P.hk; omega)
  rw [pow_one] at hε
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hM : ((n * (k + m) : ℕ) : ℝ) ≤ n * (3 * k) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) hn0
  calc ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k))
      ≤ (n * (3 * k)) * (2 * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul hM h1 (div_nonneg hx0 (by linarith)) (by positivity)
    _ = 6 * k * (n * (1 / 2 : ℝ) ^ m) := by ring
    _ ≤ 6 * k * (17 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hnx (by positivity)
    _ = 102 / (k : ℝ) := by field_simp; ring

lemma s233_SA_nonneg : 0 ≤ s233_SA n k m i0 := by
  unfold s233_SA
  refine Finset.sum_nonneg fun i _ => ?_
  have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (P.eps_half (N := k) (by omega))
  positivity

/-- **The pairs with `i₀ < |D ∩ D'| < k`**: at most `114 k⁷`. -/
theorem s233_b_le :
    ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 ≤ 114 * (k : ℝ) ^ 7 := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnhi := P.nhi
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA : (n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1) ≤ 9 * k * 2 ^ k := by
    rw [pow_succ]; nlinarith
  have hε := P.eps_half (N := k) (by omega)
  have hl1' : (2 : ℝ) ^ l ≤ k := by exact_mod_cast P.hl1
  have hterm : ∀ i ∈ Finset.Ioo i0 k,
      (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1)) ^ (k - i) /
          (k - i).factorial)) ≤ 2 * (9 * (k : ℝ) ^ 4 / 2 ^ k) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
    refine s233_SA_term hk1 hi2 (by positivity) hA hε ?_ (by linarith)
    have hki : k ≤ i + 2 * l := by have := P.hi0; omega
    calc (2 : ℝ) ^ k ≤ 2 ^ (i + 2 * l) := pow_le_pow_right₀ (by norm_num) hki
      _ = 2 ^ i * ((2 : ℝ) ^ l) ^ 2 := by rw [pow_add, pow_mul' (2 : ℝ) 2 l]
      _ ≤ 2 ^ i * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl1' 2) (by positivity)
  have hsum : s233_SA n k m i0 ≤ k * (2 * (9 * (k : ℝ) ^ 4 / 2 ^ k)) := by
    unfold s233_SA
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Ioo]
    exact_mod_cast (by omega : k - i0 - 1 ≤ k)
  have hM : ((n * (k + m) : ℕ) : ℝ) ≤ 21 / 10 * k * 2 ^ k * (3 * k) := by
    push_cast
    exact mul_le_mul hnhi (by linarith) (by positivity) (by positivity)
  calc ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0
      ≤ (21 / 10 * k * 2 ^ k * (3 * k)) * (k * (2 * (9 * (k : ℝ) ^ 4 / 2 ^ k))) :=
        mul_le_mul hM hsum (s233_SA_nonneg P) (by positivity)
    _ = 567 / 5 * (k : ℝ) ^ 7 := by field_simp; ring
    _ ≤ 114 * (k : ℝ) ^ 7 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **The far pairs**: `K_F ≤ N e^{2112/k}/(1 - 1/k)⁶`. -/
theorem s233_KF_le (t : Bool) :
    s233_KF t n k m i0 ≤ ((s062Cfg n (s233_sz t k m)).card : ℝ) *
      (exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.hm; omega
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmk := P.m_le
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnlo := P.nlo
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hh := P.h
  have hh0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
  have hh2 : ((1 / 2 : ℝ) ^ l) ^ 2 ≤ 4 / (k : ℝ) ^ 2 := by
    calc ((1 / 2 : ℝ) ^ l) ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ hh0 hh 2
      _ = 4 / (k : ℝ) ^ 2 := by rw [div_pow]; norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 1024 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) hK
  have hK4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `ε`
  have hε1 := P.eps_half (N := 1) (by omega)
  rw [pow_one] at hε1
  have hε2 : 1 - y ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m + 1)) := by
    refine le_trans ?_ (s233_eps_pow_ge k (2 * (k + m + 1)))
    have hN : ((2 * (k + m + 1) : ℕ) : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : _ ≤ 8 * k)
    have h1 : ((2 * (k + m + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 8 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
      mul_le_mul hN P.xk (by positivity) (by positivity)
    have h2 : 8 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ y := by
      rw [hy, mul_one_div, div_le_div_iff₀ (by positivity) hK0]
      nlinarith
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← hεdef] at hε1 hε2
  -- `B^n ≤ e^{64/k}`
  have hB : (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n ≤ exp (64 * y) := by
    have hz : (n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ≤ 64 * y := by
      have e1 : 2 * k - i0 = k + 2 * l := by have := P.hi0; omega
      have e2 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * k - i0) =
          (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 2 := by
        rw [e1, pow_add, pow_mul' (1 / 2 : ℝ) 2 l]; ring
      have e3 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * k - i0) ≤ 16 * y := by
        rw [e2]
        calc (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 2
            ≤ (21 / 10 * k) * (4 / (k : ℝ) ^ 2) :=
              mul_le_mul P.uhi hh2 (by positivity) (by positivity)
          _ = 42 / 5 * (1 / (k : ℝ)) := by field_simp; ring
          _ ≤ 16 * y := by rw [hy]; nlinarith
      have hε2' : (1 : ℝ) / 4 ≤ ε ^ 2 := by nlinarith
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    calc (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n
        ≤ exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have := add_one_le_exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)
          linarith
      _ = exp ((n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)) := (exp_natCast_mul _ _).symm
      _ ≤ exp (64 * y) := exp_le_exp.2 hz
  -- the number of configurations
  have hSk : (k : ℝ) + m + 1 ≤ 4 * k := by linarith
  have hS0 : (0 : ℝ) < (k : ℝ) + m + 1 := by linarith
  have hτ : ((k : ℝ) + m + 1) ^ 2 / n ≤ y := by
    rw [hy, div_le_div_iff₀ hn0 hK0]
    have h1 : ((k : ℝ) + m + 1) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * (k : ℝ) ^ 2 * k ≤ k * 2 ^ k := by nlinarith
    nlinarith
  have hN := s233_card_lower (t := t) hk1 hm1 hn1 hτ (by linarith)
  have hF0 := s233_F_pos (t := t) (k := k) (m := m)
  obtain ⟨Nc, hNc⟩ : ∃ Nc : ℝ, Nc = ((s062Cfg n (s233_sz t k m)).card : ℝ) := ⟨_, rfl⟩
  rw [← hNc] at hN ⊢
  have hNc0 : 0 ≤ Nc := by rw [hNc]; exact Nat.cast_nonneg _
  have h1y : 0 < 1 - y := by linarith
  have hnF : (n : ℝ) ^ (k + m + 1) / s233_F t k m ≤ Nc / (1 - y) ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ (k + m + 1) / s233_F t k m * (1 - y) ^ 5
        = (n : ℝ) ^ (k + m + 1) * (1 - y) ^ 5 / s233_F t k m := by ring
      _ ≤ Nc := hN
  -- the polynomial `P`
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (2 : ℝ) ^ (i0 + 5) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzle : z ≤ 128 * 2 ^ k / (k : ℝ) ^ 2 := by
    have e1 : (2 : ℝ) ^ i0 = 2 ^ k * ((1 / 2 : ℝ) ^ l) ^ 2 := by
      have : (2 : ℝ) ^ k = 2 ^ i0 * ((2 : ℝ) ^ l) ^ 2 := by
        rw [← P.hi0, pow_add, pow_mul' (2 : ℝ) 2 l]
      have e : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
      rw [this]
      linear_combination (-(2 : ℝ) ^ i0 * ((2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l + 1)) * e
    rw [hz, pow_add, e1]
    calc (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ l) ^ 2 * 2 ^ 5
        ≤ (2 : ℝ) ^ k * (4 / (k : ℝ) ^ 2) * 2 ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 h2k.le) (by norm_num)
      _ = 128 * 2 ^ k / (k : ℝ) ^ 2 := by ring
  have hy2 : ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z / n) ≤ 2048 * y := by
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    have h1 : ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z) ≤
        16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) := by
      have : ((k : ℝ) + m + 1) * ((k : ℝ) + m + 1) ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
      calc ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z)
          = (((k : ℝ) + m + 1) * ((k : ℝ) + m + 1)) * z := by ring
        _ ≤ 16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) :=
            mul_le_mul this hzle hz0.le (by positivity)
    have h2 : 16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) = 2048 * 2 ^ k := by
      field_simp; ring
    have h3 : 2048 * (2 : ℝ) ^ k = 2048 * y * (k * 2 ^ k) := by rw [hy]; field_simp
    calc ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z) ≤ 2048 * 2 ^ k := h1.trans_eq h2
      _ = 2048 * y * (k * 2 ^ k) := h3
      _ ≤ 2048 * y * n := mul_le_mul_of_nonneg_left hnlo (by positivity)
  have hP : s062P n (s233_sz t k m) z ≤ exp (2048 * y) * (Nc / (1 - y) ^ 5) := by
    rw [s233_P_eq hk1 hm1]
    have hpow : ((n : ℝ) + ((k : ℝ) + m + 1) * z) ^ (k + m + 1) ≤
        (n : ℝ) ^ (k + m + 1) * exp (2048 * y) := by
      have e : (n : ℝ) + ((k : ℝ) + m + 1) * z = n * (1 + ((k : ℝ) + m + 1) * z / n) := by
        field_simp
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + ((k : ℝ) + m + 1) * z / n) ^ (k + m + 1)
          ≤ exp (((k : ℝ) + m + 1) * z / n) ^ (k + m + 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := add_one_le_exp (((k : ℝ) + m + 1) * z / n)
            linarith
        _ = exp (((k + m + 1 : ℕ) : ℝ) * (((k : ℝ) + m + 1) * z / n)) :=
            (exp_natCast_mul _ _).symm
        _ ≤ exp (2048 * y) := by
            refine exp_le_exp.2 ?_
            have : ((k + m + 1 : ℕ) : ℝ) = (k : ℝ) + m + 1 := by push_cast; ring
            rw [this]; exact hy2
    calc ((n : ℝ) + ((k : ℝ) + m + 1) * z) ^ (k + m + 1) / s233_F t k m
        ≤ (n : ℝ) ^ (k + m + 1) * exp (2048 * y) / s233_F t k m :=
          div_le_div_of_nonneg_right hpow hF0.le
      _ = exp (2048 * y) * ((n : ℝ) ^ (k + m + 1) / s233_F t k m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnF (exp_pos _).le
  have hP0 : 0 ≤ s062P n (s233_sz t k m) z := s062P_nonneg _ hz0.le
  have e2112 : (2112 : ℝ) / k = 64 * y + 2048 * y := by rw [hy]; ring
  unfold s233_KF
  rw [← hεdef, ← hz, ← hy, e2112, exp_add]
  calc (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n / ε ^ (2 * (k + m + 1)) *
        s062P n (s233_sz t k m) z
      ≤ exp (64 * y) / (1 - y) * (exp (2048 * y) * (Nc / (1 - y) ^ 5)) := by
        refine mul_le_mul ?_ hP hP0 (by positivity)
        exact div_le_div₀ (exp_pos _).le hB h1y hε2
    _ = _ := by field_simp

/-! ## The conclusion at a fixed size -/

end par

/-- The lower bound for `P(Z ≠ 0)`. -/
noncomputable def s233_g (k : ℕ) : ℝ :=
  (1 - 3 / (k : ℝ)) ^ 2 /
    ((1 + 102 / (k : ℝ) + 114 * (k : ℝ) ^ 7) / ((6 / 5 : ℝ) ^ k / (1296 * (k : ℝ) ^ 6)) +
      exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6)

/-- **The lower bound for `P(Z ≠ 0)`** in the window. -/
theorem s233_Z_ge {k l m i0 n : ℕ} (P : s233_Par k l m i0 n) (t : Bool) :
    s233_g k ≤ pr (1 / 2) (fun x => s233_Z t n k m x ≠ 0) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.hm; omega
  have hnn : 2 * k + m + 1 ≤ n := by
    have h1 := P.hlo
    have h2 : 16 ≤ 2 ^ k := by
      have := P.hbig
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    have h3 : k * 16 ≤ k * 2 ^ k := Nat.mul_le_mul_left k h2
    have h4 := P.m_le
    omega
  have hfirst := s233_first P t
  have hc := s233_cZ P
  have ha := s233_a_le P
  have hb := s233_b_le P
  have hKF := s233_KF_le P t
  have hSA0 := s233_SA_nonneg P
  have hsec := s233_second (t := t) (n := n) hk1 hm1 hnn i0
  have hpz := s233_pz (n := n) t k m
  have hEZ := s233_ex_Z_ge (n := n) (t := t) hk1 hm1
  rw [mul_assoc (s233_pi t n k m)] at hEZ
  have hπ0 := s233_pi_nonneg (t := t) (n := n) (m := m) hk1
  have hε := s229b_eps_pos hk1
  have ha0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := by
    positivity
  have hb0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 :=
    mul_nonneg (Nat.cast_nonneg _) hSA0
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s233_sz t k m)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s233_pi t n k m := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m + 1)) *
      (1 - (k * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1))) := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : ℝ, Pp = pr (1 / 2) (fun x => s233_Z t n k m x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s233_Y t n k m x ^ 2) := ⟨_, rfl⟩
  obtain ⟨EZ, hEZdef⟩ : ∃ EZ : ℝ, EZ = ex (1 / 2) (s233_Z t n k m) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ((n * (k + m) : ℕ) : ℝ) *
      ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s233_KF t n k m i0 := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (6 / 5 : ℝ) ^ k / (1296 * (k : ℝ) ^ 6) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hGdef]
    have : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hK
      linarith
    positivity
  have hL0 : 0 < L := by rw [hLdef]; positivity
  have hc0 : (0 : ℝ) ≤ 1 - 3 / (k : ℝ) := by
    have : 3 / (k : ℝ) ≤ 3 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK
    linarith
  unfold s233_g
  rw [← hNdef, ← hπdef] at hfirst hEZ hsec
  rw [← hcdef] at hc hEZ
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hEZdef] at hpz hEZ
  rw [← hadef] at ha ha0 hsec
  rw [← hbdef] at hb hb0 hsec
  rw [← hKFdef] at hKF hsec
  rw [← hNdef, ← hGdef] at hKF
  rw [← hLdef] at hfirst ⊢
  rw [← hGdef]
  rw [← hπdef] at hπ0
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ Pp := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  clear hNdef hπdef hcdef hPdef hS2def hEZdef hadef hbdef hKFdef hGdef hLdef
  have hcc : 0 ≤ c := hc0.trans hc
  have hS : S2 ≤ N * pp * (1 + a + b) + (N * pp) ^ 2 * G := by
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (N * G) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + a + b) + pp ^ 2 * KF) := hsec
      _ ≤ N * (pp * (1 + a + b) + pp ^ 2 * (N * G)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * c) ^ 2 ≤ (N * pp * (1 + a + b) + (N * pp) ^ 2 * G) * Pp := by
    have h0 : 0 ≤ N * (pp * c) := by positivity
    calc (N * pp * c) ^ 2 = (N * (pp * c)) ^ 2 := by ring
      _ ≤ EZ ^ 2 := pow_le_pow_left₀ h0 hEZ 2
      _ ≤ S2 * Pp := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  exact s233_final hL0 hfirst hc0 hc (by linarith) (by linarith) hG0 hmain

/-- `s233_g k → 1`. -/
theorem s233_g_tendsto : Filter.Tendsto s233_g Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k : ℝ)) Filter.atTop (nhds 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have hnum : Filter.Tendsto (fun k : ℕ => (1 - 3 / (k : ℝ)) ^ 2) Filter.atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hc 3)).pow 2
    simpa using this
  have hD2 : Filter.Tendsto (fun k : ℕ => exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6)
      Filter.atTop (nhds 1) := by
    have e1 : Filter.Tendsto (fun k : ℕ => exp (2112 / (k : ℝ))) Filter.atTop (nhds 1) := by
      have := (Real.continuous_exp.tendsto 0).comp (hc 2112)
      rw [Real.exp_zero] at this
      exact this
    have e2 : Filter.Tendsto (fun k : ℕ => (1 - 1 / (k : ℝ)) ^ 6) Filter.atTop (nhds 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 6
      simpa using this
    have := e1.div e2 (by norm_num)
    rw [div_one] at this
    exact this
  have hD1 : Filter.Tendsto (fun k : ℕ => (1 + 102 / (k : ℝ) + 114 * (k : ℝ) ^ 7) /
      ((6 / 5 : ℝ) ^ k / (1296 * (k : ℝ) ^ 6))) Filter.atTop (nhds 0) := by
    have hq : (1 : ℝ) < 6 / 5 := by norm_num
    have t6 := (tendsto_pow_const_div_const_pow_of_one_lt 6 hq).const_mul 1296
    have t5 := (tendsto_pow_const_div_const_pow_of_one_lt 5 hq).const_mul 132192
    have t13 := (tendsto_pow_const_div_const_pow_of_one_lt 13 hq).const_mul 147744
    have hsum := (t6.add t5).add t13
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hq0 : (0 : ℝ) < (6 / 5 : ℝ) ^ k := by positivity
    field_simp
    ring
  have hden := hD1.add hD2
  rw [zero_add] at hden
  have := hnum.div hden (by norm_num)
  rw [div_one] at this
  exact this

end Modal.S233
