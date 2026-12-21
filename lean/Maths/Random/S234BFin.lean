import Maths.Random.S234BMoment
import Maths.Random.S234Fin

/-!
# S234, part 18: the good configurations for `ψ₂` exist with probability near `1`

Under the standing hypotheses `s234_Par` (`m = ⌈9k/8⌉`, `n = ⌈2.4 k 2^k⌉`), with the deviation
`h = ⌊k/128⌋` of the class sizes, the margin `q = ⌊k/128⌋`, `s = k/1280` for the classes of `K`
and classes of `E`, `K` of at least `⌊k/4⌋` points:

* `s234b_mu`: the mean size `|R| t` of a class of `K` is within `1/2` of `0.6 k` (the book's
  `u/4`, `u = 2.4 k`);
* `s234b_e3gen`: the error terms of the bulk, for every size `b ≥ k 2^k` of the bulk;
* `s234b_W_ge`: `P(W ≠ 0) ≥ s234b_gb k`, and `s234b_gb_tendsto`: `s234b_gb k → 1`.
-/

namespace Modal.S234

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S233

/-- The bound for the error terms of the bulk and of the arrows into the classes. -/
noncomputable def s234b_e (k : ℕ) : ℝ :=
  36 / (k : ℝ) ^ 2 + 8192 * (5 / (k : ℝ) ^ 2 + exp (-(k : ℝ)))

/-- The bound for all error terms. -/
noncomputable def s234b_d (k : ℕ) : ℝ :=
  393216 / (k : ℝ) + 6 * (k : ℝ) * (3 / 4 : ℝ) ^ k + 6553600 / (k : ℝ) + s234b_e k

/-- The lower bound for `P(W ≠ 0)`, for a bound `d` of the error terms. -/
noncomputable def s234_gbd (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - d k) ^ 2 /
    ((1 + 102 / (k : ℝ) + 135 * (k : ℝ) ^ 7) / ((7 / 4 : ℝ) ^ k / 11664) +
      exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6)

/-- The lower bound for `P(W ≠ 0)` for `ψ₂`. -/
noncomputable def s234b_gb (k : ℕ) : ℝ := s234_gbd s234b_d k

section par

variable {k l m i0 n : ℕ} (P : s234_Par k l m i0 n)
include P

lemma s234_Par.q30 : 30 ≤ k / 128 := by
  have h1 : 2 ^ 30 ≤ 2 ^ (k / 128) := by
    calc 2 ^ 30 = 1024 ^ 3 := by norm_num
      _ ≤ k ^ 3 := Nat.pow_le_pow_left P.hk 3
      _ ≤ 2 ^ (k / 128) := P.hq3
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

/-- `2^{-⌊k/128⌋} ≤ 1/k³`. -/
lemma s234_Par.q3 : (1 / 2 : ℝ) ^ (k / 128) ≤ 1 / (k : ℝ) ^ 3 := by
  have hK := P.K
  have hq3 : (k : ℝ) ^ 3 ≤ 2 ^ (k / 128) := by exact_mod_cast P.hq3
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hq3

/-- **The error terms of the bulk**, for a bulk of `b ≥ k 2^k` points. -/
lemma s234b_e3gen {g : ℝ} {b c : ℕ} (hg2 : 1 / 2 ≤ g) (hg1 : g ≤ 1)
    (hb : (k : ℝ) * 2 ^ k ≤ b) (hbn : (b : ℝ) ≤ n) (hc : c ≤ 16) :
    (b : ℝ) * ((1 / 2 : ℝ) ^ (k + k / 128) * g ^ (b - 1)) +
      n * (g - (1 / 2 : ℝ) ^ (k - k / 128 + c)) ^ b ≤
      g ^ b * (5 / (k : ℝ) ^ 2 + exp (-(k : ℝ))) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = k / 128 := ⟨_, rfl⟩
  have hq' := P.q3
  have hq3 : (k : ℝ) ^ 3 ≤ 2 ^ q := by rw [hq]; exact_mod_cast P.hq3
  rw [← hq] at hq' ⊢
  have hqk : q ≤ k := by rw [hq]; exact Nat.div_le_self k 128
  have hb1 : 1 ≤ b := by
    have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ b := le_trans (by nlinarith) hb
    exact_mod_cast this
  have hgT : 0 ≤ g ^ b := by positivity
  -- part 1
  have hp1 : (b : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (b - 1)) ≤ g ^ b * (5 / (k : ℝ) ^ 2) := by
    have e1 : g ^ b = g ^ (b - 1) * g := by rw [← pow_succ]; congr 1; omega
    have h1 : g ^ (b - 1) ≤ 2 * g ^ b := by
      have : 0 ≤ g ^ (b - 1) := by positivity
      rw [e1]; nlinarith
    have h2 : (b : ℝ) * (1 / 2 : ℝ) ^ (k + q) ≤ 5 / 2 / (k : ℝ) ^ 2 := by
      rw [pow_add, ← mul_assoc]
      calc (b : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ q
          ≤ (5 / 2 * k) * (1 / (k : ℝ) ^ 3) := by
            refine mul_le_mul ?_ hq' (by positivity) (by positivity)
            exact le_trans (mul_le_mul_of_nonneg_right hbn (by positivity)) P.uhi
        _ = 5 / 2 / (k : ℝ) ^ 2 := by field_simp
    calc (b : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (b - 1))
        = ((b : ℝ) * (1 / 2 : ℝ) ^ (k + q)) * g ^ (b - 1) := by ring
      _ ≤ (5 / 2 / (k : ℝ) ^ 2) * (2 * g ^ b) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = g ^ b * (5 / (k : ℝ) ^ 2) := by ring
  -- part 2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 / 2 : ℝ) ^ (k - q + c) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := by rw [ha]; positivity
  have hq30 := P.q30
  have ha1 : a ≤ 1 / 2 := by
    rw [ha]
    calc (1 / 2 : ℝ) ^ (k - q + c) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have haT : 3 * (k : ℝ) ≤ a * b := by
    have e : a * (2 : ℝ) ^ (k - q + c) = 1 := by
      rw [ha, ← mul_pow]; norm_num
    have h1 : (2 : ℝ) ^ (k - q + c) * (3 * k) ≤ b := by
      have e2 : (2 : ℝ) ^ k = 2 ^ (k - q) * 2 ^ q := by rw [← pow_add]; congr 1; omega
      have h3 : (3 : ℝ) * 65536 ≤ 2 ^ q := by
        have : (1024 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hK 3
        norm_num at this
        linarith
      have h4 : (0 : ℝ) < (2 : ℝ) ^ (k - q) := by positivity
      have h5 : (2 : ℝ) ^ c ≤ 65536 := by
        calc (2 : ℝ) ^ c ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hc
          _ = 65536 := by norm_num
      calc (2 : ℝ) ^ (k - q + c) * (3 * k) = k * (2 ^ (k - q) * (3 * 2 ^ c)) := by
            rw [pow_add]; ring
        _ ≤ k * (2 ^ (k - q) * (3 * 65536)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h4.le) hK0.le
            linarith
        _ ≤ k * (2 ^ (k - q) * 2 ^ q) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4.le) hK0.le
        _ = k * 2 ^ k := by rw [e2]
        _ ≤ b := hb
    calc 3 * (k : ℝ) = a * ((2 : ℝ) ^ (k - q + c) * (3 * k)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ a * b := mul_le_mul_of_nonneg_left h1 ha0.le
  have hp2 : (n : ℝ) * (g - a) ^ b ≤ g ^ b * exp (-(k : ℝ)) := by
    have hga0 : 0 ≤ g - a := by linarith
    have h1 : (g - a) ^ b ≤ g ^ b * exp (-(a * b)) := by
      have h2 : g - a ≤ g * exp (-a) := by
        have := add_one_le_exp (-a)
        nlinarith
      calc (g - a) ^ b ≤ (g * exp (-a)) ^ b := pow_le_pow_left₀ hga0 h2 b
        _ = g ^ b * exp (-(a * b)) := by
            rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
    have hn : (n : ℝ) ≤ exp (2 * (k : ℝ)) := by
      have he2 : (2 : ℝ) ^ k ≤ exp (k : ℝ) := by
        rw [s229b_exp_nat]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k
      have h5 : 5 / 2 * (k : ℝ) ≤ 2 ^ k := by
        have : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
          calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      calc (n : ℝ) ≤ 5 / 2 * k * 2 ^ k := P.nhi
        _ ≤ 2 ^ k * 2 ^ k := mul_le_mul_of_nonneg_right h5 h2k.le
        _ ≤ exp (k : ℝ) * exp (k : ℝ) := mul_le_mul he2 he2 h2k.le (exp_pos _).le
        _ = exp (2 * (k : ℝ)) := by rw [← exp_add]; congr 1; ring
    calc (n : ℝ) * (g - a) ^ b ≤ exp (2 * (k : ℝ)) * (g ^ b * exp (-(a * b))) :=
          mul_le_mul hn h1 (pow_nonneg hga0 _) (exp_pos _).le
      _ = g ^ b * exp (2 * (k : ℝ) - a * b) := by
          rw [sub_eq_add_neg, exp_add]; ring
      _ ≤ g ^ b * exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hgT
  calc (b : ℝ) * ((1 / 2 : ℝ) ^ (k + q) * g ^ (b - 1)) + n * (g - a) ^ b
      ≤ g ^ b * (5 / (k : ℝ) ^ 2) + g ^ b * exp (-(k : ℝ)) := add_le_add hp1 hp2
    _ = g ^ b * (5 / (k : ℝ) ^ 2 + exp (-(k : ℝ))) := by ring

/-- `|R| = n - (k + m + 1)` as a real number, and `k 2^k + 8k ≤ |R|`. -/
lemma s234b_T :
    ((n - (k + m + 1) : ℕ) : ℝ) = n - ((k : ℝ) + m + 1) ∧
      (k : ℝ) * 2 ^ k + 8 * k ≤ ((n - (k + m + 1) : ℕ) : ℝ) := by
  have hK := P.K
  have hT := P.T
  have hnlo := P.nlo'
  have h2k16 : (16 : ℝ) ≤ 2 ^ k := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have h1 : (k : ℝ) + m + 1 ≤ 4 * k := by
    have : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
    linarith
  have hle : k + m + 1 ≤ n := by
    have h2 : (4 : ℝ) * k ≤ n := by nlinarith
    have : ((k + m + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have e : ((n - (k + m + 1) : ℕ) : ℝ) = n - ((k : ℝ) + m + 1) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  refine ⟨e, ?_⟩
  rw [e]; nlinarith

/-- **The mean size of a class of `K`** is within `1/2` of `0.6 k`. -/
lemma s234b_mu :
    |((n - (k + m + 1) : ℕ) : ℝ) *
      (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) - 3 * k / 5| ≤ 1 / 2 := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  obtain ⟨hT1, hT2⟩ := s234b_T P
  have hxk := P.xk
  have hulo := P.ulo
  have huhi := P.uhi'
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  have ex : (1 / 2 : ℝ) ^ (k - 1) = 2 * x := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hx, Nat.add_sub_cancel, pow_succ]; ring
  rw [ex, ← hx, hT1]
  rw [← hx] at hxk hulo huhi
  have hx0 : 0 < x := by rw [hx]; positivity
  have hK4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkx : (k : ℝ) * x ≤ 1 / 16 := by
    calc (k : ℝ) * x ≤ k * (1 / (16 * (k : ℝ) ^ 4)) := mul_le_mul_of_nonneg_left hxk hK0.le
      _ ≤ 1 / 16 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hx16 : x ≤ 1 / 16 := by nlinarith
  have h1x : 0 < 1 - x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmk : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
  have e : ((n : ℝ) - ((k : ℝ) + m + 1)) * (1 / 8 * (2 * x) / (1 - x)) - 3 * k / 5 =
      (((n : ℝ) * x - ((k : ℝ) + m + 1) * x) / 4 - 3 * k / 5 * (1 - x)) / (1 - x) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos h1x, div_le_iff₀ h1x, abs_le]
  have h4 : ((k : ℝ) + m + 1) * x ≤ 4 * (k * x) := by nlinarith
  have h5 : 0 ≤ ((k : ℝ) + m + 1) * x := by positivity
  constructor <;> nlinarith

/-- **The lower bound for `P(W ≠ 0)`** for `ψ₂`. -/
theorem s234b_W_ge (hδ : 0 ≤ 1 - s234b_d k) :
    s234b_gb k ≤ pr (1 / 2) (fun x => s234b_W n k m x ≠ 0) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.m_ge; omega
  have hmk := P.m_le
  have hmge := P.m_ge
  have hq30 := P.q30
  have h0 := P.hk
  have hnn : 2 * k + m + 1 ≤ n := by
    have h1 := P.hlo
    have h2 : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : k * 16 ≤ k * 2 ^ k := Nat.mul_le_mul_left k h2
    omega
  obtain ⟨hT1, hT2⟩ := s234b_T P
  have hmu := s234b_mu P
  have hmr : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hhr : (k : ℝ) / 128 ≤ ((k / 128 : ℕ) : ℝ) + 1 := by
    have h1 : k < 128 * (k / 128 + 1) := Nat.lt_mul_div_succ k (by norm_num)
    have h2 : (k : ℝ) < 128 * (((k / 128 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hhk : ((k / 128 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 128
  have hk1r : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hk1r0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg2 : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k - 1) := by
    have : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at this; linarith
  have hg1 : 1 - (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (k - 1) := by positivity
    linarith
  have hs4 : (1 / 2 : ℝ) ^ (k / 4) ≤ 1 / (k : ℝ) ^ 3 :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) P.q3
  -- the hypotheses of `s234b_pr_good`
  have hε : ∀ b K : ℕ, b + K = n - (k + m + 1) → 5 * K ≤ 4 * (3 * k + k / 128) →
      (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ b * ((2 * (K : ℝ) + 4 * (((k - 1 : ℕ) : ℝ) + m + K + 1)) *
        (1 / 2 : ℝ) ^ (k / 4)) + s234b_eps3 n (k - 1) b (k - k / 128) (k + k / 128) ≤
        (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ b * s234b_e k := by
    intro b K hbK hK5
    have hK4 : K ≤ 4 * k := by omega
    have hK4r : (K : ℝ) ≤ 4 * k := by exact_mod_cast hK4
    have hbr : (b : ℝ) + K = ((n - (k + m + 1) : ℕ) : ℝ) := by exact_mod_cast hbK
    have hb : (k : ℝ) * 2 ^ k ≤ b := by linarith
    have hbn : (b : ℝ) ≤ n := by
      rw [hT1] at hbr
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      linarith
    have h3 := s234b_e3gen P hg2 hg1 hb hbn (c := 14) (by norm_num)
    have hgb : 0 ≤ (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ b := pow_nonneg (by linarith) _
    have hN : (2 * (K : ℝ) + 4 * (((k - 1 : ℕ) : ℝ) + m + K + 1)) * (1 / 2 : ℝ) ^ (k / 4) ≤
        36 / (k : ℝ) ^ 2 := by
      have hA : 2 * (K : ℝ) + 4 * (((k - 1 : ℕ) : ℝ) + m + K + 1) ≤ 36 * k := by
        have : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          have : k - 1 + 1 = k := by omega
          exact_mod_cast this
        linarith
      calc (2 * (K : ℝ) + 4 * (((k - 1 : ℕ) : ℝ) + m + K + 1)) * (1 / 2 : ℝ) ^ (k / 4)
          ≤ (36 * k) * (1 / (k : ℝ) ^ 3) := mul_le_mul hA hs4 (by positivity) (by positivity)
        _ = 36 / (k : ℝ) ^ 2 := by field_simp
    unfold s234b_eps3 s234b_e
    have e14 : k - k / 128 + 14 = k - k / 128 + 14 := rfl
    have h1 := mul_le_mul_of_nonneg_left hN hgb
    nlinarith
  have hs : (0 : ℝ) < (k : ℝ) / 1280 := by positivity
  have hμ : (k : ℝ) / 1280 + |((n - (k + m + 1) : ℕ) : ℝ) *
      (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) - 3 * k / 5| ≤
      (((k / 128 : ℕ) : ℝ) + 1) / 5 := by linarith
  have hε0 : 0 ≤ s234b_e k := by unfold s234b_e; positivity
  have hδ' : (16 * ((k - 1 : ℕ) : ℝ) + 4 * m) / (((k / 128 : ℕ) : ℝ) + 1) ^ 2 +
      2 * ((k - 1 + m : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m +
      4 * (((n - (k + m + 1) : ℕ) : ℝ) *
        (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) / ((k : ℝ) / 1280) ^ 2) +
      s234b_e k ≤ s234b_d k := by
    unfold s234b_d
    have t1 : (16 * ((k - 1 : ℕ) : ℝ) + 4 * m) / (((k / 128 : ℕ) : ℝ) + 1) ^ 2 ≤
        393216 / (k : ℝ) := by
      calc (16 * ((k - 1 : ℕ) : ℝ) + 4 * m) / (((k / 128 : ℕ) : ℝ) + 1) ^ 2
          ≤ (24 * (k : ℝ)) / ((k : ℝ) / 128) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (pow_le_pow_left₀ (by positivity) hhr 2)
        _ = 393216 / (k : ℝ) := by field_simp; ring
    have t2 : 2 * ((k - 1 + m : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m ≤ 6 * (k : ℝ) * (3 / 4 : ℝ) ^ k := by
      have h1 : ((k - 1 + m : ℕ) : ℝ) ≤ 3 * k := by push_cast; linarith
      have h2 : (3 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc 2 * ((k - 1 + m : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m
          ≤ 2 * (3 * (k : ℝ)) * (3 / 4 : ℝ) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
              (by positivity)
        _ = 6 * (k : ℝ) * (3 / 4 : ℝ) ^ k := by ring
    have t3 : 4 * (((n - (k + m + 1) : ℕ) : ℝ) *
        (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) / ((k : ℝ) / 1280) ^ 2) ≤
        6553600 / (k : ℝ) := by
      have hle : ((n - (k + m + 1) : ℕ) : ℝ) *
          (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) ≤ k := by
        have := (abs_le.1 hmu).2
        linarith
      calc 4 * (((n - (k + m + 1) : ℕ) : ℝ) *
            (1 / 8 * (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) / ((k : ℝ) / 1280) ^ 2)
          ≤ 4 * ((k : ℝ) / ((k : ℝ) / 1280) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by positivity))
              (by norm_num)
        _ = 6553600 / (k : ℝ) := by field_simp; ring
    linarith
  have hgood : ∀ ω ∈ s062Cfg n (s233_sz true k m),
      s233_pi true n k m * (1 - s234b_d k) ≤ pr (1 / 2) (s234b_Good ω) :=
    fun ω hω => s234b_pr_good (by omega) hm1 hω (h := k / 128) (q := k / 128)
      (smin := k / 4) P.hm1 P.hm2 (by omega) (by have := P.hm1; omega) (by omega) hs hμ hε0
      hε hδ'
  have hfirst := s234_first P true
  have ha := s234_a_le P
  have hb := s234_b_le P
  have hKF := s234_KF_le P true
  have hSA0 := s234_SA_nonneg P
  have hsec := s233_second (t := true) (n := n) hk1 hm1 hnn i0
  have hpz := s234b_pz (n := n) k m
  have hEW := s234b_ex_W_ge hgood
  have hπ0 := s233_pi_nonneg (t := true) (n := n) (m := m) hk1
  have hεp := s229b_eps_pos hk1
  have ha0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := by
    positivity
  have hb0 : 0 ≤ ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 :=
    mul_nonneg (Nat.cast_nonneg _) hSA0
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s233_sz true k m)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s233_pi true n k m := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 - s234b_d k := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : ℝ, Pp = pr (1 / 2) (fun x => s234b_W n k m x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s233_Y true n k m x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨EW, hEWdef⟩ : ∃ EW : ℝ, EW = ex (1 / 2) (s234b_W n k m) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ((n * (k + m) : ℕ) : ℝ) *
      ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s233_KF true n k m i0 := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6 := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (7 / 4 : ℝ) ^ k / 11664 := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hGdef]
    have : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hK
      linarith
    positivity
  have hL0 : 0 < L := by rw [hLdef]; positivity
  unfold s234b_gb s234_gbd
  rw [← hNdef, ← hπdef] at hfirst hEW hsec
  rw [← hcdef] at hδ hEW ⊢
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hEWdef] at hpz hEW
  rw [← hadef] at ha ha0 hsec
  rw [← hbdef] at hb hb0 hsec
  rw [← hKFdef] at hKF hsec
  rw [← hNdef, ← hGdef] at hKF
  rw [← hLdef] at hfirst ⊢
  rw [← hGdef]
  rw [← hπdef] at hπ0
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ Pp := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  clear hNdef hπdef hcdef hPdef hS2def hEWdef hadef hbdef hKFdef hGdef hLdef hgood hε
  have hS : S2 ≤ N * pp * (1 + a + b) + (N * pp) ^ 2 * G := by
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (N * G) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + a + b) + pp ^ 2 * KF) := hsec
      _ ≤ N * (pp * (1 + a + b) + pp ^ 2 * (N * G)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * c) ^ 2 ≤ (N * pp * (1 + a + b) + (N * pp) ^ 2 * G) * Pp := by
    have h0' : 0 ≤ N * (pp * c) := by positivity
    calc (N * pp * c) ^ 2 = (N * (pp * c)) ^ 2 := by ring
      _ ≤ EW ^ 2 := pow_le_pow_left₀ h0' hEW 2
      _ ≤ S2 * Pp := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  exact s233_final hL0 hfirst hδ le_rfl (by linarith) (by linarith) hG0 hmain

end par

/-- `s234b_e k → 0`. -/
lemma s234b_e_tendsto : Filter.Tendsto s234b_e Filter.atTop (nhds 0) := by
  have h1 : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    intro c
    have a := tendsto_const_div_atTop_nhds_zero_nat c
    have b := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := a.mul b
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    rw [div_mul_div_comm, mul_one, sq]
  have h2 : Filter.Tendsto (fun k : ℕ => exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have := (h1 36).add (((h1 5).add h2).const_mul 8192)
  simp only [add_zero, mul_zero] at this
  exact this

/-- `s234b_d k → 0`. -/
lemma s234b_d_tendsto : Filter.Tendsto s234b_d Filter.atTop (nhds 0) := by
  have h1 : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k : ℝ)) Filter.atTop (nhds 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (by rw [abs_of_nonneg (by norm_num)]; norm_num : |(3 / 4 : ℝ)| < 1)).const_mul 6
  have := (((h1 393216).add h2).add (h1 6553600)).add s234b_e_tendsto
  simp only [mul_zero, add_zero, pow_one] at this
  refine this.congr fun k => ?_
  unfold s234b_d; ring

/-- `s234_gbd d k → 1` if `d k → 0`. -/
theorem s234_gbd_tendsto {d : ℕ → ℝ} (hd : Filter.Tendsto d Filter.atTop (nhds 0)) :
    Filter.Tendsto (s234_gbd d) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : ∀ c : ℝ, Filter.Tendsto (fun k : ℕ => c / (k : ℝ)) Filter.atTop (nhds 0) :=
    fun c => tendsto_const_div_atTop_nhds_zero_nat c
  have hnum : Filter.Tendsto (fun k : ℕ => (1 - d k) ^ 2) Filter.atTop (nhds 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).pow 2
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
  have hD1 : Filter.Tendsto (fun k : ℕ => (1 + 102 / (k : ℝ) + 135 * (k : ℝ) ^ 7) /
      ((7 / 4 : ℝ) ^ k / 11664)) Filter.atTop (nhds 0) := by
    have hq : (1 : ℝ) < 7 / 4 := by norm_num
    have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hq
    have t7 := (tendsto_pow_const_div_const_pow_of_one_lt 7 hq).const_mul 1574640
    have t1 := ((hc 1189728).mul t0)
    have hsum := ((t0.const_mul 11664).add t1).add t7
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hq0 : (0 : ℝ) < (7 / 4 : ℝ) ^ k := by positivity
    field_simp
    ring
  have hden := hD1.add hD2
  rw [zero_add] at hden
  have := hnum.div hden (by norm_num)
  rw [div_one] at this
  exact this

/-- `s234b_gb k → 1`. -/
theorem s234b_gb_tendsto : Filter.Tendsto s234b_gb Filter.atTop (nhds 1) :=
  s234_gbd_tendsto s234b_d_tendsto

end Modal.S234
