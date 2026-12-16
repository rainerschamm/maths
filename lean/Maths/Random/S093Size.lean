import Maths.Random.S093Poisson

/-!
# S93, part 14: the sizes

`L = ⌈log₂ q⌉` (`Nat.clog`), `s = ⌊√q⌋`, `t₀ = q + L + 3`, `I = {t₀, …, t₀ + s}`,
`M = t₀ + s`, `m₁ = q + 1 - ⌊(3M+1)/4⌋`. For `q ≥ 40000`: `s ≥ 200`, `q ≤ 2^L ≤ 2q`, `L ≤ s`,
and the natural-number inequalities behind the second moment (`s093_nat_*`).
-/

namespace Modal.Random

/-- `⌈log₂ q⌉`. -/
def s093Lq (q : ℕ) : ℕ := Nat.clog 2 q
/-- `⌊√q⌋`. -/
def s093sq (q : ℕ) : ℕ := Nat.sqrt q
/-- The smallest size of `T`. -/
def s093t0 (q : ℕ) : ℕ := q + s093Lq q + 3
/-- The sizes of `T`. -/
def s093Iq (q : ℕ) : Finset ℕ := Finset.Icc (s093t0 q) (s093t0 q + s093sq q)
/-- The largest size of `T`. -/
def s093Mq (q : ℕ) : ℕ := s093t0 q + s093sq q
/-- The bound for the new points of a near pair. -/
def s093m1 (q : ℕ) : ℕ := q + 1 - (3 * s093Mq q + 1) / 4

lemma s093_sq_le_two_pow {s : ℕ} (hs : 6 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : 0 < k := by omega
    nlinarith

/-- The basic facts for `q ≥ 40000`. -/
structure S093Facts (q : ℕ) : Prop where
  s200 : 200 ≤ s093sq q
  ssq : s093sq q * s093sq q ≤ q
  qlt : q < (s093sq q + 1) * (s093sq q + 1)
  qL : q ≤ 2 ^ s093Lq q
  Lq : 2 ^ s093Lq q ≤ 2 * q
  Ls : s093Lq q ≤ s093sq q

lemma s093_facts {q : ℕ} (hq : 40000 ≤ q) : S093Facts q := by
  have h1 : 200 ≤ s093sq q := by
    unfold s093sq; rw [Nat.le_sqrt']; omega
  have h2 : s093sq q * s093sq q ≤ q := by
    have := Nat.sqrt_le' q; unfold s093sq; nlinarith
  have h3 : q < (s093sq q + 1) * (s093sq q + 1) := by
    have := Nat.lt_succ_sqrt' q; unfold s093sq; nlinarith
  refine ⟨h1, h2, h3, Nat.le_pow_clog (by norm_num) q, ?_, ?_⟩
  · have := Nat.pow_pred_clog_lt_self 2 (x := q) (by omega)
    unfold s093Lq
    have hL : 1 ≤ Nat.clog 2 q := by
      by_contra h
      push Not at h
      have h0 : Nat.clog 2 q = 0 := by omega
      have := Nat.le_pow_clog (b := 2) (by norm_num) q
      rw [h0] at this; omega
    have e : (Nat.clog 2 q).pred = Nat.clog 2 q - 1 := rfl
    rw [e] at this
    calc 2 ^ Nat.clog 2 q = 2 * 2 ^ (Nat.clog 2 q - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * q := by omega
  · unfold s093Lq
    apply Nat.clog_le_of_le_pow
    have := s093_sq_le_two_pow (s := s093sq q) (by omega)
    nlinarith

section Nat

variable {q n : ℕ} (F : S093Facts q)
include F

omit F in
lemma s093_M_ge : q + s093sq q + 3 ≤ s093Mq q := by
  unfold s093Mq s093t0; omega

lemma s093_M_le : s093Mq q ≤ q + 2 * s093sq q + 3 := by
  have := F.Ls; unfold s093Mq s093t0; omega

lemma s093_s_small : 3 * s093sq q + 10 ≤ q := by
  have := F.s200; have := F.ssq; nlinarith

lemma s093_M_le2 : s093Mq q + 2 ≤ 2 * q := by
  have := s093_M_le F; have := s093_s_small F; omega

/-- `2^{L+k} ≤ 2^q` when `L + k ≤ q`. -/
lemma s093_pow_L {k : ℕ} (hk : 2 * s093sq q + k ≤ q) : 2 ^ (s093Lq q + k) ≤ 2 ^ q := by
  have := F.Ls
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma s093_q2 : q * q * 32 ≤ 2 ^ (2 * s093Lq q + 5) := by
  have h := F.qL
  have : 2 ^ (2 * s093Lq q + 5) = 2 ^ s093Lq q * 2 ^ s093Lq q * 32 := by ring
  rw [this]
  have := Nat.mul_le_mul h h
  omega

lemma s093_nat_B (hn1 : 2 * q * 2 ^ q ≤ n) : (2 * q + 2 + s093Mq q) ^ 2 < n := by
  have hM := s093_M_le2 F
  have h8 : 8 * q < 2 ^ q := by
    have h1 := s093_pow_L F (k := 4) (by have := s093_s_small F; omega)
    have h2 := F.qL
    have : 2 ^ (s093Lq q + 4) = 2 ^ s093Lq q * 16 := by ring
    omega
  have hq : 1 ≤ q := by have := F.s200; have := F.ssq; nlinarith
  calc (2 * q + 2 + s093Mq q) ^ 2 ≤ (4 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 * q * (8 * q) := by ring
    _ < 2 * q * 2 ^ q := Nat.mul_lt_mul_of_pos_left h8 (by omega)
    _ ≤ n := hn1

lemma s093_nat_Wq (hn2 : n ≤ 3 * q * 2 ^ q) :
    2 * s093Mq q * (n + (s093Mq q + 1) * 2 ^ q) ≤ 4 ^ q := by
  have hM := s093_M_le2 F
  have h32 := s093_q2 F
  have hp : 2 ^ (2 * s093Lq q + 5) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num)
    (by have := F.Ls; have := s093_s_small F; omega)
  have e4 : 4 ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  rw [e4]
  calc 2 * s093Mq q * (n + (s093Mq q + 1) * 2 ^ q)
      ≤ 2 * (2 * q) * (3 * q * 2 ^ q + (2 * q) * 2 ^ q) := by gcongr <;> omega
    _ = (q * q * 20) * 2 ^ q := by ring
    _ ≤ 2 ^ (2 * s093Lq q + 5) * 2 ^ q := by apply Nat.mul_le_mul_right; omega
    _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hp

lemma s093_m1_bound : 4 * s093m1 q + 3 * s093sq q + 3 ≤ q + 2 := by
  have hM := s093_M_ge (q := q)
  have := s093_s_small F
  have h1 := Nat.div_add_mod (3 * s093Mq q + 1) 4
  have h2 := Nat.mod_lt (3 * s093Mq q + 1) (show 4 > 0 by norm_num)
  unfold s093m1
  omega

lemma s093_nat_Wr (hn2 : n ≤ 3 * q * 2 ^ q) :
    2 * s093Mq q * 16 ^ s093m1 q * (n + (s093Mq q + 1) * 2 ^ (q + 1)) ≤ 4 ^ (q + 1) := by
  have hM := s093_M_le2 F
  have h32 := s093_q2 F
  have hm := s093_m1_bound F
  have hLs := F.Ls
  have h200 := F.s200
  have e16 : 16 ^ s093m1 q = 2 ^ (4 * s093m1 q) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  have e4 : 4 ^ (q + 1) = 2 ^ (2 * s093Lq q + 5) * 2 ^ (4 * s093m1 q) * 2 ^ q *
      2 ^ (2 * q + 2 - (2 * s093Lq q + 5 + 4 * s093m1 q + q)) := by
    rw [← pow_add, ← pow_add, ← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1; omega
  rw [e16, e4]
  calc 2 * s093Mq q * 2 ^ (4 * s093m1 q) * (n + (s093Mq q + 1) * 2 ^ (q + 1))
      ≤ 2 * (2 * q) * 2 ^ (4 * s093m1 q) * (3 * q * 2 ^ q + (2 * q) * (2 * 2 ^ q)) := by
        rw [pow_succ, mul_comm (2 ^ q) 2]; gcongr <;> omega
    _ = (q * q * 28) * 2 ^ (4 * s093m1 q) * 2 ^ q := by ring
    _ ≤ 2 ^ (2 * s093Lq q + 5) * 2 ^ (4 * s093m1 q) * 2 ^ q := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

end Nat

end Modal.Random
