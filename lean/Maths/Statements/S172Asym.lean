import Maths.Statements.S172Ratio

/-!
# S172, the asymptotics of (a) (monograph Theorem 10.21, `thm:almost-no-axiom-frames`)

Parameters: `ℓ = ⌊log₂ k⌋`, `c = ⌊log₂ ℓ⌋`, `t = ℓ + 3 - 2c` (`s172tk`; so
`k/2^t ∈ [2^{2c-3}, 2^{2c-2})`, between about `ℓ²/32` and `ℓ²/4`), `j = 2^{c-12}` (`s172jk`,
about `ℓ/2^{12}` to `ℓ/2^{13}`), `g = 3ℓ` (`s172gk`); `z = 2^{-c}` (`< 2/ℓ`). Under
`s172Hyp k ℓ c` (`2^ℓ ≤ k < 2^{ℓ+1}`, `2^c ≤ ℓ < 2^{c+1}`, `c ≥ 32`):

* `s172_eta_le`: `η ≤ 3z` (`s172_zeta1`, `s172_zeta2`, `s172_eps3`: each part `≤ z`);
* `s172_R_le`: `R ≤ 1 + 12z` (`s172_A_le`: `1/E[X] ≤ z`; `s172_sum_le`, `s172_alpha_pow`,
  `s172_B0_le`).
* `s172_noGood_le`, `s172_noSC_le` (**the explicit bound**): if `c ≥ 32`, that is
  `k ≥ 2^{2^{32}}`, the probability that a uniform labelled frame with `k` non-central points
  (loops random) has no proper congruence with a sink-free quotient is at most
  `20 z = 20/2^{⌊log₂ ⌊log₂ k⌋⌋} < 40/⌊log₂ k⌋`.
* `s172_noSC_tendsto`: so it tends to `0` (an eventual statement with the explicit threshold
  above; the book: "for large `k`").

The book takes `λ = k 2^{-t} ∈ (L²/4, L²/2]`, `g = ⌈2L + 3 log L⌉`, `j = ⌊λ/(10g)⌋`, a pool of
`d` points with `E[X] ∈ [h, 2h]`, and the union bound; here `λ ∈ [ℓ²/32, ℓ²/4)`, `g = 3ℓ` and
`j = 2^{c-12}`, all `t`-subsets and the second-moment bound of `S172Moment.lean`. The constants
make the threshold huge (`2^{2^{32}}`) but the exponent comparisons crude; it is not optimised.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

/-- The hypotheses on `k`, `ℓ = ⌊log₂ k⌋`, `c = ⌊log₂ ℓ⌋`. -/
def s172Hyp (k ℓ c : ℕ) : Prop :=
  2 ^ ℓ ≤ k ∧ k < 2 ^ (ℓ + 1) ∧ 2 ^ c ≤ ℓ ∧ ℓ < 2 ^ (c + 1) ∧ 32 ≤ c

lemma s172_big (c : ℕ) (hc : 32 ≤ c) : 2 ^ 20 * c ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

lemma s172_two_pow_ge (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have := Nat.lt_pow_self (n := n) (a := 2) (by norm_num)
    rw [pow_succ]; omega

lemma s172_half_le {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma s172_two_mul_half {a b : ℕ} (h : a ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
  norm_num

lemma s172_two_le_half {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ c := by
  rw [s172_two_mul_half (by omega)]
  exact s172_half_le (by omega)

lemma s172_nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_pow_self (n := n) (a := 2) (by norm_num)).le

/-! ## Facts about the parameters -/

section

variable {k ℓ c : ℕ} (h : s172Hyp k ℓ c)
include h

lemma s172_P : 2 ^ c = 2 ^ 12 * 2 ^ (c - 12) := by
  obtain ⟨-, -, -, -, hc⟩ := id h
  rw [← pow_add]; congr 1; omega

lemma s172_cP : 2 ^ 20 * c ≤ 2 ^ c := s172_big c h.2.2.2.2

lemma s172_t_ge : 3 * c + 2 ≤ ℓ + 3 - 2 * c ∧ 2 * c ≤ ℓ := by
  have := s172_cP h
  have := h.2.2.1
  omega

/-- `ε₃ ≤ z`. -/
lemma s172_eps3 : (k : ℝ) * (2 ^ (ℓ + 3 - 2 * c) * ((ℓ + 3 - 2 * c : ℕ) *
    (1 / 2 : ℝ) ^ (3 * ℓ - 1))) ≤ (1 / 2 : ℝ) ^ c := by
  obtain ⟨-, hk2, -, -, hc⟩ := id h
  have ht := s172_t_ge h
  set t := ℓ + 3 - 2 * c with htdef
  have hk : (k : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hk2.le
  have htt : ((t : ℕ) : ℝ) ≤ 2 ^ t := s172_nat_le_two_pow t
  calc (k : ℝ) * (2 ^ t * ((t : ℕ) * (1 / 2 : ℝ) ^ (3 * ℓ - 1)))
      ≤ 2 ^ (ℓ + 1) * (2 ^ t * (2 ^ t * (1 / 2 : ℝ) ^ (3 * ℓ - 1))) := by gcongr
    _ = 2 ^ (ℓ + 1 + t + t) * (1 / 2 : ℝ) ^ (3 * ℓ - 1) := by ring
    _ ≤ _ := s172_two_le_half (by omega)

/-- The first part of `ζ`. -/
lemma s172_zeta1 :
    2 ^ (ℓ + 3 - 2 * c) * (((ℓ + 3 - 2 * c : ℕ) : ℝ) * 2 ^ (2 * 2 ^ (c - 12) * (3 * ℓ)) *
      (1 - (1 / 2 : ℝ) ^ (ℓ + 3 - 2 * c) / 4) ^ (k - (ℓ + 3 - 2 * c))) ≤
      (1 / 2 : ℝ) ^ c := by
  obtain ⟨hk1, -, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  have hcP := s172_cP h
  have hPU := s172_P h
  set t := ℓ + 3 - 2 * c with htdef
  set U := 2 ^ (c - 12)
  set P := 2 ^ c
  set M := 2 ^ (t + 2)
  have hM : 0 < M := by positivity
  have hMl : 2 ^ (2 * c - 5) * M = 2 ^ ℓ := by
    rw [← pow_add]; congr 1; omega
  have h25 : 2 ^ (2 * c - 5) = 2 ^ 7 * U * P := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hlM : ℓ ≤ M := by
    have : 2 ^ (c + 1) ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hl2' : ℓ < 2 * P := by rw [pow_succ] at hl2; omega
  have hU : 1 ≤ U := Nat.one_le_two_pow
  have hkey : 2 * t + 2 * U * (3 * ℓ) + c + 1 ≤ 2 ^ (2 * c - 5) := by
    rw [h25]
    have : t ≤ ℓ := by omega
    nlinarith
  set N := (k - t) / M
  have hN : 2 * t + 2 * U * (3 * ℓ) + c ≤ N := by
    rw [Nat.le_div_iff_mul_le hM]
    have : (2 * t + 2 * U * (3 * ℓ) + c + 1) * M ≤ 2 ^ ℓ := by
      rw [← hMl]; exact Nat.mul_le_mul_right _ hkey
    rw [add_mul, one_mul] at this
    have : t ≤ ℓ := by omega
    omega
  have hbase : 1 - (1 / 2 : ℝ) ^ t / 4 = 1 - 1 / (M : ℝ) := by
    simp only [M]
    push_cast
    rw [pow_add, one_div_pow]
    field_simp
    ring
  have hpow : (1 - (1 / 2 : ℝ) ^ t / 4) ^ (k - t) ≤ (1 / 2 : ℝ) ^ N := by
    rw [hbase]; exact s172_one_sub_pow_le hM (k - t)
  have htt : ((t : ℕ) : ℝ) ≤ 2 ^ t := s172_nat_le_two_pow t
  calc 2 ^ t * (((t : ℕ) : ℝ) * 2 ^ (2 * U * (3 * ℓ)) * (1 - (1 / 2 : ℝ) ^ t / 4) ^ (k - t))
      ≤ 2 ^ t * (2 ^ t * 2 ^ (2 * U * (3 * ℓ)) * (1 / 2 : ℝ) ^ N) := by
        have hb0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ t / 4 := by
          have := pow_le_one₀ (n := t) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          linarith
        gcongr
    _ = 2 ^ (t + t + 2 * U * (3 * ℓ)) * (1 / 2 : ℝ) ^ N := by ring
    _ ≤ _ := s172_two_le_half (by omega)

/-- The second part of `ζ`. -/
lemma s172_zeta2 :
    2 ^ (ℓ + 3 - 2 * c) * (((k - (ℓ + 3 - 2 * c)).choose (2 ^ (c - 12) + 1) : ℝ) *
      (2 * (1 / 2 : ℝ) ^ (ℓ + 3 - 2 * c) * (1 / 2 : ℝ) ^ 2 ^ (c - 12)) ^ (2 ^ (c - 12) + 1)) ≤
      (1 / 2 : ℝ) ^ c := by
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  have hcP := s172_cP h
  have hPU := s172_P h
  set t := ℓ + 3 - 2 * c with htdef
  set U := 2 ^ (c - 12)
  set P := 2 ^ c
  set n := k - t
  have hl2' : ℓ < 2 * P := by rw [pow_succ] at hl2; omega
  -- `2 n 2^{-t} 2^{-U} ≤ 2^{-(U + 1 - 2c)}`
  have hn : (n : ℝ) ≤ 2 ^ (ℓ + 1) := by
    have : n ≤ k := Nat.sub_le _ _
    exact_mod_cast (this.trans hk2.le)
  have hbase : (n : ℝ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U) ≤
      (1 / 2 : ℝ) ^ (U + 1 - 2 * c) := by
    calc (n : ℝ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U)
        ≤ 2 ^ (ℓ + 1) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U) := by gcongr
      _ = 2 ^ (ℓ + 2) * (1 / 2 : ℝ) ^ (t + U) := by rw [pow_add, pow_succ]; ring
      _ ≤ _ := s172_two_le_half (by omega)
  have hch : (((n.choose (U + 1)) : ℕ) : ℝ) ≤ (n : ℝ) ^ (U + 1) := by
    exact_mod_cast Nat.choose_le_pow n (U + 1)
  have hkey : t + c ≤ (U + 1 - 2 * c) * (U + 1) := by
    have h1 : 2 ^ 7 * (2 * c) ≤ U := by
      have : 2 ^ c = 2 ^ 12 * U := hPU
      omega
    have h2 : t ≤ 2 * P := by omega
    have h3 : U / 2 ≤ U + 1 - 2 * c := by omega
    have h4 : 2 ^ 20 ≤ U := by
      have : 2 ^ 20 ≤ U := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 20 ≤ c - 12 by omega)
        exact this
      exact this
    have : (U / 2) * (U + 1) ≤ (U + 1 - 2 * c) * (U + 1) := Nat.mul_le_mul_right _ h3
    have h5 : 2 * (U / 2) + 1 ≥ U := by omega
    have : P = 2 ^ 12 * U := hPU
    nlinarith
  calc 2 ^ t * (((n.choose (U + 1)) : ℕ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U) ^ (U + 1))
      ≤ 2 ^ t * ((n : ℝ) ^ (U + 1) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U) ^ (U + 1)) := by
        gcongr
    _ = 2 ^ t * ((n : ℝ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ U)) ^ (U + 1) := by
        rw [← mul_pow]
    _ ≤ 2 ^ t * ((1 / 2 : ℝ) ^ (U + 1 - 2 * c)) ^ (U + 1) := by gcongr
    _ = 2 ^ t * (1 / 2 : ℝ) ^ ((U + 1 - 2 * c) * (U + 1)) := by rw [← pow_mul]
    _ ≤ _ := s172_two_le_half (by omega)

/-- **`η ≤ 3z`.** -/
theorem s172_eta_le :
    s172η k (ℓ + 3 - 2 * c) (2 ^ (c - 12)) (3 * ℓ) ≤ 3 * (1 / 2 : ℝ) ^ c := by
  have h1 := s172_zeta1 h
  have h2 := s172_zeta2 h
  have h3 := s172_eps3 h
  unfold s172η
  rw [mul_add]
  linarith

end


lemma s172_two_mul_half' {a b : ℕ} (h : b ≤ a) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = 2 ^ (a - b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm, ← mul_assoc, ← mul_pow]
  norm_num

lemma s172_exp_le_inv {x : ℝ} (hx : x < 1) : exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [exp_neg] at h1
  rw [le_div_iff₀ (by linarith)]
  have := exp_pos x
  calc exp x * (1 - x) ≤ exp x * (exp x)⁻¹ := by gcongr
    _ = 1 := by field_simp

lemma s172_geom_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (n : ℕ) :
    ∑ i ∈ range n, ρ ^ i ≤ 2 := by
  rw [geom_sum_eq (by linarith) n]
  have : ρ - 1 < 0 := by linarith
  rw [div_le_iff_of_neg this]
  have := pow_nonneg h0 n
  linarith

section

variable {k ℓ c : ℕ} (h : s172Hyp k ℓ c)
include h

/-- `1/(C(k,t) α^{k-t}) ≤ z`. -/
lemma s172_A_le :
    1 / ((k.choose (ℓ + 3 - 2 * c) : ℝ) * s172α (ℓ + 3 - 2 * c) ^ (k - (ℓ + 3 - 2 * c))) ≤
      (1 / 2 : ℝ) ^ c := by
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  have hcP := s172_cP h
  set t := ℓ + 3 - 2 * c with htdef
  set P := 2 ^ c
  set m := 2 ^ (2 * c - 2)
  have hl2' : ℓ < 2 * P := by rw [pow_succ] at hl2; omega
  have hmP : 4 * m = P * P := by
    simp only [m, P]; rw [← pow_add, show 4 = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega
  have hq : (1 / 2 : ℝ) ^ t ≤ 1 / 2 := by
    simpa using s172_half_le (show 1 ≤ t by omega)
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  -- `α^{n} ≥ 2^{-3m}`
  have hα : (1 / 2 : ℝ) ^ (3 * m) ≤ s172α t ^ (k - t) := by
    have h1 : 1 - (1 / 2 : ℝ) ^ t ≤ s172α t := by
      unfold s172α; nlinarith
    have h2 : exp (-(2 * (1 / 2 : ℝ) ^ t * (k - t : ℕ))) ≤ (1 - (1 / 2 : ℝ) ^ t) ^ (k - t) :=
      s172_one_sub_pow_ge hq0 hq _
    have h3 : 2 * (1 / 2 : ℝ) ^ t * (k - t : ℕ) ≤ 2 * m := by
      have : ((k - t : ℕ) : ℝ) ≤ 2 ^ (ℓ + 1) := by
        have : k - t ≤ k := Nat.sub_le _ _
        exact_mod_cast (this.trans hk2.le)
      calc 2 * (1 / 2 : ℝ) ^ t * (k - t : ℕ) ≤ 2 * (1 / 2 : ℝ) ^ t * 2 ^ (ℓ + 1) := by gcongr
        _ = 2 ^ (ℓ + 2) * (1 / 2 : ℝ) ^ t := by rw [pow_succ _ (ℓ + 1)]; ring
        _ = 2 ^ (ℓ + 2 - t) := s172_two_mul_half' (by omega)
        _ = 2 * m := by
          simp only [m]; push_cast; rw [← pow_succ']; congr 1; omega
    have h4 : exp (2 * (1 / 2 : ℝ) ^ t * (k - t : ℕ)) ≤ 8 ^ m := s172_exp_le_eight h3
    have h5 : (1 / 2 : ℝ) ^ (3 * m) = 1 / 8 ^ m := by
      rw [pow_mul, ← one_div_pow]; norm_num
    rw [h5]
    refine le_trans ?_ ((h2.trans (pow_le_pow_left₀ (by linarith) h1 _)))
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) h4
  -- `C(k,t) ≥ 2^{(ℓ-c-2)t}`
  have hC : (2 : ℝ) ^ ((ℓ - c - 2) * t) ≤ k.choose t := by
    have h1 := Nat.pow_le_choose (α := ℝ) t k
    have h2 : (t.factorial : ℝ) ≤ (2 : ℝ) ^ ((c + 1) * t) := by
      have : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
      have h' : t ^ t ≤ (2 ^ (c + 1)) ^ t := Nat.pow_le_pow_left (by omega) t
      rw [pow_mul]; exact_mod_cast this.trans h'
    have h3 : (2 : ℝ) ^ ((ℓ - 1) * t) ≤ ((k + 1 - t : ℕ) : ℝ) ^ t := by
      rw [pow_mul]
      have : 2 ^ (ℓ - 1) ≤ k + 1 - t := by
        have h2l := s172_two_pow_ge ℓ
        have : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
        omega
      exact_mod_cast Nat.pow_le_pow_left this t
    have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    refine le_trans ?_ h1
    rw [le_div_iff₀ hf]
    calc (2 : ℝ) ^ ((ℓ - c - 2) * t) * t.factorial
        ≤ 2 ^ ((ℓ - c - 2) * t) * 2 ^ ((c + 1) * t) := by gcongr
      _ = 2 ^ ((ℓ - 1) * t) := by
          rw [← pow_add]; congr 1
          rw [← add_mul]; congr 1; omega
      _ ≤ _ := h3
  have hkey : 3 * m + c ≤ (ℓ - c - 2) * t := by
    have e1 : (ℓ - c - 2) + c + 2 = ℓ := by omega
    have e2 : t + 2 * c = ℓ + 3 := by omega
    nlinarith
  have hpos : (0 : ℝ) < (1 / 2) ^ (3 * m) := by positivity
  have hαp : 0 < s172α t := by linarith [(s172α_bounds t).1]
  have htk : t ≤ k := by
    have := Nat.lt_pow_self (n := ℓ) (a := 2) (by norm_num)
    omega
  rw [div_le_iff₀ (by
    have : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk
    positivity)]
  calc (1 : ℝ) = (1 / 2) ^ c * (2 ^ (3 * m + c) * (1 / 2) ^ (3 * m)) := by
        rw [s172_two_mul_half' (by omega), Nat.add_sub_cancel_left, ← mul_pow]; norm_num
    _ ≤ (1 / 2) ^ c * ((k.choose t : ℝ) * s172α t ^ (k - t)) := by
        gcongr
        exact (pow_le_pow_right₀ (by norm_num) hkey).trans hC

end

section

variable {k ℓ c : ℕ} (h : s172Hyp k ℓ c)
include h

/-- `ρ = t²/(k-t) ≤ 2^{-(ℓ-2c-3)}`. -/
lemma s172_rho_le :
    ((ℓ + 3 - 2 * c : ℕ) : ℝ) ^ 2 / ((k - (ℓ + 3 - 2 * c) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ (ℓ - 2 * c - 3) := by
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  set t := ℓ + 3 - 2 * c with htdef
  have h2l := s172_two_pow_ge ℓ
  have hl : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
  have hkt : 2 ^ (ℓ - 1) ≤ k - t := by omega
  have hkt' : (0 : ℝ) < ((k - t : ℕ) : ℝ) := by
    have : 0 < 2 ^ (ℓ - 1) := by positivity
    exact_mod_cast (show 0 < k - t by omega)
  have ht2 : ((t : ℕ) : ℝ) ^ 2 ≤ 2 ^ (2 * c + 2) := by
    have : t ≤ 2 ^ (c + 1) := by omega
    have : t ^ 2 ≤ (2 ^ (c + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    rw [show 2 * c + 2 = (c + 1) * 2 by ring, pow_mul]
    exact_mod_cast this
  rw [div_le_iff₀ hkt']
  calc ((t : ℕ) : ℝ) ^ 2 ≤ 2 ^ (2 * c + 2) := ht2
    _ = (1 / 2 : ℝ) ^ (ℓ - 2 * c - 3) * 2 ^ (ℓ - 1) := by
        rw [mul_comm ((1 / 2 : ℝ) ^ _) _, s172_two_mul_half' (by omega)]; congr 1; omega
    _ ≤ _ := by gcongr; exact_mod_cast hkt

/-- The sum of `S172Ratio.s172_ratio_le` without its term `i = 0`. -/
lemma s172_sum_le :
    ∑ i ∈ range (ℓ + 3 - 2 * c), (((ℓ + 3 - 2 * c : ℕ) : ℝ) ^ 2 /
        ((k - (ℓ + 3 - 2 * c) : ℕ) : ℝ)) ^ i *
        exp (2 * k * (1 / 2 : ℝ) ^ (2 * (ℓ + 3 - 2 * c) - i)) ≤
      exp (2 * k * (1 / 2 : ℝ) ^ (2 * (ℓ + 3 - 2 * c))) + 7 * (1 / 2 : ℝ) ^ c := by
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  have hcP := s172_cP h
  have hρ := s172_rho_le h
  set t := ℓ + 3 - 2 * c with htdef
  set ρ := ((t : ℕ) : ℝ) ^ 2 / ((k - t : ℕ) : ℝ)
  set P := 2 ^ c
  set m := 2 ^ (2 * c - 3)
  set r := 2 * t - ℓ - 1
  have hl2' : ℓ < 2 * P := by rw [pow_succ] at hl2; omega
  have hmP : 8 * m = P * P := by
    simp only [m, P]; rw [← pow_add, show 8 = 2 ^ 3 by rfl, ← pow_add]; congr 1; omega
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 :=
    hρ.trans ((s172_half_le (a := 1) (b := ℓ - 2 * c - 3) (by omega)).trans_eq (pow_one _))
  have hk : (k : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hk2.le
  -- the exponent
  have hx : ∀ e : ℕ, 2 * (k : ℝ) * (1 / 2 : ℝ) ^ e ≤ 2 ^ (ℓ + 2) * (1 / 2 : ℝ) ^ e := by
    intro e
    calc 2 * (k : ℝ) * (1 / 2 : ℝ) ^ e ≤ 2 * 2 ^ (ℓ + 1) * (1 / 2 : ℝ) ^ e := by gcongr
      _ = _ := by rw [pow_succ _ (ℓ + 1)]; ring
  have hE : exp (2 ^ (2 * c - 2)) ≤ (2 : ℝ) ^ (3 * m) := by
    have := s172_exp_le_eight (x := 2 ^ (2 * c - 2)) (m := m) (by
      simp only [m]; push_cast; rw [← pow_succ']; exact le_of_eq (by congr 1; omega))
    rw [pow_mul]; norm_num; exact this
  have hterm : ∀ i ∈ range (t - 1), ρ ^ (i + 1) * exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - (i + 1)))
      ≤ 3 * ρ * ρ ^ i + ρ ^ r * 2 ^ (3 * m) := by
    intro i hi
    have hi := mem_range.1 hi
    have hp : 0 ≤ ρ ^ (i + 1) := pow_nonneg hρ0 _
    by_cases hir : i + 1 ≤ r - 1
    · have h1 : 2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * t - (i + 1)) ≤ 1 := by
        refine (hx _).trans ?_
        have := s172_two_le_half (a := ℓ + 2) (b := 2 * t - (i + 1)) (c := 0) (by omega)
        simpa using this
      have h2 : exp (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * t - (i + 1))) ≤ 3 := by
        have := Real.exp_one_lt_d9
        have := exp_le_exp.2 h1
        linarith
      have : 0 ≤ ρ ^ r * 2 ^ (3 * m) := by positivity
      calc ρ ^ (i + 1) * exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - (i + 1))) ≤ ρ ^ (i + 1) * 3 := by
            gcongr
        _ = 3 * ρ * ρ ^ i := by ring
        _ ≤ _ := by linarith
    · have h1 : 2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * t - (i + 1)) ≤ 2 ^ (2 * c - 2) := by
        refine (hx _).trans ?_
        calc (2 : ℝ) ^ (ℓ + 2) * (1 / 2 : ℝ) ^ (2 * t - (i + 1))
            ≤ 2 ^ (ℓ + 2) * (1 / 2 : ℝ) ^ (t + 1) :=
              mul_le_mul_of_nonneg_left (s172_half_le (by omega)) (by positivity)
          _ = 2 ^ (2 * c - 2) := by rw [s172_two_mul_half' (by omega)]; congr 1; omega
      have h2 : ρ ^ (i + 1) ≤ ρ ^ r := pow_le_pow_of_le_one hρ0 (by linarith) (by omega)
      have : 0 ≤ 3 * ρ * ρ ^ i := by positivity
      calc ρ ^ (i + 1) * exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - (i + 1)))
          ≤ ρ ^ r * 2 ^ (3 * m) := by
            gcongr
            exact (exp_le_exp.2 h1).trans hE
        _ ≤ _ := by linarith
  have hsplit : t = (t - 1) + 1 := by omega
  rw [hsplit, sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [← hsplit, add_comm]
  gcongr
  calc ∑ i ∈ range (t - 1), ρ ^ (i + 1) * exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - (i + 1)))
      ≤ ∑ i ∈ range (t - 1), (3 * ρ * ρ ^ i + ρ ^ r * 2 ^ (3 * m)) := sum_le_sum hterm
    _ = 3 * ρ * ∑ i ∈ range (t - 1), ρ ^ i + (t - 1 : ℕ) * (ρ ^ r * 2 ^ (3 * m)) := by
        rw [sum_add_distrib, mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 3 * ρ * 2 + 2 ^ t * ((1 / 2 : ℝ) ^ ((ℓ - 2 * c - 3) * r) * 2 ^ (3 * m)) := by
        gcongr
        · exact s172_geom_le hρ0 hρ1 _
        · exact (s172_nat_le_two_pow _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        · rw [pow_mul]; exact pow_le_pow_left₀ hρ0 hρ r
    _ ≤ 6 * (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ c := by
        have h1 : ρ ≤ (1 / 2 : ℝ) ^ c := hρ.trans (s172_half_le (by omega))
        have hkey : t + 3 * m + c ≤ (ℓ - 2 * c - 3) * r := by
          have e1 : (ℓ - 2 * c - 3) + 2 * c + 3 = ℓ := by omega
          have e2 : r + 4 * c = ℓ + 5 := by omega
          have e3 : t + 2 * c = ℓ + 3 := by omega
          nlinarith
        have h2 : (2 : ℝ) ^ t * ((1 / 2 : ℝ) ^ ((ℓ - 2 * c - 3) * r) * 2 ^ (3 * m)) ≤
            (1 / 2 : ℝ) ^ c := by
          rw [mul_comm ((1 / 2 : ℝ) ^ _), ← mul_assoc, ← pow_add]
          exact s172_two_le_half (by omega)
        linarith
    _ = 7 * (1 / 2 : ℝ) ^ c := by ring

/-- `α^{2t} ≥ 1 - z`. -/
lemma s172_alpha_pow :
    1 - (1 / 2 : ℝ) ^ c ≤ s172α (ℓ + 3 - 2 * c) ^ (2 * (ℓ + 3 - 2 * c)) := by
  obtain ⟨-, -, -, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  set t := ℓ + 3 - 2 * c with htdef
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have hq : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : 1 - (1 / 2 : ℝ) ^ t ≤ s172α t := by unfold s172α; nlinarith
  have h2 := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ t) (by linarith) (2 * t)
  have h3 : (2 * t : ℕ) * (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ c := by
    have : ((2 * t : ℕ) : ℝ) ≤ 2 ^ (c + 2) := by
      have : 2 * t ≤ 2 ^ (c + 2) := by rw [pow_succ]; omega
      exact_mod_cast this
    calc ((2 * t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ t ≤ 2 ^ (c + 2) * (1 / 2 : ℝ) ^ t := by gcongr
      _ ≤ _ := s172_two_le_half (by omega)
  have h4 : (1 - (1 / 2 : ℝ) ^ t) ^ (2 * t) ≤ s172α t ^ (2 * t) :=
    pow_le_pow_left₀ (by linarith) h1 _
  rw [← sub_eq_add_neg] at h2
  have : (1 : ℝ) + (2 * t : ℕ) * -(1 / 2 : ℝ) ^ t = 1 - (2 * t : ℕ) * (1 / 2 : ℝ) ^ t := by ring
  linarith

/-- `exp(2k 2^{-2t}) ≤ 1/(1-z)`. -/
lemma s172_B0_le :
    exp (2 * k * (1 / 2 : ℝ) ^ (2 * (ℓ + 3 - 2 * c))) ≤ 1 / (1 - (1 / 2 : ℝ) ^ c) := by
  obtain ⟨-, hk2, -, -, hc⟩ := id h
  have ht := s172_t_ge h
  set t := ℓ + 3 - 2 * c with htdef
  have hk : (k : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hk2.le
  have hz : (1 / 2 : ℝ) ^ c < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hx : 2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * t) ≤ (1 / 2 : ℝ) ^ c := by
    calc 2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * t) ≤ 2 * 2 ^ (ℓ + 1) * (1 / 2 : ℝ) ^ (2 * t) := by
          gcongr
      _ = 2 ^ (ℓ + 2) * (1 / 2 : ℝ) ^ (2 * t) := by rw [pow_succ _ (ℓ + 1)]; ring
      _ ≤ _ := s172_two_le_half (by omega)
  refine (s172_exp_le_inv (hx.trans_lt hz)).trans ?_
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **`R ≤ 1 + 12z`.** -/
theorem s172_R_le : s172R k (ℓ + 3 - 2 * c) ≤ 1 + 12 * (1 / 2 : ℝ) ^ c := by
  obtain ⟨hk1, -, -, -, hc⟩ := id h
  have ht := s172_t_ge h
  have hA := s172_A_le h
  have hS := s172_sum_le h
  have hα := s172_alpha_pow h
  have hB := s172_B0_le h
  set t := ℓ + 3 - 2 * c with htdef
  have h2t : 2 * t ≤ k := by
    have := Nat.lt_pow_self (n := ℓ) (a := 2) (by norm_num)
    have := s172_two_pow_ge ℓ
    omega
  have hR := s172_ratio_le (k := k) (t := t) (by omega) h2t
  set z := (1 / 2 : ℝ) ^ c
  have hz0 : 0 ≤ z := by positivity
  have hz : z ≤ 1 / 8 := by
    have := s172_half_le (show 3 ≤ c by omega); norm_num at this ⊢; exact this
  have hw : 0 < 1 - z := by linarith
  set w := 1 - z
  have hα0 : 0 < s172α t ^ (2 * t) := lt_of_lt_of_le hw hα
  set S := ∑ i ∈ range t, ((t : ℝ) ^ 2 / (k - t : ℕ)) ^ i *
    exp (2 * k * (1 / 2 : ℝ) ^ (2 * t - i))
  have hS' : S ≤ 1 / w + 7 * z := hS.trans (by linarith)
  have hS0 : 0 ≤ S := by
    refine sum_nonneg fun i _ => ?_
    have : (0 : ℝ) ≤ (t : ℝ) ^ 2 / (k - t : ℕ) := by positivity
    positivity
  have h1 : 1 / s172α t ^ (2 * t) * S ≤ 1 / w * (1 / w + 7 * z) := by
    gcongr
  have h2 : 1 / w * (1 / w + 7 * z) ≤ 1 + 11 * z := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hw, div_add' _ _ _ hw.ne',
      div_le_iff₀ hw]
    simp only [w]
    nlinarith [mul_nonneg hz0 hz0, mul_nonneg (mul_nonneg hz0 hz0) hz0]
  linarith

end

/-- The parameters as functions of `k`. -/
def s172tk (k : ℕ) : ℕ := Nat.log 2 k + 3 - 2 * Nat.log 2 (Nat.log 2 k)
/-- `j = 2^{c-12}`. -/
def s172jk (k : ℕ) : ℕ := 2 ^ (Nat.log 2 (Nat.log 2 k) - 12)
/-- `g = 3ℓ`. -/
def s172gk (k : ℕ) : ℕ := 3 * Nat.log 2 k

/-- The parameters satisfy `s172Hyp`. -/
lemma s172_hyp_of {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) :
    s172Hyp k (Nat.log 2 k) (Nat.log 2 (Nat.log 2 k)) := by
  have hl0 : Nat.log 2 k ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
  have hk0 : k ≠ 0 := by intro h0; rw [h0] at hl0; simp at hl0
  exact ⟨Nat.pow_log_le_self 2 hk0, Nat.lt_pow_succ_log_self (by norm_num) k,
    Nat.pow_log_le_self 2 hl0, Nat.lt_pow_succ_log_self (by norm_num) _, hk⟩

/-- **The explicit bound of (a)** at `p = 1/2`, without loops: for `c = ⌊log₂ ⌊log₂ k⌋⌋ ≥ 32`
the probability that a uniform labelled frame has no proper congruence with a sink-free quotient
is at most `20 · 2^{-c}`. -/
theorem s172_noGood_le {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ¬ s172Good (s172tk k) (s172jk k) (s172gk k) e) ≤
      20 * (1 / 2 : ℝ) ^ Nat.log 2 (Nat.log 2 k) := by
  have h := s172_hyp_of hk
  set ℓ := Nat.log 2 k
  set c := Nat.log 2 ℓ
  obtain ⟨hk1, hk2, hl1, hl2, hc⟩ := id h
  have ht := s172_t_ge h
  have hcP := s172_cP h
  have hR := s172_R_le h
  have hη := s172_eta_le h
  set z := (1 / 2 : ℝ) ^ c
  have hz0 : 0 ≤ z := by positivity
  have hz : z ≤ 1 / 64 := by
    have := s172_half_le (show 6 ≤ c by omega); norm_num at this ⊢; exact this
  have hU : 2 ^ (c - 12) ≤ ℓ + 3 - 2 * c := by
    have : 2 ^ c = 2 ^ 12 * 2 ^ (c - 12) := s172_P h
    omega
  have htk : ℓ + 3 - 2 * c ≤ k := by
    have := Nat.lt_pow_self (n := ℓ) (a := 2) (by norm_num)
    omega
  have hb := s172_bound_good (k := k) (t := ℓ + 3 - 2 * c) (j := 2 ^ (c - 12)) (g := 3 * ℓ)
    htk hU (by linarith)
  refine hb.trans ?_
  set η := s172η k (ℓ + 3 - 2 * c) (2 ^ (c - 12)) (3 * ℓ)
  set R := s172R k (ℓ + 3 - 2 * c)
  have hw : 0 < 1 - 3 * z := by linarith
  have h1 : (1 - 3 * z) ^ 2 ≤ (1 - η) ^ 2 := pow_le_pow_left₀ hw.le (by linarith) 2
  have h2 : R / (1 - η) ^ 2 ≤ (1 + 12 * z) / (1 - 3 * z) ^ 2 := by
    calc R / (1 - η) ^ 2 ≤ (1 + 12 * z) / (1 - η) ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have h3 : (1 + 12 * z) / (1 - 3 * z) ^ 2 ≤ 1 + 20 * z := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hz0 hz0, mul_nonneg (mul_nonneg hz0 hz0) hz0]
  linarith

/-- The parameters satisfy the hypotheses of `s172_SC_of_good`. -/
lemma s172_params {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) :
    1 ≤ s172tk k ∧ 1 ≤ s172jk k ∧ s172jk k ≤ s172tk k ∧ 2 ≤ s172gk k := by
  have h := s172_hyp_of hk
  have ht := s172_t_ge h
  have hP := s172_P h
  obtain ⟨-, -, hl1, -, hc⟩ := id h
  refine ⟨by unfold s172tk; omega, Nat.one_le_two_pow, ?_, by unfold s172gk; omega⟩
  unfold s172tk s172jk
  omega

/-- The explicit bound of (a) for `¬ s172SC`. -/
theorem s172_noSC_le {k : ℕ} (hk : 32 ≤ Nat.log 2 (Nat.log 2 k)) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ¬ s172SC e) ≤
      20 * (1 / 2 : ℝ) ^ Nat.log 2 (Nat.log 2 k) := by
  obtain ⟨h1, h2, h3, h4⟩ := s172_params hk
  exact (pr_mono (by norm_num) (by norm_num) fun e h hg =>
    h (s172_SC_of_good h1 h2 h3 h4 hg)).trans (s172_noGood_le hk)

lemma s172_log_tendsto : Filter.Tendsto (Nat.log 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  exact fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by norm_num) ha⟩

/-- **Theorem 172(a)** at `p = 1/2` without loops (the eventual form): the probability that a
uniform labelled frame with `k` non-central points has no proper congruence with a sink-free
quotient tends to `0`. -/
theorem s172_noSC_tendsto :
    Filter.Tendsto (fun k => pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ¬ s172SC e))
      Filter.atTop (nhds 0) := by
  have hc := s172_log_tendsto.comp s172_log_tendsto
  have hz : Filter.Tendsto (fun k => 20 * (1 / 2 : ℝ) ^ Nat.log 2 (Nat.log 2 k))
      Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp hc
    simpa using this.const_mul 20
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
  · exact Filter.Eventually.of_forall fun k => pr_nonneg (by norm_num) (by norm_num) _
  · have : ∀ᶠ k in Filter.atTop, 32 ≤ Nat.log 2 (Nat.log 2 k) :=
      Filter.tendsto_atTop.1 hc 32
    exact this.mono fun k hk => s172_noSC_le hk


end Modal
