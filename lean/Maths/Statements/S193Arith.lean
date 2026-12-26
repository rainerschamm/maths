import Maths.Statements.S189Arith

/-!
# S193(b), the arithmetic (monograph Theorem 10.35(b), `thm:gadget-log-k`)

The numerical facts behind Theorem 193(b), for `k ≥ 2^10` and `m = ⌈log₂ k⌉ + 14`
(`Nat.clog 2 k + 14`):

* `s193_cube_le`: `m³ ≤ 2^{m-6}` for `m ≥ 24`; `s193_m_props`: `m ≥ 24`, `2^14 k ≤ 2^m`,
  `m³ < 512 k` (so `m³/40960 + 1 ≤ k/8`) and `m ≤ k`.
* `s193_le3`: the number of maps `V → Bool` with at most three ones is at most
  `1 + m + m²/2 + m³/6` (`|V| = m`); `s193_poly`: this is at most `m³/5` for `m ≥ 18`.
* `s193_amgm`: `2^{-2q} ≤ 1 - q` for `0 ≤ q ≤ 1/2` (the book's `1 - q ≥ 4^{-q}`), by the
  weighted inequality of the arithmetic and geometric means.
* `s193_regime1`: the two terms of regime 1 of the union bound of Theorem 189(b)
  (`s189_bad_count`), with `K₁` such that `2^14 k ≤ 2^{K₁}`, are at most `2^{-k/8}` together
  (the book's bound for regime 1).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-- `m³ ≤ 2^{m-6}` for `m ≥ 24`. -/
lemma s193_cube_le {m : ℕ} (hm : 24 ≤ m) : m ^ 3 ≤ 2 ^ (m - 6) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 6 = (n - 6) + 1 := by omega
    rw [e, pow_succ]
    have h1 : 24 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hn
    have h2 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have e1 : (n + 1) ^ 3 = n * (n * n) + 3 * (n * n) + 3 * n + 1 := by ring
      have e2 : 2 * n ^ 3 = n * (n * n) + n * (n * n) := by ring
      rw [e1, e2]
      nlinarith
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h2
      _ ≤ 2 * 2 ^ (n - 6) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n - 6) * 2 := by ring

/-- The parameters of Theorem 193: `m = ⌈log₂ k⌉ + 14`. -/
lemma s193_m_props {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    24 ≤ Nat.clog 2 k + 14 ∧ 2 ^ 14 * k ≤ 2 ^ (Nat.clog 2 k + 14) ∧
      (Nat.clog 2 k + 14) ^ 3 < 512 * k ∧ Nat.clog 2 k + 14 ≤ k := by
  set L := Nat.clog 2 k with hL
  have hL1 : k ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) k
  have hL2 : 2 ^ (L - 1) < k := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hL10 : 10 ≤ L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hLe : 2 ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [pow_add, mul_comm]; exact Nat.mul_le_mul_right _ hL1
  · have h := s193_cube_le (m := L + 14) (by omega)
    have e : L + 14 - 6 = (L - 1) + 9 := by omega
    rw [e, pow_add] at h
    calc (L + 14) ^ 3 ≤ 2 ^ (L - 1) * 2 ^ 9 := h
      _ < k * 2 ^ 9 := Nat.mul_lt_mul_of_pos_right hL2 (by positivity)
      _ = 512 * k := by ring
  · have h2 : L + 14 < 2 ^ (L - 1) := by
      have : L + 15 ≤ 2 ^ (L - 1) := by
        have hh : ∀ j, 9 ≤ j → j + 16 ≤ 2 ^ j := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ n hn ih => rw [pow_succ]; omega
        have := hh (L - 1) (by omega)
        omega
      omega
    omega

open Classical in
/-- At most `1 + m + m²/2 + m³/6` maps `V → Bool` have at most three ones. -/
lemma s193_le3 (V : Type*) [Fintype V] :
    ((univ.filter fun p : V → Bool => (univ.filter fun v => p v = true).card ≤ 3).card : ℝ) ≤
      1 + Fintype.card V + (Fintype.card V : ℝ) ^ 2 / 2 + (Fintype.card V : ℝ) ^ 3 / 6 := by
  set m := Fintype.card V
  have hsub : ((univ.filter fun p : V → Bool => (univ.filter fun v => p v = true).card ≤ 3).card)
      ≤ ((range 4).biUnion fun i => powersetCard i (univ : Finset V)).card := by
    refine card_le_card_of_injOn (fun p => univ.filter fun v => p v = true) ?_ ?_
    · intro p hp
      have hp' := (mem_filter.1 hp).2
      simp only [coe_biUnion, coe_range, Set.mem_iUnion, mem_coe, mem_powersetCard,
        subset_univ, true_and, Set.mem_Iio]
      exact ⟨_, by omega, rfl⟩
    · intro p _ p' _ h
      funext v
      have := congrArg (fun s : Finset V => v ∈ s) h
      simp only [mem_filter, mem_univ, true_and] at this
      cases hp : p v <;> cases hp' : p' v <;> simp_all
  have h2 := hsub.trans card_biUnion_le
  have h3 : ((∑ i ∈ range 4, (powersetCard i (univ : Finset V)).card : ℕ) : ℝ) ≤
      1 + m + (m : ℝ) ^ 2 / 2 + (m : ℝ) ^ 3 / 6 := by
    simp only [card_powersetCard, card_univ]
    simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right]
    push_cast
    have c2 := Nat.choose_le_pow_div (α := ℝ) 2 m
    have c3 := Nat.choose_le_pow_div (α := ℝ) 3 m
    norm_num [Nat.factorial] at c2 c3
    linarith
  exact (Nat.cast_le.2 h2).trans h3

/-- `1 + m + m²/2 + m³/6 ≤ m³/5` for `m ≥ 18`. -/
lemma s193_poly {m : ℝ} (hm : 18 ≤ m) : 1 + m + m ^ 2 / 2 + m ^ 3 / 6 ≤ m ^ 3 / 5 := by
  nlinarith [sq_nonneg m, mul_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < m)]

/-- `2^{-2q} ≤ 1 - q` for `0 ≤ q ≤ 1/2`. -/
lemma s193_amgm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) : (2 : ℝ) ^ (-(2 * q)) ≤ 1 - q := by
  have h := geom_mean_le_arith_mean2_weighted (w₁ := 2 * q) (w₂ := 1 - 2 * q) (p₁ := 1 / 2)
    (p₂ := 1) (by linarith) (by linarith) (by norm_num) (by norm_num) (by ring)
  rw [one_rpow, mul_one, div_rpow (by norm_num) (by norm_num), one_rpow, one_div,
    ← rpow_neg (by norm_num)] at h
  linarith

/-- **Regime 1 of Theorem 189(b) is at most `2^{-k/8}`**, for `k ≥ 2^10`, `n ≤ k` and
`2^14 k ≤ 2^{K₁}`. -/
theorem s193_regime1 {m n K1 : ℕ} (hk : 1024 ≤ m + n) (hK1 : 2 ^ 14 * (m + n) ≤ 2 ^ K1) :
    ((1 + ((m : ℝ) + n + 2) * s189c0 ^ (m + n)) ^ n - 1) +
      (1 / 2) ^ (m + n) * (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
      (2 : ℝ) ^ (-(((m + n : ℕ) : ℝ) / 8)) := by
  set k := m + n with hkdef
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hkc : ((m : ℝ) + n) = k := by rw [hkdef]; push_cast; ring
  have hnk : (n : ℝ) ≤ k := by rw [← hkc]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hC := s189_C_le hk
  set C := s189c0 ^ k with hCdef
  have hC0 : 0 ≤ C := pow_nonneg s189c0_nonneg _
  have hK1r : (2 : ℝ) ^ 14 * k ≤ 2 ^ K1 := by exact_mod_cast hK1
  clear_value C
  -- term A
  have hA : (1 + ((m : ℝ) + n + 2) * C) ^ n - 1 ≤ 4 * (k : ℝ) ^ 2 * C := by
    rw [hkc]
    have hna : (n : ℝ) * ((k + 2) * C) ≤ 2 / (2 ^ 10 * (k : ℝ) ^ 3) := by
      calc (n : ℝ) * ((k + 2) * C) ≤ k * ((k + k) * (1 / (2 ^ 10 * (k : ℝ) ^ 5))) := by
            gcongr; linarith
        _ = 2 / (2 ^ 10 * (k : ℝ) ^ 3) := by field_simp; ring
    have hle1 : 2 / (2 ^ 10 * (k : ℝ) ^ 3) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      rw [div_le_one (by positivity)]; norm_num; linarith
    refine (s189_one_add_pow (mul_nonneg (by positivity) hC0) (hna.trans hle1)).trans ?_
    calc 2 * ((n : ℝ) * ((k + 2) * C)) ≤ 2 * (k * ((k + k) * C)) := by gcongr; linarith
      _ = 4 * (k : ℝ) ^ 2 * C := by ring
  -- term B
  have hB : (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
      C := by
    rw [hkc]
    have hb : ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) ≤ 1 / 4 := by
      rw [one_div_pow, show ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2 ^ K1)) = (k + 1) * 2 ^ 11 / 2 ^ K1
        by ring, div_le_iff₀ (by positivity)]
      linarith
    have hbase : (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ≤ 11 / 8 := by linarith
    have h0 : (0 : ℝ) ≤ 1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) := by positivity
    have h1 : (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
        (11 / 16) ^ k := by
      calc (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n
          ≤ (1 / 2) ^ k * (11 / 8) ^ n := by gcongr
        _ ≤ (1 / 2) ^ k * (11 / 8) ^ k := by
            gcongr
            · norm_num
            · omega
        _ = (11 / 16) ^ k := by rw [← mul_pow]; norm_num
    have h2 : ((11 / 16 : ℝ) ^ k) ≤ C := by
      refine (pow_le_pow_iff_left₀ (by positivity) hC0 (n := 4) (by norm_num)).1 ?_
      rw [hCdef, ← pow_mul, ← pow_mul, mul_comm k 4, pow_mul, pow_mul, s189c0_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    exact h1.trans h2
  -- `(4k² + 1) C ≤ 2^{-k/8}`
  set u : ℝ := (2 : ℝ) ^ (-((k : ℝ) / 8)) with hu
  have hu0 : 0 < u := by positivity
  have hu8 : u ^ 8 = (1 / 2) ^ k := by
    rw [hu, ← rpow_natCast, ← rpow_mul (by norm_num)]
    rw [show -((k : ℝ) / 8) * ((8 : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring, rpow_neg
      (by norm_num), rpow_natCast, one_div_pow, one_div]
  have hC8 : C ^ 8 = (1 / 4) ^ k := by
    rw [hCdef, ← pow_mul, mul_comm, pow_mul, show 8 = 4 * 2 by rfl, pow_mul, s189c0_pow]
    norm_num
  have hP := s189_pow_poly hk
  have hfin : (4 * (k : ℝ) ^ 2 + 1) * C ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0.le (n := 8) (by norm_num)).1 ?_
    rw [mul_pow, hC8, hu8]
    have h5 : (4 * (k : ℝ) ^ 2 + 1) ^ 8 ≤ 2 ^ k := by
      have h51 : 4 * (k : ℝ) ^ 2 + 1 ≤ 5 * (k : ℝ) ^ 2 := by nlinarith
      have h52 : (5 * (k : ℝ) ^ 2) ^ 8 ≤ 2 ^ 40 * (k : ℝ) ^ 20 := by
        rw [show (5 * (k : ℝ) ^ 2) ^ 8 = 390625 * (k : ℝ) ^ 16 by ring]
        have : (k : ℝ) ^ 16 ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h0 : (0 : ℝ) ≤ (k : ℝ) ^ 16 := by positivity
        nlinarith
      calc (4 * (k : ℝ) ^ 2 + 1) ^ 8 ≤ (5 * (k : ℝ) ^ 2) ^ 8 := by gcongr
        _ ≤ 2 ^ 40 * (k : ℝ) ^ 20 := h52
        _ ≤ 2 ^ k := hP
    have e1 : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have e2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e1]
    have hh : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    calc (4 * (k : ℝ) ^ 2 + 1) ^ 8 * ((1 / 2) ^ k * (1 / 2) ^ k)
        ≤ 2 ^ k * ((1 / 2) ^ k * (1 / 2) ^ k) := by gcongr
      _ = (1 / 2) ^ k := by rw [← mul_assoc, mul_comm ((2 : ℝ) ^ k), e2, one_mul]
  have : ((1 + ((m : ℝ) + n + 2) * C) ^ n - 1) +
      (1 / 2) ^ k * (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤ u := by
    nlinarith
  simpa [hkdef] using this

end Modal
