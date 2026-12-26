import Maths.Statements.S193Arith

/-!
# S194(b), the parameters (monograph Theorem 10.36(b))

The book's parameters, with `⌈log₂ x⌉ = Nat.clog 2 x`: `s = ⌈log₂ k⌉ + 14` (`s194s`),
`r = ⌈log₂ s⌉ + 3` (`s194r`), `n = k - r`, for `k ≥ 2^16`.

* `s194_params`: `30 ≤ s`, `8 ≤ r`, `8s ≤ 2^r`, `r ≤ s`, `4r ≤ k`, `s + 2 ≤ n`,
  `2^14 k ≤ 2^s`.
* `s194_choose_le`: `256 (1 + r + C(r,2) + C(r,3)) ≤ 93 · 2^r` for `r ≥ 8` (the book's
  `q ≤ q(8) = 93/256`, by Pascal's rule); `s194_le3`: the maps `V → Bool` with at most three ones
  are at most `1 + r + C(r,2) + C(r,3)`.
* `s194_miss_small`: `s n (1 - 2^{-(r+2)})^n ≤ 1/2`, the union bound over the pairs `(j, w)` of
  the probability that `w` misses the cell of `a_j` (`s194_card_miss`: the factor
  `1 - 1/(4τ) ≤ 1 - 2^{-(r+2)}` as `τ ≤ 2^r`). Two cases: `s ≤ 32` (then `r = 8`), and `s ≥ 33`
  (then `k > 2^{s-15} ≥ 128 s² + 65 s`). The book uses Chernoff bounds for the sizes of the cells
  and `n π ≥ 6 log k`.
* `s194_r_log`: `r ≤ log₂ log₂ k + 5` (for (c)).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-- `s = ⌈log₂ k⌉ + 14`. -/
def s194s (k : ℕ) : ℕ := Nat.clog 2 k + 14

/-- `r = ⌈log₂ s⌉ + 3`. -/
def s194r (k : ℕ) : ℕ := Nat.clog 2 (s194s k) + 3

/-- `2^{clog x - 1} < x` and `x ≤ 2^{clog x}`, `2^{clog x} < 2x`. -/
lemma s194_clog {x : ℕ} (hx : 2 ≤ x) :
    x ≤ 2 ^ Nat.clog 2 x ∧ 2 ^ Nat.clog 2 x < 2 * x ∧ 1 ≤ Nat.clog 2 x := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) x
  have h2 : 2 ^ (Nat.clog 2 x - 1) < x := Nat.pow_pred_clog_lt_self 2 (x := x) (by omega)
  have h3 : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := by
    rw [← pow_succ']; congr 1; omega
  exact ⟨h1, by omega, h3⟩

/-- `128 s² + 65 s ≤ 2^{s-15}` for `s ≥ 33`. -/
lemma s194_poly {s : ℕ} (hs : 33 ≤ s) : 128 * s ^ 2 + 65 * s ≤ 2 ^ (s - 15) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 15 = (n - 15) + 1 := by omega
    rw [e, pow_succ 2 (n - 15)]
    have : 128 * (n + 1) ^ 2 + 65 * (n + 1) ≤ 2 * (128 * n ^ 2 + 65 * n) := by nlinarith
    omega

/-- From `c (q₀ + 1) ≤ 2^{q₀}`: `c (q + 1) ≤ 2^q` for `q ≥ q₀`. -/
lemma s194_lin_exp {c q0 : ℕ} (h0 : c * (q0 + 1) ≤ 2 ^ q0) : ∀ q, q0 ≤ q → c * (q + 1) ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact h0
  | succ n _ ih =>
    rw [pow_succ]
    have : c * (n + 1 + 1) ≤ 2 * (c * (n + 1)) := by nlinarith
    omega

/-- **The parameters.** -/
lemma s194_params {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    30 ≤ s194s k ∧ 8 ≤ s194r k ∧ 8 * s194s k ≤ 2 ^ s194r k ∧ s194r k ≤ s194s k ∧
      4 * s194r k ≤ k ∧ s194s k + 2 ≤ k - s194r k ∧ 2 ^ 14 * k ≤ 2 ^ s194s k ∧
      2 ^ (s194s k - 15) < k := by
  obtain ⟨hk1, hk2, hk3⟩ := s194_clog (x := k) (by omega)
  set L := Nat.clog 2 k with hL
  have hL16 : 16 ≤ L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs : s194s k = L + 14 := rfl
  obtain ⟨hs1, hs2, hs3⟩ := s194_clog (x := s194s k) (by rw [hs]; omega)
  set c := Nat.clog 2 (s194s k) with hc
  have hr : s194r k = c + 3 := rfl
  have hc5 : 5 ≤ c := by
    by_contra h
    have : 2 ^ c ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- `c ≤ s - 4`, via `2^{c-1} < s ≤ 2^{s-4}`
  have hcs : c + 4 ≤ s194s k := by
    have h1 : 2 ^ (c - 1) < s194s k := Nat.pow_pred_clog_lt_self 2 (x := s194s k) (by omega)
    have h2 : s194s k ≤ 2 ^ (s194s k - 4) := by
      have hh : ∀ j, 8 ≤ j → j ≤ 2 ^ (j - 4) := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          have e : n + 1 - 4 = (n - 4) + 1 := by omega
          rw [e, pow_succ]
          have : 1 ≤ 2 ^ (n - 4) := Nat.one_le_two_pow
          omega
      exact hh _ (by omega)
    have h3 : 2 ^ (c - 1) < 2 ^ (s194s k - 4) := lt_of_lt_of_le h1 h2
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  -- `2^{L-1} < k` and `4 (L + 14) ≤ 2^{L-1}`
  have hk4 : 2 ^ (L - 1) < k := Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)
  have hpow : 4 * (L + 14) + 4 ≤ 2 ^ (L - 1) := by
    have hh : ∀ j, 15 ≤ j → 4 * (j + 15) + 4 ≤ 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ n hn ih => rw [pow_succ]; omega
    have := hh (L - 1) (by omega)
    have e : L - 1 + 15 = L + 14 := by omega
    rw [e] at this
    omega
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hr, pow_add]; omega
  · rw [hs, pow_add, mul_comm]; exact Nat.mul_le_mul_right _ hk1
  · rw [hs, show L + 14 - 15 = L - 1 by omega]; exact hk4

/-- `256 (1 + r + C(r,2) + C(r,3)) ≤ 93 · 2^r` for `r ≥ 8`. -/
lemma s194_choose_le {r : ℕ} (hr : 8 ≤ r) :
    256 * (1 + r + r.choose 2 + r.choose 3) ≤ 93 * 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have h2 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have h3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
    rw [h2, h3, pow_succ]
    omega

/-- At most `1 + r + C(r,2) + C(r,3)` maps `V → Bool` have at most three ones. -/
lemma s194_le3 (V : Type*) [Fintype V] [DecidableEq V] :
    (univ.filter fun p : V → Bool => (univ.filter fun v => p v = true).card ≤ 3).card ≤
      1 + Fintype.card V + (Fintype.card V).choose 2 + (Fintype.card V).choose 3 := by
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
  refine (hsub.trans card_biUnion_le).trans (le_of_eq ?_)
  simp only [card_powersetCard, card_univ, sum_range_succ, sum_range_zero,
    Nat.choose_zero_right, Nat.choose_one_right]

/-- `(1 - 1/M)^n ≤ (1/2)^{⌊n/M⌋}`. -/
lemma s194_pow_half {M n : ℕ} (hM : 1 ≤ M) :
    (1 - 1 / (M : ℝ)) ^ n ≤ (1 / 2) ^ (n / M) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hM'
  have h1 : (1 - 1 / (M : ℝ)) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hexp : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
    have := one_sub_div_pow_le_exp_neg (n := M) (t := 1) hM'
    refine this.trans ?_
    rw [exp_neg, ← one_div]
    have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) this
  calc (1 - 1 / (M : ℝ)) ^ n ≤ (1 - 1 / (M : ℝ)) ^ (M * (n / M)) :=
        pow_le_pow_of_le_one h0 h1 (Nat.mul_div_le n M)
    _ = ((1 - 1 / (M : ℝ)) ^ M) ^ (n / M) := by rw [pow_mul]
    _ ≤ (1 / 2) ^ (n / M) := pow_le_pow_left₀ (pow_nonneg h0 _) hexp _

/-- **The union bound for (E3)**: `s n (1 - 2^{-(r+2)})^n ≤ 1/2`. -/
lemma s194_miss_small {k : ℕ} (hk : 2 ^ 16 ≤ k) :
    (s194s k : ℝ) * ((k - s194r k : ℕ) : ℝ) *
      (1 - 1 / ((2 ^ (s194r k + 2) : ℕ) : ℝ)) ^ (k - s194r k) ≤ 1 / 2 := by
  obtain ⟨hs30, hr8, h8s, hrs, h4r, hsn, h14, hk15⟩ := s194_params hk
  set s := s194s k
  set r := s194r k
  set n := k - r
  set M := 2 ^ (r + 2)
  have hM : 1 ≤ M := Nat.one_le_two_pow
  set q := n / M
  have hnq : n < M * (q + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < M by omega)
    exact this
  -- the key: `2 s M (q + 1) ≤ 2^q`
  have hkey : 2 * s * M * (q + 1) ≤ 2 ^ q := by
    have hc := s194_clog (x := s) (by omega)
    have hrc : r = Nat.clog 2 s + 3 := rfl
    by_cases hs32 : s ≤ 32
    · -- `r = 8`, `M = 1024`, `q ≥ 63`
      have hc5 : Nat.clog 2 s = 5 := by
        have h1 : 2 ^ (Nat.clog 2 s - 1) < s := Nat.pow_pred_clog_lt_self 2 (x := s) (by omega)
        have h2 : Nat.clog 2 s ≤ 5 := by
          by_contra h
          have : 2 ^ 5 ≤ 2 ^ (Nat.clog 2 s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have h3 : 5 ≤ Nat.clog 2 s := by
          by_contra h
          have : 2 ^ Nat.clog 2 s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
      have hM1024 : M = 1024 := by simp only [M, hrc, hc5]; norm_num
      have hq63 : 63 ≤ q := by
        have : 63 * M ≤ n := by rw [hM1024]; omega
        exact (Nat.le_div_iff_mul_le (by omega)).2 this
      have := s194_lin_exp (c := 2 ^ 16) (q0 := 63) (by norm_num) q hq63
      calc 2 * s * M * (q + 1) ≤ 2 * 32 * 1024 * (q + 1) := by rw [hM1024]; gcongr
        _ = 2 ^ 16 * (q + 1) := by norm_num
        _ ≤ 2 ^ q := this
    · -- `M ≤ 64 s`, `q ≥ 2s + 1`
      push Not at hs32
      have hM64 : M ≤ 64 * s := by
        have : M = 32 * 2 ^ Nat.clog 2 s := by
          simp only [M, hrc]; rw [show Nat.clog 2 s + 3 + 2 = 5 + Nat.clog 2 s by omega,
            pow_add]; norm_num
        omega
      have hP := s194_poly (s := s) (by omega)
      have hn : 64 * s * (2 * s + 1) ≤ n := by
        have : 64 * s * (2 * s + 1) = 128 * s ^ 2 + 64 * s := by ring
        rw [this]
        have hk' : 2 ^ (s - 15) + 1 ≤ k := hk15
        have hn' : n + r = k := Nat.sub_add_cancel (by omega)
        omega
      have hq : 2 * s + 1 ≤ q := by
        refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
        calc (2 * s + 1) * M ≤ (2 * s + 1) * (64 * s) := Nat.mul_le_mul_left _ hM64
          _ = 64 * s * (2 * s + 1) := by ring
          _ ≤ n := hn
      have hbase : 128 * s ^ 2 * (2 * s + 1 + 1) ≤ 2 ^ (2 * s + 1) := by
        have e : 2 ^ (2 * s + 1) = 2 ^ (s - 15) * 2 ^ (s + 16) := by
          rw [← pow_add]; congr 1; omega
        have h1 : 2 * s + 2 ≤ 2 ^ (s + 16) := by
          have := Nat.lt_two_pow_self (n := s)
          rw [pow_add]
          norm_num
          omega
        rw [e]
        calc 128 * s ^ 2 * (2 * s + 1 + 1) = (128 * s ^ 2) * (2 * s + 2) := by ring
          _ ≤ 2 ^ (s - 15) * 2 ^ (s + 16) := Nat.mul_le_mul (by omega) h1
      have := s194_lin_exp hbase q hq
      calc 2 * s * M * (q + 1) ≤ 2 * s * (64 * s) * (q + 1) := by gcongr
        _ = 128 * s ^ 2 * (q + 1) := by ring
        _ ≤ 2 ^ q := this
  -- conclude
  have hpow := s194_pow_half (n := n) hM
  have hn' : (n : ℝ) ≤ M * (q + 1) := by exact_mod_cast hnq.le
  have hkey' : (2 : ℝ) * s * M * (q + 1) ≤ 2 ^ q := by exact_mod_cast hkey
  have hh : (1 / 2 : ℝ) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  calc (s : ℝ) * n * (1 - 1 / (M : ℝ)) ^ n ≤ s * (M * (q + 1)) * (1 / 2) ^ q := by
        gcongr
        · have : (0 : ℝ) ≤ 1 - 1 / (M : ℝ) := by
            have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
            rw [sub_nonneg, div_le_one (by linarith)]; exact hM'
          exact pow_nonneg this _
    _ = (1 / 2) * ((2 * s * M * (q + 1)) * (1 / 2) ^ q) := by ring
    _ ≤ (1 / 2) * (2 ^ q * (1 / 2) ^ q) := by gcongr
    _ = 1 / 2 := by rw [mul_comm ((2 : ℝ) ^ q), hh, mul_one]

/-- `r ≤ log₂ log₂ k + 5` for `k ≥ 2^16`. -/
lemma s194_r_log {k : ℕ} (hk : 2 ^ 16 ≤ k) : (s194r k : ℝ) ≤ logb 2 (logb 2 k) + 5 := by
  obtain ⟨hs30, -, -, -, -, -, -, -⟩ := s194_params hk
  have hk1 : (65536 : ℝ) ≤ k := by exact_mod_cast hk
  set L := logb 2 (k : ℝ)
  have hL16 : 16 ≤ L := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hk1
    rwa [show (65536 : ℝ) = 2 ^ (16 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
      at this
  -- `s < L + 15`
  have hsL : (s194s k : ℝ) < L + 15 := by
    have h1 : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)
    have h2 : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) < k := by exact_mod_cast h1
    have h3 : ((Nat.clog 2 k - 1 : ℕ) : ℝ) < L := by
      rw [← rpow_natCast] at h2
      exact (lt_logb_iff_rpow_lt (by norm_num) (by positivity)).2 h2
    have h0 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
    have h4 : s194s k = (Nat.clog 2 k - 1) + 15 := by unfold s194s; omega
    rw [h4]; push_cast; linarith
  -- `clog s - 1 < log₂ s`
  have hs1 : 2 ^ (Nat.clog 2 (s194s k) - 1) < s194s k :=
    Nat.pow_pred_clog_lt_self 2 (x := s194s k) (by omega)
  have hs2 : ((2 : ℝ) ^ (Nat.clog 2 (s194s k) - 1)) < s194s k := by exact_mod_cast hs1
  have hspos : (0 : ℝ) < s194s k := by have : (30 : ℝ) ≤ s194s k := by exact_mod_cast hs30
                                       linarith
  have hs3 : ((Nat.clog 2 (s194s k) - 1 : ℕ) : ℝ) < logb 2 (s194s k) := by
    rw [← rpow_natCast] at hs2
    exact (lt_logb_iff_rpow_lt (by norm_num) hspos).2 hs2
  -- `log₂ s ≤ 1 + log₂ L`
  have hs4 : logb 2 (s194s k : ℝ) ≤ 1 + logb 2 L := by
    have : (s194s k : ℝ) ≤ 2 * L := by linarith
    have h := logb_le_logb_of_le (b := 2) (by norm_num) hspos this
    rw [logb_mul (by norm_num) (by linarith), logb_self_eq_one (by norm_num)] at h
    exact h
  have h0 : 1 ≤ Nat.clog 2 (s194s k) := Nat.clog_pos (by norm_num) (by omega)
  have hr : s194r k = (Nat.clog 2 (s194s k) - 1) + 4 := by unfold s194r; omega
  rw [hr]; push_cast; linarith

end Modal
