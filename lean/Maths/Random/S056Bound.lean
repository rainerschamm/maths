import Maths.Random.S056First
import Maths.Random.S056Gamma

/-!
# S56 / S55(b), part 3: the first moment is small where the lattice misses the window

Let `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`) and `U_k = n q^k`. Suppose the lattice
`{U_k / L}` has a gap around the window `[1/e, γ₊]`: for some `m`,

  `b L ≤ U_m`  and  `U_{m+1} ≤ a L`,   with `a e < 1` and `b ≥ 5` (later `b > γ₊`).

Then (`s056_bound_at`), for `L ≥ 2/ρ` and `log L ≤ (1 - ρ) L` (`ρ = (1 + a e)/2`,
`θ = a e/ρ < 1`):

  `Pr(𝒢_n ↠ 221) ≤ e L e^{-L} + e · exp(L Φ₁(b)) + exp(ρ L log θ)/(1 - θ)`   (`s056F a b L`).

The three terms come from the sizes `k < m` (`A = n`, `r = q` in `s056_first_moment`: the
class is far too large for `Z(C)` to be non-empty), `k = m` (`A = γ^L`, `r = 1/γ`,
`γ = U_m/L`: the exponent is exactly `Φ₁(γ) ≤ Φ₁(b)`) and `k > m` (too few independent
sets: `C(n,k) q^{k²} ≤ (e U_k/k)^k ≤ θ^k`). The bound tends to `0` as `L → ∞` when
`Φ₁(b) < 0` (`s056_F_tendsto`).

Differences from the book's proof of Theorem 55(b): no `O(log² L)` corrections (the term for
`k = m` is at most `e · exp(L Φ₁(γ))`), and the sizes `k < m` are handled by one crude bound
instead of steps 1, 2, 4 of Theorem 52(b).
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## Real-number lemmas -/

lemma s056_choose_le {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ ((n : ℝ) * q ^ k) ^ k / (k.factorial : ℝ) := by
  have h := Nat.choose_le_pow_div (α := ℝ) k n
  have e : ((n : ℝ) * q ^ k) ^ k / (k.factorial : ℝ) =
      (n : ℝ) ^ k / k.factorial * q ^ (k ^ 2) := by
    rw [mul_pow, ← pow_mul, sq]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hq _)

lemma s056_pow_fact_le {U s : ℝ} (hU : 0 ≤ U) (hs : 0 < s) (k : ℕ) :
    U ^ k / (k.factorial : ℝ) ≤ (U / s) ^ k * Real.exp s := by
  have h1 : s ^ k / (k.factorial : ℝ) ≤ Real.exp s := by
    have := Real.sum_le_exp_of_nonneg hs.le (k + 1)
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun i => s ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.self_mem_range_succ k)
  have e : U ^ k / (k.factorial : ℝ) = (U / s) ^ k * (s ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma s056_mul_pow_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (m : ℕ) :
    (m : ℝ) * q ^ m ≤ 1 := by
  have h1 : q ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hq0 hq m
  have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc (m : ℝ) * q ^ m ≤ 2 ^ m * (1 / 2 : ℝ) ^ m :=
        mul_le_mul h2 h1 (pow_nonneg hq0 _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- `(q^k r + 1 - q^k)^{n-k} ≤ exp(1 - (1 - r) n q^k)`. -/
lemma s056_factor_le {q r : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {n k : ℕ} (hkn : k ≤ n) :
    (q ^ k * r + (1 - q ^ k)) ^ (n - k) ≤ Real.exp (-((1 - r) * ((n : ℝ) * q ^ k)) + 1) := by
  have hqk0 : 0 ≤ q ^ k := by positivity
  have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  have hx0 : 0 ≤ q ^ k * (1 - r) := mul_nonneg hqk0 (by linarith)
  have hx1 : q ^ k * (1 - r) ≤ 1 := by nlinarith
  have e : q ^ k * r + (1 - q ^ k) = 1 - q ^ k * (1 - r) := by ring
  rw [e]
  refine (s055_qpow_le_exp hx0 hx1 (n - k)).trans (Real.exp_le_exp.2 ?_)
  rw [Nat.cast_sub hkn]
  have hk := s056_mul_pow_le_one hq0.le hq k
  have h1 : (1 - r) * ((k : ℝ) * q ^ k) ≤ 1 := by
    have h0 : 0 ≤ (k : ℝ) * q ^ k := by positivity
    nlinarith
  have e2 : -(q ^ k * (1 - r)) * ((n : ℝ) - k) =
      -((1 - r) * ((n : ℝ) * q ^ k)) + (1 - r) * ((k : ℝ) * q ^ k) := by ring
  rw [e2]
  linarith

lemma s056_exp_nat (k : ℕ) : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
  rw [← Real.exp_natCast_mul, mul_one]

/-- The sizes above the gap: `C(n,k) q^{k²} ≤ θ^k` when `e n q^k ≤ θ k`. -/
lemma s056_tail_term {q θ : ℝ} (hq : 0 ≤ q) {n k : ℕ} (hk : 1 ≤ k)
    (h : Real.exp 1 * ((n : ℝ) * q ^ k) ≤ θ * k) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ θ ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hU : 0 ≤ (n : ℝ) * q ^ k := by positivity
  refine (s056_choose_le hq n k).trans ((s056_pow_fact_le hU hk0 k).trans ?_)
  rw [s056_exp_nat, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
  linarith

/-- The sizes below the gap. -/
lemma s056_head_term {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) {n k : ℕ} (hn : 1 ≤ n)
    (hkn : k ≤ n) :
    (n.choose k : ℝ) * (q ^ (k ^ 2) * n * (q ^ k * q + (1 - q ^ k)) ^ (n - k)) ≤
      2 ^ k * n * Real.exp (1 - (1 / 2 - q) * ((n : ℝ) * q ^ k)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : 0 < (n : ℝ) * q ^ k := by positivity
  have h1 := (s056_choose_le hq0.le n k).trans (s056_pow_fact_le hU.le (half_pos hU) k)
  have h2 := s056_factor_le hq0 hq hq0.le (by linarith) hkn (r := q)
  have e2 : ((n : ℝ) * q ^ k / ((n : ℝ) * q ^ k / 2)) ^ k = 2 ^ k := by
    congr 1; field_simp
  rw [e2] at h1
  have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  have hbase : 0 ≤ q ^ k * q + (1 - q ^ k) := by
    have : 0 ≤ q ^ k * q := by positivity
    linarith
  calc (n.choose k : ℝ) * (q ^ (k ^ 2) * n * (q ^ k * q + (1 - q ^ k)) ^ (n - k))
      = ((n.choose k : ℝ) * q ^ (k ^ 2)) * n * (q ^ k * q + (1 - q ^ k)) ^ (n - k) := by ring
    _ ≤ (2 ^ k * Real.exp ((n : ℝ) * q ^ k / 2)) * n *
          Real.exp (-((1 - q) * ((n : ℝ) * q ^ k)) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hn0.le) h2 (pow_nonneg hbase _)
          (by positivity)
    _ = 2 ^ k * n * Real.exp (1 - (1 / 2 - q) * ((n : ℝ) * q ^ k)) := by
        rw [show (2 : ℝ) ^ k * Real.exp ((n : ℝ) * q ^ k / 2) * n *
            Real.exp (-((1 - q) * ((n : ℝ) * q ^ k)) + 1) =
          2 ^ k * n * (Real.exp ((n : ℝ) * q ^ k / 2) *
            Real.exp (-((1 - q) * ((n : ℝ) * q ^ k)) + 1)) by ring, ← Real.exp_add]
        congr 2; ring

/-- The size at the lower end of the gap: the exponent is `Φ₁(γ)`, `γ = n q^m / L`. -/
lemma s056_mid_term {q L : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hmL : (m : ℝ) ≤ L) (hLU : L ≤ (n : ℝ) * q ^ m) :
    (n.choose m : ℝ) * (q ^ (m ^ 2) * Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) *
      (q ^ m * Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) + (1 - q ^ m)) ^ (n - m)) ≤
      Real.exp 1 * Real.exp (L * s200Φ ((n : ℝ) * q ^ m / L)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL0 : 0 < L := lt_of_lt_of_le hm0 hmL
  have hU0 : 0 < (n : ℝ) * q ^ m := lt_of_lt_of_le hL0 hLU
  have h1 := (s056_choose_le hq0.le n m).trans (s056_pow_fact_le hU0.le hm0 m)
  set U := (n : ℝ) * q ^ m with hU
  have hγ1 : 1 ≤ U / L := by rw [le_div_iff₀ hL0]; linarith
  have hγ0 : 0 < U / L := by linarith
  have hlg : 0 ≤ Real.log (U / L) := Real.log_nonneg hγ1
  have h1' : (U / m) ^ m * Real.exp m ≤ Real.exp (L * Real.log (U / L) + L) := by
    have hUm : 0 < U / m := div_pos hU0 hm0
    have e : (U / m) ^ m = Real.exp (m * Real.log (U / m)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hUm]
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log (U / m) = Real.log (U / L) + Real.log (L / m) := by
      rw [← Real.log_mul hγ0.ne' (div_pos hL0 hm0).ne']; congr 1; field_simp
    have hl2 : Real.log (L / m) ≤ L / m - 1 := Real.log_le_sub_one_of_pos (div_pos hL0 hm0)
    have hmm : (m : ℝ) * (L / m - 1) = L - m := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hl2 hm0.le
    have h4 := mul_le_mul_of_nonneg_right hmL hlg
    rw [hlog]
    nlinarith
  have hr : Real.exp (-Real.log (U / L)) = 1 / (U / L) := by
    rw [Real.exp_neg, Real.exp_log hγ0, one_div]
  have hr1 : Real.exp (-Real.log (U / L)) ≤ 1 := by
    rw [hr, div_le_one hγ0]; exact hγ1
  have h2 := s056_factor_le hq0 hq (Real.exp_pos _).le hr1 hmn (n := n) (k := m)
  rw [← hU] at h2
  have hqk1 : q ^ m ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  have hbase : 0 ≤ q ^ m * Real.exp (-Real.log (U / L)) + (1 - q ^ m) := by
    have : 0 ≤ q ^ m * Real.exp (-Real.log (U / L)) := by positivity
    linarith
  have e3 : (1 - 1 / (U / L)) * U = U - L := by field_simp
  have e4 : L * (U / L) = U := by field_simp
  calc (n.choose m : ℝ) * (q ^ (m ^ 2) * Real.exp (L * Real.log (U / L)) *
        (q ^ m * Real.exp (-Real.log (U / L)) + (1 - q ^ m)) ^ (n - m))
      = ((n.choose m : ℝ) * q ^ (m ^ 2)) * Real.exp (L * Real.log (U / L)) *
        (q ^ m * Real.exp (-Real.log (U / L)) + (1 - q ^ m)) ^ (n - m) := by ring
    _ ≤ Real.exp (L * Real.log (U / L) + L) * Real.exp (L * Real.log (U / L)) *
          Real.exp (-((1 - Real.exp (-Real.log (U / L))) * U) + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (h1.trans h1') (Real.exp_pos _).le) h2
          (pow_nonneg hbase _) (by positivity)
    _ = Real.exp 1 * Real.exp (L * s200Φ (U / L)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hr, e3]
        unfold s200Φ
        rw [show L * (2 + 2 * Real.log (U / L) - U / L) =
          2 * L + 2 * L * Real.log (U / L) - L * (U / L) by ring, e4]
        ring

/-! ## The bound at one size -/

/-- `ρ = (1 + a e)/2`. -/
noncomputable def s056ρ (a : ℝ) : ℝ := (1 + a * Real.exp 1) / 2

/-- `θ = a e/ρ`. -/
noncomputable def s056θ (a : ℝ) : ℝ := a * Real.exp 1 / s056ρ a

/-- The bound of Theorem 55(b) as a function of `L`. -/
noncomputable def s056F (a b L : ℝ) : ℝ :=
  Real.exp 1 * L * Real.exp (-L) + Real.exp 1 * Real.exp (L * s200Φ b) +
    Real.exp (s056ρ a * L * Real.log (s056θ a)) / (1 - s056θ a)

lemma s056_ρθ {a : ℝ} (ha0 : 0 < a) (ha : a * Real.exp 1 < 1) :
    0 < s056ρ a ∧ s056ρ a < 1 ∧ 0 < s056θ a ∧ s056θ a < 1 ∧
      s056θ a * s056ρ a = a * Real.exp 1 := by
  have he := Real.exp_pos 1
  have hρ0 : 0 < s056ρ a := by unfold s056ρ; positivity
  have hρ1 : s056ρ a < 1 := by unfold s056ρ; linarith
  have hρa : a * Real.exp 1 < s056ρ a := by unfold s056ρ; linarith
  refine ⟨hρ0, hρ1, ?_, ?_, ?_⟩
  · unfold s056θ; positivity
  · unfold s056θ; rw [div_lt_one hρ0]; exact hρa
  · unfold s056θ; field_simp

set_option maxHeartbeats 1000000 in
-- many abbreviations and real-arithmetic steps in one proof
/-- **Theorem 55(b) at one size**: the probability of a `221`-partition at a size `n` where the
lattice has the gap `U_{m+1} ≤ a L < b L ≤ U_m`. -/
theorem s056_bound_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b : ℝ} (ha0 : 0 < a)
    (ha : a * Real.exp 1 < 1) (hb : 5 ≤ b) {n m : ℕ} (hn : 1 ≤ n)
    (hg1 : b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m)
    (hg2 : (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n)
    (hL : 2 / s056ρ a ≤ coverL p n)
    (hlog : Real.log (coverL p n) ≤ (1 - s056ρ a) * coverL p n) :
    pr p (fun x : Fin n × Fin n → Bool =>
        MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) ≤ s056F a b (coverL p n) := by
  obtain ⟨hρ0, hρ1, hθ0, hθ1, hθρ⟩ := s056_ρθ ha0 ha
  have he := Real.exp_pos 1
  have he2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hβ := s055β_pos hp0 hp1
  have hnexp : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn
  have hqpow : ∀ j : ℕ, (1 - p) ^ j = Real.exp (-s055β p * j) := fun j => s055_qpow_nat hp1 j
  have hβdef : s055β p = Real.log (1 / (1 - p)) := rfl
  set L := coverL p n with hLdef
  set q := 1 - p with hqdef
  set ρ := s056ρ a with hρdef
  set θ := s056θ a with hθdef
  set β := s055β p with hβd
  clear_value L q ρ θ β
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hq1 : q ≤ 1 := by rw [hqdef]; linarith
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  have hL0 : 0 < L := by linarith
  have hUexp : ∀ j : ℕ, (n : ℝ) * q ^ j = Real.exp (β * (L - j)) := fun j => by
    rw [hnexp, hqpow, ← Real.exp_add]; ring_nf
  -- `q` is small
  have hbq : b * q ≤ a := by
    have h1 : b * L * q ≤ a * L :=
      calc b * L * q ≤ (n : ℝ) * q ^ m * q := mul_le_mul_of_nonneg_right hg1 hq0.le
        _ = (n : ℝ) * q ^ (m + 1) := by ring
        _ ≤ a * L := hg2
    have h2 : (b * q) * L ≤ a * L := by linarith
    exact le_of_mul_le_mul_right h2 hL0
  have hq5 : 5 * q ≤ a := by nlinarith
  have hqe : q * (5 * Real.exp 1) < 1 := by nlinarith
  have hqhalf : q ≤ 1 / 2 := by nlinarith
  have hw : 5 * Real.exp 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
  have hw0 : 0 < 1 / q := by positivity
  have hqw : q * (1 / q) = 1 := by field_simp
  have hβ1 : 1 ≤ β := by
    have h1 : Real.exp 1 ≤ 1 / q := by linarith
    have := Real.log_le_log he h1
    rwa [Real.log_exp, ← hβdef] at this
  have hβw : β ≤ 1 / q - 1 := by rw [hβdef]; exact Real.log_le_sub_one_of_pos hw0
  have ha1 : a ≤ 1 := by nlinarith
  -- `m ≤ L`
  have hmL : (m : ℝ) ≤ L := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * q ^ m := by nlinarith
    rw [hUexp] at h1
    have h2 : Real.exp 0 ≤ Real.exp (β * (L - m)) := by rwa [Real.exp_zero]
    have h3 := Real.exp_le_exp.1 h2
    have h4 : β * 0 ≤ β * (L - m) := by linarith
    have := le_of_mul_le_mul_left h4 hβ
    linarith
  -- `ρ L ≤ m + 1`
  have hm1 : ρ * L ≤ m + 1 := by
    have h1 := hg2
    rw [hUexp] at h1
    have h2 : β * (L - ((m + 1 : ℕ) : ℝ)) ≤ Real.log (a * L) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; exact h1
    have h3 : Real.log (a * L) ≤ Real.log L := Real.log_le_log (by positivity) (by nlinarith)
    push_cast at h2
    have h0 : 0 ≤ (1 - ρ) * L := mul_nonneg (by linarith) hL0.le
    have h4 : (1 - ρ) * L ≤ β * ((1 - ρ) * L) := by nlinarith
    have h5 : β * (L - (m + 1)) ≤ β * ((1 - ρ) * L) := by linarith
    have := le_of_mul_le_mul_left h5 hβ
    linarith
  have hm_ge1 : 1 ≤ m := by
    have h1 := mul_le_mul_of_nonneg_left hL hρ0.le
    rw [mul_div_cancel₀ _ hρ0.ne'] at h1
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hLn : L < n := by
    rw [hnexp]
    have := Real.add_one_le_exp (β * L)
    nlinarith
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- `γ = U_m / L`
  have hLU : L ≤ (n : ℝ) * q ^ m := by nlinarith
  have hγb : b ≤ (n : ℝ) * q ^ m / L := by rw [le_div_iff₀ hL0]; exact hg1
  have hγ0 : 0 < (n : ℝ) * q ^ m / L := by linarith
  have hlg0 : 0 ≤ Real.log ((n : ℝ) * q ^ m / L) := Real.log_nonneg (by linarith)
  have hlgβ : Real.log ((n : ℝ) * q ^ m / L) ≤ β := by
    rw [hβdef]
    refine Real.log_le_log hγ0 ?_
    rw [div_le_div_iff₀ hL0 hq0]
    calc (n : ℝ) * q ^ m * q = (n : ℝ) * q ^ (m + 1) := by ring
      _ ≤ a * L := hg2
      _ ≤ 1 * L := by nlinarith
  have key := s056_first_moment hp0.le hp1.le n
    (fun k => if k < m then (n : ℝ) else if k = m then
      Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
    (fun k => if k < m then q else if k = m then
      Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) (by
    intro k c
    rw [← hqdef]
    by_cases h1 : k < m
    · simp only [h1, ↓reduceIte]; exact min_le_right _ _
    · by_cases h2 : k = m
      · simp only [h2, lt_self_iff_false, ↓reduceIte]
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        by_cases hc : (c : ℝ) ≤ L
        · refine (min_le_left _ _).trans (Real.one_le_exp ?_)
          nlinarith
        · push Not at hc
          refine (min_le_right _ _).trans ?_
          rw [hUexp]
          refine Real.exp_le_exp.2 ?_
          nlinarith
      · simp only [h1, h2, ↓reduceIte, one_pow, mul_one]; exact min_le_left _ _)
  refine key.trans ?_
  rw [← Finset.sum_Ico_consecutive _ hm_ge1 (show m ≤ n + 1 by omega),
    ← Finset.sum_Ico_consecutive _ (Nat.le_succ m) (show m + 1 ≤ n + 1 by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton]
  -- the sizes below `m`
  have hhead : ∑ k ∈ Ico 1 m, s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
      Real.exp 1 * L * Real.exp (-L) := by
    have hterm : ∀ k ∈ Ico 1 m, s056T p n
        (fun k => if k < m then (n : ℝ) else if k = m then
          Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
        (fun k => if k < m then q else if k = m then
          Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
        Real.exp 1 * Real.exp (-L) := by
      intro k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.1 hk
      unfold s056T
      rw [← hqdef]
      simp only [hkm, ↓reduceIte]
      refine (s056_head_term hq0 hqhalf hn (by omega)).trans ?_
      have hkL : (k : ℝ) ≤ L := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
        linarith
      have h2k : (2 : ℝ) ^ k ≤ Real.exp L := by
        calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) he2.le k
          _ = Real.exp k := (s056_exp_nat k).symm
          _ ≤ Real.exp L := Real.exp_le_exp.2 hkL
      have hV : b * L ≤ (n : ℝ) * q ^ k * q := by
        have h1 : q ^ m ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
        calc b * L ≤ (n : ℝ) * q ^ m := hg1
          _ ≤ (n : ℝ) * q ^ (k + 1) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
          _ = (n : ℝ) * q ^ k * q := by ring
      generalize (n : ℝ) * q ^ k = V at hV ⊢
      have hV' : 5 * L * (1 / q) ≤ V := by
        have h1 := mul_le_mul_of_nonneg_right hV hw0.le
        have h2 : V * q * (1 / q) = V := by rw [mul_assoc, hqw, mul_one]
        rw [h2] at h1
        have h3 : 5 * L * (1 / q) ≤ b * L * (1 / q) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hw0.le
        linarith
      have hhalf : 0 ≤ 1 / 2 - q := by linarith
      have h4 : (1 / 2 - q) * (5 * L * (1 / q)) ≤ (1 / 2 - q) * V :=
        mul_le_mul_of_nonneg_left hV' hhalf
      have h5 : (1 / 2 - q) * (5 * L * (1 / q)) = 5 * L * ((1 / q) / 2 - 1) := by
        have : (1 / 2 - q) * (5 * L * (1 / q)) =
          5 * L * ((1 / q) / 2) - 5 * L * (q * (1 / q)) := by ring
        rw [this, hqw]; ring
      have h6 : 2 * L + β * L ≤ 5 * L * ((1 / q) / 2 - 1) := by
        have hw4 : (4 : ℝ) ≤ 1 / q := by nlinarith
        nlinarith
      calc (2 : ℝ) ^ k * n * Real.exp (1 - (1 / 2 - q) * V)
          ≤ Real.exp L * Real.exp (β * L) * Real.exp (1 - (1 / 2 - q) * V) := by
            rw [← hnexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2k (Nat.cast_nonneg n)) (Real.exp_pos _).le
        _ = Real.exp (L + β * L + (1 - (1 / 2 - q) * V)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (1 + -L) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 * Real.exp (-L) := Real.exp_add _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : (((m - 1 : ℕ)) : ℝ) ≤ L := by
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    calc ((m - 1 : ℕ) : ℝ) * (Real.exp 1 * Real.exp (-L))
        ≤ L * (Real.exp 1 * Real.exp (-L)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Real.exp 1 * L * Real.exp (-L) := by ring
  -- the size `m`
  have hmid : s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) m ≤
      Real.exp 1 * Real.exp (L * s200Φ b) := by
    unfold s056T
    rw [← hqdef]
    simp only [lt_self_iff_false, ↓reduceIte]
    refine (s056_mid_term hq0 hqhalf hm_ge1 hmn hmL hLU).trans ?_
    have hΦ : s200Φ ((n : ℝ) * q ^ m / L) ≤ s200Φ b :=
      s056_Φ_strictAnti.antitoneOn (show (2 : ℝ) ≤ b by linarith)
        (show (2 : ℝ) ≤ (n : ℝ) * q ^ m / L by linarith) hγb
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΦ hL0.le)) he.le
  -- the sizes above `m`
  have htail : ∑ k ∈ Ico (m + 1) (n + 1), s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
      Real.exp (ρ * L * Real.log θ) / (1 - θ) := by
    have hterm : ∀ k ∈ Ico (m + 1) (n + 1), s056T p n
        (fun k => if k < m then (n : ℝ) else if k = m then
          Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
        (fun k => if k < m then q else if k = m then
          Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤ θ ^ k := by
      intro k hk
      obtain ⟨hk1, -⟩ := Finset.mem_Ico.1 hk
      have h1 : ¬ k < m := by omega
      have h2 : ¬ k = m := by omega
      unfold s056T
      rw [← hqdef]
      simp only [h1, h2, ↓reduceIte, mul_one]
      rw [show q ^ k + (1 - q ^ k) = 1 by ring, one_pow, mul_one]
      refine s056_tail_term hq0.le (by omega) ?_
      have h3 : q ^ k ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0.le hq1 hk1
      have h4 : (n : ℝ) * q ^ k ≤ a * L :=
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans hg2
      have h5 : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hk1
      have h6 : θ * (ρ * L) ≤ θ * k := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
      have h7 : Real.exp 1 * ((n : ℝ) * q ^ k) ≤ Real.exp 1 * (a * L) :=
        mul_le_mul_of_nonneg_left h4 he.le
      have h8 : θ * (ρ * L) = Real.exp 1 * (a * L) := by rw [← mul_assoc, hθρ]; ring
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    refine (geom_sum_Ico_le_of_lt_one hθ0.le hθ1).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have e : θ ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log θ) := by
      rw [Real.exp_natCast_mul, Real.exp_log hθ0]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1.le
    push_cast
    nlinarith
  unfold s056F
  rw [← hρdef, ← hθdef]
  linarith

end Modal.Random
