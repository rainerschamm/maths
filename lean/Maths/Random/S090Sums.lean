import Maths.Random.S088Cycle
import Maths.Random.S088Prob

/-!
# S89/S90: the sums of Theorem 90 and Lemma 89(a) (`lem:capped-clusters`)

Pure analysis, for monograph Chapter 5, section "Leaves". Write `q = 1 - p ∈ (0,1)`,
`L = log_{1/q} n`, `K = ⌊L - log_{1/q} L⌋` (`s087L`, `s087K`).

* Partial exponential sums (Chernoff-type): for `z ≥ 0`, `∑_{j ≥ J₀} z^j/j! ≤ e^{lz}/l^{J₀}`
  for `l ≥ 1` (`s090_tail`), `∑_{j ≤ J₁} z^j/j! ≤ e^{lz}/l^{J₁}` for `0 < l ≤ 1` (`s090_head`),
  and the same for the full tail `e^z − ∑_{k<J₀} z^k/k!` (`s090_exp_tail`).
* The sums of Theorem 90 for one cluster hanging on a core cluster (`x = q^{k_t}`, `y = nx`):
  a tied leaf (`s090_tied_sum`, `≤ 2^{K₁} q^{dK₁} e^{y/2}`), merged leaves of multiplicity `m`
  (`s090_merged_sum`, `≤ ((1+m)/m)^{mK₁} e^{my/(1+m)}`), a capped leaf with a chain
  (`s090_capped_sum`, `≤ 2·2^{k*} e^{y/2}`), and the paid points (`s090_paid_sum`,
  `≤ (⌈γ⌉+2) τ^{e⌈γ⌉} τ^{iλ₁} n^{-γ}`, `λ₁ = ln(1/(1-q))/ln(1/q)`).
* **Lemma 89(a)** (`S089`): the cycle sum of Lemma 87 (`S087`) with weighted, capped and tied
  indices, `φ_i(u) = e^{-ρ_i u}`, `e^{-u} h(u)` or `e^{-u} h_{θ_i,m_i}(u)`, is at most
  `(C₀ L^C)^{|ι|} ∏_i (ρ_i^{-K}, 4^K or ζ_{m_i}^K θ_i^{m_i(K-A)})`, with `C₀, C` depending only on
  `q, c₀, c₂, s, m_max` (not on the `θ_i`, `|ι|`, `A`, `k*`, `h`). As in `S087` it is stated
  for a permutation `σ` of a finite index type and for every finite box `[K - A, N]`.

The proof of `S089` is not the book's case analysis: pointwise, a capped factor is at most
`2(k*+1)2^{k*} e^{-u/2}` and a tied factor at most `((1+m)θ/m)^{m(K-A)} e^{-u/(1+m)}`, so every
index is a weighted index of `S087` (weights `ρ_i`, `1/2`, `1/(1+m_i)`) times a constant.

**Hypothesis added to `S089`:** `0 ≤ h u` for `0 < u ≤ n q^{K-A}`. Without it the statement is
false (with two capped indices and `h = -M` the product of the two negative factors is
unbounded in `M`); in the book `h` is a sum of non-negative terms.
-/

namespace Modal.Random

open Finset
open scoped Nat

/-- `∑_{j ∈ B} w^j/j! ≤ e^w` for `w ≥ 0`. -/
lemma s090_exp_partial {w : ℝ} (hw : 0 ≤ w) (B : Finset ℕ) :
    ∑ j ∈ B, w ^ j / (j ! : ℝ) ≤ Real.exp w := by
  calc ∑ j ∈ B, w ^ j / (j ! : ℝ) ≤ ∑ j ∈ range (B.sup id + 1), w ^ j / (j ! : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))
          (fun _ _ _ => by positivity)
    _ ≤ Real.exp w := Real.sum_le_exp_of_nonneg hw _

/-- The common step: if `l^j ≥ l^J` on `B` then `∑_B z^j/j! ≤ e^{lz}/l^J`. -/
lemma s090_scaled {z l : ℝ} (hz : 0 ≤ z) (hl : 0 < l) (J : ℕ) (B : Finset ℕ)
    (hB : ∀ j ∈ B, l ^ J ≤ l ^ j) : ∑ j ∈ B, z ^ j / (j ! : ℝ) ≤ Real.exp (l * z) / l ^ J := by
  have hlJ : 0 < l ^ J := pow_pos hl J
  calc ∑ j ∈ B, z ^ j / (j ! : ℝ) ≤ ∑ j ∈ B, (l * z) ^ j / (j ! : ℝ) / l ^ J := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc z ^ j / (j ! : ℝ) = z ^ j / (j ! : ℝ) * 1 := (mul_one _).symm
          _ ≤ z ^ j / (j ! : ℝ) * (l ^ j / l ^ J) := by
              gcongr; rw [one_le_div hlJ]; exact hB j hj
          _ = (l * z) ^ j / (j ! : ℝ) / l ^ J := by rw [mul_pow]; ring
    _ = (∑ j ∈ B, (l * z) ^ j / (j ! : ℝ)) / l ^ J := by rw [Finset.sum_div]
    _ ≤ Real.exp (l * z) / l ^ J :=
        div_le_div_of_nonneg_right (s090_exp_partial (by positivity) B) hlJ.le

lemma s090_tail {z l : ℝ} (hz : 0 ≤ z) (hl : 1 ≤ l) (J0 : ℕ) (B : Finset ℕ)
    (hB : ∀ j ∈ B, J0 ≤ j) : ∑ j ∈ B, z ^ j / (j ! : ℝ) ≤ Real.exp (l * z) / l ^ J0 :=
  s090_scaled hz (by linarith) J0 B fun j hj => pow_le_pow_right₀ hl (hB j hj)

lemma s090_head {z l : ℝ} (hz : 0 ≤ z) (hl0 : 0 < l) (hl : l ≤ 1) (J1 : ℕ) (B : Finset ℕ)
    (hB : ∀ j ∈ B, j ≤ J1) : ∑ j ∈ B, z ^ j / (j ! : ℝ) ≤ Real.exp (l * z) / l ^ J1 :=
  s090_scaled hz hl0 J1 B fun j hj => pow_le_pow_of_le_one hl0.le hl (hB j hj)

/-- `C(n,k) a^k ≤ (na)^k/k!`. -/
lemma s090_choose_le {a : ℝ} (ha : 0 ≤ a) (n k : ℕ) :
    (n.choose k : ℝ) * a ^ k ≤ ((n : ℝ) * a) ^ k / (k ! : ℝ) := by
  have := Nat.choose_le_pow_div (α := ℝ) k n
  calc (n.choose k : ℝ) * a ^ k ≤ (n : ℝ) ^ k / (k ! : ℝ) * a ^ k :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = ((n : ℝ) * a) ^ k / (k ! : ℝ) := by rw [mul_pow]; ring

/-- The exponential tail: `e^z − ∑_{k<J₀} z^k/k! ≤ e^{lz}/l^{J₀}` for `z ≥ 0`, `l ≥ 1`. -/
lemma s090_exp_tail {z l : ℝ} (hz : 0 ≤ z) (hl : 1 ≤ l) (J0 : ℕ) :
    Real.exp z - ∑ k ∈ range J0, z ^ k / (k ! : ℝ) ≤ Real.exp (l * z) / l ^ J0 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z
  rw [← Real.exp_eq_exp_ℝ] at h
  have h' := (hasSum_nat_add_iff' (f := fun k => z ^ k / (k ! : ℝ)) J0).2 h
  refine hasSum_le_of_sum_le h' fun s => ?_
  have e : ∑ i ∈ s, z ^ (i + J0) / ((i + J0) ! : ℝ) =
      ∑ j ∈ s.image (fun k => k + J0), z ^ j / (j ! : ℝ) :=
    (Finset.sum_image (f := fun j => z ^ j / (j ! : ℝ))
      (fun a _ b _ hab => by simpa using hab)).symm
  rw [e]
  refine s090_tail hz hl J0 _ fun j hj => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
  omega

/-- The exponential tail is non-negative. -/
lemma s090_exp_tail_nonneg {z : ℝ} (hz : 0 ≤ z) (J0 : ℕ) :
    0 ≤ Real.exp z - ∑ k ∈ range J0, z ^ k / (k ! : ℝ) := by
  have := Real.sum_le_exp_of_nonneg hz J0; linarith

/-- `∑_{k ∈ B} C(n,k) (θx)^k ≤ e^{l θ n x}/l^{J₀}` for `k ≥ J₀` on `B`, `l ≥ 1`. -/
lemma s090_binom_tail {a l : ℝ} (ha : 0 ≤ a) (hl : 1 ≤ l) (n J0 : ℕ) (B : Finset ℕ)
    (hB : ∀ k ∈ B, J0 ≤ k) :
    ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ Real.exp (l * (n * a)) / l ^ J0 :=
  (Finset.sum_le_sum fun k _ => s090_choose_le ha n k).trans
    (s090_tail (by positivity) hl J0 B hB)

-- `hq1` is not needed.
set_option linter.unusedVariables false in
lemma s090_tied_sum {q x : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) {n K1 d m : ℕ}
    (hθ : q ^ (d + m) ≤ 1 / 2) (B : Finset ℕ) (hB : ∀ k ∈ B, K1 ≤ k) :
    ∑ k ∈ B, (n.choose k : ℝ) * x ^ k * q ^ (d * k) * q ^ (m * (k - K1)) ≤
      2 ^ K1 * q ^ (d * K1) * Real.exp (n * x / 2) := by
  set θ := q ^ (d + m) with hθdef
  have hθ0 : 0 < θ := pow_pos hq0 _
  have hqm : 0 < q ^ (m * K1) := pow_pos hq0 _
  have hterm : ∀ k ∈ B, (n.choose k : ℝ) * x ^ k * q ^ (d * k) * q ^ (m * (k - K1)) =
      (n.choose k : ℝ) * (θ * x) ^ k / q ^ (m * K1) := by
    intro k hk
    have hk := hB k hk
    rw [eq_div_iff hqm.ne', hθdef, mul_pow, ← pow_mul]
    have : (d + m) * k = d * k + m * (k - K1) + m * K1 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]; ring
    rw [this, pow_add, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hl : 1 ≤ 1 / (2 * θ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 := s090_binom_tail (mul_nonneg hθ0.le hx) hl n K1 B hB
  have e1 : 1 / (2 * θ) * (n * (θ * x)) = n * x / 2 := by field_simp
  rw [e1] at h1
  have e2 : Real.exp (n * x / 2) / (1 / (2 * θ)) ^ K1 / q ^ (m * K1) =
      2 ^ K1 * q ^ (d * K1) * Real.exp (n * x / 2) := by
    rw [hθdef, one_div, inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul, add_mul, pow_add]
    field_simp
  rw [← e2]
  exact div_le_div_of_nonneg_right h1 hqm.le

-- `hq1` is not needed.
set_option linter.unusedVariables false in
lemma s090_merged_sum {q x : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) {n K1 j m : ℕ}
    (hm : 1 ≤ m) (hθ : q ^ j ≤ 1 / 2) (B : Finset ℕ) (hB : ∀ z ∈ B, m * K1 ≤ z) :
    ∑ z ∈ B, (n.choose z : ℝ) * x ^ z * q ^ (j * (z - m * K1)) ≤
      (((1 : ℝ) + m) / m) ^ (m * K1) * Real.exp (m * (n * x) / (1 + m)) := by
  set θ := q ^ j with hθdef
  have hθ0 : 0 < θ := pow_pos hq0 _
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hqm : 0 < θ ^ (m * K1) := pow_pos hθ0 _
  have hterm : ∀ z ∈ B, (n.choose z : ℝ) * x ^ z * q ^ (j * (z - m * K1)) =
      (n.choose z : ℝ) * (θ * x) ^ z / θ ^ (m * K1) := by
    intro z hz
    have hz := hB z hz
    rw [eq_div_iff hqm.ne', hθdef, mul_pow, ← pow_mul, ← pow_mul]
    have : j * z = j * (z - m * K1) + j * (m * K1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hz]
    rw [this, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hl : 1 ≤ m / ((1 + m) * θ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h1 := s090_binom_tail (mul_nonneg hθ0.le hx) hl n (m * K1) B hB
  have e1 : (m : ℝ) / ((1 + m) * θ) * (n * (θ * x)) = m * (n * x) / (1 + m) := by
    field_simp
  rw [e1] at h1
  have e2 : Real.exp (m * (n * x) / (1 + m)) / ((m : ℝ) / ((1 + m) * θ)) ^ (m * K1) /
      θ ^ (m * K1) = (((1 : ℝ) + m) / m) ^ (m * K1) * Real.exp (m * (n * x) / (1 + m)) := by
    have e3 : (m : ℝ) / ((1 + m) * θ) * θ = m / (1 + m) := by field_simp
    rw [div_div, ← mul_pow, e3, div_eq_mul_inv, ← inv_pow, inv_div, mul_comm]
  rw [← e2]
  exact div_le_div_of_nonneg_right h1 hqm.le

/-- The inner sum of a capped leaf is at most `1`. -/
lemma s090_inner_le_one {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (B : Finset ℕ) :
    Real.exp (-(n * a)) * ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ 1 := by
  have := s088_binom_sum n B ha
  calc Real.exp (-(n * a)) * ∑ k ∈ B, (n.choose k : ℝ) * a ^ k
      ≤ Real.exp (-(n * a)) * Real.exp (n * a) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The inner sum of a capped leaf when `v = n a` is small: if `v ≤ c K₁ / e²` with
`0 ≤ c ≤ 1`, then `e^{-v} ∑_{k ≥ K₁} C(n,k) a^k ≤ c^{K₁}` (for `K₁ ≥ 1`). -/
lemma s090_inner_small {a c : ℝ} (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {n K1 : ℕ}
    (hK1 : 1 ≤ K1) (hv : (n : ℝ) * a ≤ c * K1 / Real.exp 2) (B : Finset ℕ)
    (hB : ∀ k ∈ B, K1 ≤ k) :
    Real.exp (-(n * a)) * ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ c ^ K1 := by
  have hK : (1 : ℝ) ≤ K1 := by exact_mod_cast hK1
  have hS : ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ c ^ K1 := by
    set v := (n : ℝ) * a with hvdef
    have hv0 : 0 ≤ v := by positivity
    have hS1 : ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ ∑ k ∈ B, v ^ k / (k ! : ℝ) :=
      Finset.sum_le_sum fun k _ => s090_choose_le ha n k
    rcases hv0.eq_or_lt with h0 | hpos
    · refine hS1.trans (le_of_eq_of_le ?_ (by positivity))
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [← h0, zero_pow (by have := hB k hk; omega)]; simp
    · have he2 : 0 < Real.exp 2 := Real.exp_pos 2
      have hvK : v ≤ K1 := by
        have : c * K1 / Real.exp 2 ≤ K1 := by
          rw [div_le_iff₀ he2]
          have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
          nlinarith
        linarith
      have hl : 1 ≤ (K1 : ℝ) / v := by rw [le_div_iff₀ hpos]; linarith
      have h2 := s090_tail hpos.le hl K1 B hB
      have e1 : (K1 : ℝ) / v * v = K1 := by field_simp
      rw [e1] at h2
      refine hS1.trans (h2.trans ?_)
      -- `e^{K₁} (v/K₁)^{K₁} ≤ c^{K₁}`
      have hb : Real.exp 1 * (v / K1) ≤ c := by
        have h3 : v * Real.exp 2 ≤ c * K1 := by rwa [le_div_iff₀ he2] at hv
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h5 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < K1)]
        have h6 : Real.exp 1 * v ≤ v * Real.exp 2 := by
          rw [h4]
          have := mul_le_mul_of_nonneg_right h5 (mul_nonneg (Real.exp_pos 1).le hpos.le)
          linarith
        linarith
      calc Real.exp K1 / ((K1 : ℝ) / v) ^ K1 = (Real.exp 1 * (v / K1)) ^ K1 := by
            rw [mul_pow, ← Real.exp_natCast_mul, mul_one, div_pow, div_pow]
            field_simp
        _ ≤ c ^ K1 := pow_le_pow_left₀ (by positivity) hb K1
  calc Real.exp (-(n * a)) * ∑ k ∈ B, (n.choose k : ℝ) * a ^ k ≤ 1 * c ^ K1 := by
        refine mul_le_mul ?_ hS (by positivity) zero_le_one
        rw [Real.exp_le_one_iff]; have : 0 ≤ (n : ℝ) * a := by positivity
        linarith
    _ = c ^ K1 := one_mul _

/-- `∑_{k ∈ B} y^{k - k₀} ≤ 2y` over sizes `k > k₀`, for `0 ≤ y ≤ 1/2`. -/
lemma s090_geom_shift (B : Finset ℕ) (k0 : ℕ) (hB : ∀ k ∈ B, k0 < k) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) : ∑ k ∈ B, y ^ (k - k0) ≤ 2 * y := by
  have e : ∑ k ∈ B, y ^ (k - k0) = ∑ j ∈ B.image (fun k => k - k0), y ^ j :=
    (Finset.sum_image (f := fun j => y ^ j) fun a ha b hb hab => by
      have := hB a ha; have := hB b hb
      have hab' : a - k0 = b - k0 := hab
      omega).symm
  rw [e]
  refine s088_geom_le _ (fun j hj => ?_) hy0 hy
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
  have := hB k hk; omega

lemma s090_capped_sum {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) {n K1 ks : ℕ}
    (hK1 : 1 ≤ K1) (hks : (n : ℝ) * q ^ ks ≤ K1 / Real.exp 2)
    (hy : (n : ℝ) * x * q ^ K1 ≤ 1 / 4) (Bl Bw : Finset ℕ) (hBw : ∀ k ∈ Bw, K1 ≤ k) :
    ∑ kl ∈ Bl, (n.choose kl : ℝ) * x ^ kl * Real.exp (-(n * q ^ kl)) *
        ∑ kw ∈ Bw, (n.choose kw : ℝ) * q ^ (kl * kw) ≤
      2 * 2 ^ ks * Real.exp (n * x / 2) := by
  set y := (n : ℝ) * x with hydef
  have hy0 : 0 ≤ y := by positivity
  set g : ℕ → ℝ := fun kl => Real.exp (-(n * q ^ kl)) *
    ∑ kw ∈ Bw, (n.choose kw : ℝ) * (q ^ kl) ^ kw with hg
  have hterm : ∀ kl, (n.choose kl : ℝ) * x ^ kl * Real.exp (-(n * q ^ kl)) *
      ∑ kw ∈ Bw, (n.choose kw : ℝ) * q ^ (kl * kw) = (n.choose kl : ℝ) * x ^ kl * g kl := by
    intro kl; simp only [hg, pow_mul]; ring
  have hg1 : ∀ kl, g kl ≤ 1 := fun kl => s090_inner_le_one (by positivity) n Bw
  have hf : ∀ kl, (n.choose kl : ℝ) * x ^ kl ≤ y ^ kl / (kl ! : ℝ) :=
    fun kl => s090_choose_le hx n kl
  have hY : y ^ ks / (ks ! : ℝ) ≤ 2 ^ ks * Real.exp (y / 2) := by
    have := s090_head hy0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ks {ks}
      (by simp)
    rw [Finset.sum_singleton] at this
    convert this using 1
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]; ring_nf
  -- small leaves
  have hlow : ∀ kl, kl ≤ ks → (n.choose kl : ℝ) * x ^ kl * g kl ≤ y ^ kl / (kl ! : ℝ) := by
    intro kl _
    have hg0 : 0 ≤ g kl := by simp only [hg]; positivity
    calc (n.choose kl : ℝ) * x ^ kl * g kl ≤ (n.choose kl : ℝ) * x ^ kl * 1 :=
          mul_le_mul_of_nonneg_left (hg1 kl) (by positivity)
      _ ≤ y ^ kl / (kl ! : ℝ) := by rw [mul_one]; exact hf kl
  -- large leaves
  have hhigh : ∀ kl, ks < kl → (n.choose kl : ℝ) * x ^ kl * g kl ≤
      y ^ ks / (ks ! : ℝ) * (1 / 4) ^ (kl - ks) := by
    intro kl hkl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hkl
    rw [show ks + j + 1 - ks = j + 1 by omega]
    set j' := j + 1
    have hqj0 : 0 ≤ q ^ j' := by positivity
    have hqj1 : q ^ j' ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hv : (n : ℝ) * q ^ (ks + j') ≤ q ^ j' * K1 / Real.exp 2 := by
      rw [pow_add, ← mul_assoc, mul_comm _ (q ^ j'), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hks hqj0
    have hgs : g (ks + j') ≤ (q ^ j') ^ K1 :=
      s090_inner_small (by positivity) hqj0 hqj1 hK1 hv Bw hBw
    have hfact : y ^ (ks + j') / ((ks + j') ! : ℝ) ≤ y ^ ks / (ks ! : ℝ) * y ^ j' := by
      have hfac : (ks ! : ℝ) ≤ ((ks + j') ! : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc y ^ (ks + j') / ((ks + j') ! : ℝ) ≤ y ^ (ks + j') / (ks ! : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
        _ = y ^ ks / (ks ! : ℝ) * y ^ j' := by rw [pow_add]; ring
    have hyq : y ^ j' * (q ^ j') ^ K1 ≤ (1 / 4) ^ j' := by
      rw [← pow_mul, mul_comm j' K1, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hy j'
    calc (n.choose (ks + j') : ℝ) * x ^ (ks + j') * g (ks + j')
        ≤ y ^ (ks + j') / ((ks + j') ! : ℝ) * (q ^ j') ^ K1 :=
          mul_le_mul (hf _) hgs (by simp only [hg]; positivity) (by positivity)
      _ ≤ y ^ ks / (ks ! : ℝ) * y ^ j' * (q ^ j') ^ K1 :=
          mul_le_mul_of_nonneg_right hfact (by positivity)
      _ = y ^ ks / (ks ! : ℝ) * (y ^ j' * (q ^ j') ^ K1) := by ring
      _ ≤ y ^ ks / (ks ! : ℝ) * (1 / 4) ^ j' := mul_le_mul_of_nonneg_left hyq (by positivity)
  rw [Finset.sum_congr rfl fun kl _ => hterm kl,
    ← Finset.sum_filter_add_sum_filter_not Bl (fun kl => kl ≤ ks)]
  have h1 : ∑ kl ∈ Bl.filter (fun kl => kl ≤ ks), (n.choose kl : ℝ) * x ^ kl * g kl ≤
      2 ^ ks * Real.exp (y / 2) := by
    refine (Finset.sum_le_sum fun kl hkl => hlow kl (Finset.mem_filter.1 hkl).2).trans ?_
    have := s090_head hy0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ks
      (Bl.filter (fun kl => kl ≤ ks)) (fun kl hkl => (Finset.mem_filter.1 hkl).2)
    convert this using 1
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]; ring_nf
  have h2 : ∑ kl ∈ Bl.filter (fun kl => ¬ kl ≤ ks), (n.choose kl : ℝ) * x ^ kl * g kl ≤
      2 ^ ks * Real.exp (y / 2) * (1 / 2) := by
    refine (Finset.sum_le_sum fun kl hkl =>
      hhigh kl (by have := (Finset.mem_filter.1 hkl).2; omega)).trans ?_
    rw [← Finset.mul_sum]
    have hg := s090_geom_shift (Bl.filter (fun kl => ¬ kl ≤ ks)) ks
      (fun kl hkl => by have := (Finset.mem_filter.1 hkl).2; omega)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    rw [this] at hg
    exact mul_le_mul hY hg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hE : 0 ≤ 2 ^ ks * Real.exp (y / 2) := by positivity
  linarith

/-- One term of the paid sum in exponential form (`ω = ln(1/q)`, `ℓ = ln n`). -/
lemma s090_paid_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n K1 e i k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) ≤
      Real.exp (k * Real.log n - Real.log (1 / q) * (e * K1 * k) -
        i * K1 * Real.log (1 / (1 - q ^ k))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hqk : 0 < 1 - q ^ k := by linarith
  have h1 : (n.choose k : ℝ) ≤ Real.exp (k * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn0]; exact_mod_cast Nat.choose_le_pow n k
  have h2 : q ^ (e * K1 * k) = Real.exp (-(Real.log (1 / q) * (e * K1 * k))) := by
    rw [one_div, Real.log_inv, neg_mul, neg_neg, show Real.log q * (e * K1 * k) =
      ((e * K1 * k : ℕ) : ℝ) * Real.log q by push_cast; ring, Real.exp_natCast_mul,
      Real.exp_log hq0]
  have h3 : (1 - q ^ k) ^ (i * K1) = Real.exp (-(i * K1 * Real.log (1 / (1 - q ^ k)))) := by
    rw [one_div, Real.log_inv, neg_mul_eq_mul_neg, neg_neg,
      show (i : ℝ) * K1 * Real.log (1 - q ^ k) = ((i * K1 : ℕ) : ℝ) * Real.log (1 - q ^ k) by
        push_cast; ring, Real.exp_natCast_mul, Real.exp_log hqk]
  rw [h2, h3, mul_assoc, ← Real.exp_add, sub_sub, sub_eq_add_neg _ (_ + _), neg_add,
    Real.exp_add (k * Real.log n)]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The exponent of a paid term, rearranged (pure algebra). -/
lemma s090_paid_exponent {k e i K1 ℓ ω lk T l1 γ k0 : ℝ} (hω : 0 < ω) (hℓ : 0 ≤ ℓ)
    (hT : 0 ≤ T) (he : 2 ≤ e) (hk : 1 ≤ k) (hi : 0 ≤ i) (hlk : 0 ≤ lk) (hl1 : lk / ω ≤ l1)
    (hD : ℓ - ω * K1 ≤ T) (hγ : γ ≤ k * (e - 1) + i * (lk / ω)) (hγk0 : γ ≤ k0) :
    k * ℓ - ω * (e * K1 * k) - i * K1 * lk ≤
      (e * k0 * T + i * l1 * T - γ * ℓ) + max 0 (k - k0) * (e * T - ℓ) := by
  set lam := lk / ω with hlam
  have hlk' : lk = ω * lam := by rw [hlam]; field_simp
  have hlam0 : 0 ≤ lam := div_nonneg hlk hω.le
  rw [hlk']
  have hid : k * ℓ - ω * (e * K1 * k) - i * K1 * (ω * lam) =
      -((k * (e - 1) + i * lam) * ℓ) + e * k * (ℓ - ω * K1) + i * lam * (ℓ - ω * K1) := by ring
  rw [hid]
  have hA : e * k * (ℓ - ω * K1) ≤ e * k * T :=
    mul_le_mul_of_nonneg_left hD (by nlinarith)
  have hB : i * lam * (ℓ - ω * K1) ≤ i * l1 * T := by
    have h1 : i * lam * (ℓ - ω * K1) ≤ i * lam * T :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hi hlam0)
    have h2 : i * lam * T ≤ i * l1 * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hi) hT
    linarith
  rcases le_total k k0 with hkk | hkk
  · rw [max_eq_left (by linarith), zero_mul, add_zero]
    have h1 : γ * ℓ ≤ (k * (e - 1) + i * lam) * ℓ := mul_le_mul_of_nonneg_right hγ hℓ
    have h2 : e * k * T ≤ e * k0 * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkk (by linarith)) hT
    linarith
  · rw [max_eq_right (by linarith)]
    have h1 : (γ + (k - k0)) * ℓ ≤ (k * (e - 1) + i * lam) * ℓ := by
      refine mul_le_mul_of_nonneg_right ?_ hℓ
      have : k ≤ k * (e - 1) := by nlinarith
      have : 0 ≤ i * lam := mul_nonneg hi hlam0
      linarith
    have h2 : e * k * T = e * k0 * T + (k - k0) * (e * T) := by ring
    nlinarith

-- `hτ` and `hγ0` are not needed (`hK1` already gives `n q^{K₁} ≤ τ`).
set_option linter.unusedVariables false in
lemma s090_paid_sum {q τ γ L : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n K1 e i : ℕ} (hn : 1 ≤ n)
    (hLn : Real.log n = Real.log (1 / q) * L) (he : 2 ≤ e) (hτ1 : 1 ≤ τ)
    (hτ : (n : ℝ) * q ^ K1 ≤ τ) (hK1 : L - Real.log τ / Real.log (1 / q) ≤ K1)
    (hτn : 2 * τ ^ e ≤ n) (hγ0 : 0 ≤ γ)
    (hγ : ∀ k : ℕ, 1 ≤ k →
      γ ≤ k * ((e : ℝ) - 1) + i * (Real.log (1 / (1 - q ^ k)) / Real.log (1 / q)))
    (B : Finset ℕ) (hB : ∀ k ∈ B, 1 ≤ k) :
    ∑ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) ≤
      ((⌈γ⌉₊ : ℝ) + 2) * τ ^ (e * ⌈γ⌉₊) *
        τ ^ ((i : ℝ) * (Real.log (1 / (1 - q)) / Real.log (1 / q))) * (n : ℝ) ^ (-γ) := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ℓ := Real.log n with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by exact_mod_cast hn)
  have hτ0 : 0 < τ := by linarith
  set T := Real.log τ with hTdef
  have hT : 0 ≤ T := Real.log_nonneg hτ1
  set k0 := ⌈γ⌉₊ with hk0
  set l1 := Real.log (1 / (1 - q)) / ω with hl1def
  have hD : ℓ - ω * K1 ≤ T := by
    have := mul_le_mul_of_nonneg_left hK1 hω.le
    rw [mul_sub, mul_div_cancel₀ _ hω.ne'] at this
    linarith
  set M := Real.exp (e * k0 * T + i * l1 * T - γ * ℓ) with hM
  set r := Real.exp (e * T - ℓ) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 / 2 := by
    have : r = τ ^ e / n := by
      rw [hr, Real.exp_sub, Real.exp_natCast_mul, hTdef, Real.exp_log hτ0, hℓdef,
        Real.exp_log hn0]
    rw [this, div_le_iff₀ hn0]; linarith
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hterm : ∀ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) ≤
      if k ≤ k0 then M else M * r ^ (k - k0) := by
    intro k hk
    have hk1 := hB k hk
    have hqk1 : q ^ k ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
    have hqk : 0 < 1 - q ^ k := by linarith
    have hlk : 0 ≤ Real.log (1 / (1 - q ^ k)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hqk]; linarith [pow_pos hq0 k])
    have hl1 : Real.log (1 / (1 - q ^ k)) / ω ≤ l1 := by
      rw [hl1def]
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hω.le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hexp := s090_paid_exponent (k := (k : ℝ)) (e := (e : ℝ)) (i := (i : ℝ))
      (K1 := (K1 : ℝ)) (k0 := (k0 : ℝ)) hω hℓ hT (by exact_mod_cast he)
      (by exact_mod_cast hk1) (Nat.cast_nonneg i) hlk hl1 hD (hγ k hk1) (Nat.le_ceil γ)
    refine (s090_paid_term hq0 hq1 hn hk1).trans ?_
    refine (Real.exp_le_exp.2 hexp).trans ?_
    rw [Real.exp_add, ← hM]
    split_ifs with hkk
    · have : (k : ℝ) ≤ k0 := by exact_mod_cast hkk
      rw [max_eq_left (by linarith), zero_mul, Real.exp_zero, mul_one]
    · have hc : ((k - k0 : ℕ) : ℝ) = (k : ℝ) - k0 := by rw [Nat.cast_sub (by omega)]
      rw [max_eq_right (by rw [← hc]; positivity), ← hc, Real.exp_natCast_mul, ← hr]
  rw [← Finset.sum_filter_add_sum_filter_not B (fun k => k ≤ k0)]
  have h1 : ∑ k ∈ B.filter (fun k => k ≤ k0),
      (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) ≤ (k0 + 1) * M := by
    refine (Finset.sum_le_sum fun k hk => (hterm k (Finset.mem_filter.1 hk).1).trans
      (show (if k ≤ k0 then M else M * r ^ (k - k0)) ≤ M by
        simp [(Finset.mem_filter.1 hk).2])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    have hsub : B.filter (fun k => k ≤ k0) ⊆ range (k0 + 1) := fun k hk =>
      Finset.mem_range.2 (by have := (Finset.mem_filter.1 hk).2; omega)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h2 : ∑ k ∈ B.filter (fun k => ¬ k ≤ k0),
      (n.choose k : ℝ) * q ^ (e * K1 * k) * (1 - q ^ k) ^ (i * K1) ≤ M := by
    refine (Finset.sum_le_sum fun k hk => (hterm k (Finset.mem_filter.1 hk).1).trans
      (show (if k ≤ k0 then M else M * r ^ (k - k0)) ≤ M * r ^ (k - k0) by
        simp [(Finset.mem_filter.1 hk).2])).trans ?_
    rw [← Finset.mul_sum]
    have hg := s090_geom_shift (B.filter (fun k => ¬ k ≤ k0)) k0
      (fun k hk => by have := (Finset.mem_filter.1 hk).2; omega) hr0 hr1
    calc M * ∑ k ∈ B.filter (fun k => ¬ k ≤ k0), r ^ (k - k0) ≤ M * (2 * r) :=
          mul_le_mul_of_nonneg_left hg hM0
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ = M := mul_one M
  have hfin : ((k0 : ℝ) + 2) * τ ^ (e * k0) *
      τ ^ ((i : ℝ) * l1) * (n : ℝ) ^ (-γ) = ((k0 : ℝ) + 2) * M := by
    rw [hM, Real.rpow_def_of_pos hτ0, Real.rpow_def_of_pos hn0, ← hTdef, ← hℓdef,
      show τ ^ (e * k0) = Real.exp (((e * k0 : ℕ) : ℝ) * T) by
        rw [Real.exp_natCast_mul, hTdef, Real.exp_log hτ0],
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hfin]
  linarith

/-! ## Lemma 89(a) -/

/-- `h_{θ,m}(u) = ∑_{k ≥ J₀} (θu)^k/k!`, written exactly as `e^{θu} − ∑_{k < J₀} (θu)^k/k!`. -/
noncomputable def s089h (θ u : ℝ) (J0 : ℕ) : ℝ :=
  Real.exp (θ * u) - ∑ k ∈ Finset.range J0, (θ * u) ^ k / (k ! : ℝ)

/-- `ζ_m = (1+m)^{1+m}/m^m`. -/
noncomputable def s089zeta (m : ℕ) : ℝ := ((1 : ℝ) + m) ^ (1 + m) / (m : ℝ) ^ m

/-- The factor `φ_i(u)`: weighted (`typ = 0`, weight `ρ`), capped (`typ = 1`, function `h`),
tied (`typ = 2`, `θ`, multiplicity `m`; `J = K − A`). -/
noncomputable def s089phi (h : ℝ → ℝ) (typ : Fin 3) (ρ θ : ℝ) (m J : ℕ) (u : ℝ) : ℝ :=
  if typ = 0 then Real.exp (-(ρ * u)) else if typ = 1 then Real.exp (-u) * h u
  else Real.exp (-u) * s089h θ u (m * J)

/-- A capped factor: `e^{-u} h(u) ≤ 2(k*+1) 2^{k*} e^{-u/2}`. -/
lemma s090_capped_point {h : ℝ → ℝ} {ks : ℕ} (hks : 1 ≤ ks) {U u : ℝ} (hu : 0 < u)
    (huU : u ≤ U) (h1 : ∀ u : ℝ, 0 < u → u ≤ U → h u ≤ 2 * Real.exp u)
    (h2 : ∀ u : ℝ, (ks : ℝ) ≤ u → u ≤ U → h u ≤ 2 * (ks + 1) * (Real.exp 1 * u / ks) ^ ks) :
    Real.exp (-u) * h u ≤ 2 * (ks + 1) * 2 ^ ks * Real.exp (-(1 / 2 * u)) := by
  have hks' : (1 : ℝ) ≤ ks := by exact_mod_cast hks
  have hE : 0 < Real.exp (-u) := Real.exp_pos _
  rcases le_total u ks with hle | hge
  · have hb : Real.exp (-u) * h u ≤ 2 := by
      have := mul_le_mul_of_nonneg_left (h1 u hu huU) hE.le
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      exact this
    have h2k : Real.exp (1 / 2 * u) ≤ 2 ^ ks := by
      rw [show (2 : ℝ) ^ ks = Real.exp (ks * Real.log 2) by
        rw [Real.exp_natCast_mul, Real.exp_log two_pos]]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_two_gt_d9
      nlinarith
    have h3 : (2 : ℝ) ^ ks ≤ ((ks : ℝ) + 1) * 2 ^ ks :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have hx : 2 * Real.exp (1 / 2 * u) * Real.exp (-(1 / 2 * u)) = 2 := by
      rw [mul_assoc, ← Real.exp_add]; simp
    calc Real.exp (-u) * h u ≤ 2 := hb
      _ = 2 * Real.exp (1 / 2 * u) * Real.exp (-(1 / 2 * u)) := hx.symm
      _ ≤ 2 * (((ks : ℝ) + 1) * 2 ^ ks) * Real.exp (-(1 / 2 * u)) := by
          gcongr; exact h2k.trans h3
      _ = 2 * (ks + 1) * 2 ^ ks * Real.exp (-(1 / 2 * u)) := by ring
  · have hb := h2 u hge huU
    have hks0 : (0 : ℝ) < ks := by linarith
    have hcore : Real.exp 1 * u / ks ≤ 2 * Real.exp (u / (2 * ks)) := by
      have := Real.add_one_le_exp (u / (2 * ks) - 1)
      rw [Real.exp_sub] at this
      have he1 := Real.exp_pos 1
      rw [le_div_iff₀ he1] at this
      have e : Real.exp 1 * u / ks = 2 * (Real.exp 1 * (u / (2 * ks))) := by
        field_simp
      rw [e]; nlinarith
    have hpow : (Real.exp 1 * u / ks) ^ ks ≤ 2 ^ ks * Real.exp (1 / 2 * u) := by
      refine (pow_le_pow_left₀ (by positivity) hcore ks).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2; field_simp
    calc Real.exp (-u) * h u ≤ Real.exp (-u) * (2 * (ks + 1) * (Real.exp 1 * u / ks) ^ ks) :=
          mul_le_mul_of_nonneg_left hb hE.le
      _ ≤ Real.exp (-u) * (2 * (ks + 1) * (2 ^ ks * Real.exp (1 / 2 * u))) := by
          gcongr
      _ = 2 * (ks + 1) * 2 ^ ks * (Real.exp (-u) * Real.exp (1 / 2 * u)) := by ring
      _ = 2 * (ks + 1) * 2 ^ ks * Real.exp (-(1 / 2 * u)) := by
          rw [← Real.exp_add]; congr 2; ring

/-- `h_{θ,m}(u) ≥ 0`. -/
lemma s090_s089h_nonneg {θ u : ℝ} (hθ : 0 ≤ θ) (hu : 0 ≤ u) (J0 : ℕ) : 0 ≤ s089h θ u J0 :=
  s090_exp_tail_nonneg (mul_nonneg hθ hu) J0

/-- A tied factor: `e^{-u} h_{θ,m}(u) ≤ ((1+m)θ/m)^{mJ} e^{-u/(1+m)}`. -/
lemma s090_tied_point {θ u : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) {m J : ℕ} (hm : 1 ≤ m)
    (hu : 0 ≤ u) :
    Real.exp (-u) * s089h θ u (m * J) ≤
      ((1 + (m : ℝ)) * θ / m) ^ (m * J) * Real.exp (-(1 / (1 + (m : ℝ)) * u)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 1 ≤ (m : ℝ) / ((1 + m) * θ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have ht := s090_exp_tail (mul_nonneg hθ0.le hu) hl (m * J)
  have e1 : (m : ℝ) / ((1 + m) * θ) * (θ * u) = u - 1 / (1 + m) * u := by
    field_simp; ring
  rw [e1] at ht
  have e2 : 1 / ((m : ℝ) / ((1 + m) * θ)) ^ (m * J) = ((1 + (m : ℝ)) * θ / m) ^ (m * J) := by
    rw [one_div, ← inv_pow, inv_div]
  unfold s089h
  calc Real.exp (-u) * (Real.exp (θ * u) - ∑ k ∈ range (m * J), (θ * u) ^ k / (k ! : ℝ))
      ≤ Real.exp (-u) * (Real.exp (u - 1 / (1 + m) * u) / ((m : ℝ) / ((1 + m) * θ)) ^ (m * J)) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = 1 / ((m : ℝ) / ((1 + m) * θ)) ^ (m * J) *
          (Real.exp (-u) * Real.exp (u - 1 / (1 + m) * u)) := by ring
    _ = ((1 + (m : ℝ)) * θ / m) ^ (m * J) * Real.exp (-(1 / (1 + (m : ℝ)) * u)) := by
        rw [e2, ← Real.exp_add]; congr 2; ring

/-- Each index: `c_i ρ'_i^{-K} ≤ D L · (target)_i`, `D = 2(c₂+2)2^{c₂}`. -/
lemma s090_index_bound {K A ks c2 m : ℕ} {L ρ θ : ℝ} (typ : Fin 3) (hL : 1 ≤ L)
    (hKL : (K : ℝ) ≤ L) (hks : ks ≤ K + c2)
    (hρ : typ = 0 → 0 < ρ) (hθ : typ = 2 → 0 < θ ∧ 1 ≤ m) :
    (if typ = 0 then 1 else if typ = 1 then 2 * ((ks : ℝ) + 1) * 2 ^ ks
        else ((1 + (m : ℝ)) * θ / m) ^ (m * (K - A))) *
      (1 / (if typ = 0 then ρ else if typ = 1 then 1 / 2 else 1 / (1 + (m : ℝ)))) ^ K ≤
      2 * ((c2 : ℝ) + 2) * 2 ^ c2 * L *
        (if typ = 0 then (1 / ρ) ^ K else if typ = 1 then (4 : ℝ) ^ K
          else s089zeta m ^ K * θ ^ (m * (K - A))) := by
  have hD : (1 : ℝ) ≤ 2 * ((c2 : ℝ) + 2) * 2 ^ c2 := by
    have : (1 : ℝ) ≤ 2 ^ c2 := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 2 * ((c2 : ℝ) + 2) := by linarith [(Nat.cast_nonneg c2 : (0 : ℝ) ≤ c2)]
    nlinarith
  have hDL : (1 : ℝ) ≤ 2 * ((c2 : ℝ) + 2) * 2 ^ c2 * L := by nlinarith
  by_cases h0 : typ = 0
  · simp only [h0, ↓reduceIte]
    have := hρ h0
    nlinarith [pow_nonneg (le_of_lt (one_div_pos.2 this)) K]
  by_cases h1 : typ = 1
  · simp only [h1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    have hks' : (ks : ℝ) + 1 ≤ (c2 + 2) * L := by
      have : (ks : ℝ) ≤ K + c2 := by exact_mod_cast hks
      nlinarith [(Nat.cast_nonneg c2 : (0 : ℝ) ≤ c2)]
    have h2 : (2 : ℝ) ^ ks ≤ 2 ^ K * 2 ^ c2 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hks
    have e4 : (4 : ℝ) ^ K = 2 ^ K * 2 ^ K := by
      rw [← mul_pow]; norm_num
    rw [e4, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    have hp : (0 : ℝ) ≤ 2 ^ K := by positivity
    calc 2 * ((ks : ℝ) + 1) * 2 ^ ks * 2 ^ K ≤ 2 * ((c2 + 2) * L) * (2 ^ K * 2 ^ c2) * 2 ^ K := by
          gcongr
      _ = 2 * ((c2 : ℝ) + 2) * 2 ^ c2 * L * (2 ^ K * 2 ^ K) := by ring
  · have h2 : typ = 2 := by
      revert h0 h1; generalize typ = t; fin_cases t <;> simp
    simp only [h0, h1, ↓reduceIte]
    obtain ⟨hθ0, hm⟩ := hθ h2
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hr : (1 : ℝ) ≤ (1 + m) / m := by rw [le_div_iff₀ (by linarith)]; linarith
    have hz : s089zeta m ^ K = (1 + (m : ℝ)) ^ K * ((1 + m) / m) ^ (m * K) := by
      have hz1 : s089zeta m = (1 + (m : ℝ)) * ((1 + m) / m) ^ m := by
        unfold s089zeta; rw [div_pow, pow_add, pow_one]; ring
      rw [hz1, mul_pow, ← pow_mul]
    have e1 : ((1 + (m : ℝ)) * θ / m) ^ (m * (K - A)) =
        ((1 + m) / m) ^ (m * (K - A)) * θ ^ (m * (K - A)) := by
      rw [← mul_pow]; ring
    have hle : ((1 + (m : ℝ)) / m) ^ (m * (K - A)) ≤ ((1 + m) / m) ^ (m * K) :=
      pow_le_pow_right₀ hr (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [e1, hz, one_div_one_div]
    have hθp : 0 ≤ θ ^ (m * (K - A)) := by positivity
    have hX : 0 ≤ (1 + (m : ℝ)) ^ K * ((1 + m) / m) ^ (m * K) * θ ^ (m * (K - A)) := by
      positivity
    calc ((1 + (m : ℝ)) / m) ^ (m * (K - A)) * θ ^ (m * (K - A)) * (1 + m) ^ K
        ≤ (1 + (m : ℝ)) ^ K * ((1 + m) / m) ^ (m * K) * θ ^ (m * (K - A)) := by
          have : 0 ≤ (1 + (m : ℝ)) ^ K := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hθp this)]
      _ ≤ 2 * ((c2 : ℝ) + 2) * 2 ^ c2 * L *
            ((1 + (m : ℝ)) ^ K * ((1 + m) / m) ^ (m * K) * θ ^ (m * (K - A))) :=
          le_mul_of_one_le_left hX hDL

/-- Each factor `φ_i(u)` is non-negative and at most `c_i e^{-ρ'_i u}`. -/
lemma s090_phi_point {h : ℝ → ℝ} {typ : Fin 3} {ρ θ : ℝ} {m J ks : ℕ} {U u : ℝ} (hu : 0 < u)
    (huU : u ≤ U) (hks : 1 ≤ ks) (hpos : ∀ u : ℝ, 0 < u → u ≤ U → 0 ≤ h u)
    (h1 : ∀ u : ℝ, 0 < u → u ≤ U → h u ≤ 2 * Real.exp u)
    (h2 : ∀ u : ℝ, (ks : ℝ) ≤ u → u ≤ U → h u ≤ 2 * (ks + 1) * (Real.exp 1 * u / ks) ^ ks)
    (hθ : typ = 2 → 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ m) :
    0 ≤ s089phi h typ ρ θ m J u ∧ s089phi h typ ρ θ m J u ≤
      (if typ = 0 then 1 else if typ = 1 then 2 * ((ks : ℝ) + 1) * 2 ^ ks
        else ((1 + (m : ℝ)) * θ / m) ^ (m * J)) *
      Real.exp (-((if typ = 0 then ρ else if typ = 1 then 1 / 2 else 1 / (1 + (m : ℝ))) * u)) := by
  unfold s089phi
  by_cases h0 : typ = 0
  · simp only [h0, ↓reduceIte, one_mul]
    exact ⟨(Real.exp_pos _).le, le_rfl⟩
  by_cases h1' : typ = 1
  · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    exact ⟨mul_nonneg (Real.exp_pos _).le (hpos u hu huU), s090_capped_point hks hu huU h1 h2⟩
  · have h2' : typ = 2 := by
      revert h0 h1'; generalize typ = t; fin_cases t <;> simp
    simp only [h0, h1', ↓reduceIte]
    obtain ⟨hθ0, hθ1, hm⟩ := hθ h2'
    exact ⟨mul_nonneg (Real.exp_pos _).le (s090_s089h_nonneg hθ0.le hu.le _),
      s090_tied_point hθ0 hθ1 hm hu.le⟩

/-- **S89 (Lemma 89(a))**, for a permutation `σ` of a finite index type (a cycle in the book),
for every finite box `[K - A, N]`. Each index is weighted (`typ = 0`, `ρ_i ∈ [q^s, 1]`), capped
(`typ = 1`, the function `h`) or tied (`typ = 2`, `θ_i ∈ (0, 1/2]`, `1 ≤ m_i ≤ m_max`). -/
theorem S089 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 < c0) (c2 s mmax : ℕ) :
    ∃ C0 C : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : ℕ, (A : ℝ) ≤ c0 * Real.logb (1 / q) (s087L q n) →
      ∀ ks : ℕ, s087K q n < ks → ks ≤ s087K q n + c2 →
      ∀ h : ℝ → ℝ,
        (∀ u : ℝ, 0 < u → u ≤ n * q ^ (s087K q n - A) → 0 ≤ h u) →
        (∀ u : ℝ, 0 < u → u ≤ n * q ^ (s087K q n - A) → h u ≤ 2 * Real.exp u) →
        (∀ u : ℝ, (ks : ℝ) ≤ u → u ≤ n * q ^ (s087K q n - A) →
          h u ≤ 2 * (ks + 1) * (Real.exp 1 * u / ks) ^ ks) →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (typ : ι → Fin 3)
        (ρ θ : ι → ℝ) (m : ι → ℕ),
        (∀ i, typ i = 0 → q ^ s ≤ ρ i ∧ ρ i ≤ 1) →
        (∀ i, typ i = 2 → 0 < θ i ∧ θ i ≤ 1 / 2 ∧ 1 ≤ m i ∧ m i ≤ mmax) →
        ∀ N : ℕ,
          ∑ k ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (s087K q n - A) N),
              (∏ i, ((n : ℝ) ^ (k i) / ((k i) ! : ℝ) *
                s089phi h (typ i) (ρ i) (θ i) (m i) (s087K q n - A) (n * q ^ (k i)))) *
                q ^ (∑ i, k i * k (σ i)) ≤
            (C0 * s087L q n ^ C) ^ Fintype.card ι *
              ∏ i, (if typ i = 0 then (1 / ρ i) ^ s087K q n
                else if typ i = 1 then (4 : ℝ) ^ s087K q n
                else s089zeta (m i) ^ s087K q n * θ i ^ (m i * (s087K q n - A))) := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 + mmax)) hq1
  obtain ⟨n1, hn1⟩ := S087 hq0 hq1 hc0 (s + t)
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.1 (s087_eventually hq0 hq1 hc0.le (s + t))
  set a1 := ⌈2 + 4 / Real.log (1 / q)⌉₊ + (s + t) with ha1
  set Cst0 : ℝ := (a1 : ℝ) * (2 / q) ^ a1 + 2 with hCst0
  set Dc : ℝ := 2 * ((c2 : ℝ) + 2) * 2 ^ c2 with hDc
  refine ⟨Cst0 * Dc, 2 * c0 * (a1 : ℝ) + 1, max (max n1 n2) 1, ?_⟩
  intro n hn A hA ks hks1 hks2 h hpos h1 h2 ι _ _ σ typ ρ θ m hρ hθ N
  obtain ⟨hL1, hK1, -, hKL, -, -, -, hKA⟩ :=
    hn2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  set K := s087K q n with hK
  set L := s087L q n with hL
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hAK : A ≤ K := by
    have h3 : (A : ℝ) ≤ c0 * Real.log L / Real.log (1 / q) := by
      have : Real.logb (1 / q) L = Real.log L / Real.log (1 / q) := rfl
      rw [this] at hA; rw [mul_div_assoc]; exact hA
    have : (A : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hks1' : 1 ≤ ks := by omega
  -- the modified weights and constants
  set ρ' : ι → ℝ := fun i =>
    if typ i = 0 then ρ i else if typ i = 1 then 1 / 2 else 1 / (1 + (m i : ℝ)) with hρ'
  set c : ι → ℝ := fun i =>
    if typ i = 0 then 1 else if typ i = 1 then 2 * ((ks : ℝ) + 1) * 2 ^ ks
      else ((1 + (m i : ℝ)) * θ i / m i) ^ (m i * (K - A)) with hc
  have hqt : q ^ (s + t) ≤ q ^ t := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hρ'b : ∀ i, q ^ (s + t) ≤ ρ' i ∧ ρ' i ≤ 1 := by
    intro i
    simp only [hρ']
    by_cases h0 : typ i = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨le_trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) (hρ i h0).1, (hρ i h0).2⟩
    by_cases h1' : typ i = 1
    · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      refine ⟨le_trans hqt (le_trans ht.le ?_), by norm_num⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ mmax := Nat.cast_nonneg _
      linarith
    · have h2' : typ i = 2 := by
        revert h0 h1'; generalize typ i = t; fin_cases t <;> simp
      simp only [h0, h1', ↓reduceIte]
      obtain ⟨-, -, -, hmm⟩ := hθ i h2'
      refine ⟨le_trans hqt (le_trans ht.le ?_), ?_⟩
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m i : ℝ) ≤ mmax := by exact_mod_cast hmm
        linarith
      · rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
        linarith
  have hc0' : ∀ i, 0 ≤ c i := by
    intro i; simp only [hc]
    split_ifs with h0 h1'
    · norm_num
    · positivity
    · have h2' : typ i = 2 := by
        revert h0 h1'; generalize typ i = t; fin_cases t <;> simp
      have := (hθ i h2').1
      positivity
  have hS := hn1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)) A hA σ ρ'
    hρ'b N
  -- pointwise
  have hφ : ∀ i, ∀ k : ℕ, K - A ≤ k →
      0 ≤ s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ k) ∧
      s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ k) ≤
        c i * Real.exp (-(ρ' i * (n * q ^ k))) := by
    intro i k hk
    have hu : 0 < (n : ℝ) * q ^ k := by positivity
    have huU : (n : ℝ) * q ^ k ≤ n * q ^ (K - A) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hk) hnpos.le
    exact s090_phi_point hu huU hks1' hpos h1 h2 fun h2' =>
      ⟨(hθ i h2').1, (hθ i h2').2.1, (hθ i h2').2.2.1⟩
  have hpt : ∀ k ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (K - A) N),
      (∏ i, ((n : ℝ) ^ (k i) / ((k i) ! : ℝ) *
        s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ (k i)))) *
        q ^ (∑ i, k i * k (σ i)) ≤
      (∏ i, c i) * ((∏ i, ((n : ℝ) ^ (k i) / (k i) ! *
        Real.exp (-(ρ' i * n * q ^ (k i))))) * q ^ (∑ i, k i * k (σ i))) := by
    intro k hk
    have hki : ∀ i, K - A ≤ k i := fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)).1
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
      (by positivity)
    · exact mul_nonneg (by positivity) (hφ i (k i) (hki i)).1
    · have := mul_le_mul_of_nonneg_left (hφ i (k i) (hki i)).2
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k i) / ((k i) ! : ℝ))
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc (ρ' i)]; ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hcp : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => hc0' i
  refine (mul_le_mul_of_nonneg_left hS hcp).trans ?_
  set Cst : ℝ := Cst0 * L ^ (2 * c0 * (a1 : ℝ)) with hCst
  have hCst0' : 0 ≤ Cst := by positivity
  have hLpos : 0 < L := by linarith
  have hC : Cst0 * Dc * L ^ (2 * c0 * (a1 : ℝ) + 1) = Cst * (Dc * L) := by
    rw [Real.rpow_add_one hLpos.ne', hCst]; ring
  rw [hC]
  have key : ∀ (a : ℝ) (f : ι → ℝ), ∏ i, (a * f i) = a ^ Fintype.card ι * ∏ i, f i :=
    fun a f => by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hρ'0 : ∀ i, 0 ≤ ρ' i := fun i => le_trans (by positivity) (hρ'b i).1
  clear_value c ρ' Cst Dc
  have eL : (∏ i, c i) * (Cst ^ Fintype.card ι * ∏ i, (1 / ρ' i) ^ K) =
      ∏ i, (Cst * (c i * (1 / ρ' i) ^ K)) := by
    rw [key, Finset.prod_mul_distrib]; ring
  have eR : (Cst * (Dc * L)) ^ Fintype.card ι *
      ∏ i, (if typ i = 0 then (1 / ρ i) ^ K else if typ i = 1 then (4 : ℝ) ^ K
        else s089zeta (m i) ^ K * θ i ^ (m i * (K - A))) =
      ∏ i, (Cst * (Dc * L * (if typ i = 0 then (1 / ρ i) ^ K else if typ i = 1 then (4 : ℝ) ^ K
        else s089zeta (m i) ^ K * θ i ^ (m i * (K - A))))) := by
    rw [key, key, mul_pow]; ring
  rw [eL, eR]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg hCst0' (mul_nonneg (hc0' i) ?_))
    fun i _ => mul_le_mul_of_nonneg_left ?_ hCst0'
  · have := hρ'0 i
    positivity
  · rw [hc, hρ', hDc]
    exact s090_index_bound (typ i) hL1 hKL hks2
      (fun h0 => lt_of_lt_of_le (by positivity) (hρ i h0).1)
      (fun h2' => ⟨(hθ i h2').1, (hθ i h2').2.2.1⟩)

end Modal.Random
