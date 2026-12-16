import Maths.Random.S212Asym

/-!
# S212: the second-moment ratio is bounded

`ratio_le`: under explicit numerical hypotheses (checked for `n = n_k`, `q = 2^k` in
`S212Lim.lean`),

  `∑_i C(k,i) C(n-k,k-i) B_sum(i) ≤ 65 · |Cfg| · P₀²`,

so `E[Z²] ≤ 65 E[Z]²`. The book shows `E[Z²] ≤ (1 + o(1)) E[Z]²`; a bounded ratio is enough
for a positive lower bound (Paley–Zygmund). As in the book, the sum is split at
`i = k - L` (`2^L ≥ 64k²`): for small overlaps each pair is at most `4` times a product
(`Γ ≤ 4`), and the overlaps are rare; for large overlaps the pair bound is compared with the
first moment `M = C(n-q,k) 2^{-k²}` directly (the book's Cases I and II; the factor
`e^{u/4}` of its Case II is `Γ_F ≤ (1 - 3t/4)^m / β^{2n'}`).
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

/-- `Γ(i, e₀) = g^m / β^{2n'}`. -/
noncomputable def Gam (n k i : ℕ) (e0 : Bool) : ℝ :=
  gpair k i e0 ^ (n - (2 * k + 4)) / β k ^ (2 * (n - k - 1))

lemma Gam_nonneg (n k i : ℕ) (e0 : Bool) : 0 ≤ Gam n k i e0 := by
  unfold Gam
  have := gpair_nonneg k i e0
  have := beta_pos' k
  positivity

lemma half_pow_sub {a b : ℕ} (h : b ≤ a) : (1 / 2 : ℝ) ^ (a - b) = (1 / 2) ^ a * 2 ^ b := by
  have : (1 / 2 : ℝ) ^ a = (1 / 2) ^ (a - b) * (1 / 2) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [this, mul_assoc, ← mul_pow]; norm_num

/-- `B(i, e₀, e₁) ≤ P₀² 2^{i²} (4^i if e₁) 2 Γ(i, e₀)`. -/
lemma Bpair_le_P0 {n k i : ℕ} (hi : i ≤ k) (e0 e1 : Bool) :
    Bpair n k i e0 e1 ≤
      P0 n k ^ 2 * 2 ^ (i ^ 2) * (if e1 then 4 ^ i else 1) * 2 * Gam n k i e0 := by
  unfold Bpair P0 Gam
  have hβ := beta_pos' k
  have hi2 : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
  have h4 : 2 * i * (if e1 then 1 else 0) ≤ 4 * k := by split_ifs <;> omega
  rw [half_pow_sub hi2, half_pow_sub h4]
  have h2 : (1 / 2 : ℝ) ^ (2 - (if e0 && e1 then 1 else 0)) ≤ 2 * (1 / 2) ^ 2 := by
    split_ifs <;> norm_num
  have hg : 0 ≤ gpair k i e0 ^ (n - (2 * k + 4)) := pow_nonneg (gpair_nonneg k i e0) _
  have e4 : (2 : ℝ) ^ (2 * i * (if e1 then 1 else 0)) = if e1 then 4 ^ i else 1 := by
    split_ifs
    · rw [mul_one, pow_mul]; norm_num
    · simp
  rw [e4]
  have hpos : (0 : ℝ) ≤ (if e1 then (4 : ℝ) ^ i else 1) := by split_ifs <;> positivity
  have hβn : β k ^ (2 * (n - k - 1)) ≠ 0 := by positivity
  have e : ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 1) * β k ^ (n - k - 1)) ^ 2 =
      (1 / 2) ^ (2 * k ^ 2) * (1 / 2) ^ (4 * k) * (1 / 2) ^ 2 * β k ^ (2 * (n - k - 1)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show (k ^ 2 + 2 * k + 1) * 2 = 2 * k ^ 2 + 4 * k + 2 by ring,
      pow_add, pow_add]; ring
  rw [e]
  calc (1 / 2 : ℝ) ^ (2 * k ^ 2) * 2 ^ (i ^ 2) * ((1 / 2) ^ (4 * k) * (if e1 then 4 ^ i else 1)) *
        (1 / 2) ^ (2 - (if e0 && e1 then 1 else 0)) * gpair k i e0 ^ (n - (2 * k + 4))
      ≤ (1 / 2 : ℝ) ^ (2 * k ^ 2) * 2 ^ (i ^ 2) * ((1 / 2) ^ (4 * k) * (if e1 then 4 ^ i else 1)) *
        (2 * (1 / 2) ^ 2) * gpair k i e0 ^ (n - (2 * k + 4)) := by gcongr
    _ = _ := by field_simp

/-- `Y(i)`: the bound for `B_sum(i) / (P₀² 2^{i²})`. -/
noncomputable def Ysum (n k q i : ℕ) : ℝ :=
  2 * (((q : ℝ) - 1) ^ 2 * Gam n k i false +
    ((q : ℝ) - 1) * (Gam n k i true + 4 ^ i * Gam n k i false) + 4 ^ i * Gam n k i true)

lemma Bsum_le {n k q i : ℕ} (hq : 1 ≤ q) (hi : i ≤ k) :
    Bsum n k q i ≤ P0 n k ^ 2 * 2 ^ (i ^ 2) * Ysum n k q i := by
  unfold Bsum Ysum
  have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have b1 := Bpair_le_P0 (n := n) hi false false
  have b2 := Bpair_le_P0 (n := n) hi true false
  have b3 := Bpair_le_P0 (n := n) hi false true
  have b4 := Bpair_le_P0 (n := n) hi true true
  simp only [if_true, if_false, Bool.false_eq_true] at b1 b2 b3 b4
  have hP := sq_nonneg (P0 n k)
  have h2 : (0 : ℝ) ≤ 2 ^ (i ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left b1 (sq_nonneg ((q : ℝ) - 1))
  have h2 := mul_le_mul_of_nonneg_left b2 hq'
  have h3 := mul_le_mul_of_nonneg_left b3 hq'
  have key := add_le_add (add_le_add h1 (add_le_add h2 h3)) b4
  refine (le_of_eq (by ring)).trans (key.trans (le_of_eq (by ring)))

lemma geom_half_le (k : ℕ) : ∑ i ∈ range (k + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
  have := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) (k + 1)
  rw [this]
  have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

lemma geom_half_rev_le (k : ℕ) : ∑ i ∈ range (k + 1), (1 / 2 : ℝ) ^ (k - i) ≤ 2 := by
  have h := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (k + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]; exact geom_half_le k

/-- **The ratio.** -/
theorem ratio_le (n k L : ℕ) (hk : 1 ≤ k) {Bb Gf : ℝ}
    (hsmall : ∀ i, i + L ≤ k → ∀ e0, Gam n k i e0 ≤ 4)
    (hBb : ∀ i ≤ k, ∀ e0, Gam n k i e0 ≤ Bb)
    (hGf : ∀ i ≤ k, Gam n k i false ≤ Gf)
    (hchoose : ∀ i, i + L ≤ k → (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) *
      4 ^ i ≤ (n - 2 ^ k).choose k * (2 * (1 / 2) ^ i))
    (hlarge : ∀ i ≤ k, k < i + L → (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
      2 ^ (i ^ 2) ≤ 2 ^ (k ^ 2) * (1 / 2) ^ (k - i))
    (hM : 4 * (3 * Bb + 2 ^ k * Gf) * 2 ^ (k ^ 2) ≤ (n - 2 ^ k).choose k) :
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Bsum n k (2 ^ k) i ≤
      65 * (((n - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) * P0 n k ^ 2) := by
  set q : ℕ := 2 ^ k with hqdef
  have hq2 : 2 ≤ q := by
    rw [hqdef]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : 1 ≤ q := by omega
  set C := ((n - q).choose k : ℝ)
  set Q := (q : ℝ) * ((q : ℝ) - 1)
  have hQ0 : 0 < Q := by unfold Q; nlinarith
  have hcast : (((n - q).choose k * (q * (q - 1)) : ℕ) : ℝ) = C * Q := by
    unfold C Q; push_cast [Nat.cast_sub hq1]; ring
  rw [hcast]
  have hP := sq_nonneg (P0 n k)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hBb0 : 0 ≤ Bb := (Gam_nonneg n k 0 false).trans (hBb 0 (Nat.zero_le _) false)
  have hGf0 : 0 ≤ Gf := (Gam_nonneg n k 0 false).trans (hGf 0 (Nat.zero_le _))
  -- the pointwise bound for `Y`
  have hY : ∀ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
      (2 ^ (i ^ 2) * Ysum n k q i) ≤
        Q * (16 * (C * (2 * (1 / 2) ^ i)) + 2 * (3 * Bb + 2 ^ k * Gf) *
          (2 ^ (k ^ 2) * (1 / 2) ^ (k - i))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hcc : (0 : ℝ) ≤ (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) := by
      positivity
    have h4i : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    have hq' : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hG := fun e0 => Gam_nonneg n k i e0
    by_cases hs : i + L ≤ k
    · -- small overlap
      have hYs : Ysum n k q i ≤ 16 * 4 ^ i * Q := by
        unfold Ysum Q
        have g1 := hsmall i hs false
        have g2 := hsmall i hs true
        have e1 : ((q : ℝ) - 1) ^ 2 * Gam n k i false ≤ ((q : ℝ) - 1) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left g1 (sq_nonneg _)
        have e2 : ((q : ℝ) - 1) * (Gam n k i true + 4 ^ i * Gam n k i false) ≤
            ((q : ℝ) - 1) * (4 + 4 ^ i * 4) :=
          mul_le_mul_of_nonneg_left (add_le_add g2 (mul_le_mul_of_nonneg_left g1 (by positivity)))
            hq'
        have e3 : (4 : ℝ) ^ i * Gam n k i true ≤ 4 ^ i * 4 :=
          mul_le_mul_of_nonneg_left g2 (by positivity)
        have : 2 * (((q : ℝ) - 1) ^ 2 * 4 + ((q : ℝ) - 1) * (4 + 4 ^ i * 4) + 4 ^ i * 4) ≤
            16 * 4 ^ i * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
        linarith
      have hc := hchoose i hs
      have hrhs : 0 ≤ 2 * (3 * Bb + 2 ^ k * Gf) * (2 ^ (k ^ 2) * (1 / 2) ^ (k - i)) := by
        positivity
      calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (2 ^ (i ^ 2) * Ysum n k q i)
          = (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * Ysum n k q i := by ring
        _ ≤ (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * (16 * 4 ^ i * Q) :=
            mul_le_mul_of_nonneg_left hYs hcc
        _ = Q * 16 * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * 4 ^ i) := by
            ring
        _ ≤ Q * 16 * (C * (2 * (1 / 2) ^ i)) := by gcongr
        _ ≤ _ := by nlinarith
    · -- large overlap
      push Not at hs
      have hYl : Ysum n k q i ≤ 2 * Q * (3 * Bb + 2 ^ k * Gf) := by
        unfold Ysum Q
        have g1 := hBb i hik false
        have g2 := hBb i hik true
        have g3 := hGf i hik
        have h4 : (4 : ℝ) ^ i ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hik
        have hqq : (4 : ℝ) ^ k = (q : ℝ) * q := by
          rw [hqdef]; push_cast; rw [← mul_pow]; norm_num
        have e1 : ((q : ℝ) - 1) ^ 2 * Gam n k i false ≤ ((q : ℝ) - 1) ^ 2 * Bb :=
          mul_le_mul_of_nonneg_left g1 (sq_nonneg _)
        have e2 : ((q : ℝ) - 1) * Gam n k i true ≤ ((q : ℝ) - 1) * Bb :=
          mul_le_mul_of_nonneg_left g2 hq'
        have e3 : ((q : ℝ) - 1) * (4 ^ i * Gam n k i false) ≤ ((q : ℝ) - 1) * (4 ^ k * Gf) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4 g3 (hG false) (by positivity)) hq'
        have e4 : (4 : ℝ) ^ i * Gam n k i true ≤ 4 ^ k * Bb :=
          mul_le_mul h4 g2 (hG true) (by positivity)
        have hq2k : (q : ℝ) = 2 ^ k := by rw [hqdef]; push_cast; rfl
        have : 2 * (((q : ℝ) - 1) ^ 2 * Bb + ((q : ℝ) - 1) * Bb + ((q : ℝ) - 1) * (4 ^ k * Gf) +
            4 ^ k * Bb) ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) * (3 * Bb + 2 ^ k * Gf) := by
          rw [hqq, ← hq2k]
          nlinarith [mul_nonneg hq' hBb0, mul_nonneg (mul_nonneg hq' hq') hBb0]
        nlinarith
      have hl := hlarge i hik hs
      have hrhs : 0 ≤ 16 * (C * (2 * (1 / 2) ^ i)) := by positivity
      calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (2 ^ (i ^ 2) * Ysum n k q i)
          = (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) * Ysum n k q i := by ring
        _ ≤ (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) *
              (2 * Q * (3 * Bb + 2 ^ k * Gf)) := mul_le_mul_of_nonneg_left hYl hcc
        _ ≤ 2 ^ (k ^ 2) * (1 / 2) ^ (k - i) * (2 * Q * (3 * Bb + 2 ^ k * Gf)) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ _ := by nlinarith
  calc ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * Bsum n k q i
      ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (P0 n k ^ 2 * 2 ^ (i ^ 2) * Ysum n k q i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (Bsum_le hq1 (Nat.lt_succ_iff.1 (mem_range.1 hi)))
          (by positivity)
    _ = P0 n k ^ 2 * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (2 ^ (i ^ 2) * Ysum n k q i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ P0 n k ^ 2 * ∑ i ∈ range (k + 1), Q * (16 * (C * (2 * (1 / 2) ^ i)) +
          2 * (3 * Bb + 2 ^ k * Gf) * (2 ^ (k ^ 2) * (1 / 2) ^ (k - i))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hY) hP
    _ = P0 n k ^ 2 * Q * (32 * C * ∑ i ∈ range (k + 1), (1 / 2 : ℝ) ^ i +
          2 * (3 * Bb + 2 ^ k * Gf) * 2 ^ (k ^ 2) *
            ∑ i ∈ range (k + 1), (1 / 2 : ℝ) ^ (k - i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ P0 n k ^ 2 * Q * (32 * C * 2 + 2 * (3 * Bb + 2 ^ k * Gf) * 2 ^ (k ^ 2) * 2) := by
        have h1 := geom_half_le k
        have h2 := geom_half_rev_le k
        have : 0 ≤ 2 * (3 * Bb + 2 ^ k * Gf) * 2 ^ (k ^ 2) := by positivity
        gcongr
    _ ≤ 65 * (C * Q * P0 n k ^ 2) := by
        have : P0 n k ^ 2 * Q * (2 * (3 * Bb + 2 ^ k * Gf) * 2 ^ (k ^ 2) * 2) ≤
            P0 n k ^ 2 * Q * C := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hP hQ0.le)
          linarith
        nlinarith [mul_nonneg hP hQ0.le]

end Modal.S212
