import Maths.Random.S142SMUniq
import Maths.Random.S107SMFirst
import Maths.Random.S107SMExp

/-!
# S142 with the pattern engine, part 5: the first moment from below

Theorem 142 (monograph Theorem A.46), at `p = 1/2`. The lower bound `E_low` of the pattern
engine (`|Cfg| 2^{-α} ι e₀^{n-t}`), split into factors whose logarithms are estimated here and
in `S142SMAsym`.

* `s142sm_Elow_core`: `E_low ≥ M E_core` with `E_core = |Cfg| 2^{-α_max} ι e₀^{n-t}`,
  `α_max = (k + 2c) k + t + 2c`, and `M = s142M P c` (`1` in case (D), `C(2c, c) ≤ 4^c` in
  the twin case), when `P.Ok` and `k ≤ c`. So the multiplicity of the close pairs is paid by
  the first moment;
* `s142sm_Ecore_split`: `E_core ≥ (1 - t²/n) ι · n 2^{-t} · E W''_{64} · (1 - 2^{-c})^n · Q`
  with `E W''_{64} = s200EW (1/2) n k c` (the seed and the class `C₁`, as in Theorem 64) and
  `Q = C(n,c) 2^{-kc} 2^{-2c} (1 - 2^{-c})^n` (the class `C₂` and the two arrows per point of a
  class that `α_max` charges);
* `s142_Q_ge`: `Q ≥ exp(e (1 + log(D/e)) - 1 - log √e - 2)` with `D = (n + 1 - e) 2^{-k} 2^{-δ}`
  (as `s107sm_Q_ge`, without its last factor);
* `s142_phi`, `s142_exponent`: the exponent per `L`, `3 + 3 ln x - 4 ln 2 - x ≥ 0.3` on
  `x = n 2^{-k}/L ∈ [2, 4]`, and the lower bound `0.3 L - 25 - 3 log₂ L` for the sum of the
  logarithms of the factors. This is the book's exponent
  `3 + 3 ln x - x - (2 + ι + ρ₁ + ρ₂) ln 2` at the largest cost `2` (the twin case included);
  the book gets `E[W] ≥ n^{0.45}` on its window `(2.1 L, 4.2 L]`, the weaker
  `E_low ≥ M e^{L/4}` here is enough.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Modal.PatSM

variable {n : ℕ}

/-- `α_max = (k + 2c) k + t + 2c`. -/
def s142smαmax (k c : ℕ) : ℕ := (k + 2 * c) * k + (k + 2 * c + 1) + 2 * c

/-- `E_core = |Cfg| 2^{-α_max} ι e₀^{n-t}`. -/
noncomputable def s142Ecore (n k c : ℕ) : ℝ :=
  ((s062Cfg n (s142smS k c)).card : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s142smαmax k c * s142smι k c * s142smE0 k c ^ (n - (k + 2 * c + 1)))

/-- **`E_low ≥ M E_core`** when `P.Ok` and `k ≤ c`. -/
lemma s142sm_Elow_core (P : S142Par) {k c : ℕ} (hP : P.Ok) (hkc : k ≤ c)
    (hι : 0 ≤ s142smι k c) :
    (s142M P c : ℝ) * s142Ecore n k c ≤
      psmElow (1 / 2) (s142smD n P k c) (s142smα P k c) (s142smι k c) := by
  unfold psmElow s142Ecore
  have hs : (s142smD n P k c).s = s142smS k c := rfl
  have he0 : (s142smD n P k c).e0 = s142smE0 k c := rfl
  rw [hs, he0, s142sm_sum_s]
  have hE0 : 0 ≤ s142smE0 k c ^ (n - (k + 2 * c + 1)) := pow_nonneg (s142sm_E0_nonneg k c) _
  have hkey : (s142M P c : ℝ) * (1 - 1 / 2 : ℝ) ^ s142smαmax k c ≤
      (1 - 1 / 2 : ℝ) ^ s142smα P k c := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    obtain ⟨-, -, hcost⟩ := hP
    unfold s142M
    by_cases hu : P.uniq = true
    · simp only [hu, ↓reduceIte, Nat.cast_one, one_mul]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      unfold S142Par.cost at hcost
      unfold s142smα s142smαmax
      simp only [hu, ↓reduceIte] at hcost
      split_ifs at hcost ⊢ <;> omega
    · have hu' : P.uniq = false := by simpa using hu
      simp only [hu', Bool.false_eq_true, ↓reduceIte]
      unfold S142Par.cost at hcost
      simp only [hu', Bool.false_eq_true, ↓reduceIte] at hcost
      have hys : P.ys = true := by
        by_contra h; simp only [h, ↓reduceIte] at hcost; split_ifs at hcost <;>
          omega
      have hr₁ : P.r₁ = false := by
        by_contra h; simp only [Bool.not_eq_false] at h; simp only [h, hys, ↓reduceIte] at hcost
        split_ifs at hcost <;> omega
      have hr₂ : P.r₂ = false := by
        by_contra h; simp only [Bool.not_eq_false] at h; simp only [h, hys, ↓reduceIte] at hcost
        split_ifs at hcost <;> omega
      have hα : s142smα P k c = (k + 2 * c) * k + (k + 2 * c + 1) := by
        unfold s142smα; simp [hys, hr₁, hr₂]
      have hM : ((2 * c).choose c : ℝ) ≤ 2 ^ (2 * c) := by
        exact_mod_cast Nat.choose_le_two_pow (2 * c) c
      rw [hα, s142smαmax, pow_add (1 / 2 : ℝ) _ (2 * c)]
      have h2 : (2 : ℝ) ^ (2 * c) * (1 / 2 : ℝ) ^ (2 * c) = 1 := by
        rw [← mul_pow]; norm_num
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ ((k + 2 * c) * k + (k + 2 * c + 1)) := by positivity
      calc ((2 * c).choose c : ℝ) * ((1 / 2 : ℝ) ^ ((k + 2 * c) * k + (k + 2 * c + 1)) *
            (1 / 2 : ℝ) ^ (2 * c))
          ≤ (2 : ℝ) ^ (2 * c) * ((1 / 2 : ℝ) ^ ((k + 2 * c) * k + (k + 2 * c + 1)) *
            (1 / 2 : ℝ) ^ (2 * c)) := by gcongr
        _ = _ := by rw [mul_comm ((1 / 2 : ℝ) ^ _), ← mul_assoc, h2, one_mul]
  have hC : (0 : ℝ) ≤ (s062Cfg n (s142smS k c)).card := Nat.cast_nonneg _
  calc (s142M P c : ℝ) * (((s062Cfg n (s142smS k c)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s142smαmax k c * s142smι k c * s142smE0 k c ^ (n - (k + 2 * c + 1))))
      = ((s062Cfg n (s142smS k c)).card : ℝ) * (((s142M P c : ℝ) *
          (1 - 1 / 2 : ℝ) ^ s142smαmax k c) * s142smι k c *
          s142smE0 k c ^ (n - (k + 2 * c + 1))) := by ring
    _ ≤ _ := by gcongr

/-- **The factors of `E_core`.** -/
lemma s142sm_Ecore_split {k c : ℕ} (hn : 1 ≤ n) (hι : 0 ≤ s142smι k c)
    (ht : 0 ≤ 1 - ((k + 2 * c + 1 : ℕ) : ℝ) ^ 2 / n) :
    (1 - ((k + 2 * c + 1 : ℕ) : ℝ) ^ 2 / n) * s142smι k c *
        ((n : ℝ) * (1 / 2 : ℝ) ^ (k + 2 * c + 1)) * s200EW (1 / 2) n k c *
        (1 - (1 / 2 : ℝ) ^ c) ^ n *
        ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (2 * c) *
          (1 - (1 / 2 : ℝ) ^ c) ^ n) ≤
      s142Ecore n k c := by
  unfold s142Ecore
  have hcard := s062_card_cfg_ge (s142smS k c) hn
  have hprod : (∏ a, (n.choose (s142smS k c a) : ℝ)) =
      n.choose k * n.choose c * n.choose c * n := by
    simp [s142smS, Fin.prod_univ_four]
  have hsum : (∑ a, (s142smS k c a : ℝ)) = ((k + 2 * c + 1 : ℕ) : ℝ) := by
    simp [s142smS, Fin.sum_univ_four]; ring
  rw [hprod, hsum] at hcard
  set t := k + 2 * c + 1 with htdef
  set a1 := 1 - (1 / 2 : ℝ) ^ k with ha1
  set a2 := 1 - (1 / 2 : ℝ) ^ c with ha2
  have hb : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := fun j => by
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j
    constructor <;> linarith
  obtain ⟨a10, a11⟩ := hb k
  obtain ⟨a20, a21⟩ := hb c
  have hE0 : s142smE0 k c = a1 * a2 * a2 := rfl
  have he : a1 ^ (n - k - c) * a2 ^ n * a2 ^ n ≤ s142smE0 k c ^ (n - t) := by
    rw [hE0, mul_pow, mul_pow]
    have h1 : a1 ^ (n - k - c) ≤ a1 ^ (n - t) := pow_le_pow_of_le_one a10 a11 (by omega)
    have h2 : a2 ^ n ≤ a2 ^ (n - t) := pow_le_pow_of_le_one a20 a21 (by omega)
    gcongr
  have hα : (1 - 1 / 2 : ℝ) ^ s142smαmax k c = (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c *
      (1 / 2 : ℝ) ^ t * (((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (2 * c)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add]
    congr 1
    unfold s142smαmax
    ring
  have hEW : s200EW (1 / 2) n k c = n.choose k * ((n - k).choose c *
      ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c))) := by
    rw [s200_EW_eq]; unfold s200P1; norm_num; left; left; rfl
  have hch : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ s142smαmax k c * s142smι k c := by positivity
  calc _ = (1 - (t : ℝ) ^ 2 / n) * s142smι k c * ((n : ℝ) * (1 / 2 : ℝ) ^ t) *
          ((n.choose k : ℝ) * ((n - k).choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
          ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (2 * c) * a2 ^ n) := by
        rw [hEW]
    _ ≤ (n.choose k * n.choose c * n.choose c * n : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          ((1 - 1 / 2 : ℝ) ^ s142smαmax k c * s142smι k c *
            (a1 ^ (n - k - c) * a2 ^ n * a2 ^ n)) := by
        rw [hα]
        have : 0 ≤ (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c) := by
          positivity
        calc _ ≤ (1 - (t : ℝ) ^ 2 / n) * s142smι k c * ((n : ℝ) * (1 / 2 : ℝ) ^ t) *
              ((n.choose k : ℝ) * (n.choose c *
                ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
              ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (2 * c) * a2 ^ n) := by
              gcongr
          _ = _ := by ring
    _ ≤ ((s062Cfg n (s142smS k c)).card : ℝ) *
          ((1 - 1 / 2 : ℝ) ^ s142smαmax k c * s142smι k c *
            (a1 ^ (n - k - c) * a2 ^ n * a2 ^ n)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        positivity
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left he hpos

/-- **The factor of the second class from below** (as `s107sm_Q_ge`, without its last
factor). -/
lemma s142_Q_ge {k e δ : ℕ} (he1 : 1 ≤ e) (hen : e ≤ n)
    (hne : (n : ℝ) * (1 / 2 : ℝ) ^ e ≤ 1) :
    Real.exp (e * (1 + Real.log (((n + 1 - e : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ / e)) -
        1 - Real.log (Real.sqrt e) - 2) ≤
      (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) *
        (1 - (1 / 2 : ℝ) ^ e) ^ n := by
  set M : ℝ := ((n + 1 - e : ℕ) : ℝ) with hM
  set y : ℝ := (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ with hy
  have hy0 : 0 < y := by positivity
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast (by omega : 0 < n + 1 - e)
  have he0 : (0 : ℝ) < e := by exact_mod_cast he1
  set D := M * y with hD
  have hD0 : 0 < D := mul_pos hM0 hy0
  have eD : M * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ = D := by rw [hD, hy]; ring
  rw [eD]
  have hchoose := s200_choose_ge n e
  have hfac := s055_factorial_le e he1
  have hpow : ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) = y ^ e := by
    rw [hy, mul_pow, pow_mul]
  have hB : (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) ≤
      (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (δ * e) := by
    rw [mul_assoc, hpow]
    have e1 : (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) =
        M ^ e / (Real.exp 1 * Real.sqrt e * ((e : ℝ) / Real.exp 1) ^ e) * y ^ e := by
      rw [hD, div_pow, mul_pow, mul_pow, div_pow]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0.le e)
    refine le_trans ?_ hchoose
    exact div_le_div_of_nonneg_left (pow_nonneg hM0.le e) (by positivity) hfac
  have hexpB : Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e)) =
      (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Real.sqrt_pos.2 he0), Real.exp_natCast_mul,
      Real.exp_add, Real.exp_log (div_pos hD0 he0)]
    rw [hD]; ring
  have hq1 : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he1
      _ = 1 / 2 := by norm_num
  have h3 := s107_one_sub_pow_ge (by positivity) hq1 n
  have h3' : Real.exp (-2) ≤ (1 - (1 / 2 : ℝ) ^ e) ^ n := by
    refine le_trans (Real.exp_le_exp.2 ?_) h3
    have : (n : ℝ) * ((1 / 2 : ℝ) ^ e) ^ 2 ≤ n * (1 / 2 : ℝ) ^ e / 2 := by
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
      have : ((1 / 2 : ℝ) ^ e) ^ 2 ≤ (1 / 2 : ℝ) ^ e / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
      linarith
    linarith
  have e2 : Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e) - 2) =
      Real.exp (e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e)) * Real.exp (-2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2, hexpB]
  have hB0 : 0 ≤ (Real.exp 1 * D / e) ^ e / (Real.exp 1 * Real.sqrt e) := by positivity
  exact mul_le_mul hB h3' (Real.exp_pos _).le (hB0.trans hB)

/-! ## The exponent -/

/-- **The exponent per `L` is at least `0.3`** on `[2, 4]`. -/
lemma s142_phi {x : ℝ} (hx1 : 2 ≤ x) (hx2 : x ≤ 4) :
    (0.3 : ℝ) ≤ 3 + 3 * Real.log x - 4 * Real.log 2 - x := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set a := (4 - x) / 2 with ha
  set b := (x - 2) / 2 with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have hb0 : 0 ≤ b := div_nonneg (by linarith) (by norm_num)
  have hab : a + b = 1 := by rw [ha, hb]; ring
  have hx : a * 2 + b * 4 = x := by rw [ha, hb]; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 4)) ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hx] at hconc
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hl4] at hconc
  have e1 : (0.3 : ℝ) ≤ 3 + 3 * Real.log 2 - 4 * Real.log 2 - 2 := by linarith
  have e2 : (0.3 : ℝ) ≤ 3 + 3 * (2 * Real.log 2) - 4 * Real.log 2 - 4 := by linarith
  nlinarith

/-- `L (1 + B) - 5 ≤ c (1 + (B - log(c/L)))` for `c ∈ [L + 1, L + 2]` and `1 + B ≥ -1`. -/
lemma s142_ex_t3 {L c B lcl : ℝ} (hL : 4 ≤ L) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (hB : -1 ≤ 1 + B) (hcl : lcl ≤ c / L - 1) :
    L * (1 + B) - 5 ≤ c * (1 + (B - lcl)) := by
  have hL0 : 0 < L := by linarith
  have i1 : c * (c / L - 1) ≤ 3 := by
    have e2 : c * (c / L - 1) = c * (c - L) / L := by field_simp
    rw [e2, div_le_iff₀ hL0]; nlinarith
  have i2 : c * lcl ≤ c * (c / L - 1) := mul_le_mul_of_nonneg_left hcl (by linarith)
  have i3 := mul_nonneg (sub_nonneg.2 (by linarith : L ≤ c)) (by linarith : (0 : ℝ) ≤ 2 + B)
  have e : c * (1 + (B - lcl)) = c * (1 + B) - c * lcl := by ring
  nlinarith

/-- **The exponent of the first moment**, as a sum of the logarithms of its factors: the seed
(`k (1 + log(U/(L+2)))`), the class `C₁` (`c (1 + log(U/c))`), the class `C₂`
(`c (1 + log(D/c))` with `D ≥ U (1 - 1/L)/4`), the outside points (`-U`), the arrows to the
anchor (`-(k + 2c + 1) log 2`) and the choice of the anchor (`L log 2`). -/
lemma s142_exponent {L U k c D : ℝ} (hL : 1000 ≤ L) (hU1 : 2 * L ≤ U) (hU2 : U ≤ 4 * L)
    (hk1 : L - 2 - Real.logb 2 L ≤ k) (hk2 : k ≤ L) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (hD : 1 / 4 * U * (1 - 1 / L) ≤ D) :
    0.3 * L - 25 - 3 * Real.logb 2 L ≤
      k * (1 + Real.log (U / (L + 2))) + c * (1 + Real.log (U / c)) + c * (1 + Real.log (D / c)) -
        U - (k + 2 * c + 1) * Real.log 2 + L * Real.log 2 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  set x := U / L with hxdef
  have hUx : U = x * L := by rw [hxdef]; field_simp
  have hx1 : 2 ≤ x := by rw [hxdef, le_div_iff₀ hL0]; linarith
  have hx2 : x ≤ 4 := by rw [hxdef, div_le_iff₀ hL0]; linarith
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U := by rw [hUx]; positivity
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog2L : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hphi := s142_phi hx1 hx2
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  -- (1) the seed
  have hA1 : Real.log x - 2 / L ≤ Real.log (U / (L + 2)) := by
    have e : U / (L + 2) = x * (L / (L + 2)) := by rw [hUx]; field_simp
    rw [e, Real.log_mul hx0.ne' (by positivity)]
    have : Real.log ((L + 2) / L) ≤ (L + 2) / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : Real.log (L / (L + 2)) = - Real.log ((L + 2) / L) := by
      rw [← Real.log_inv, inv_div]
    have e3 : (L + 2) / L - 1 = 2 / L := by field_simp; ring
    linarith
  have hA2 : Real.log (U / (L + 2)) ≤ 1.9 := by
    have : U / (L + 2) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have := Real.log_le_log (div_pos hU0 (by linarith : (0 : ℝ) < L + 2)) this
    linarith
  have t1 := s107_ex_t1 hL0 hA1 hA2 hk1 hk2
  -- (2) the class `C₁`
  have t2 : L * (1 + Real.log x) - 3 ≤ c * (1 + Real.log (U / c)) := by
    have hc0 : 0 < c := by linarith
    have e : U / c = x * (L / c) := by rw [hUx]; field_simp
    have hlc : Real.log (L / c) = - Real.log (c / L) := by rw [← Real.log_inv, inv_div]
    have hcl : Real.log (c / L) ≤ c / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e, Real.log_mul hx0.ne' (by positivity), hlc]
    have := s107_ex_t2 (by linarith) hc1 hc2 hlogx0 hcl
    rw [sub_eq_add_neg] at this
    exact this
  -- (3) the class `C₂`
  have h1L : 1 / L < 1 := by rw [div_lt_one hL0]; linarith
  have hD0 : 0 < D := by
    have : 0 < 1 / 4 * U * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    linarith
  have hB1 : -(2 * Real.log 2) + Real.log x - 2 / L ≤ Real.log (D / L) := by
    have hpos : 0 < 1 / 4 * x * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    have h1 : 1 / 4 * x * (1 - 1 / L) ≤ D / L := by
      rw [le_div_iff₀ hL0]; rw [hUx] at hD; linarith
    have h2 := Real.log_le_log hpos h1
    have h1L' : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have h3 := s200_log_one_sub_ge (x := 1 / L) (by positivity) h1L'
    have hL1 : (1 : ℝ) - 1 / L ≠ 0 := by linarith
    rw [Real.log_mul (by positivity) hL1, Real.log_mul (by norm_num) hx0.ne'] at h2
    have e4 : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by rw [one_div, Real.log_inv, hl4]
    rw [e4] at h2
    have e5 : -2 * (1 / L) = - (2 / L) := by ring
    linarith
  have h2L : 2 / L ≤ 1 / 100 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hB2 : -1 ≤ 1 + Real.log (D / L) := by
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx1
    linarith
  have t3 : L * (1 + Real.log (D / L)) - 5 ≤ c * (1 + Real.log (D / c)) := by
    have hc0 : 0 < c := by linarith
    have e1 : D / c = (D / L) * (L / c) := by field_simp
    have hle : Real.log (L / c) = - Real.log (c / L) := by rw [← Real.log_inv, inv_div]
    have hcl : Real.log (c / L) ≤ c / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e1, Real.log_mul (by positivity) (by positivity), hle]
    have := s142_ex_t3 (by linarith) hc1 hc2 hB2 hcl
    rw [sub_eq_add_neg] at this
    exact this
  have t3' : L * (-(2 * Real.log 2) + Real.log x - 2 / L) ≤ L * Real.log (D / L) :=
    mul_le_mul_of_nonneg_left hB1 hL0.le
  have i4 : L * (2 / L) = 2 := by field_simp
  -- the sum
  have hphiL : L * 0.3 ≤ L * (3 + 3 * Real.log x - 4 * Real.log 2 - x) :=
    mul_le_mul_of_nonneg_left hphi hL0.le
  have hl2p : 0 ≤ Real.log 2 := by linarith
  have q1 : k * Real.log 2 ≤ L * Real.log 2 := mul_le_mul_of_nonneg_right hk2 hl2p
  have q2 : c * Real.log 2 ≤ (L + 2) * Real.log 2 := mul_le_mul_of_nonneg_right hc2 hl2p
  have hxL : U = L * x := by rw [hUx]; ring
  have e1 : L * (3 + 3 * Real.log x - 4 * Real.log 2 - x) =
      3 * L + 3 * (L * Real.log x) - 4 * (L * Real.log 2) - L * x := by ring
  have e2 : L * (1 + Real.log x) = L + L * Real.log x := by ring
  have e3 : L * (1 + Real.log (D / L)) = L + L * Real.log (D / L) := by ring
  have e4 : L * (-(2 * Real.log 2) + Real.log x - 2 / L) =
      -(2 * (L * Real.log 2)) + L * Real.log x - L * (2 / L) := by ring
  have e5 : (k + 2 * c + 1) * Real.log 2 = k * Real.log 2 + 2 * (c * Real.log 2) + Real.log 2 := by
    ring
  have e6 : (L + 2) * Real.log 2 = L * Real.log 2 + 2 * Real.log 2 := by ring
  linarith

/-- The combination of the factors. -/
lemma s142_Elow_real {F1 ι N EW F3 Q X L : ℝ} (h1 : 1 / 2 ≤ F1) (h2 : 1 / 2 ≤ ι)
    (h3 : 1 / 2 ≤ F3) (hN : 0 < N) (hEW : 0 < EW) (hQ : Real.exp X ≤ Q)
    (hX : L / 4 + Real.log 8 ≤ Real.log N + Real.log EW + X) :
    Real.exp (L / 4) ≤ F1 * ι * N * EW * F3 * Q := by
  have hE : 8 * Real.exp (L / 4) ≤ N * EW * Real.exp X := by
    have : Real.exp (L / 4 + Real.log 8) ≤ Real.exp (Real.log N + Real.log EW + X) :=
      Real.exp_le_exp.2 hX
    rwa [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hN, Real.exp_log hEW,
      Real.exp_log (by norm_num), mul_comm] at this
  have hNQ : N * EW * Real.exp X ≤ N * EW * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hF : 1 / 8 ≤ F1 * ι * F3 := by
    have := mul_le_mul h1 h2 (by norm_num) (by linarith)
    have := mul_le_mul this h3 (by norm_num) (by positivity)
    linarith
  have hQ0 : 0 ≤ N * EW * Q := by linarith [Real.exp_pos (L / 4)]
  have e : F1 * ι * N * EW * F3 * Q = (F1 * ι * F3) * (N * EW * Q) := by ring
  rw [e]
  nlinarith

end Modal.Random
