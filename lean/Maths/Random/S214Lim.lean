import Maths.Random.S214Bad
import Maths.Random.S213Lim
import Maths.Random.S207Lim

/-!
# S214(b): the limit along the critical sizes

At `n = n*_s` with `L = 2 log₂ s + 2`, `M = s - ⌊s/4⌋`, `ρ = ⌊n/8⌋`, `N₀ = ⌊s²/32⌋`,
`dev = δs/8`, `devR = n/40`, `t = 2^{-M}/2`, the hypotheses of `pr_bad214` hold for `s ≥ 576²`
(`hyps_at`), and `eps214 ≤ E₂(s) → 0` (`eps214_at`, `E2fun_tendsto`). With the second moment of
Theorem 213 (`s213_fixed`, `ratio_at`): `P(𝒢_{n*_s} has no ℱ₂-partition) → 0` (`s214_tendsto`).

The block sizes: the book asks for `0.4s ≤ |block| ≤ 0.6s` and `|block ∪ block'| ≥ s + 2 log s`;
here every block has between `(s+L)/2` and `3s/4` points (so two blocks have at least `s + L`),
with Chebyshev at deviation `δs/8` (the book: Chernoff).
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset Real Filter Topology
open Modal.S207 (St Rx beta beta_pos beta_ge34 beta_le_one LL LL_ge LL_le half_div_two_tendsto)

/-! ## Elementary facts -/

lemma log_ge_eight {s : ℕ} (hs : 331776 ≤ s) : 8 ≤ log (s : ℝ) := by
  have hs' : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have h3 : exp 8 ≤ 3 ^ 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
  rw [← Real.log_exp 8]
  exact Real.log_le_log (exp_pos 8) (by norm_num at h3 ⊢; linarith)

lemma s_le_log {s : ℕ} (hs : 331776 ≤ s) : 288 * log (s : ℝ) ≤ s := by
  have hs' : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hsq : (576 : ℝ) ≤ √s := by
    rw [show (576 : ℝ) = √(576 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hl := log_le_two_sqrt hs0
  have hss : √(s : ℝ) * √s = s := Real.mul_self_sqrt hs0.le
  nlinarith

lemma dlt_big2 {s : ℕ} (hs : 331776 ≤ s) : 6 * log s + 8 ≤ dlt s * s / 2 := by
  have hl8 := log_ge_eight hs
  have h288 := s_le_log hs
  have hsq2 : (dlt s * s / 2) ^ 2 = s * log s / 2 := by
    rw [div_pow, mul_pow, dlt_sq (by omega)]; field_simp
  have h2 : (6 * log s + 8) ^ 2 ≤ (dlt s * s / 2) ^ 2 := by
    rw [hsq2]; nlinarith
  have h0 : 0 ≤ dlt s * s / 2 := by have := dlt_nonneg s; positivity
  exact (pow_le_pow_iff_left₀ (by linarith) h0 (by norm_num)).1 h2

lemma dlt_small {s : ℕ} (hs : 331776 ≤ s) : dlt s ≤ 1 / 10 := by
  have h288 := s_le_log hs
  have hl8 := log_ge_eight hs
  have hs0 : (0 : ℝ) < s := by have : (331776 : ℝ) ≤ s := by exact_mod_cast hs
                               linarith
  have hsq := dlt_sq (s := s) (by omega)
  have h : dlt s ^ 2 ≤ (1 / 10) ^ 2 := by
    rw [hsq, div_le_iff₀ hs0]; nlinarith
  exact (pow_le_pow_iff_left₀ (dlt_nonneg s) (by norm_num) (by norm_num)).1 h

lemma two_pow_ge (m : ℕ) (hm : 5 ≤ m) : 4 * m + 4 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · interval_cases m <;> simp_all
    · have := ih h; rw [pow_succ]; omega

lemma s_le_two_pow_quarter {s : ℕ} (hs : 20 ≤ s) : (s : ℝ) ≤ 2 ^ (s / 4) := by
  have h := two_pow_ge (s / 4) (by omega)
  have : s ≤ 2 ^ (s / 4) := by omega
  exact_mod_cast this

/-! ## The parameters at `n*_s` -/

/-- `M = s - ⌊s/4⌋`. -/
def MM (s : ℕ) : ℕ := s - s / 4

/-- `N₀ = ⌊s²/32⌋`. -/
def NN (s : ℕ) : ℕ := s ^ 2 / 32

lemma pow_MM (s : ℕ) : (2 : ℝ) ^ s * (1 / 2) ^ MM s = 2 ^ (s / 4) := by
  have e : (2 : ℝ) ^ s = 2 ^ MM s * 2 ^ (s / 4) := by
    rw [← pow_add]; congr 1; unfold MM; omega
  rw [e, mul_comm ((2 : ℝ) ^ MM s), mul_assoc, ← mul_pow]
  norm_num

lemma tpat_ge {n s L : ℕ} (hs : 8 ≤ s) (bl : Bool × Bool → Finset (Fin n))
    (h : SizeOK s L (MM s) bl) (mo : Option (Bool × Bool)) :
    (1 / 2) ^ MM s / 2 ≤ tpat bl mo := by
  have hsmall : ∀ k, (1 / 2 : ℝ) ^ (bl k).card ≤ 1 / 16 := by
    intro k
    have h1 : 4 ≤ (bl k).card := by have := (h k).1; omega
    calc (1 / 2 : ℝ) ^ (bl k).card ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      _ = 1 / 16 := by norm_num
  have hbig : ∀ k, (1 / 2 : ℝ) ^ MM s ≤ (1 / 2) ^ (bl k).card := fun k =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (h k).2
  have hf : ∀ k, (if mo = some k then (1 / 2 : ℝ) ^ (bl k).card else 1 - (1 / 2) ^ (bl k).card)
      ≥ if mo = some k then (1 / 2) ^ MM s else 15 / 16 := by
    intro k
    split_ifs
    · exact hbig k
    · linarith [hsmall k]
  have hM1 : (1 / 2 : ℝ) ^ MM s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hM0 : (0 : ℝ) < (1 / 2) ^ MM s := by positivity
  unfold tpat
  calc (1 / 2 : ℝ) ^ MM s / 2
      ≤ ∏ k : Bool × Bool, (if mo = some k then (1 / 2 : ℝ) ^ MM s else 15 / 16) := by
        have hX0 : (0 : ℝ) < (2 ^ MM s)⁻¹ := by positivity
        have hX1 : (2 ^ MM s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
        rcases mo with _ | ⟨a, b⟩
        · simp; norm_num; linarith
        · cases a <;> cases b <;> simp <;> nlinarith
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> positivity) (fun k _ => hf k)

section atsize

variable {s : ℕ}

/-- The hypotheses of `pr_bad214` at `n*_s`. -/
lemma hyps_at (hs : 331776 ≤ s) (k : Bool × Bool) :
    ((s + LL s : ℕ) : ℝ) / 2 + dlt s * s / 8 ≤
      ((nstar s - (s + 1) : ℕ) : ℝ) * (pk s k / beta s) ∧
    ((nstar s - (s + 1) : ℕ) : ℝ) * (pk s k / beta s) + dlt s * s / 8 ≤ MM s := by
  set n := nstar s
  have hs1 : 1 ≤ s := by omega
  have hsr : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have hb := beta_pos s
  have hb34 := beta_ge34 hs1
  have hb1 := beta_le_one s
  obtain ⟨hlo, hhi⟩ := nstar_bounds s
  have hd0 := dlt_nonneg s
  have hd1 := dlt_small hs
  have hbig := dlt_big2 hs
  have hn4 := nstar_le4 hs1
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hsh := s_half_pow hs1
  have hn8 : s + 1 ≤ n := by
    have := nstar_ge_nat s
    have : s + 1 ≤ s * 2 ^ (s + 1) := by
      have : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have hN : ((n - (s + 1) : ℕ) : ℝ) = n - s - 1 := by
    rw [Nat.cast_sub hn8, Nat.cast_add, Nat.cast_one]; ring
  rw [hN]
  have hq : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
      _ = 1 / 2 := by norm_num
  have hpk_lo : (1 / 2 : ℝ) ^ (s + 2) * (1 - (1 / 2) ^ s) ≤ pk s k := by
    unfold pk; split_ifs
    · exact le_refl _
    · have : (0 : ℝ) ≤ (1 / 2) ^ (s + 2) * (1 / 2) ^ s := by positivity
      nlinarith
  have hpk_hi : pk s k ≤ (1 / 2 : ℝ) ^ (s + 2) := by
    unfold pk; split_ifs
    · have : (0 : ℝ) ≤ (1 / 2) ^ (s + 2) * (1 / 2) ^ s := by positivity
      nlinarith
    · exact le_refl _
  have e2 : (1 / 2 : ℝ) ^ (s + 2) = (1 / 2) ^ s / 4 := by rw [pow_add]; norm_num; ring
  have hN0 : (0 : ℝ) ≤ n - s - 1 := by
    have : ((s + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn8
    push_cast at this; linarith
  -- the L bound
  have hL : ((LL s : ℕ) : ℝ) ≤ 3 * log s + 2 := by
    have h1 := Real.natLog_le_logb s 2
    simp only [Nat.cast_ofNat] at h1
    have h2 : Real.logb 2 s ≤ 3 / 2 * log s := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      have hl : 0 ≤ log (s : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    unfold LL; push_cast; linarith
  constructor
  · -- lower
    have hmu : (s : ℝ) / 2 + dlt s * s / 4 - 1 ≤ (n - s - 1) * (pk s k / beta s) := by
      have h1 : (n - s - 1 : ℝ) * ((1 / 2) ^ (s + 2) * (1 - (1 / 2) ^ s)) ≤
          (n - s - 1) * (pk s k / beta s) := by
        gcongr
        rw [le_div_iff₀ hb]
        have : 0 ≤ pk s k := pk_nonneg s k
        nlinarith
      refine le_trans ?_ h1
      rw [e2]
      have hA : ((2 + dlt s) * s * 2 ^ s - s - 1) * ((1 / 2) ^ s / 4) =
          s / 2 + dlt s * s / 4 - (s + 1) * (1 / 2) ^ s / 4 := by
        have : ((2 + dlt s) * s * 2 ^ s) * ((1 / 2) ^ s / 4) = s / 2 + dlt s * s / 4 := by
          rw [show ((2 + dlt s) * s * 2 ^ s) * ((1 / 2) ^ s / 4) =
            ((2 + dlt s) * s / 4) * (2 ^ s * (1 / 2) ^ s) by ring, hp]; ring
        linarith [this]
      have hB : (n - s - 1 : ℝ) * ((1 / 2) ^ s / 4) * (1 / 2) ^ s ≤ s * (1 / 2) ^ s := by
        have : (n - s - 1 : ℝ) ≤ 4 * s * 2 ^ s := by linarith
        calc (n - s - 1 : ℝ) * ((1 / 2) ^ s / 4) * (1 / 2) ^ s
            ≤ (4 * s * 2 ^ s) * ((1 / 2) ^ s / 4) * (1 / 2) ^ s := by gcongr
          _ = s * (1 / 2) ^ s * (2 ^ s * (1 / 2) ^ s) := by ring
          _ = s * (1 / 2) ^ s := by rw [hp, mul_one]
      have hC : ((2 + dlt s) * s * 2 ^ s - s - 1) * ((1 / 2) ^ s / 4) ≤
          (n - s - 1) * ((1 / 2) ^ s / 4) := by gcongr
      have : (s + 1 : ℝ) * (1 / 2) ^ s / 4 ≤ 1 / 2 := by nlinarith
      nlinarith
    push_cast
    linarith
  · -- upper
    have h1 : (n - s - 1 : ℝ) * (pk s k / beta s) ≤ (n : ℝ) * ((1 / 2) ^ (s + 2) * (4 / 3)) := by
      have : pk s k / beta s ≤ (1 / 2) ^ (s + 2) * (4 / 3) := by
        rw [div_le_iff₀ hb]
        have : (0 : ℝ) ≤ (1 / 2) ^ (s + 2) := by positivity
        nlinarith
      have : (n - s - 1 : ℝ) ≤ n := by linarith
      have : 0 ≤ pk s k / beta s := div_nonneg (pk_nonneg s k) hb.le
      nlinarith
    have h2 : (n : ℝ) * ((1 / 2) ^ (s + 2) * (4 / 3)) ≤ 7 / 10 * s + 1 := by
      rw [e2]
      have : (n : ℝ) ≤ (2 + 1 / 10) * s * 2 ^ s + 1 := by
        have : (2 + dlt s) * s * 2 ^ s ≤ (2 + 1 / 10) * s * 2 ^ s := by gcongr
        linarith
      calc (n : ℝ) * ((1 / 2) ^ s / 4 * (4 / 3)) ≤ ((2 + 1 / 10) * s * 2 ^ s + 1) *
            ((1 / 2) ^ s / 4 * (4 / 3)) := by gcongr
        _ = 7 / 10 * s * (2 ^ s * (1 / 2) ^ s) + (1 / 2) ^ s / 3 := by ring
        _ ≤ 7 / 10 * s + 1 := by rw [hp]; linarith
    have hM : 3 * (s : ℝ) / 4 ≤ MM s := by
      have : 3 * s ≤ 4 * MM s := by unfold MM; omega
      have : (3 * s : ℝ) ≤ 4 * MM s := by exact_mod_cast this
      linarith
    have hd : dlt s * s / 8 ≤ s / 80 := by
      have : dlt s * s ≤ 1 / 10 * s := by gcongr
      linarith
    linarith

lemma muR_at (hs : 331776 ≤ s) :
    ((nstar s / 8 : ℕ) : ℝ) + (nstar s : ℝ) / 40 ≤
      ((nstar s - (s + 1) : ℕ) : ℝ) * (pR s / beta s) ∧
    ((nstar s - (s + 1) : ℕ) : ℝ) * (pR s / beta s) ≤ nstar s / 3 := by
  set n := nstar s
  have hs1 : 1 ≤ s := by omega
  have hb := beta_pos s
  have hb34 := beta_ge34 hs1
  have hb1 := beta_le_one s
  have hn4 := nstar_le4 hs1
  have hng := nstar_ge s
  have hn8 : s + 1 ≤ n := by
    have := nstar_ge_nat s
    have : s + 1 ≤ s * 2 ^ (s + 1) := by
      have : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have hN : ((n - (s + 1) : ℕ) : ℝ) = n - s - 1 := by
    rw [Nat.cast_sub hn8, Nat.cast_add, Nat.cast_one]; ring
  rw [hN]
  have hρ : ((n / 8 : ℕ) : ℝ) ≤ n / 8 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 8
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have hsh := s_half_pow hs1
  have hN0 : (0 : ℝ) ≤ n - s - 1 := by
    have : ((s + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn8
    push_cast at this; linarith
  have hs20 : (20 : ℝ) * s ≤ n := by
    have : (20 : ℝ) ≤ 2 * 2 ^ s := by
      have : (16 : ℝ) ≤ 2 ^ s := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  unfold pR
  constructor
  · have h1 : (n - s - 1 : ℝ) * (1 / 4 * (1 - (1 / 2) ^ s)) ≤
        (n - s - 1) * (1 / 4 * (1 - (1 / 2) ^ s) / beta s) := by
      gcongr
      rw [le_div_iff₀ hb]
      have : (0 : ℝ) ≤ 1 / 4 * (1 - (1 / 2) ^ s) := by
        have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      nlinarith
    refine le_trans ?_ h1
    have h2 : (n : ℝ) * (1 / 2) ^ s ≤ 4 * s := by
      calc (n : ℝ) * (1 / 2) ^ s ≤ 4 * s * 2 ^ s * (1 / 2) ^ s := by gcongr
        _ = 4 * s := by rw [mul_assoc, hp, mul_one]
    have h3 : (n - s - 1 : ℝ) * (1 / 4 * (1 - (1 / 2) ^ s)) =
        (n - s - 1) / 4 - (n - s - 1) * (1 / 2) ^ s / 4 := by ring
    have h4 : (n - s - 1 : ℝ) * (1 / 2) ^ s ≤ n * (1 / 2) ^ s := by nlinarith
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  · have h1 : 1 / 4 * (1 - (1 / 2 : ℝ) ^ s) / beta s ≤ 1 / 3 := by
      rw [div_le_iff₀ hb]; nlinarith
    have : (n - s - 1 : ℝ) ≤ n := by linarith
    have : 0 ≤ 1 / 4 * (1 - (1 / 2 : ℝ) ^ s) / beta s := by
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact div_nonneg (by nlinarith) hb.le
    nlinarith

/-- `ρ t ≥ s²/16`. -/
lemma rho_t (hs : 331776 ≤ s) :
    (s : ℝ) ^ 2 / 16 ≤ ((nstar s / 8 : ℕ) : ℝ) * ((1 / 2) ^ MM s / 2) := by
  set n := nstar s
  have hs1 : 1 ≤ s := by omega
  have hng := nstar_ge s
  have hρ : (n : ℝ) / 8 - 1 ≤ ((n / 8 : ℕ) : ℝ) := by
    have : n < 8 * (n / 8 + 1) := by omega
    have : (n : ℝ) < 8 * ((n / 8 : ℕ) + 1) := by exact_mod_cast this
    linarith
  have hq := s_le_two_pow_quarter (s := s) (by omega)
  have hpm := pow_MM s
  have hM0 : (0 : ℝ) < (1 / 2) ^ MM s := by positivity
  have hM1 : (1 / 2 : ℝ) ^ MM s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (s : ℝ) * 2 ^ s / 8 ≤ ((n / 8 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ s * 2 ^ s / 8 := by
      have : (16 : ℝ) ≤ 2 ^ s := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    linarith
  calc (s : ℝ) ^ 2 / 16 ≤ s * 2 ^ (s / 4) / 16 := by
        rw [sq]; gcongr
    _ = s * 2 ^ s / 8 * ((1 / 2) ^ MM s / 2) := by rw [← hpm]; ring
    _ ≤ _ := by gcongr

/-- `E₂(s)`. -/
noncomputable def E2fun (s : ℕ) : ℝ :=
  128 / log s + 1264 / s + 18 * (((s : ℝ) + 1) * (1 / 2) ^ (s / 2)) + 640 / s +
    40 * ((s : ℝ) * (1 / 2) ^ s)

lemma eps214_at (hs : 331776 ≤ s) :
    eps214 (nstar s) s (LL s) (MM s) (nstar s / 8) (NN s) (dlt s * s / 8) ((nstar s : ℝ) / 40)
      (((nstar s - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) ((1 / 2) ^ MM s / 2) ≤ E2fun s := by
  have hs1 : 1 ≤ s := by omega
  have hsr : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hl8 := log_ge_eight hs
  have hn4 := nstar_le4 hs1
  have hng := nstar_ge s
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨-, hmuR⟩ := muR_at hs
  have hrt := rho_t hs
  set n := nstar s
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hng
  have hM : (MM s : ℝ) ≤ s := by exact_mod_cast (Nat.sub_le s (s / 4))
  unfold eps214 E2fun
  -- term 1
  have t1 : 4 * ((MM s : ℝ) / (dlt s * s / 8) ^ 2) ≤ 128 / log s := by
    have hsq : (dlt s * s / 8) ^ 2 = s * log s / 32 := by
      rw [div_pow, mul_pow, dlt_sq hs1]; field_simp; ring
    rw [hsq]
    rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- term 2
  have t2 : 2 * ((((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) / ((n : ℝ) / 40) ^ 2) ≤
      1200 / s := by
    have : (((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) / ((n : ℝ) / 40) ^ 2 ≤
        (n / 3) / ((n : ℝ) / 40) ^ 2 := by
      gcongr
    have e : (n / 3 : ℝ) / ((n : ℝ) / 40) ^ 2 = 1600 / (3 * n) := by field_simp; ring
    rw [e] at this
    have : (1600 : ℝ) / (3 * n) ≤ 1600 / (3 * (2 * s)) := by
      gcongr
      have : (2 : ℝ) * s ≤ 2 * s * 2 ^ s := by
        have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have e2 : (1600 : ℝ) / (3 * (2 * s)) = 800 / (3 * s) := by field_simp; ring
    rw [e2] at this
    have : 2 * (800 / (3 * (s : ℝ))) ≤ 1200 / s := by
      rw [show 2 * (800 / (3 * (s : ℝ))) = (1600 / 3) / s by field_simp; ring]
      gcongr; norm_num
    linarith
  -- term 3
  have t3 : (n : ℝ) * 16 * (1 / 2) ^ (s + LL s) ≤ 64 / s := by
    have hL : (s : ℝ) ^ 2 ≤ 2 ^ LL s := by exact_mod_cast LL_ge s
    rw [pow_add, show (1 / 2 : ℝ) ^ LL s = 1 / 2 ^ LL s by rw [one_div_pow]]
    calc (n : ℝ) * 16 * ((1 / 2) ^ s * (1 / 2 ^ LL s))
        ≤ 4 * s * 2 ^ s * 16 * ((1 / 2) ^ s * (1 / s ^ 2)) := by gcongr
      _ = 64 / s * (2 ^ s * (1 / 2) ^ s) := by field_simp; ring
      _ = 64 / s := by rw [hp, mul_one]
  -- terms 4, 5
  have t45 : 16 * (MM s : ℝ) * (1 / 2) ^ (s / 2) + 2 * s * (1 / 2) ^ (s / 2) ≤
      18 * (((s : ℝ) + 1) * (1 / 2) ^ (s / 2)) := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (s / 2) := by positivity
    nlinarith
  -- term 6
  have t6 : 10 * (4 / (((n / 8 : ℕ) : ℝ) * ((1 / 2) ^ MM s / 2))) ≤ 640 / s := by
    have hpos : (0 : ℝ) < (s : ℝ) ^ 2 / 16 := by positivity
    calc 10 * (4 / (((n / 8 : ℕ) : ℝ) * ((1 / 2) ^ MM s / 2)))
        ≤ 10 * (4 / ((s : ℝ) ^ 2 / 16)) := by gcongr
      _ = 640 / s ^ 2 := by field_simp; ring
      _ ≤ 640 / s := by
          gcongr
          · nlinarith
  -- term 7
  have t7 : (n : ℝ) * 10 * (1 / 2) ^ NN s ≤ 40 * ((s : ℝ) * (1 / 2) ^ s) := by
    have hNN : 2 * s ≤ NN s := by
      unfold NN
      have : 64 * s ≤ s ^ 2 := by nlinarith
      omega
    have h1 : (1 / 2 : ℝ) ^ NN s ≤ (1 / 2) ^ (2 * s) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hNN
    have e : (1 / 2 : ℝ) ^ (2 * s) = (1 / 2) ^ s * (1 / 2) ^ s := by rw [two_mul, pow_add]
    calc (n : ℝ) * 10 * (1 / 2) ^ NN s ≤ 4 * s * 2 ^ s * 10 * (1 / 2) ^ (2 * s) := by gcongr
      _ = 40 * (s * (1 / 2) ^ s) * (2 ^ s * (1 / 2) ^ s) := by rw [e]; ring
      _ = _ := by rw [hp, mul_one]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t45) t6) t7
  refine le_trans (le_of_eq ?_) (hsum.trans (le_of_eq ?_))
  · ring
  · ring

end atsize

lemma E2fun_tendsto : Tendsto E2fun atTop (𝓝 0) := by
  have hs : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun s : ℕ => log (s : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hs
  have b1 : Tendsto (fun s : ℕ => 128 / log (s : ℝ)) atTop (𝓝 0) := hl.const_div_atTop 128
  have b2 : Tendsto (fun s : ℕ => 1264 / (s : ℝ)) atTop (𝓝 0) := hs.const_div_atTop 1264
  have b3 := half_div_two_tendsto.const_mul 18
  rw [mul_zero] at b3
  have b4 : Tendsto (fun s : ℕ => 640 / (s : ℝ)) atTop (𝓝 0) := hs.const_div_atTop 640
  have b5 : Tendsto (fun s : ℕ => 40 * ((s : ℝ) * (1 / 2) ^ s)) atTop (𝓝 0) := by
    have h := (half_pow_tendsto 1).const_mul 40
    rw [mul_zero] at h
    exact h.congr fun s => by ring
  have h := (((b1.add b2).add b3).add b4).add b5
  rw [add_zero, add_zero, add_zero, add_zero] at h
  exact h

/-- **S214(b)** (states): the probability that `𝒢_{n*_s}` does not map onto `ℱ₂` tends to `0`. -/
theorem s214_tendsto :
    Tendsto (fun s => pr (1 / 2) (fun x : St (nstar s) => ¬ MapsOnto (Rx x) R2)) atTop
      (𝓝 0) := by
  have hR := Rfun_tendsto
  have hE := E2fun_tendsto
  have hlim : Tendsto (fun s => Rfun s / (1 - E2fun s) ^ 2 - 1) atTop (𝓝 0) := by
    have := (hR.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hE).pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  have ev1 : ∀ᶠ s : ℕ in atTop, 331776 ≤ s := eventually_ge_atTop _
  have ev2 : ∀ᶠ s : ℕ in atTop, E2fun s < 1 / 2 := hE.eventually (gt_mem_nhds (by norm_num))
  have ev3 : ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ) ^ 4 * (1 / 2) ^ s) ≤ 1 / 2 :=
    ((half_pow_tendsto 4).const_mul 16).eventually (ge_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [ev1, ev2, ev3] with s hs hEs hbq
  set n := nstar s
  have hs1 : 1 ≤ s := by omega
  -- `L ≤ s`
  have hLs : LL s ≤ s := by
    have h := LL_le (k := s) (by omega)
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ s < 2 ^ LL s := pow_lt_pow_right₀ (by norm_num) hc
    have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
    have : (s : ℝ) ^ 4 * (1 / 2) ^ s * 2 ^ s = s ^ 4 := by
      rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ s), hp, mul_one]
    have h3 : 32 * (s : ℝ) ^ 4 ≤ 2 ^ s := by
      have h0 : (0 : ℝ) < 2 ^ s := by positivity
      nlinarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hs0 2]
  have hsn : s < n := by
    have := nstar_ge_nat s
    have : s < s * 2 ^ (s + 1) := by
      have : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have hρ : 0 < n / 8 := by
    have := nstar_ge_nat s
    have : 8 ≤ s * 2 ^ (s + 1) := by
      have : 8 ≤ 2 ^ (s + 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have hN01 : 1 ≤ NN s := by
    unfold NN
    have : 32 ≤ s ^ 2 := by nlinarith
    omega
  have hdev : 0 < dlt s * s / 8 := by
    have := dlt_ge (s := s) (by omega)
    have : (0 : ℝ) < dlt s := lt_of_lt_of_le (by positivity) this
    have : (0 : ℝ) < s := by exact_mod_cast hs1
    positivity
  have hn0 : (0 : ℝ) < n / 40 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have ht : (0 : ℝ) < (1 / 2) ^ MM s / 2 := by positivity
  have hrt := rho_t hs
  have hN0 : 2 * (NN s : ℝ) ≤ ((n / 8 : ℕ) : ℝ) * ((1 / 2) ^ MM s / 2) := by
    have : (2 * NN s : ℝ) ≤ s ^ 2 / 16 := by
      have : 2 * NN s * 16 ≤ s ^ 2 := by unfold NN; omega
      have : ((2 * NN s * 16 : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    linarith
  have heps := eps214_at hs
  have hfix := s213_fixed (n := n) s hsn (fun D r x => Hev D r x)
    (fun x => MapsOnto (Rx x) R2)
    (fun D r x hD hr hEv hH => lemma2 hr (Finset.card_pos.1 (by omega)) hEv hH)
    (ε := eps214 n s (LL s) (MM s) (n / 8) (NN s) (dlt s * s / 8) ((n : ℝ) / 40)
      (((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) ((1 / 2) ^ MM s / 2)) (by linarith)
    (fun D r hD hr => by
      have hc : (Sg D r)ᶜ.card = n - (s + 1) := by
        rw [card_compl, Fintype.card_fin, card_Sg hr, hD]
      have h := pr_bad214 hr hD (LL s) (MM s) (n / 8) (NN s) hdev hn0 ht hρ hN01
        (fun k => by rw [hc]; exact hyps_at hs k)
        (by rw [hc]; exact (muR_at hs).1)
        (fun bl hbl mo => tpat_ge (by omega) bl hbl mo) hN0
      rw [hc] at h
      rw [mul_comm]
      exact h)
  have hrat := ratio_at (s := s) (by omega) hLs hbq
  have hrat0 : 0 ≤ ratio n s := by
    unfold ratio
    have := P1_pos n s
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    have := fpair_nonneg n s i
    positivity
  have heps0 : 0 ≤ eps214 n s (LL s) (MM s) (n / 8) (NN s) (dlt s * s / 8) ((n : ℝ) / 40)
      (((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) ((1 / 2) ^ MM s / 2) := by
    unfold eps214
    have : 0 ≤ ((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pR_nonneg s) (beta_pos s).le)
    have : (0 : ℝ) < ((n / 8 : ℕ) : ℝ) := by exact_mod_cast hρ
    positivity
  refine hfix.trans ?_
  have h1 : (1 - E2fun s) ^ 2 ≤ (1 - eps214 n s (LL s) (MM s) (n / 8) (NN s) (dlt s * s / 8)
      ((n : ℝ) / 40) (((n - (s + 1) : ℕ) : ℝ) * (pR s / beta s)) ((1 / 2) ^ MM s / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : 0 < (1 - E2fun s) ^ 2 := by
    have : 0 < 1 - E2fun s := by linarith
    positivity
  have := div_le_div₀ (hrat0.trans hrat) hrat h2 h1
  linarith

end Modal.S214
