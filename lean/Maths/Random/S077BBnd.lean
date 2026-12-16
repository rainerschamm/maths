import Maths.Random.S077BLow

/-!
# S077B, part 8: the terms of the second moment at our sizes

At a fixed `n` with `S077BFacts n`: `t = k + c + b + d ≤ 5L`, `ε = 5L/n`, `ι = 1 - 6tε`,
the hypotheses of `s077b_ratio_le`, the first moment from below
(`E_low ≥ (1 - t²/n) ι e^{0.2L} C(b,m) e^{-0.765 L} e^{-1}`, `s077b_Elow_ge`), and the three
small terms: close pairs (`s077b_close_bd`), near choices (`s077b_ncl_bd`), far choices with the
same seed (`s077b_same_bd`), each at most `e^{-L/100}`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

noncomputable def s077bT (n : ℕ) : ℕ := s077bK n + s077bC n + s077bB n + s077bD n
noncomputable def s077bEps (n : ℕ) : ℝ := 5 * s059L n / n
noncomputable def s077bIota (n : ℕ) : ℝ := 1 - 6 * ((s077bT n : ℕ) : ℝ) * s077bEps n
noncomputable def s077bE0 (n : ℕ) : ℝ := s077bE (s077bK n) (s077bC n) (s077bM n) (s077bD n)
noncomputable def s077bDel (n : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ s077bK n + 2 * (1 - 1 / 2) ^ s077bC n +
    2 * (1 - 1 / 2) ^ (s077bM n + s077bM0 n + 1) + (1 - 1 / 2) ^ s077bD n + 36 * s077bEps n ^ 2

variable {n : ℕ}

/-- `C(n,m) C(n,b-m) ≥ C(n,b) C(b,m)`. -/
lemma s077b_choose_split {n m b : ℕ} (hmb : m ≤ b) :
    (n.choose b : ℝ) * (b.choose m : ℝ) ≤ (n.choose m : ℝ) * (n.choose (b - m) : ℝ) := by
  have h := Nat.choose_mul (n := n) (k := b) (s := m) hmb
  have : n.choose b * b.choose m ≤ n.choose m * n.choose (b - m) := by
    rw [h]; exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le n m))
  exact_mod_cast this

/-- **The close sum** (Lemma D): `q^{k²} Σ_close ≤ 28 L² 2^{-k}`. -/
lemma s077b_SigC_le {n k c b d i₁ : ℕ} {L : ℝ} (hL : 1 ≤ L) (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 3 * L)
    (hk : (k : ℝ) ≤ L) (hc : (c : ℝ) ≤ L) (hbd : (b : ℝ) + d ≤ 3 * L)
    (hr : 7 * L ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4) :
    (1 - 1 / 2 : ℝ) ^ (k * k) * s077bSigC n k c b d i₁ ≤ 28 * L ^ 2 * (1 / 2 : ℝ) ^ k := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  unfold s077bSigC
  rw [Finset.mul_sum]
  set r := 7 * L ^ 2 * (1 / 2 : ℝ) ^ i₁ with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ i ∈ Ioo i₁ k, (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
      (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i)) ^ (k - i) / (k - i).factorial))) ≤
      7 * L ^ 2 * (1 / 2 : ℝ) ^ (k - 1) * r ^ (k - 1 - i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ioo.1 hi
    set j := k - i with hj
    have hkij : k = i + j := by omega
    have hj1 : 1 ≤ j := by omega
    -- the powers of two
    have hA : (1 / 2 : ℝ) ^ (k * k) * 2 ^ (i * i) = ((1 / 2 : ℝ) ^ (k + i)) ^ j := by
      have e : k * k = i * i + (k + i) * j := by rw [hkij]; ring
      have h1 : (1 / 2 : ℝ) ^ (i * i) * 2 ^ (i * i) = 1 := by rw [← mul_pow]; norm_num
      rw [e, pow_add]
      calc (1 / 2 : ℝ) ^ (i * i) * (1 / 2) ^ ((k + i) * j) * 2 ^ (i * i)
          = ((1 / 2 : ℝ) ^ (i * i) * 2 ^ (i * i)) * (1 / 2) ^ ((k + i) * j) := by ring
        _ = _ := by rw [h1, one_mul, pow_mul]
    have hB : (k.choose i : ℝ) ≤ (k : ℝ) ^ j := by
      rw [← Nat.choose_symm hi2.le]
      exact_mod_cast Nat.choose_le_pow k (k - i)
    have hX : ((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) * (1 / 2 : ℝ) ^ (k + i) ≤
        7 * L * (1 / 2 : ℝ) ^ i := by
      have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ (k + i) ≤ 3 * L * (1 / 2 : ℝ) ^ i := by
        rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hU (by positivity)
      have h2 : (c : ℝ) * 2 ^ i * (1 / 2 : ℝ) ^ (k + i) ≤ L * (1 / 2 : ℝ) ^ i := by
        have e : (c : ℝ) * 2 ^ i * (1 / 2 : ℝ) ^ (k + i) = c * (1 / 2 : ℝ) ^ k := by
          have h1 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
          rw [pow_add]
          calc (c : ℝ) * 2 ^ i * ((1 / 2 : ℝ) ^ k * (1 / 2) ^ i)
              = c * (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ i * (1 / 2) ^ i) := by ring
            _ = _ := by rw [h1, mul_one]
        rw [e]
        exact mul_le_mul hc (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi2.le)
          (by positivity) (by linarith)
      have h3 : ((b : ℝ) + d) * 2 ^ j * (1 / 2 : ℝ) ^ (k + i) ≤ 3 * L * (1 / 2 : ℝ) ^ i := by
        have e : ((b : ℝ) + d) * 2 ^ j * (1 / 2 : ℝ) ^ (k + i) =
            (b + d) * (1 / 2 : ℝ) ^ (i + i) := by
          have h1 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
          rw [show k + i = j + (i + i) by omega, pow_add]
          calc ((b : ℝ) + d) * 2 ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2) ^ (i + i))
              = (b + d) * (1 / 2 : ℝ) ^ (i + i) * ((2 : ℝ) ^ j * (1 / 2) ^ j) := by ring
            _ = _ := by rw [h1, mul_one]
        rw [e]
        exact mul_le_mul hbd (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (by positivity) (by linarith)
      have e : ((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) * (1 / 2 : ℝ) ^ (k + i) =
          (n : ℝ) * (1 / 2 : ℝ) ^ (k + i) + c * 2 ^ i * (1 / 2 : ℝ) ^ (k + i) +
          (b + d) * 2 ^ j * (1 / 2 : ℝ) ^ (k + i) := by ring
      rw [e]; linarith
    -- the term
    have hX0 : 0 ≤ (n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j := by positivity
    have hT1 : (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
        (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j / j.factorial))) ≤
        (7 * L ^ 2 * (1 / 2 : ℝ) ^ i) ^ j := by
      have hf : ((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j / j.factorial ≤
          ((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j :=
        div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))
      calc (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
            (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j / j.factorial)))
          = ((1 / 2 : ℝ) ^ (k * k) * 2 ^ (i * i)) * ((k.choose i : ℝ) *
            (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j / j.factorial)) := by ring
        _ ≤ ((1 / 2 : ℝ) ^ (k + i)) ^ j * ((k : ℝ) ^ j *
            ((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) ^ j) := by
            rw [hA]; gcongr
        _ = ((k : ℝ) * (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ j) * (1 / 2 : ℝ) ^ (k + i))) ^ j := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ (L * (7 * L * (1 / 2 : ℝ) ^ i)) ^ j := by
            gcongr
        _ = (7 * L ^ 2 * (1 / 2 : ℝ) ^ i) ^ j := by ring
    refine hT1.trans ?_
    -- `ij ≥ (k - 1) + (j - 1) i₁`
    have hij : (k - 1) + (j - 1) * i₁ ≤ i * j := by
      obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      have hk1 : k - 1 = i + a := by omega
      rw [ha, hk1, Nat.add_sub_cancel]
      have h1 : a * (i₁ + 1) ≤ a * i := Nat.mul_le_mul_left a hi1
      have e1 : i * (a + 1) = a * i + i := by ring
      have e2 : a * (i₁ + 1) = a * i₁ + a := by ring
      rw [e1]; rw [e2] at h1
      rw [mul_comm a i₁] at h1 ⊢
      omega
    have hkj : k - 1 - i = j - 1 := by omega
    rw [hkj, mul_pow (7 * L ^ 2) ((1 / 2 : ℝ) ^ i) j]
    have h7 : (7 * L ^ 2) ^ j = 7 * L ^ 2 * (7 * L ^ 2) ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h12 : ((1 / 2 : ℝ) ^ i) ^ j ≤ (1 / 2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ i₁) ^ (j - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [mul_comm i₁]; omega)
    rw [h7, hrdef, mul_pow (7 * L ^ 2) ((1 / 2 : ℝ) ^ i₁) (j - 1)]
    have : 0 ≤ 7 * L ^ 2 * (7 * L ^ 2) ^ (j - 1) := by positivity
    calc 7 * L ^ 2 * (7 * L ^ 2) ^ (j - 1) * ((1 / 2 : ℝ) ^ i) ^ j
        ≤ 7 * L ^ 2 * (7 * L ^ 2) ^ (j - 1) *
          ((1 / 2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ i₁) ^ (j - 1)) :=
          mul_le_mul_of_nonneg_left h12 this
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ i ∈ Ioo i₁ k, r ^ (k - 1 - i) ≤ 2 := by
    calc ∑ i ∈ Ioo i₁ k, r ^ (k - 1 - i) ≤ ∑ i ∈ range k, r ^ (k - 1 - i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ioo.1 hi).2)
            fun _ _ _ => by positivity
      _ = ∑ t ∈ range k, r ^ t := by
          rw [← Finset.sum_range_reflect]
          exact Finset.sum_congr rfl fun j hj => by
            rw [mem_range] at hj; congr 1; omega
      _ ≤ 2 := by
          have hr1 : r < 1 := by linarith
          rw [geom_sum_eq hr1.ne, div_le_iff_of_neg (by linarith)]
          have : 0 ≤ r ^ k := by positivity
          nlinarith
  have hk1 : 1 ≤ k ∨ k = 0 := by omega
  rcases hk1 with hk1 | hk0
  · have e : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    rw [e]
    have : 0 ≤ 7 * L ^ 2 * (2 * (1 / 2 : ℝ) ^ k) := by positivity
    nlinarith
  · rw [hk0, Finset.Ioo_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity

/-- **The sum over `D'`**: `Σ_D ≤ C(n,d) (1 + d 2^a/(n-d))^d`. -/
lemma s077b_SigD_le {n m d m₀ : ℕ} (hdn : d < n) :
    s077bSigD n m d m₀ ≤ (n.choose d : ℝ) *
      (1 + d * 2 ^ (m - (m₀ + 1)) / ((n - d : ℕ) : ℝ)) ^ d := by
  unfold s077bSigD
  set a := m - (m₀ + 1)
  set N := ((n - d : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt hdn
  have hch : N ^ d / d.factorial ≤ (n.choose d : ℝ) := by
    refine le_trans ?_ (s062_choose_ge n d)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ hN0.le ?_ _) (by positivity)
    rw [hN]; exact_mod_cast (by omega : n - d ≤ n + 1 - d)
  have hterm : ∀ j ∈ range (d + 1), (d.choose j : ℝ) * (N ^ (d - j) / (d - j).factorial) *
      2 ^ (a * j) ≤ N ^ d / d.factorial * ((d.choose j : ℝ) * (d * 2 ^ a / N) ^ j) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hf : (d.factorial : ℝ) ≤ (d : ℝ) ^ j * (d - j).factorial := by
      have h1 := Nat.factorial_mul_descFactorial hjd
      have h2 := Nat.descFactorial_le_pow d j
      have : d.factorial ≤ d ^ j * (d - j).factorial := by
        rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2
      exact_mod_cast this
    have hpow : N ^ (d - j) * N ^ j = N ^ d := by rw [← pow_add]; congr 1; omega
    have hdf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have hdjf : (0 : ℝ) < (d - j).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_pow, mul_pow, ← pow_mul, mul_comm a j]
    rw [show (d.choose j : ℝ) * (N ^ (d - j) / (d - j).factorial) * 2 ^ (j * a) =
      (d.choose j : ℝ) * 2 ^ (j * a) * (N ^ (d - j) / (d - j).factorial) by ring]
    rw [show N ^ d / d.factorial * ((d.choose j : ℝ) * ((d : ℝ) ^ j * 2 ^ (j * a) / N ^ j)) =
      (d.choose j : ℝ) * 2 ^ (j * a) * ((d : ℝ) ^ j * N ^ d / (d.factorial * N ^ j)) by
      field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ hdjf (by positivity), ← hpow]
    have : 0 ≤ N ^ (d - j) * N ^ j := by positivity
    calc N ^ (d - j) * (d.factorial * N ^ j) = (N ^ (d - j) * N ^ j) * d.factorial := by ring
      _ ≤ (N ^ (d - j) * N ^ j) * ((d : ℝ) ^ j * (d - j).factorial) :=
          mul_le_mul_of_nonneg_left hf this
      _ = _ := by ring
  calc ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (N ^ (d - j) / (d - j).factorial) * 2 ^ (a * j)
      ≤ ∑ j ∈ range (d + 1), N ^ d / d.factorial * ((d.choose j : ℝ) * (d * 2 ^ a / N) ^ j) :=
        Finset.sum_le_sum hterm
    _ = N ^ d / d.factorial * (1 + d * 2 ^ a / N) ^ d := by
        rw [← Finset.mul_sum, show (1 + d * 2 ^ a / N) = (d * 2 ^ a / N + 1) by ring, add_pow]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hch (by positivity)

section facts

variable (F : S077BFacts n)
include F

lemma s077b_n0 : (0 : ℝ) < n := by exact_mod_cast F.n1

lemma s077b_t_le : ((s077bT n : ℕ) : ℝ) ≤ 5 * s059L n := by
  have := F.L1
  simp only [s077bT]; push_cast
  linarith [F.kL, F.cL, F.b2, F.d2]

lemma s077b_mb : s077bM n ≤ s077bB n := by
  have h1 := F.mL; have h2 := F.b1; have := F.L1
  have : (s077bM n : ℝ) ≤ s077bB n := by linarith
  exact_mod_cast this

lemma s077b_cube' : 10 ^ 6 * s059L n ^ 3 ≤ n := F.cube

lemma s077b_eps_small : 6 * ((s077bT n : ℕ) : ℝ) * s077bEps n ≤ 1 / 1000 := by
  have hL := F.L1
  have hn := s077b_n0 F
  have ht := s077b_t_le F
  have hc := F.cube
  have ht0 : (0 : ℝ) ≤ ((s077bT n : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [s077bEps]
  rw [show 6 * ((s077bT n : ℕ) : ℝ) * (5 * s059L n / n) = 30 * (s077bT n : ℝ) * s059L n / n by
    ring, div_le_iff₀ hn]
  have h1 : (s077bT n : ℝ) * s059L n ≤ 5 * s059L n * s059L n :=
    mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
  nlinarith

lemma s077b_iota : 999 / 1000 ≤ s077bIota n ∧ s077bIota n ≤ 1 := by
  have := s077b_eps_small F
  have h0 : 0 ≤ 6 * ((s077bT n : ℕ) : ℝ) * s077bEps n := by
    simp only [s077bEps]; have := s077b_n0 F; have := F.L1; positivity
  simp only [s077bIota]; constructor <;> linarith

lemma s077b_t2 : ((s077bT n : ℕ) : ℝ) ^ 2 / n ≤ 1 / 1000 := by
  have hL := F.L1
  have hn := s077b_n0 F
  have ht := s077b_t_le F
  have hc := F.cube
  have ht0 : (0 : ℝ) ≤ ((s077bT n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hn]
  have h1 : ((s077bT n : ℕ) : ℝ) ^ 2 ≤ (5 * s059L n) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
  nlinarith

lemma s077b_t2' : ((s077bT n : ℕ) : ℝ) ^ 2 < n := by
  have := s077b_t2 F; have hn := s077b_n0 F
  rw [div_le_iff₀ hn] at this; linarith

lemma s077b_htn : 2 * s077bT n + s077bK n + s077bD n ≤ n := by
  have hL := F.L1
  have ht := s077b_t_le F
  have hc := F.cube
  have : (2 * s077bT n + s077bK n + s077bD n : ℝ) ≤ n := by
    push_cast
    have h1 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith [F.kL, F.d2]
  exact_mod_cast this

/-- The requirements: every `q^{|X|}` is at most `ε = 5L/n`. -/
lemma s077b_heps (r : Fin 6) :
    (1 - 1 / 2 : ℝ) ^ s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)
      (s077bCls r) ≤ s077bEps n := by
  have hL := F.L1
  have hn := s077b_n0 F
  have key : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 5 * s059L n →
      (1 - 1 / 2 : ℝ) ^ j ≤ s077bEps n := fun j h => by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s077bEps, le_div_iff₀ hn, mul_comm]
    exact h
  have hk : (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n ≤ 5 * s059L n := by
    have := F.U2; have := s077b_sqrt2.2; nlinarith
  have hc : (n : ℝ) * (1 / 2 : ℝ) ^ s077bC n ≤ 5 * s059L n := by have := F.mu2; linarith
  have hm : (n : ℝ) * (1 / 2 : ℝ) ^ s077bM n ≤ 5 * s059L n := by
    have := F.la2; have := s077b_sqrt2.1
    have : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
    linarith
  have hd : (n : ℝ) * (1 / 2 : ℝ) ^ s077bD n ≤ 5 * s059L n := by
    have := s077b_nx_le F (s077bD n) F.d1; linarith
  fin_cases r
  · exact key _ hk
  · exact key _ hc
  · exact key _ hc
  · exact key _ hm
  · exact key _ hm
  · exact key _ hd

lemma s077b_eps0 : 0 ≤ s077bEps n := by
  simp only [s077bEps]; have := F.L1; have := s077b_n0 F; positivity

/-- `e₀ ≥ 1 - 6ε`. -/
lemma s077b_e0_ge : 1 - 6 * s077bEps n ≤ s077bE0 n := by
  have h0 : (1 - 1 / 2 : ℝ) ^ s077bK n ≤ s077bEps n := s077b_heps F 0
  have h1 : (1 - 1 / 2 : ℝ) ^ s077bC n ≤ s077bEps n := s077b_heps F 1
  have h3 : (1 - 1 / 2 : ℝ) ^ s077bM n ≤ s077bEps n := s077b_heps F 3
  have h5 : (1 - 1 / 2 : ℝ) ^ s077bD n ≤ s077bEps n := s077b_heps F 5
  unfold s077bE0 s077bE s186e0
  set a := (1 - 1 / 2 : ℝ) ^ s077bK n
  set b := (1 - 1 / 2 : ℝ) ^ s077bC n
  set c := (1 - 1 / 2 : ℝ) ^ s077bM n
  set d := (1 - 1 / 2 : ℝ) ^ s077bD n
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have he := s077b_eps_small F
  have ht : (1 : ℝ) ≤ ((s077bT n : ℕ) : ℝ) := by
    have := F.d1; have := F.L1
    simp only [s077bT]; push_cast
    have : (0 : ℝ) ≤ s077bK n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s077bC n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s077bB n := Nat.cast_nonneg _
    linarith
  have hε0 := s077b_eps0 F
  have hε1 : s077bEps n ≤ 1 / 6000 := by nlinarith
  have step : ∀ X S y : ℝ, S ≤ X → S ≤ 1 → 0 ≤ y → y ≤ 1 → S - y ≤ X * (1 - y) := by
    intro X S y h1 h2 h3 h4
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - y by linarith)
    nlinarith
  have p1 := step (1 - a) (1 - a) b le_rfl (by linarith) hb (by linarith)
  have p2 := step _ _ b p1 (by linarith) hb (by linarith)
  have p3 := step _ _ c p2 (by linarith) hc (by linarith)
  have p4 := step _ _ c p3 (by linarith) hc (by linarith)
  have p5 := step _ _ d p4 (by linarith) hd (by linarith)
  linarith

/-- **Lemma 78 at our sizes**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, `θ = 2^{0.95 L}`. -/
lemma s077b_hΛ : ∀ ω ∈ s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)),
    ∀ ω' ∈ s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)),
    (ω 0 ∩ ω' 0).card ≤ s077bI1 n →
      (2 : ℝ) ^ (s186A ω ∩ s186A ω').card ≤ s184θ (19 / 20) n ^ (s062U ω ∩ s062U ω').card := by
  intro ω hω ω' hω' hi
  have hL := F.L1
  have h := s077b_Lam (s077b_mb F) hω hω' (M := s059L n + 1) (i₁ := s059L n / 50)
    (by linarith [F.kL]) (by linarith [F.cL]) (by linarith [F.mL]) (by linarith [F.d2])
    (by linarith [F.kL, F.b2])
    (le_trans (by exact_mod_cast hi) F.i1)
  have hc : (s059L n / 50 + 0.92 * (s059L n + 1)) ≤ 19 / 20 * s059L n := by linarith
  have h2 : ((s186A ω ∩ s186A ω').card : ℝ) ≤ 19 / 20 * s059L n * (s062U ω ∩ s062U ω').card :=
    h.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- **The number of configurations.** -/
lemma s077b_N_ge : (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) *
    ((n.choose (s077bK n) : ℝ) * (n.choose (s077bC n) : ℝ) * (n.choose (s077bB n) : ℝ) *
      ((s077bB n).choose (s077bM n) : ℝ) * (n.choose (s077bD n) : ℝ)) ≤
    ((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) := by
  have hmb := s077b_mb F
  have h := s062_card_cfg_ge (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))
    F.n1
  rw [s077b_sum_sz_real hmb, Fin.prod_univ_five] at h
  simp only [s186sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four] at h
  have hT : ((s077bT n : ℕ) : ℝ) = ((s077bK n + s077bC n + s077bB n + s077bD n : ℕ) : ℝ) := rfl
  rw [← hT] at h
  refine le_trans ?_ h
  have hpos : 0 ≤ 1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n := by have := s077b_t2 F; linarith
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  have hs := s077b_choose_split (n := n) hmb
  have h0 : ∀ a b : ℕ, (0 : ℝ) ≤ (a.choose b : ℝ) := fun a b => Nat.cast_nonneg _
  calc (n.choose (s077bK n) : ℝ) * (n.choose (s077bC n) : ℝ) * (n.choose (s077bB n) : ℝ) *
        ((s077bB n).choose (s077bM n) : ℝ) * (n.choose (s077bD n) : ℝ)
      = (n.choose (s077bK n) : ℝ) * (n.choose (s077bC n) : ℝ) *
        ((n.choose (s077bB n) : ℝ) * ((s077bB n).choose (s077bM n) : ℝ)) *
        (n.choose (s077bD n) : ℝ) := by ring
    _ ≤ (n.choose (s077bK n) : ℝ) * (n.choose (s077bC n) : ℝ) *
        ((n.choose (s077bM n) : ℝ) * (n.choose (s077bB n - s077bM n) : ℝ)) *
        (n.choose (s077bD n) : ℝ) := by gcongr
    _ = _ := by ring

/-- **The first moment from below.** -/
lemma s077b_Elow_ge :
    (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) * (Real.exp (0.2 * s059L n) *
      ((s077bB n).choose (s077bM n) : ℝ) * Real.exp (-0.765 * s059L n) * Real.exp (-1)) ≤
    ((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
      s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n) := by
  set k := s077bK n; set c := s077bC n; set m := s077bM n; set b := s077bB n
  set d := s077bD n
  have hN := s077b_N_ge F
  have hE1 := s077b_E1 F
  have hE2 := s077b_E2 F
  have he := s077b_e0n F
  have hpos : 0 ≤ 1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n := by have := s077b_t2 F; linarith
  have he0 : 0 ≤ s077bE k c m d := s077b_e0_nonneg
  have he1 : s077bE k c m d ≤ 1 := s077b_e0_le_one
  have hnt : s077bE k c m d ^ n ≤ s077bE k c m d ^ (n - (k + c + b + d)) :=
    pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ c
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ m
  set ν := (n : ℝ) * (1 / 2 : ℝ) ^ d
  set X1 := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k * ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
    ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b)
  set X2 := (n.choose d : ℝ) * ((1 / 2 : ℝ) ^ m) ^ d
  have hP0 : (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) * (b.choose m : ℝ) *
      (n.choose d : ℝ) * s077bPi0 n k c m b d = X1 * (b.choose m : ℝ) * X2 *
        s077bE k c m d ^ (n - (k + c + b + d)) := by
    simp only [s077bPi0, X1, X2]
    have e : ((1 / 2 : ℝ) ^ c) ^ k = ((1 / 2 : ℝ) ^ k) ^ c := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, pow_add, pow_add, pow_add, pow_mul, pow_mul,
      pow_mul, pow_mul, e]
    ring
  have hX : Real.exp (0.2 * s059L n) * (b.choose m : ℝ) * Real.exp (-0.765 * s059L n) *
      Real.exp (-1) ≤ X1 * (b.choose m : ℝ) * X2 * s077bE k c m d ^ (n - (k + c + b + d)) := by
    have h1 := mul_le_mul hE1 hE2 (by positivity) (by
      have : 0 ≤ X1 := by positivity
      positivity)
    have hexp : Real.exp (-(U + 2 * μ)) * Real.exp (-(2 * la + ν)) * Real.exp (-1) =
        Real.exp (-(U + 2 * μ + 2 * la + ν) - 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hC : (0 : ℝ) ≤ (b.choose m : ℝ) := Nat.cast_nonneg _
    calc Real.exp (0.2 * s059L n) * (b.choose m : ℝ) * Real.exp (-0.765 * s059L n) *
          Real.exp (-1)
        = (Real.exp (0.2 * s059L n) * Real.exp (-0.765 * s059L n)) * (b.choose m : ℝ) *
          Real.exp (-1) := by ring
      _ ≤ (X1 * Real.exp (-(U + 2 * μ)) * (X2 * Real.exp (-(2 * la + ν)))) *
          (b.choose m : ℝ) * Real.exp (-1) := by gcongr
      _ = X1 * (b.choose m : ℝ) * X2 * (Real.exp (-(U + 2 * μ)) * Real.exp (-(2 * la + ν)) *
          Real.exp (-1)) := by ring
      _ ≤ X1 * (b.choose m : ℝ) * X2 * s077bE k c m d ^ (n - (k + c + b + d)) := by
          rw [hexp]
          have : 0 ≤ X1 := by positivity
          have : 0 ≤ X2 := by positivity
          exact mul_le_mul_of_nonneg_left (he.trans hnt) (by positivity)
  have hP0' : 0 ≤ s077bPi0 n k c m b d := by
    simp only [s077bPi0]; exact mul_nonneg (by positivity) (pow_nonneg he0 _)
  calc (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) * (Real.exp (0.2 * s059L n) *
        (b.choose m : ℝ) * Real.exp (-0.765 * s059L n) * Real.exp (-1))
      ≤ (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) * (X1 * (b.choose m : ℝ) * X2 *
          s077bE k c m d ^ (n - (k + c + b + d))) := mul_le_mul_of_nonneg_left hX hpos
    _ = (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * (n.choose c : ℝ) *
          (n.choose b : ℝ) * (b.choose m : ℝ) * (n.choose d : ℝ) * s077bPi0 n k c m b d) := by
        rw [hP0]
    _ = (1 - ((s077bT n : ℕ) : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * (n.choose c : ℝ) *
          (n.choose b : ℝ) * (b.choose m : ℝ) * (n.choose d : ℝ)) * s077bPi0 n k c m b d := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN hP0'

/-- `e₀^j ≥ 1/2` for `j ≤ 2(L + 1)`. -/
lemma s077b_e0_pow (j : ℕ) (hj : (j : ℝ) ≤ 2 * (s059L n + 1)) : 1 / 2 ≤ s077bE0 n ^ j := by
  have he := s077b_e0_ge F
  have hε := s077b_eps0 F
  have hL := F.L1
  have hn := s077b_n0 F
  have hc := F.cube
  have hεL : (j : ℝ) * (6 * s077bEps n) ≤ 1 / 2 := by
    simp only [s077bEps]
    rw [show (j : ℝ) * (6 * (5 * s059L n / n)) = 30 * j * s059L n / n by ring, div_le_iff₀ hn]
    have h1 : (j : ℝ) * s059L n ≤ 2 * (s059L n + 1) * s059L n :=
      mul_le_mul_of_nonneg_right hj (by linarith)
    have h3 : 2 * (s059L n + 1) * s059L n ≤ 4 * s059L n ^ 2 := by nlinarith
    have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hε1 : s077bEps n ≤ 1 / 6 := by
    simp only [s077bEps]; rw [div_le_iff₀ hn]
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hb := one_add_mul_le_pow (a := s077bE0 n - 1) (by linarith) j
  rw [show 1 + (s077bE0 n - 1) = s077bE0 n by ring] at hb
  have : (j : ℝ) * (s077bE0 n - 1) ≥ -((j : ℝ) * (6 * s077bEps n)) := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  linarith

/-- The near choices: `Ncl ≤ e^{L/1000}`. -/
lemma s077b_Ncl_le : s077bNcl (s077bM n) (s077bB n) (s077bM0 n) ≤ Real.exp (s059L n / 1000) := by
  have hL := F.L1
  set L := s059L n
  set m₀ := s077bM0 n
  have hmL : (s077bM n : ℝ) ≤ L := F.mL
  have hbm : ((s077bB n - s077bM n : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_sub (s077b_mb F)]; linarith [F.b2, F.mD, F.lgL']
  have hterm : ∀ j ∈ range (m₀ + 1), ((s077bM n).choose j : ℝ) *
      (((s077bB n - s077bM n : ℕ) : ℝ) ^ j / j.factorial) ≤ (L ^ 2) ^ m₀ := by
    intro j hj
    have hjm : j ≤ m₀ := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 : ((s077bM n).choose j : ℝ) ≤ (s077bM n : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow _ _
    have h2 : ((s077bB n - s077bM n : ℕ) : ℝ) ^ j / j.factorial ≤
        ((s077bB n - s077bM n : ℕ) : ℝ) ^ j :=
      div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))
    calc ((s077bM n).choose j : ℝ) * (((s077bB n - s077bM n : ℕ) : ℝ) ^ j / j.factorial)
        ≤ (s077bM n : ℝ) ^ j * ((s077bB n - s077bM n : ℕ) : ℝ) ^ j :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((s077bM n : ℝ) * ((s077bB n - s077bM n : ℕ) : ℝ)) ^ j := by rw [mul_pow]
      _ ≤ (L ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (by nlinarith) j
      _ ≤ (L ^ 2) ^ m₀ := pow_le_pow_right₀ (by nlinarith) hjm
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  -- `(m₀ + 1) L^{2 m₀} ≤ e^{L/1000}`
  have hm01 := F.m02
  have hlg := s077b_lgle F
  have hlg0 := F.lgL
  have hlogL := s077b_logL F
  have h1 : ((m₀ + 1 : ℕ) : ℝ) ≤ Real.exp m₀ := by
    push_cast; exact Real.add_one_le_exp _
  have h2 : (L ^ 2) ^ m₀ = Real.exp (2 * m₀ * Real.log L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.rpow_def_of_pos (by positivity)]
    push_cast; ring_nf
  rw [h2]
  calc ((m₀ + 1 : ℕ) : ℝ) * Real.exp (2 * m₀ * Real.log L)
      ≤ Real.exp m₀ * Real.exp (2 * m₀ * Real.log L) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (m₀ + 2 * m₀ * Real.log L) := by rw [← Real.exp_add]
    _ ≤ Real.exp (L / 1000) := by
        refine Real.exp_le_exp.2 ?_
        have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
        have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        have h3 : (m₀ : ℝ) * Real.log L ≤ (2 * Real.logb 2 L + 1) * Real.logb 2 L :=
          mul_le_mul hm01.le hlogL hlog0 (by linarith)
        have h4 := F.lg2
        nlinarith

lemma s077b_nexp : (n : ℝ) = Real.exp (s059L n * Real.log 2) := by
  rw [← s059_two_pow_L F.n1, Real.rpow_def_of_pos (by norm_num), mul_comm]

lemma s077b_half_m0 : (1 / 2 : ℝ) ^ s077bM0 n ≤ 1 / s059L n ^ 2 := by
  have hL := F.L1
  have h := F.m01
  rw [s059_half_pow]
  have e : (2 : ℝ) ^ (-(2 * Real.logb 2 (s059L n))) = 1 / s059L n ^ 2 := by
    rw [Real.rpow_neg (by norm_num), show 2 * Real.logb 2 (s059L n) = Real.logb 2 (s059L n) * 2
      by ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_two, one_div]
  rw [← e]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `n δ / e₀² ≤ U + 2μ + 4`. -/
lemma s077b_ndel : (n : ℝ) * (s077bDel n / s077bE0 n ^ 2) ≤
    n * (1 / 2 : ℝ) ^ s077bK n + 2 * (n * (1 / 2 : ℝ) ^ s077bC n) + 4 := by
  have hL := F.L1
  have hn := s077b_n0 F
  have hε0 := s077b_eps0 F
  have he := s077b_e0_ge F
  have hc := F.cube
  have hε1 : s077bEps n ≤ 1 / 6000 := by
    simp only [s077bEps]; rw [div_le_iff₀ hn]
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ s077bC n
  have hU : U ≤ 3 * s059L n := by have := F.U2; have := s077b_sqrt2.2; nlinarith
  have hμ : μ ≤ s059L n := F.mu2
  have hU0 : 0 ≤ U := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  -- `n δ ≤ U + 2μ + 3`
  have hnd : (n : ℝ) * s077bDel n ≤ U + 2 * μ + 3 := by
    simp only [s077bDel]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have h1 : (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (s077bM n + s077bM0 n + 1)) ≤ 1 := by
      have e : (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (s077bM n + s077bM0 n + 1)) =
          (n * (1 / 2 : ℝ) ^ s077bM n) * (1 / 2 : ℝ) ^ s077bM0 n := by
        rw [pow_succ, pow_add]; ring
      rw [e]
      have hla : (n : ℝ) * (1 / 2 : ℝ) ^ s077bM n ≤ s059L n := by
        have := F.la2; have := s077b_sqrt2.1
        have : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
        linarith
      have hm0 := s077b_half_m0 F
      calc (n * (1 / 2 : ℝ) ^ s077bM n) * (1 / 2 : ℝ) ^ s077bM0 n
          ≤ s059L n * (1 / s059L n ^ 2) := mul_le_mul hla hm0 (by positivity) (by linarith)
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ s077bD n ≤ 1 := s077b_nx_le F _ F.d1
    have h3 : (n : ℝ) * (36 * s077bEps n ^ 2) ≤ 1 := by
      simp only [s077bEps]
      rw [show (n : ℝ) * (36 * (5 * s059L n / n) ^ 2) = 900 * s059L n ^ 2 / n by
        field_simp; ring, div_le_one hn]
      have h0 : 1 ≤ s059L n := by linarith
      nlinarith
    have e : (n : ℝ) * ((1 / 2 : ℝ) ^ s077bK n + 2 * (1 / 2) ^ s077bC n +
        2 * (1 / 2) ^ (s077bM n + s077bM0 n + 1) + (1 / 2) ^ s077bD n + 36 * s077bEps n ^ 2) =
        U + 2 * μ + n * (2 * (1 / 2 : ℝ) ^ (s077bM n + s077bM0 n + 1)) +
        n * (1 / 2 : ℝ) ^ s077bD n + n * (36 * s077bEps n ^ 2) := by
      simp only [U, μ]; ring
    rw [e]; linarith
  -- `1/e₀² ≤ 1 + 24ε`
  have he2 : 1 - 12 * s077bEps n ≤ s077bE0 n ^ 2 := by nlinarith
  have he2pos : 0 < s077bE0 n ^ 2 := by linarith
  have hinv : 1 / s077bE0 n ^ 2 ≤ 1 + 24 * s077bEps n := by
    rw [div_le_iff₀ he2pos]; nlinarith
  have hδ0 : 0 ≤ (n : ℝ) * s077bDel n := by
    simp only [s077bDel]; positivity
  calc (n : ℝ) * (s077bDel n / s077bE0 n ^ 2) = (n * s077bDel n) * (1 / s077bE0 n ^ 2) := by
        ring
    _ ≤ (U + 2 * μ + 3) * (1 + 24 * s077bEps n) :=
        mul_le_mul hnd hinv (by positivity) (by linarith)
    _ ≤ U + 2 * μ + 4 := by
        have hεL : s077bEps n * (U + 2 * μ + 3) ≤ 1 / 24 := by
          have h1 : U + 2 * μ + 3 ≤ 6 * s059L n := by linarith
          have h2 : s077bEps n * (U + 2 * μ + 3) ≤ s077bEps n * (6 * s059L n) :=
            mul_le_mul_of_nonneg_left h1 hε0
          have h3 : s077bEps n * (6 * s059L n) ≤ 1 / 24 := by
            simp only [s077bEps]
            rw [show 5 * s059L n / n * (6 * s059L n) = 30 * s059L n ^ 2 / n by ring,
              div_le_iff₀ hn]
            have h0 : 1 ≤ s059L n := by linarith
            nlinarith
          linarith
        nlinarith

/-- `(1 + d 2^a/(n-d))^d ≤ e`, `a = m - (m₀ + 1)`. -/
lemma s077b_dsmall : (1 + (s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) /
    ((n - s077bD n : ℕ) : ℝ)) ^ s077bD n ≤ Real.exp 1 := by
  have hL := F.L1
  have hn := s077b_n0 F
  have hc := F.cube
  have hd2 := F.d2
  have hd1 := F.d1
  have hdn : (s077bD n : ℝ) ≤ n / 2 := by
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hnd : ((n - s077bD n : ℕ) : ℝ) = n - s077bD n := by
    rw [Nat.cast_sub]; exact_mod_cast (show (s077bD n : ℝ) ≤ n by linarith)
  have hnd2 : (n : ℝ) / 2 ≤ ((n - s077bD n : ℕ) : ℝ) := by rw [hnd]; linarith
  have hm0m : s077bM0 n + 1 ≤ s077bM n := by
    have := F.m02; have := F.mD; have := F.lgL'
    have : ((s077bM0 n + 1 : ℕ) : ℝ) ≤ s077bM n := by push_cast; linarith
    exact_mod_cast this
  -- `2^a ≤ n/(λ · 2 L²)`
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ s077bM n
  have hla : s059L n / 3 ≤ la := by
    have := F.la1; have := s077b_sqrt2.2
    have : s059L n / 3 ≤ s059L n / (2 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have h2a : (2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) * la ≤ n / (2 * s059L n ^ 2) := by
    have e : (2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) * la =
        n * (1 / 2 : ℝ) ^ (s077bM0 n + 1) := by
      have h : (1 / 2 : ℝ) ^ s077bM n =
          (1 / 2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) * (1 / 2) ^ (s077bM0 n + 1) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) *
          (1 / 2) ^ (s077bM n - (s077bM0 n + 1)) = 1 := by rw [← mul_pow]; norm_num
      simp only [la]; rw [h]
      calc (2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) * (n * ((1 / 2 : ℝ) ^
            (s077bM n - (s077bM0 n + 1)) * (1 / 2) ^ (s077bM0 n + 1)))
          = n * (1 / 2 : ℝ) ^ (s077bM0 n + 1) * ((2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) *
            (1 / 2) ^ (s077bM n - (s077bM0 n + 1))) := by ring
        _ = _ := by rw [h1, mul_one]
    rw [e, pow_succ]
    have hm0 := s077b_half_m0 F
    calc (n : ℝ) * ((1 / 2 : ℝ) ^ s077bM0 n * (1 / 2)) ≤ n * (1 / s059L n ^ 2 * (1 / 2)) := by
          gcongr
      _ = n / (2 * s059L n ^ 2) := by ring
  have hla0 : 0 < la := by linarith
  have hx : (s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) / ((n - s077bD n : ℕ) : ℝ) ≤
      1 / s077bD n := by
    have hd0 : (0 : ℝ) < s077bD n := by linarith
    have hpos : (0 : ℝ) < ((n - s077bD n : ℕ) : ℝ) := by linarith
    rw [div_le_div_iff₀ hpos hd0]
    have h2a' : (2 : ℝ) ^ (s077bM n - (s077bM0 n + 1)) ≤ n / (2 * s059L n ^ 2) / la := by
      rw [le_div_iff₀ hla0]; exact h2a
    have h3 : n / (2 * s059L n ^ 2) / la ≤ n / (2 * s059L n ^ 2) / (s059L n / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hla
    have h4 : (s077bD n : ℝ) * s077bD n * (n / (2 * s059L n ^ 2) / (s059L n / 3)) ≤ n / 2 := by
      have e : (s077bD n : ℝ) * s077bD n * (n / (2 * s059L n ^ 2) / (s059L n / 3)) =
          n * (3 * (s077bD n : ℝ) * s077bD n / (2 * s059L n ^ 3)) := by
        field_simp
      rw [e]
      have : 3 * (s077bD n : ℝ) * s077bD n / (2 * s059L n ^ 3) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    have : (s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) * s077bD n ≤
        (s077bD n : ℝ) * s077bD n * (n / (2 * s059L n ^ 2) / (s059L n / 3)) := by
      have := mul_le_mul_of_nonneg_left (h2a'.trans h3)
        (by positivity : (0 : ℝ) ≤ s077bD n * s077bD n)
      linarith
    nlinarith
  calc (1 + (s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) /
        ((n - s077bD n : ℕ) : ℝ)) ^ s077bD n
      ≤ Real.exp (s077bD n * ((s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) /
          ((n - s077bD n : ℕ) : ℝ))) := one_add_pow_le_exp (by positivity) _
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        have hd0 : (0 : ℝ) < s077bD n := by linarith
        calc (s077bD n : ℝ) * ((s077bD n : ℝ) * 2 ^ (s077bM n - (s077bM0 n + 1)) /
              ((n - s077bD n : ℕ) : ℝ)) ≤ s077bD n * (1 / s077bD n) :=
              mul_le_mul_of_nonneg_left hx hd0.le
          _ = 1 := by field_simp

lemma s077b_Lcube : s059L n ^ 3 ≤ Real.exp (3 * Real.logb 2 (s059L n)) := by
  have hL := F.L1
  have h := s077b_logL F
  have e : s059L n ^ 3 = Real.exp (3 * Real.log (s059L n)) := by
    rw [← Real.log_rpow (by linarith), Real.exp_log (by positivity)]; norm_cast
  rw [e]; exact Real.exp_le_exp.2 (by linarith)

/-- `N Π₀ ≥ 0.999 C(b,m) e^{-0.565 L - 1}`. -/
lemma s077b_NP0 : 0.999 * (((s077bB n).choose (s077bM n) : ℝ) * Real.exp (-0.565 * s059L n - 1)) ≤
    ((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
      s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n) := by
  have h := s077b_Elow_ge F
  have ht := s077b_t2 F
  have e : Real.exp (0.2 * s059L n) * ((s077bB n).choose (s077bM n) : ℝ) *
      Real.exp (-0.765 * s059L n) * Real.exp (-1) =
      ((s077bB n).choose (s077bM n) : ℝ) * Real.exp (-0.565 * s059L n - 1) := by
    rw [mul_comm (Real.exp _), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e] at h
  have h0 : 0 ≤ ((s077bB n).choose (s077bM n) : ℝ) * Real.exp (-0.565 * s059L n - 1) := by
    positivity
  nlinarith

/-- **The close pairs are negligible.** -/
theorem s077b_close_bd :
    ((s077bB n).choose (s077bM n) : ℝ) * (1 - 1 / 2) ^ (s077bK n * s077bK n) *
        s077bSigC n (s077bK n) (s077bC n) (s077bB n) (s077bD n) (s077bI1 n) /
      ((((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
        s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n) * s077bIota n) *
        s077bIota n * s077bE0 n ^ s077bK n) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := F.L1
  have hn := s077b_n0 F
  obtain ⟨hι1', hι2⟩ := s077b_iota F
  have hι1 : (0.999 : ℝ) ≤ s077bIota n := by norm_num at hι1' ⊢; linarith
  have hNP := s077b_NP0 F
  have he := s077b_e0_pow F (s077bK n) (by linarith [F.kL])
  set C := ((s077bB n).choose (s077bM n) : ℝ)
  have hC : Real.exp (0.659 * s059L n) ≤ C := s077b_E3 F
  have hC0 : 0 < C := lt_of_lt_of_le (Real.exp_pos _) hC
  -- numerator
  have hS := s077b_SigC_le (n := n) (k := s077bK n) (c := s077bC n) (b := s077bB n)
    (d := s077bD n) (i₁ := s077bI1 n) (L := s059L n) (by linarith)
    (by have := F.U2; have := s077b_sqrt2.2; nlinarith) F.kL F.cL
    (by linarith [F.b2, F.d2]) (by have := F.i1s; linarith)
  have hk : (1 / 2 : ℝ) ^ s077bK n ≤ 3 * s059L n / n := by
    rw [le_div_iff₀ hn, mul_comm]; have := F.U2; have := s077b_sqrt2.2; nlinarith
  have hnum : C * (1 - 1 / 2) ^ (s077bK n * s077bK n) *
      s077bSigC n (s077bK n) (s077bC n) (s077bB n) (s077bD n) (s077bI1 n) ≤
      C * (84 * s059L n ^ 3 / n) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hS.trans ?_) hC0.le
    calc 28 * s059L n ^ 2 * (1 / 2 : ℝ) ^ s077bK n ≤ 28 * s059L n ^ 2 * (3 * s059L n / n) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 84 * s059L n ^ 3 / n := by ring
  -- denominator
  set NP := ((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
    s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)
  have hden : 0.49 * (C * Real.exp (-0.565 * s059L n - 1)) ≤
      NP * s077bIota n * s077bIota n * s077bE0 n ^ s077bK n := by
    have h0 : 0 ≤ C * Real.exp (-0.565 * s059L n - 1) := by positivity
    have h1 : 0.999 * (C * Real.exp (-0.565 * s059L n - 1)) * 0.999 ≤ NP * s077bIota n :=
      mul_le_mul hNP hι1 (by norm_num) (le_trans (by positivity) hNP)
    have h2 : 0.999 * (C * Real.exp (-0.565 * s059L n - 1)) * 0.999 * 0.999 ≤
        NP * s077bIota n * s077bIota n :=
      mul_le_mul h1 hι1 (by norm_num) (le_trans (by positivity) h1)
    have h3 := mul_le_mul h2 he (by norm_num) (le_trans (by positivity) h2)
    nlinarith
  have hden0 : 0 < 0.49 * (C * Real.exp (-0.565 * s059L n - 1)) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
  refine hnum.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
  -- `84 L³/n ≤ e^{-L/100} 0.49 e^{-0.565 L - 1}`
  have hL3 := s077b_Lcube F
  have hlg := s077b_lgle F
  have hnL := s077b_nexp F
  have hl2 := s077b_l2.1
  have key : 84 * s059L n ^ 3 / n ≤ Real.exp (-(s059L n / 100)) *
      (0.49 * Real.exp (-0.565 * s059L n - 1)) := by
    rw [div_le_iff₀ hn, hnL]
    have h84 : (84 : ℝ) ≤ 0.49 * Real.exp 6 := by
      have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 := Real.exp_one_gt_d9
      have h2 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      rw [e]; nlinarith
    calc 84 * s059L n ^ 3 ≤ 0.49 * Real.exp 6 * Real.exp (3 * Real.logb 2 (s059L n)) :=
          mul_le_mul h84 hL3 (by positivity) (by positivity)
      _ = 0.49 * Real.exp (6 + 3 * Real.logb 2 (s059L n)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ 0.49 * Real.exp (-(s059L n / 100) + (-0.565 * s059L n - 1) +
            s059L n * Real.log 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have := mul_le_mul_of_nonneg_left hl2.le (show 0 ≤ s059L n by linarith)
          linarith
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  calc C * (84 * s059L n ^ 3 / n) ≤ C * (Real.exp (-(s059L n / 100)) *
        (0.49 * Real.exp (-0.565 * s059L n - 1))) := mul_le_mul_of_nonneg_left key hC0.le
    _ = _ := by ring

/-- **The near choices are negligible.** -/
theorem s077b_ncl_bd :
    s077bNcl (s077bM n) (s077bB n) (s077bM0 n) /
      ((((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
        s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n) * s077bIota n) *
        s077bIota n) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := F.L1
  obtain ⟨hι1', hι2⟩ := s077b_iota F
  have hι1 : (0.999 : ℝ) ≤ s077bIota n := by norm_num at hι1' ⊢; linarith
  have hNP := s077b_NP0 F
  set C := ((s077bB n).choose (s077bM n) : ℝ)
  have hC : Real.exp (0.659 * s059L n) ≤ C := s077b_E3 F
  set NP := ((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
    s077bPi0 n (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)
  have hlow : 0.99 * Real.exp (0.094 * s059L n - 1) ≤ NP * s077bIota n * s077bIota n := by
    have h0 : Real.exp (0.094 * s059L n - 1) ≤ C * Real.exp (-0.565 * s059L n - 1) := by
      calc Real.exp (0.094 * s059L n - 1) = Real.exp (0.659 * s059L n) *
            Real.exp (-0.565 * s059L n - 1) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h1 : 0.999 * Real.exp (0.094 * s059L n - 1) ≤ NP := le_trans (by linarith) hNP
    have h2 : 0.999 * Real.exp (0.094 * s059L n - 1) * 0.999 ≤ NP * s077bIota n :=
      mul_le_mul h1 hι1 (by norm_num) (le_trans (by positivity) h1)
    have h3 : 0.999 * Real.exp (0.094 * s059L n - 1) * 0.999 * 0.999 ≤
        NP * s077bIota n * s077bIota n :=
      mul_le_mul h2 hι1 (by norm_num) (le_trans (by positivity) h2)
    have : 0 ≤ Real.exp (0.094 * s059L n - 1) := (Real.exp_pos _).le
    nlinarith
  have hlow0 : 0 < 0.99 * Real.exp (0.094 * s059L n - 1) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hlow0 hlow)]
  refine (s077b_Ncl_le F).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le)
  have e : Real.exp (-(s059L n / 100)) * (0.99 * Real.exp (0.094 * s059L n - 1)) =
      0.99 * Real.exp (-(s059L n / 100) + (0.094 * s059L n - 1)) := by
    rw [Real.exp_add]; ring
  rw [e]
  have h1 : Real.exp (s059L n / 1000) * Real.exp 1 ≤ Real.exp (-(s059L n / 100) +
      (0.094 * s059L n - 1)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : (1 : ℝ) ≤ 0.99 * Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  nlinarith [Real.exp_pos (s059L n / 1000)]

/-- **The far choices with the same seed are negligible** (Lemma E). -/
theorem s077b_same_bd :
    2 ^ (s077bK n * s077bK n + s077bC n * s077bK n + s077bC n * s077bB n) *
        (1 + s077bDel n / s077bE0 n ^ 2) ^ n * ((s077bB n).choose (s077bM n) : ℝ) *
        s077bSigD n (s077bM n) (s077bD n) (s077bM0 n) /
      (((s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card : ℝ) *
        s077bE0 n ^ (2 * s077bD n) * s077bIota n ^ 2) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := F.L1
  have hn := s077b_n0 F
  obtain ⟨hι1', hι2⟩ := s077b_iota F
  have hι1 : (0.999 : ℝ) ≤ s077bIota n := by norm_num at hι1' ⊢; linarith
  have hN := s077b_N_ge F
  have ht := s077b_t2 F
  have he := s077b_e0_pow F (2 * s077bD n) (by push_cast; linarith [F.d2])
  have hE1 := s077b_E1 F
  set k := s077bK n; set c := s077bC n; set m := s077bM n; set b := s077bB n
  set d := s077bD n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ c
  have hdn : d < n := by
    have : (d : ℝ) < n := by
      have := F.d2; have := F.cube
      have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
      have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
      linarith
    exact_mod_cast this
  -- the pieces
  have hSD : s077bSigD n m d (s077bM0 n) ≤ (n.choose d : ℝ) * Real.exp 1 :=
    (s077b_SigD_le hdn).trans (mul_le_mul_of_nonneg_left (s077b_dsmall F) (Nat.cast_nonneg _))
  have hδ0 : 0 ≤ s077bDel n / s077bE0 n ^ 2 := by
    simp only [s077bDel]
    have := s077b_eps0 F
    positivity
  have hpow : (1 + s077bDel n / s077bE0 n ^ 2) ^ n ≤ Real.exp (U + 2 * μ + 4) :=
    (one_add_pow_le_exp hδ0 n).trans (Real.exp_le_exp.2 (s077b_ndel F))
  set X1 := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k * ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
    ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b)
  have hX1 : Real.exp (0.2 * s059L n) * Real.exp (U + 2 * μ) ≤ X1 := by
    have e : X1 * Real.exp (-(U + 2 * μ)) * Real.exp (U + 2 * μ) = X1 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc Real.exp (0.2 * s059L n) * Real.exp (U + 2 * μ)
        ≤ X1 * Real.exp (-(U + 2 * μ)) * Real.exp (U + 2 * μ) :=
          mul_le_mul_of_nonneg_right hE1 (Real.exp_pos _).le
      _ = X1 := e
  have hX1' : X1 = (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) *
      (1 / 2 : ℝ) ^ (k * k + c * k + c * b) := by
    simp only [X1]
    rw [pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c k]; ring
  set C := (b.choose m : ℝ)
  have hC0 : 0 < C := by
    have := s077b_E3 F; exact lt_of_lt_of_le (Real.exp_pos _) this
  set Nd := (n.choose d : ℝ)
  have hNd : 0 < Nd := by
    simp only [Nd]; exact_mod_cast Nat.choose_pos hdn.le
  -- the denominator
  set N := ((s062Cfg n (s186sz k c m b d)).card : ℝ)
  have hden : 0.49 * ((n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) * C * Nd) ≤
      N * s077bE0 n ^ (2 * d) * s077bIota n ^ 2 := by
    have hP : 0 ≤ (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) * C * Nd := by
      positivity
    have h1 : 0.999 * ((n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) * C * Nd) ≤ N :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hP) hN
    have h2 := mul_le_mul h1 he (by norm_num) (le_trans (by positivity) h1)
    have h3 : (0.999 : ℝ) ^ 2 ≤ s077bIota n ^ 2 := pow_le_pow_left₀ (by norm_num) hι1 2
    have h4 := mul_le_mul h2 h3 (by norm_num) (le_trans (by positivity) h2)
    nlinarith
  have hden0 : 0 < 0.49 * ((n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) * C * Nd) := by
    have : 0 < (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) := by
      have hpos : 0 < X1 := lt_of_lt_of_le (by positivity) hX1
      rw [hX1'] at hpos
      exact pos_of_mul_pos_left hpos (by positivity)
    positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
  -- the numerator
  have h2k : (2 : ℝ) ^ (k * k + c * k + c * b) * X1 =
      (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) := by
    rw [hX1', show (2 : ℝ) ^ (k * k + c * k + c * b) * ((n.choose k : ℝ) * (n.choose c : ℝ) *
      (n.choose b : ℝ) * (1 / 2 : ℝ) ^ (k * k + c * k + c * b)) = (n.choose k : ℝ) *
      (n.choose c : ℝ) * (n.choose b : ℝ) * ((2 : ℝ) * (1 / 2)) ^ (k * k + c * k + c * b) by
      rw [mul_pow]; ring]
    norm_num
  have hP3 : 0 < (n.choose k : ℝ) * (n.choose c : ℝ) * (n.choose b : ℝ) := by
    rw [← h2k]; exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hX1)
  have hkey : (2 : ℝ) ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ + 4) * Real.exp 1 ≤
      Real.exp (-(s059L n / 100)) * 0.49 * ((n.choose k : ℝ) * (n.choose c : ℝ) *
        (n.choose b : ℝ)) := by
    rw [← h2k]
    have e1 : Real.exp (U + 2 * μ + 4) * Real.exp 1 =
        Real.exp (U + 2 * μ) * Real.exp 5 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h5 : Real.exp 5 ≤ Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (0.2 * s059L n) := by
      have e2 : Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (0.2 * s059L n) =
          0.49 * Real.exp (0.19 * s059L n) := by
        rw [mul_comm (Real.exp _) 0.49, mul_assoc, ← Real.exp_add]; ring_nf
      rw [e2]
      have h6 : Real.exp 5 * Real.exp 1 ≤ Real.exp (0.19 * s059L n) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h7 : (1 : ℝ) ≤ 0.49 * Real.exp 1 := by
        have e : Real.exp 1 = Real.exp 1 := rfl
        have := Real.exp_one_gt_d9; linarith
      nlinarith [Real.exp_pos 5]
    have h2p : (0 : ℝ) < 2 ^ (k * k + c * k + c * b) := by positivity
    calc (2 : ℝ) ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ + 4) * Real.exp 1
        = (2 : ℝ) ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ) * Real.exp 5 := by
          rw [mul_assoc, e1, ← mul_assoc]
      _ ≤ (2 : ℝ) ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ) *
          (Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (0.2 * s059L n)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = Real.exp (-(s059L n / 100)) * 0.49 * ((2 : ℝ) ^ (k * k + c * k + c * b) *
          (Real.exp (0.2 * s059L n) * Real.exp (U + 2 * μ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 h2p.le)
          (by positivity)
  have hδpos : 0 ≤ (1 + s077bDel n / s077bE0 n ^ 2) ^ n := by positivity
  calc 2 ^ (k * k + c * k + c * b) * (1 + s077bDel n / s077bE0 n ^ 2) ^ n * C *
        s077bSigD n m d (s077bM0 n)
      ≤ 2 ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ + 4) * C * (Nd * Real.exp 1) := by
        have hSD0 : 0 ≤ s077bSigD n m d (s077bM0 n) := by
          unfold s077bSigD; exact Finset.sum_nonneg fun _ _ => by positivity
        gcongr
    _ = (2 ^ (k * k + c * k + c * b) * Real.exp (U + 2 * μ + 4) * Real.exp 1) * (C * Nd) := by
        ring
    _ ≤ (Real.exp (-(s059L n / 100)) * 0.49 * ((n.choose k : ℝ) * (n.choose c : ℝ) *
          (n.choose b : ℝ))) * (C * Nd) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = _ := by ring

end facts

end Modal.GenSM
