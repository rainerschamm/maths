import Maths.Random.S044CEps
import Maths.Random.S044BLim

/-!
# S44 (monograph Theorem 7.10) in general: the sizes

`s044c_final_fixed`: for fixed `n`, under explicit inequalities between `n`, `L = log_{1/q} n`
and the sizes, every tuple of seeds `Σ` (in the part `W` outside the candidates, disjoint, of
size `k`) satisfies `Pr(Ind_Σ ∧ no ℱ-partition) ≤ ε Pr(Ind_Σ)`.

The sizes: those of `S044B` for the front end (`ks`, `kr`, `M`, the window `cl = ⌈(2/5) q L⌉`,
`ch = ⌊(19/20) L⌋`), and for the back end those of Lemma 43 (`k` with `32|ℱ⁻| L < n q^k ≤
32|ℱ⁻| L/q`, `m ≈ 2L`) with `MU ≈ √n + 2 n q^{cl}` (the book's `M`, enlarged so that the
points of the region that miss `C` are also controlled) and `B = N/|ℱ⁻| - |ℱ⁻| MU - |ℱ⁻| k`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {p : ℝ}

lemma s044c_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb0]
  linarith

lemma s044c_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

lemma s044c_aux_poly {G L q : ℝ} (hG : 1 ≤ G) (hL : 0 ≤ L) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    G ^ 2 ≤ 2048 * G ^ 4 / q ^ 2 * (L + 1) ^ 2 ∧
      32 * G ^ 3 * L ^ 2 / q ≤ 2048 * G ^ 4 / q ^ 2 * (L + 1) ^ 2 ∧
      1024 * G ^ 4 / q ^ 2 * L ^ 2 ≤ 2048 * G ^ 4 / q ^ 2 * (L + 1) ^ 2 ∧
      128 * G ^ 3 * L / q ≤ 2048 * G ^ 4 / q ^ 2 * (L + 1) ^ 2 := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hY1 : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
  have hY : 1 / q ≤ 1 / q ^ 2 := one_div_le_one_div_of_le hq2 (by nlinarith)
  have hG23 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hG34 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have hL1 : L ≤ (L + 1) ^ 2 := by nlinarith
  have hL0 : 1 ≤ (L + 1) ^ 2 := by nlinarith
  have hG0 : 0 ≤ G := by linarith
  have e : 2048 * G ^ 4 / q ^ 2 * (L + 1) ^ 2 = 2048 * (G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2)) := by
    ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : G ^ 2 * 1 * 1 ≤ G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2) := by
      gcongr
      · exact hY1.trans hY
    have h0 : 0 ≤ G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2) := by positivity
    linarith
  · have : G ^ 3 * L ^ 2 * (1 / q) ≤ G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2) := by gcongr
    have e2 : 32 * G ^ 3 * L ^ 2 / q = 32 * (G ^ 3 * L ^ 2 * (1 / q)) := by ring
    have h0 : 0 ≤ G ^ 3 * L ^ 2 * (1 / q) := by positivity
    linarith
  · have : G ^ 4 * L ^ 2 * (1 / q ^ 2) ≤ G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2) := by gcongr
    have e2 : 1024 * G ^ 4 / q ^ 2 * L ^ 2 = 1024 * (G ^ 4 * L ^ 2 * (1 / q ^ 2)) := by ring
    have h0 : 0 ≤ G ^ 4 * L ^ 2 * (1 / q ^ 2) := by positivity
    linarith
  · have : G ^ 3 * L * (1 / q) ≤ G ^ 4 * (L + 1) ^ 2 * (1 / q ^ 2) := by gcongr
    have e2 : 128 * G ^ 3 * L / q = 128 * (G ^ 3 * L * (1 / q)) := by ring
    have h0 : 0 ≤ G ^ 3 * L * (1 / q) := by positivity
    linarith

set_option maxHeartbeats 3200000 in
/-- **The bound for fixed `n`**, under explicit inequalities. -/
theorem s044c_final_fixed (hp0 : 0 < p) (hp1 : p < 1)
    {D : ForestData (s044c_RFm RF r t)} {cm : s044c_Fm r t}
    (hx0 : IsCentral RF x0) (hx0r : x0 ≠ r)
    (hx0t : x0 ≠ t) (hcm : cm.1 = c) (hcs : D.IsSeed cm) (hccl : RF c c)
    (F1 : ∀ b, RF r b) (F2 : ∀ b, b ≠ r → RF t b) (F3 : ∀ a, a ≠ t → RF a r)
    (F4 : ∀ a, a ≠ c → RF a t) (F5 : ∀ b, b ≠ c → RF (D.lc cm).1 b) (htr : t ≠ r)
    (G2 : ¬ RF t r) (G4 : ¬ RF c t) (G5 : ¬ RF (D.lc cm).1 c)
    {n ks kr M cl ch k m MU : ℕ} {ε δ A : ℝ}
    (hδ1 : δ ≤ 1 / 40) (hδ2 : δ ≤ ε / 16)
    (hδ3 : δ * (32 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 2) ≤ ε / 16 * (1 - p))
    (hA : Real.exp (-A) ≤ ε / 16)
    (hL1 : 400 ≤ (1 - p) * coverL p n) (hL2 : 20000 ≤ ε * ((1 - p) * coverL p n))
    (hL3 : 16 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 2 ≤ ε * coverL p n)
    (hks1 : 1 ≤ ks) (hksL : (ks : ℝ) ≤ coverL p n + 1)
    (hUt_lo : 9 / 10 * (1 - p) * coverL p n < n * (1 - p) ^ ks)
    (hUt_hi : (n : ℝ) * (1 - p) ^ ks ≤ 9 / 10 * coverL p n)
    (hkr1 : 1 ≤ kr) (hkrL : (kr : ℝ) ≤ coverL p n + 1)
    (hUr_lo : (1 - p) * ks < n * (1 - p) ^ kr) (hUr_hi : (n : ℝ) * (1 - p) ^ kr ≤ ks)
    (hXM : (n : ℝ) ^ (1 - s044b_s p / 2) / 2 ≤ M) (hMX : (M : ℝ) ≤ (n : ℝ) ^ (1 - s044b_s p / 2))
    (htot : M * kr + ks ≤ n) (hB : ((M * kr + ks : ℕ) : ℝ) * (coverL p n + 1) ≤ δ * n)
    (hE3 : 64 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 2 / (1 - p) * (coverL p n + 1) ≤
      ε / 16 * (n : ℝ) ^ (2 / 5 * (1 - p)))
    (hE8 : 16 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 5 * (1 - p)))
    (hE4 : (coverL p n + 1) * A ≤
      2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) * (n : ℝ) ^ (s044b_s p / 2))
    (hE5 : 2048 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 4 / (1 - p) ^ 2 * (coverL p n + 1) ^ 2 ≤
      ε / 16 * n)
    (hE7 : 16 * (Fintype.card (s044c_Fm r t) : ℝ) ^ 2 * (Real.sqrt n + coverL p n + 6) ≤ n)
    (hE9 : (Fintype.card (s044c_Fm r t) : ℝ) * (coverL p n + 1) ^ 2 ≤
      ε / 16 * (n : ℝ) ^ (s044b_s p / 2))
    (hE10 : 32 * (Fintype.card (s044c_Fm r t) : ℝ) * (coverL p n + 1) / (1 - p) ≤
      (n : ℝ) ^ ((1 : ℝ) / 20))
    (hE11 : 64 * (Fintype.card (s044c_Fm r t) : ℝ) * (coverL p n + 1) / (1 - p) ≤ Real.sqrt n)
    (hE12 : 32 * (Fintype.card (s044c_Fm r t) : ℝ) ≤ ε * Real.sqrt n)
    (hnq : (n : ℝ) * (1 - p) ^ (n / (4 * Fintype.card (s044c_Fm r t))) ≤
      ε / (16 * Fintype.card (s044c_Fm r t)))
    (hk_lo : 32 * (Fintype.card (s044c_Fm r t) : ℝ) * coverL p n < n * (1 - p) ^ k)
    (hk_hi : (n : ℝ) * (1 - p) ^ k ≤ 32 * (Fintype.card (s044c_Fm r t) : ℝ) * coverL p n / (1 - p))
    (hm_lo : 2 * coverL p n ≤ m) (hm_hi : (m : ℝ) ≤ 2 * coverL p n + 2)
    (hcl_lo : 2 / 5 * (1 - p) * coverL p n ≤ cl)
    (hcl_hi : (cl : ℝ) < 2 / 5 * (1 - p) * coverL p n + 1)
    (hch_hi : (ch : ℝ) ≤ 19 / 20 * coverL p n) (hch_lo : 19 / 20 * coverL p n - 1 < ch)
    (hMU1 : Real.sqrt n ≤ MU) (hMU2 : 2 * ((n : ℝ) * (1 - p) ^ cl) ≤ MU)
    (hMU3 : (MU : ℝ) ≤ Real.sqrt n + 2 + 2 * ((n : ℝ) * (1 - p) ^ cl))
    {Sg : s044c_Fm r t → Finset (Fin n)} (hSgW : ∀ y, Sg y ⊆ s044b_W kr M)
    (hSgd : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ cm → y' ≠ cm → y ≠ y' →
      Disjoint (Sg y) (Sg y'))
    (hSgk : ∀ y, D.IsSeed y → y ≠ cm → (Sg y).card = k) :
    pr p (fun x => s044c_Ind D Sg x ∧ ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) ≤
      pr p (s044c_Ind D Sg) * ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqa := s044b_qpow hp0 hp1 hn (2 / 5 * (1 - p))
  have hqb := s044b_qpow hp0 hp1 hn (19 / 20)
  have hqc := s044b_qpow hp0 hp1 hn 2
  have hβL := s044b_beta_pow hp0 hp1 hn
  set G := Fintype.card (s044c_Fm r t) with hGdef
  have hG1 : 1 ≤ G := Fintype.card_pos
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  -- the constants
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hna0 : 0 < (n : ℝ) ^ (2 / 5 * (1 - p)) := Real.rpow_pos_of_pos hn0 _
  have hqcl : (1 - p) ^ cl ≤ ((n : ℝ) ^ (2 / 5 * (1 - p)))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← hqa]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hcl_lo
  have hqm : (1 - p) ^ m ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn0.le, Real.rpow_two]
    rw [← Real.rpow_natCast, ← h1, ← hqc]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hm_lo
  have hXdef : (n : ℝ) ^ (1 - s044b_s p / 2) * (n : ℝ) ^ (s044b_s p / 2) = n := by
    rw [← Real.rpow_add hn0]
    have : 1 - s044b_s p / 2 + s044b_s p / 2 = 1 := by ring
    rw [this, Real.rpow_one]
  have hns0 : 0 < (n : ℝ) ^ (s044b_s p / 2) := Real.rpow_pos_of_pos hn0 _
  have hsplit : (n : ℝ) * (n : ℝ) ^ (-((19 : ℝ) / 20)) = (n : ℝ) ^ ((1 : ℝ) / 20) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  -- `ch ≤ k`
  have hchk : ch ≤ k := by
    have hk19 : 19 / 20 * coverL p n ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 - p) ^ (19 / 20 * coverL p n) < (1 - p) ^ (k : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 hlt
      rw [hqb, Real.rpow_natCast] at h1
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 20) < n * (1 - p) ^ k := by
        have := mul_lt_mul_of_pos_left h1 hn0
        rwa [hsplit] at this
      have h3 : 32 * (G : ℝ) * coverL p n / (1 - p) ≤
          32 * (G : ℝ) * (coverL p n + 1) / (1 - p) :=
        div_le_div_of_nonneg_right (by nlinarith only [hGr]) hq0.le
      linarith only [h2, h3, hE10, hk_hi]
    have : (ch : ℝ) ≤ k := hch_hi.trans hk19
    exact_mod_cast this
  generalize hL : coverL p n = L at *
  have hL0 : 0 < L := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  have hqL : (1 - p) * L ≤ L := mul_le_of_le_one_left hL0.le hq1.le
  have hε : 0 < ε := by
    by_contra h
    rw [not_lt] at h
    have : ε * ((1 - p) * L) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith only [hL1])
    linarith only [this, hL2]
  have hL400 : 400 ≤ L := hL1.trans hqL
  have hksR : (1 : ℝ) ≤ ks := by exact_mod_cast hks1
  -- the size of `k`
  have hkL : (k : ℝ) ≤ L := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 - p) ^ (k : ℝ) ≤ (1 - p) ^ L := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hlt.le
    rw [Real.rpow_natCast, ← hL, qpow_coverL hp0 hp1 hn] at h1
    have h2 : (n : ℝ) * (1 - p) ^ k ≤ 1 := by
      calc (n : ℝ) * (1 - p) ^ k ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hn0.le
        _ = 1 := by field_simp
    nlinarith only [h2, hk_lo, hGr, hL400]
  have hch1 : 1 ≤ ch := by
    have : (1 : ℝ) ≤ ch := by linarith only [hch_lo, hL400]
    exact_mod_cast this
  have hk1 : 1 ≤ k := hch1.trans hchk
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith only [hkL, hm_lo, hL0]
    exact_mod_cast this
  have hqk0 : 0 < (1 - p) ^ k := pow_pos hq0 _
  have hqk : (1 - p) ^ k ≤ 32 * G * L / (1 - p) / n := by
    rw [le_div_iff₀ hn0]; linarith only [hk_hi]
  -- the region
  have hBcast : ((M * kr : ℕ) : ℝ) + ks = ((M * kr + ks : ℕ) : ℝ) := by push_cast; ring
  have hN1 : ((n - M * kr - ks : ℕ) : ℝ) = n - ((M * kr + ks : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub htot]
  have hB0 : (0 : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδn : δ * n ≤ n / 40 := by
    have := mul_le_mul_of_nonneg_right hδ1 hn0.le
    linarith only [this]
  have hBn : ((M * kr + ks : ℕ) : ℝ) ≤ n / 40 := by
    have := le_mul_of_one_le_right hB0 (by linarith only [hL0] : (1 : ℝ) ≤ L + 1)
    linarith only [this, hB, hδn]
  have hBks : (ks : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left ks (M * kr)
  set N := n - M * kr - ks with hNdef
  have hNlo : 39 / 40 * (n : ℝ) ≤ N := by rw [hN1]; linarith only [hBn]
  have hNhi : (N : ℝ) ≤ n := by rw [hN1]; linarith only [hB0]
  have hN : 0 < N := by
    have : (0 : ℝ) < N := by linarith only [hNlo, hn0]
    exact_mod_cast this
  have hqks0 : 0 < (1 - p) ^ ks := pow_pos hq0 _
  have hμ_hi : (N : ℝ) * (1 - p) ^ ks ≤ 9 / 10 * L :=
    (mul_le_mul_of_nonneg_right hNhi hqks0.le).trans hUt_hi
  have hμ_lo : 39 / 40 * (9 / 10 * (1 - p) * L) ≤ (N : ℝ) * (1 - p) ^ ks := by
    have h1 : 39 / 40 * n * (1 - p) ^ ks ≤ (N : ℝ) * (1 - p) ^ ks :=
      mul_le_mul_of_nonneg_right (by linarith only [hNlo]) hqks0.le
    linarith only [h1, hUt_lo]
  have hqLpos : 0 < (1 - p) * L := by linarith only [hL1]
  have hμ0 : 0 < (N : ℝ) * (1 - p) ^ ks := by linarith only [hμ_lo, hqLpos]
  -- the reservoirs
  have hGpos : 0 < G := hG1
  have hG0 : (0 : ℝ) < G := by linarith only [hGr]
  have hqcl' : (n : ℝ) * (1 - p) ^ cl ≤ n / (16 * G ^ 2) := by
    have h1 : (n : ℝ) * (1 - p) ^ cl ≤ n * ((n : ℝ) ^ (2 / 5 * (1 - p)))⁻¹ :=
      mul_le_mul_of_nonneg_left hqcl hn0.le
    refine h1.trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hn0.le (by positivity) hE8
  have hNG := s044c_div_ge N G hGpos
  have hMUr : (MU : ℝ) ≤ Real.sqrt n + 2 + n / (8 * G ^ 2) := by
    have : 2 * ((n : ℝ) * (1 - p) ^ cl) ≤ n / (8 * G ^ 2) := by
      have e : (n : ℝ) / (8 * G ^ 2) = 2 * (n / (16 * G ^ 2)) := by field_simp; ring
      rw [e]; linarith only [hqcl']
    linarith only [this, hMU3]
  have hsum : (n / (4 * G) : ℕ) + G * MU + G * k ≤ N / G := by
    have h1 : (((n / (4 * G) : ℕ) + G * MU + G * k : ℕ) : ℝ) ≤
        n / (4 * G) + G * (Real.sqrt n + 2 + n / (8 * G ^ 2)) + G * L := by
      push_cast
      have h2 := s044c_div_le n (4 * G)
      push_cast at h2
      have h3 := mul_le_mul_of_nonneg_left hMUr hG0.le
      have h4 := mul_le_mul_of_nonneg_left hkL hG0.le
      linarith only [h2, h3, h4]
    have h5 : (n : ℝ) / (4 * G) + G * (Real.sqrt n + 2 + n / (8 * G ^ 2)) + G * L ≤
        (N : ℝ) / G - 1 := by
      have e1 : (n : ℝ) / (4 * G) = n / G / 4 := by field_simp
      have e2 : (G : ℝ) * (n / (8 * G ^ 2)) = n / G / 8 := by field_simp
      have e3 : (N : ℝ) / G ≥ 39 / 40 * (n / G) := by
        rw [ge_iff_le, ← mul_div_assoc, div_le_div_iff_of_pos_right hG0]; exact hNlo
      have e4 : (G : ℝ) * (Real.sqrt n + L + 3) ≤ n / G / 16 := by
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ hG0]
        nlinarith only [hE7, hG0, hsq0, hL0]
      have : (G : ℝ) * (Real.sqrt n + 2 + n / (8 * G ^ 2)) + G * L =
          G * (Real.sqrt n + L + 3) - G + n / G / 8 := by rw [mul_add, e2]; ring
      rw [e1]
      linarith only [this, e3, e4, hG0, hn0, div_pos hn0 hG0, hGr]
    have h6 : (((n / (4 * G) : ℕ) + G * MU + G * k : ℕ) : ℝ) < ((N / G : ℕ) : ℝ) + 1 := by
      linarith only [h1, h5, hNG]
    have : (n / (4 * G) : ℕ) + G * MU + G * k < N / G + 1 := by exact_mod_cast h6
    omega
  set B := N / G - G * MU - G * k with hBdef
  have hBB : B + G * MU + G * k ≤ N / G := by
    have h := hsum
    rw [hBdef]
    generalize N / G = X at h ⊢
    generalize n / (4 * G) = Y at h ⊢
    generalize G * MU = a at h ⊢
    generalize G * k = b at h ⊢
    omega
  have hBlo : n / (4 * G) ≤ B := by
    have h := hsum
    rw [hBdef]
    generalize N / G = X at h ⊢
    generalize n / (4 * G) = Y at h ⊢
    generalize G * MU = a at h ⊢
    generalize G * k = b at h ⊢
    omega
  have hkB : k ≤ B := by
    refine le_trans ?_ hBlo
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (k : ℝ) * (4 * G) ≤ n := by
      have h1 : (k : ℝ) * (4 * G) ≤ L * (4 * G) := mul_le_mul_of_nonneg_right hkL (by positivity)
      nlinarith only [h1, hE7, hGr, hsq0, hL0]
    exact_mod_cast this
  have hmin : min k (min m B) = k := min_eq_left (le_min hkm hkB)
  -- the hypotheses of `s044c_fixed`
  have hsz : 2 * (m : ℝ) ≤ ((N / G - G * k : ℕ) : ℝ) * (1 - p) ^ k := by
    have hle : G * k ≤ N / G := by omega
    have h1 : (n : ℝ) / (2 * G) ≤ ((N / G - G * k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
      push_cast
      have h4 := mul_le_mul_of_nonneg_left hkL hG0.le
      have e3 : (N : ℝ) / G ≥ 39 / 40 * (n / G) := by
        rw [ge_iff_le, ← mul_div_assoc, div_le_div_iff_of_pos_right hG0]; exact hNlo
      have e4 : (G : ℝ) * (L + 1) ≤ n / G / 16 := by
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ hG0]
        nlinarith only [hE7, hG0, hsq0, hL0]
      have e1 : (n : ℝ) / (2 * G) = n / G / 2 := by field_simp
      rw [e1]
      linarith only [e3, e4, h4, hNG, div_pos hn0 hG0, hGr]
    have h2 : (n : ℝ) / (2 * G) * (1 - p) ^ k ≤ ((N / G - G * k : ℕ) : ℝ) * (1 - p) ^ k :=
      mul_le_mul_of_nonneg_right h1 hqk0.le
    have h3 : 16 * L ≤ (n : ℝ) / (2 * G) * (1 - p) ^ k := by
      have e : (n : ℝ) / (2 * G) * (1 - p) ^ k = n * (1 - p) ^ k / (2 * G) := by ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith only [hk_lo]
    linarith only [h2, h3, hm_hi, hL400]
  have hMU0 : 0 < MU := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have : (0 : ℝ) < MU := by linarith only [h1, hMU1]
    exact_mod_cast this
  have h2 : 2 * ((N : ℝ) * (1 - p) ^ k) ≤ MU := by
    have h1 : 2 * ((N : ℝ) * (1 - p) ^ k) ≤ 2 * (n * (1 - p) ^ k) := by
      have := mul_le_mul_of_nonneg_right hNhi hqk0.le; linarith only [this]
    have h3 : 32 * (G : ℝ) * L / (1 - p) ≤ 32 * (G : ℝ) * (L + 1) / (1 - p) :=
      div_le_div_of_nonneg_right (by nlinarith only [hGr]) hq0.le
    have e : 64 * (G : ℝ) * (L + 1) / (1 - p) = 2 * (32 * G * (L + 1) / (1 - p)) := by ring
    linarith only [h1, hk_hi, h3, e, hE11, hMU1]
  have h2c : 2 * ((N : ℝ) * (1 - p) ^ cl) ≤ MU := by
    have := mul_le_mul_of_nonneg_right hNhi (pow_nonneg hq0.le cl)
    linarith only [this, hMU2]
  have hlo : (cl : ℝ) ≤ 19 / 20 * ((N : ℝ) * (1 - p) ^ ks) := by
    linarith only [hcl_hi, hμ_lo, hL1]
  have hhi : 21 / 20 * ((N : ℝ) * (1 - p) ^ ks) ≤ ch := by
    linarith only [hμ_hi, hch_lo, hL400]
  have hcl1 : 1 ≤ cl := by
    have : (1 : ℝ) ≤ cl := by linarith only [hcl_lo, hL1]
    exact_mod_cast this
  have hfix := s044c_fixed hp0 hp1 hx0 hx0r hx0t hcm hcs hccl F1 F2 F3 F4 F5 htr G2 G4 G5
    (by omega : M * kr ≤ n) hkr1 hks1 hcl1 hchk hk1 hkm hN hlo hhi hμ0 hsz hMU0 h2 h2c hBB
    hSgW hSgd hSgk
  refine hfix.trans (mul_le_mul_of_nonneg_left ?_ (pr_nonneg hp0.le hp1.le _))
  clear hfix
  -- the candidates (as in `s044b_final_fixed`)
  have hBk40 : ((M * kr + ks : ℕ) : ℝ) * ks ≤ n / 40 := by
    have h1 := mul_le_mul_of_nonneg_left hksL hB0
    linarith only [h1, hB, hδn]
  have hnone := s044b_pr_none_le (p := p) (n := n) hp0.le hp1.le kr M ks
    (ρ := 4 / 5 * (((1 - p) * Real.exp (1 - (1 - p))) ^ ks / (Real.exp 1 * √ks)))
    fun j hj => s044b_pr_succ_ge' hp0 hp1 hks1 htot hBk40 hUr_lo hUr_hi hj
  have hT3 : pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) ≤ ε / 16 := by
    refine hnone.trans (le_trans (Real.exp_le_exp.2 ?_) hA)
    clear hnone
    rw [neg_le_neg_iff]
    have hβ0 : 0 < (1 - p) * Real.exp (1 - (1 - p)) := mul_pos hq0 (Real.exp_pos _)
    have hβ1 : (1 - p) * Real.exp (1 - (1 - p)) ≤ 1 := by
      have h1 : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
      have h2 : Real.exp (1 - (1 - p)) = Real.exp p := by congr 1; ring
      calc (1 - p) * Real.exp (1 - (1 - p)) = (1 - p) * Real.exp p := by rw [h2]
        _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    generalize (1 - p) * Real.exp (1 - (1 - p)) = β at hβ0 hβ1 hβL hE4 ⊢
    have hβks : β * (n : ℝ) ^ (s044b_s p - 1) ≤ β ^ ks := by
      have h1 : β ^ (L + 1) = β * (n : ℝ) ^ (s044b_s p - 1) := by
        rw [Real.rpow_add hβ0, Real.rpow_one, hβL]; ring
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 hksL
    have hsq : √(ks : ℝ) ≤ L + 1 := by
      refine le_trans ?_ hksL
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith only [hksR], by nlinarith only [hksR]⟩
    have hsq0' : 0 < √(ks : ℝ) := Real.sqrt_pos.2 (by linarith only [hksR])
    have hns0' : 0 < (n : ℝ) ^ (s044b_s p - 1) := Real.rpow_pos_of_pos hn0 _
    have hL1pos : 0 < L + 1 := by linarith only [hL0]
    have he0 := Real.exp_pos 1
    have hρ : 4 / 5 * (β * (n : ℝ) ^ (s044b_s p - 1) / (Real.exp 1 * (L + 1))) ≤
        4 / 5 * (β ^ ks / (Real.exp 1 * √ks)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact div_le_div₀ (pow_nonneg hβ0.le _) hβks (mul_pos he0 hsq0')
        (mul_le_mul_of_nonneg_left hsq he0.le)
    have hXs : (n : ℝ) ^ (s044b_s p - 1) * (n : ℝ) ^ (1 - s044b_s p / 2) =
        (n : ℝ) ^ (s044b_s p / 2) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hX0 : 0 < (n : ℝ) ^ (1 - s044b_s p / 2) := Real.rpow_pos_of_pos hn0 _
    calc A ≤ 2 * β / (5 * Real.exp 1) * (n : ℝ) ^ (s044b_s p / 2) / (L + 1) := by
          rw [le_div_iff₀ hL1pos]; linarith only [hE4]
      _ = 4 / 5 * (β * (n : ℝ) ^ (s044b_s p - 1) / (Real.exp 1 * (L + 1))) *
            ((n : ℝ) ^ (1 - s044b_s p / 2) / 2) := by
          rw [← hXs]; field_simp; norm_num
      _ ≤ 4 / 5 * (β ^ ks / (Real.exp 1 * √ks)) * M :=
          mul_le_mul hρ hXM (by positivity) (by positivity)
  clear hnone
  -- the other terms
  have hGk : ((G * k : ℕ) : ℝ) ≤ G * L := by
    push_cast; exact mul_le_mul_of_nonneg_left hkL hG0.le
  have hMq : (M : ℝ) * (1 - p) ^ ks ≤ (L + 1) / (n : ℝ) ^ (s044b_s p / 2) ∧
      (M : ℝ) * (1 - p) ^ kr ≤ (L + 1) / (n : ℝ) ^ (s044b_s p / 2) := by
    have key : ∀ j : ℕ, (n : ℝ) * (1 - p) ^ j ≤ L + 1 →
        (M : ℝ) * (1 - p) ^ j ≤ (L + 1) / (n : ℝ) ^ (s044b_s p / 2) := by
      intro j hj
      rw [le_div_iff₀ hns0]
      have h1 : (M : ℝ) * (1 - p) ^ j * (n : ℝ) ^ (s044b_s p / 2) ≤
          (n : ℝ) ^ (1 - s044b_s p / 2) * (1 - p) ^ j * (n : ℝ) ^ (s044b_s p / 2) := by
        gcongr
      have h2 : (n : ℝ) ^ (1 - s044b_s p / 2) * (1 - p) ^ j * (n : ℝ) ^ (s044b_s p / 2) =
          n * (1 - p) ^ j := by
        calc _ = ((n : ℝ) ^ (1 - s044b_s p / 2) * (n : ℝ) ^ (s044b_s p / 2)) * (1 - p) ^ j := by
              ring
          _ = _ := by rw [hXdef]
      linarith only [h1, h2, hj]
    exact ⟨key ks (by linarith only [hUt_hi, hL0]), key kr (by linarith only [hUr_hi, hksL])⟩
  have hT12 : (M : ℝ) * (((G * k : ℕ) : ℝ) * (1 - p) ^ kr) +
      M * (((G * k : ℕ) : ℝ) * (1 - p) ^ ks) ≤ ε / 8 := by
    have e : (M : ℝ) * (((G * k : ℕ) : ℝ) * (1 - p) ^ kr) +
        M * (((G * k : ℕ) : ℝ) * (1 - p) ^ ks) =
        ((G * k : ℕ) : ℝ) * (M * (1 - p) ^ kr + M * (1 - p) ^ ks) := by ring
    rw [e]
    have h1 : ((G * k : ℕ) : ℝ) * (M * (1 - p) ^ kr + M * (1 - p) ^ ks) ≤
        (G * (L + 1)) * (2 * ((L + 1) / (n : ℝ) ^ (s044b_s p / 2))) :=
      mul_le_mul (by linarith only [hGk, hG0]) (by linarith only [hMq.1, hMq.2])
        (by positivity) (by positivity)
    have h2 : (G * (L + 1)) * (2 * ((L + 1) / (n : ℝ) ^ (s044b_s p / 2))) =
        2 * (G * (L + 1) ^ 2 / (n : ℝ) ^ (s044b_s p / 2)) := by ring
    have h3 : (G : ℝ) * (L + 1) ^ 2 / (n : ℝ) ^ (s044b_s p / 2) ≤ ε / 16 := by
      rw [div_le_iff₀ hns0]; exact hE9
    linarith only [h1, h2, h3]
  have hT4 : (((M * kr : ℕ) : ℝ) + ks) * (1 - p) ^ ks ≤ ε / 16 := by
    rw [hBcast]
    have h1 : ((M * kr + ks : ℕ) : ℝ) * (1 - p) ^ ks * n ≤
        ((M * kr + ks : ℕ) : ℝ) * (9 / 10 * L) := by
      calc ((M * kr + ks : ℕ) : ℝ) * (1 - p) ^ ks * n =
            ((M * kr + ks : ℕ) : ℝ) * (n * (1 - p) ^ ks) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hUt_hi hB0
    have h2 : ((M * kr + ks : ℕ) : ℝ) * (1 - p) ^ ks * n ≤ ε / 16 * n := by
      have := mul_le_mul_of_nonneg_right hδ2 hn0.le
      nlinarith only [h1, hB, this, hB0, hL0]
    exact le_of_mul_le_mul_right h2 hn0
  have hT5 : 400 / ((N : ℝ) * (1 - p) ^ ks) ≤ ε / 16 := by
    rw [div_le_iff₀ hμ0]
    have := mul_le_mul_of_nonneg_left hμ_lo hε.le
    linarith only [this, hL2]
  -- the back end
  have hmR : (0 : ℝ) < m := by linarith only [hm_lo, hL0]
  have hT6 : (G : ℝ) ^ 2 * (2 / m) ≤ ε / 16 := by
    have : (G : ℝ) ^ 2 * (2 / m) = 2 * G ^ 2 / m := by ring
    rw [this, div_le_iff₀ hmR]
    have := mul_le_mul_of_nonneg_left hm_lo hε.le
    nlinarith only [this, hL3]
  have hqkn : (n : ℝ) * (1 - p) ^ k ≤ 32 * G * L / (1 - p) := hk_hi
  have hC2 : (2048 : ℝ) * G ^ 4 / (1 - p) ^ 2 * (L + 1) ^ 2 ≤ ε / 16 * n := hE5
  have hq2 : (1 - p) ^ 2 ≤ 1 - p := by nlinarith only [hq0, hq1]
  have hq2pos : 0 < (1 - p) ^ 2 := by positivity
  obtain ⟨hP1, hP2, hP3, hP4⟩ := s044c_aux_poly hGr hL0.le hq0 hq1.le
  have hT7 : (G : ℝ) * (((G * k : ℕ) : ℝ) * (1 - p) ^ k) ≤ ε / 16 := by
    have h1 : (G : ℝ) * (((G * k : ℕ) : ℝ) * (1 - p) ^ k) * n ≤
        G * (G * L) * (32 * G * L / (1 - p)) := by
      have := mul_le_mul hGk hqkn (by positivity) (by positivity)
      nlinarith only [this, hG0]
    have h2 : (G : ℝ) * (G * L) * (32 * G * L / (1 - p)) ≤
        2048 * G ^ 4 / (1 - p) ^ 2 * (L + 1) ^ 2 := by
      rw [show (G : ℝ) * (G * L) * (32 * G * L / (1 - p)) = 32 * G ^ 3 * L ^ 2 / (1 - p) by ring]
      exact hP2
    exact le_of_mul_le_mul_right (by linarith only [h1, h2, hC2]) hn0
  have hT8 : (G : ℝ) ^ 2 * (N * ((1 - p) ^ k * (1 - p) ^ k)) ≤ ε / 16 := by
    have h1 : (G : ℝ) ^ 2 * (N * ((1 - p) ^ k * (1 - p) ^ k)) * n ≤
        G ^ 2 * ((n * (1 - p) ^ k) * (n * (1 - p) ^ k)) := by
      have h4 : (G : ℝ) ^ 2 * (N * ((1 - p) ^ k * (1 - p) ^ k)) * n ≤
          G ^ 2 * (n * ((1 - p) ^ k * (1 - p) ^ k)) * n := by gcongr
      linarith only [h4, show (G : ℝ) ^ 2 * (n * ((1 - p) ^ k * (1 - p) ^ k)) * n =
        G ^ 2 * ((n * (1 - p) ^ k) * (n * (1 - p) ^ k)) by ring]
    have h2 : (G : ℝ) ^ 2 * ((n * (1 - p) ^ k) * (n * (1 - p) ^ k)) ≤
        G ^ 2 * ((32 * G * L / (1 - p)) * (32 * G * L / (1 - p))) := by
      gcongr
    have h3 : (G : ℝ) ^ 2 * ((32 * G * L / (1 - p)) * (32 * G * L / (1 - p))) ≤
        2048 * G ^ 4 / (1 - p) ^ 2 * (L + 1) ^ 2 := by
      rw [show (G : ℝ) ^ 2 * ((32 * G * L / (1 - p)) * (32 * G * L / (1 - p))) =
        1024 * G ^ 4 / (1 - p) ^ 2 * L ^ 2 by field_simp; ring]
      exact hP3
    exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3, hC2]) hn0
  have hT9 : (G : ℝ) ^ 2 * (N * (1 - p) ^ m) ≤ ε / 16 := by
    have h1 : (N : ℝ) * (1 - p) ^ m ≤ 1 / n := by
      calc (N : ℝ) * (1 - p) ^ m ≤ n * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul hNhi hqm (pow_nonneg hq0.le _) hn0.le
        _ = 1 / n := by field_simp
    have h2 : (G : ℝ) ^ 2 * (1 / n) ≤ ε / 16 := by
      rw [mul_one_div, div_le_iff₀ hn0]
      linarith only [hP1, hC2]
    calc (G : ℝ) ^ 2 * (N * (1 - p) ^ m) ≤ G ^ 2 * (1 / n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ε / 16 := h2
  have hMUsq : (n : ℝ) ≤ (MU : ℝ) ^ 2 := by nlinarith only [hMU1, hsq0, hsqn]
  have hT10 : (G : ℝ) ^ 2 * (4 * (N * (1 - p) ^ k) / (MU : ℝ) ^ 2) ≤ ε / 16 := by
    have hMU0' : (0 : ℝ) < (MU : ℝ) ^ 2 := by linarith only [hMUsq, hn0]
    have h1 : 4 * ((N : ℝ) * (1 - p) ^ k) / (MU : ℝ) ^ 2 ≤ 4 * (32 * G * L / (1 - p)) / n := by
      have h3 : 4 * ((N : ℝ) * (1 - p) ^ k) ≤ 4 * (32 * G * L / (1 - p)) := by
        have := mul_le_mul_of_nonneg_right hNhi hqk0.le; linarith only [this, hqkn]
      exact div_le_div₀ (by positivity) h3 hn0 hMUsq
    have h2 : (G : ℝ) ^ 2 * (4 * (32 * G * L / (1 - p)) / n) ≤ ε / 16 := by
      rw [show (G : ℝ) ^ 2 * (4 * (32 * G * L / (1 - p)) / n) =
        128 * G ^ 3 * L / (1 - p) / n by ring, div_le_iff₀ hn0]
      linarith only [hP4, hC2]
    calc (G : ℝ) ^ 2 * (4 * (N * (1 - p) ^ k) / (MU : ℝ) ^ 2)
        ≤ G ^ 2 * (4 * (32 * G * L / (1 - p)) / n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ε / 16 := h2
  have hT11 : (G : ℝ) * (N * (1 - p) ^ B) ≤ ε / 16 := by
    have h1 : (1 - p) ^ B ≤ (1 - p) ^ (n / (4 * G)) := pow_le_pow_of_le_one hq0.le hq1.le hBlo
    have h2 : (N : ℝ) * (1 - p) ^ B ≤ ε / (16 * G) :=
      (mul_le_mul hNhi h1 (pow_nonneg hq0.le _) hn0.le).trans hnq
    calc (G : ℝ) * (N * (1 - p) ^ B) ≤ G * (ε / (16 * G)) := mul_le_mul_of_nonneg_left h2 hG0.le
      _ = ε / 16 := by field_simp
  have hncl : (n : ℝ) ^ (2 / 5 * (1 - p)) * (1 - p) ^ cl ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hqcl hna0.le
    rwa [mul_inv_cancel₀ hna0.ne'] at this
  have hC1 : 64 * (G : ℝ) ^ 2 / (1 - p) * (L + 1) * (1 - p) ^ cl ≤ ε / 16 := by
    have := mul_le_mul_of_nonneg_right hE3 (pow_nonneg hq0.le cl)
    have h2 : ε / 16 * (n : ℝ) ^ (2 / 5 * (1 - p)) * (1 - p) ^ cl ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_left hncl (by positivity : (0 : ℝ) ≤ ε / 16)
      linarith only [this]
    linarith only [this, h2]
  have hGq : (G : ℝ) ≤ 64 * G ^ 2 / (1 - p) := by
    rw [le_div_iff₀ hq0]; nlinarith only [hGr, hq0, hq1]
  have hT12' : ((G * k : ℕ) : ℝ) * (1 - p) ^ cl ≤ ε / 16 := by
    have h1 : ((G * k : ℕ) : ℝ) ≤ 64 * G ^ 2 / (1 - p) * (L + 1) := by
      have := mul_le_mul hGq (by linarith only : L ≤ L + 1) hL0.le (by positivity)
      linarith only [this, hGk]
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le cl)
    linarith only [this, hC1]
  have hT13 : (G : ℝ) * (N * ((1 - p) ^ cl * (1 - p) ^ k)) ≤ ε / 16 := by
    have h1 : (N : ℝ) * (1 - p) ^ k ≤ 32 * G * (L + 1) / (1 - p) := by
      have := mul_le_mul_of_nonneg_right hNhi hqk0.le
      have h3 : 32 * (G : ℝ) * L / (1 - p) ≤ 32 * G * (L + 1) / (1 - p) :=
        div_le_div_of_nonneg_right (by nlinarith only [hGr]) hq0.le
      linarith only [this, hqkn, h3]
    have h2 : (G : ℝ) * (N * ((1 - p) ^ cl * (1 - p) ^ k)) ≤
        G * (32 * G * (L + 1) / (1 - p)) * (1 - p) ^ cl := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le cl))
        hG0.le
      linarith only [this]
    have h3 : (G : ℝ) * (32 * G * (L + 1) / (1 - p)) ≤ 64 * G ^ 2 / (1 - p) * (L + 1) := by
      rw [show (G : ℝ) * (32 * G * (L + 1) / (1 - p)) = 32 * G ^ 2 / (1 - p) * (L + 1) by ring]
      have : 32 * (G : ℝ) ^ 2 / (1 - p) ≤ 64 * G ^ 2 / (1 - p) :=
        div_le_div_of_nonneg_right (by nlinarith only [hGr]) hq0.le
      nlinarith only [this, hL0]
    have := mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0.le cl)
    linarith only [h2, this, hC1]
  have hT14 : (G : ℝ) * (4 * (N * (1 - p) ^ cl) / (MU : ℝ) ^ 2) ≤ ε / 16 := by
    have hMUp : (0 : ℝ) < MU := by exact_mod_cast hMU0
    have h1 : 4 * ((N : ℝ) * (1 - p) ^ cl) ≤ 2 * MU := by
      have := mul_le_mul_of_nonneg_right hNhi (pow_nonneg hq0.le cl)
      linarith only [this, hMU2]
    have h2 : 4 * ((N : ℝ) * (1 - p) ^ cl) / (MU : ℝ) ^ 2 ≤ 2 / Real.sqrt n := by
      have hsqp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
      rw [div_le_div_iff₀ (by positivity) hsqp]
      nlinarith only [h1, hMU1, hsqp, hMUp]
    have hsqp : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have h3 : (G : ℝ) * (2 / Real.sqrt n) ≤ ε / 16 := by
      rw [show (G : ℝ) * (2 / Real.sqrt n) = 2 * G / Real.sqrt n by ring, div_le_iff₀ hsqp]
      linarith only [hE12]
    exact (mul_le_mul_of_nonneg_left h2 hG0.le).trans h3
  have hT15 : (((M * kr + ks : ℕ) : ℝ)) * (G * (1 - p) ^ k) ≤ ε / 16 := by
    have h1 : ((M * kr + ks : ℕ) : ℝ) * (G * (1 - p) ^ k) * n ≤
        ((M * kr + ks : ℕ) : ℝ) * (G * (32 * G * L / (1 - p))) := by
      have := mul_le_mul_of_nonneg_left hqkn (mul_nonneg hB0 hG0.le)
      nlinarith only [this]
    have h2 : ((M * kr + ks : ℕ) : ℝ) * (G * (32 * G * L / (1 - p))) ≤
        δ * n * (32 * G ^ 2 / (1 - p)) := by
      rw [show ((M * kr + ks : ℕ) : ℝ) * (G * (32 * G * L / (1 - p))) =
        ((M * kr + ks : ℕ) : ℝ) * L * (32 * G ^ 2 / (1 - p)) by ring]
      have h3 : ((M * kr + ks : ℕ) : ℝ) * L ≤ δ * n := by nlinarith only [hB, hB0]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h3 : δ * n * (32 * G ^ 2 / (1 - p)) ≤ ε / 16 * n := by
      rw [show δ * n * (32 * G ^ 2 / (1 - p)) = δ * (32 * G ^ 2) / (1 - p) * n by ring]
      refine mul_le_mul_of_nonneg_right ?_ hn0.le
      rw [div_le_iff₀ hq0]; exact hδ3
    exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3]) hn0
  have hT16 : (((kr + ks : ℕ) : ℝ)) * (1 - p) ^ cl ≤ ε / 16 := by
    have h1 : ((kr + ks : ℕ) : ℝ) ≤ 64 * G ^ 2 / (1 - p) * (L + 1) := by
      push_cast
      have h2 : (2 : ℝ) ≤ 64 * G ^ 2 / (1 - p) := by
        rw [le_div_iff₀ hq0]; nlinarith only [hGr, hq0, hq1]
      nlinarith only [h2, hkrL, hksL, hL0]
    have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0.le cl)
    linarith only [this, hC1]
  simp only [s044c_eps]
  rw [hmin]
  linarith only [hT12, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11, hT12', hT13, hT14, hT15,
    hT16]

end Modal.S044C
