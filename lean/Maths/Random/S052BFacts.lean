import Maths.Statements.S045
import Maths.Random.S052BReal

/-!
# S52(a) at general `p`: the second-moment ratio for given sizes

The analysis of `Maths/Statements/S045.lean` (Part II, `Facts … bound_le`, there for `p = 1/2`)
for every `0 < q < 1`: the base `2` becomes `Z = 1/q`, and the constant `3` of
`n 2^{-k} ≤ 3 L` becomes a constant `M ≥ 1`. `S052BFacts q M n k c j ℓ₁ ℓ₂ ℓ₃ L` collects what
is used of the sizes; `S052BFacts.bound_le` is the bound

`EW2 / (E W)² - 1 ≤ g/(1-h) - 1 + (1 + (L+2) 2e γ)/E W + (L+2) e^{M L} β^{ℓ₃}/(E W)²`

with the functions `g, h, γ, β` of `Maths/Random/S052BReal.lean`. This is the book's Lemmas 47
to 49 and the proof of Theorem 45 "with constants that depend on `q`" (statement 052, proof of
(a)); the organisation is that of S045 (see its module docstring), not the book's.
-/

namespace Modal.S052B

open Modal.Random Modal.S045 Finset Real

/-- The facts about the sizes and parameters that the analysis uses (`q = 1 - p`, `Z = 1/q`,
`n = Z^L`). -/
structure S052BFacts (q M : ℝ) (n k c j l1 l2 l3 : ℕ) (L : ℝ) : Prop where
  hq0 : 0 < q
  hq1 : q < 1
  hM : 1 ≤ M
  hL : 16 ≤ L
  hn : (n : ℝ) = q⁻¹ ^ L
  hk : 1 ≤ k
  hkc : k ≤ c
  hkj : k ≤ j
  ht : ((k + c + j : ℕ) : ℝ) ≤ 3 * L + 3
  hnt : 2 * (k + c + j) ≤ n
  ak : q ^ k ≤ M * L / n
  ac : q ^ c ≤ M * L / n
  aj : q ^ j ≤ M * L / n
  c2 : q⁻¹ ^ c ≤ M * n / L
  l12 : l1 ≤ l2
  l1le : (l1 : ℝ) ≤ L / 3
  l1ge : L / 3 - 1 ≤ l1
  l2le : (l2 : ℝ) ≤ L / 2
  l2ge : L / 2 - 1 ≤ l2
  l3le : (l3 : ℝ) ≤ L / 4
  l3ge : L / 4 - 1 ≤ l3
  l1c : q⁻¹ ^ (2 * l1) ≤ M * n / L
  eps : 8 * M * L ≤ n
  hkL : (k : ℝ) ≤ L
  k2 : q⁻¹ ^ k ≤ M * n / L
  hc1 : (c : ℝ) ≤ L + 1
  big : 2 * (3 * L + 3) ^ 2 ≤ n
  hsmall : s052bH q⁻¹ M L ≤ 1 / 2
  kge : L / 2 ≤ k

lemma s052b_rpow_nat_le {Z : ℝ} (hZ : 1 ≤ Z) {m : ℕ} {x : ℝ} (h : (m : ℝ) ≤ x) :
    Z ^ m ≤ Z ^ x := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hZ h

lemma s052b_inv_pow_le {Z : ℝ} (hZ : 1 ≤ Z) {m : ℕ} {x : ℝ} (h : x ≤ m) :
    (Z ^ m)⁻¹ ≤ Z ^ (-x) := by
  have hZ0 : 0 < Z := by linarith
  rw [Real.rpow_neg hZ0.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hZ0 _) ?_
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hZ h

/-- The expected number of good triples. -/
noncomputable def s052bEW (q : ℝ) (n k c j : ℕ) : ℝ :=
  (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * piG q n k c j

section facts

variable {q M : ℝ} {n k c j l1 l2 l3 : ℕ} {L : ℝ} (F : S052BFacts q M n k c j l1 l2 l3 L)
include F

lemma S052BFacts.Z1 : 1 < q⁻¹ := (one_lt_inv₀ F.hq0).2 F.hq1

lemma S052BFacts.Z0 : 0 < q⁻¹ := inv_pos.2 F.hq0

lemma S052BFacts.M0 : 0 < M := by linarith [F.hM]

lemma S052BFacts.npos : (0 : ℝ) < n := by rw [F.hn]; exact Real.rpow_pos_of_pos F.Z0 _

lemma S052BFacts.L1 : 1 ≤ L := by linarith [F.hL]

lemma S052BFacts.eps0 : M * L / n ≤ 1 / 8 := by
  have := F.npos; rw [div_le_iff₀ this]; linarith [F.eps]

lemma S052BFacts.div_n (x : ℝ) : q⁻¹ ^ x / n = q⁻¹ ^ (x - L) := by
  rw [F.hn, Real.rpow_sub F.Z0]

lemma S052BFacts.inv_n : 1 / (n : ℝ) = q⁻¹ ^ (-L) := by
  rw [F.hn, Real.rpow_neg F.Z0.le, one_div]

lemma S052BFacts.min_eq : min k (min c j) = k := by
  have := F.hkc; have := F.hkj; omega

lemma S052BFacts.one_sub_ge : (1 - M * L / n ≤ 1 - q ^ k) ∧
    (1 - M * L / n ≤ 1 - q ^ c) ∧ (1 - M * L / n ≤ 1 - q ^ j) ∧
    0 ≤ 1 - M * L / n := by
  have := F.ak; have := F.ac; have := F.aj; have := F.eps0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma S052BFacts.e0_ge : (1 - M * L / n) ^ 4 ≤ e0 q k c j := by
  obtain ⟨h1, h2, h3, h0⟩ := F.one_sub_ge
  unfold e0
  have e : (1 - M * L / n) ^ 4 = (1 - M * L / n) * (1 - M * L / n) ^ 2 * (1 - M * L / n) := by
    ring
  rw [e]
  exact mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ h0 h2 2) (by positivity) (h0.trans h1)) h3
    h0 (mul_nonneg (h0.trans h1) (sq_nonneg _))

lemma S052BFacts.e0_half : 1 / 2 ≤ e0 q k c j := by
  have h0 := F.eps0
  have h1 := Modal.S045.one_sub_pow_ge (x := M * L / n) (by linarith) 4
  have := F.e0_ge
  push_cast at h1
  linarith

lemma S052BFacts.e0_pos : 0 < e0 q k c j := by linarith [F.e0_half]

lemma S052BFacts.e0_le : e0 q k c j ≤ 1 := e0_le_one F.hq0.le F.hq1.le k c j

/-- `e₀^{2t} ι² ≥ 1 - h(L)`. -/
lemma S052BFacts.e0_iota_ge : 1 - s052bH q⁻¹ M L ≤
    e0 q k c j ^ (2 * (k + c + j)) * iota q k c j ^ 2 := by
  have h0 := F.eps0
  have hM0 := F.M0
  have hε : 0 ≤ M * L / n := by have := F.npos; have := F.L1; positivity
  set ε := M * L / n with hεdef
  have hb : 0 ≤ 1 - ε := by linarith
  have hb1 : 1 - ε ≤ 1 := by linarith
  have hι : (1 - ε) ^ (2 * k + c + 3 * j) ≤ iota q k c j := by
    obtain ⟨h1, h2, h3, -⟩ := F.one_sub_ge
    unfold iota
    have e : (1 - ε) ^ (2 * k + c + 3 * j) =
        (1 - ε) ^ k * (1 - ε) ^ k * (1 - ε) ^ c * ((1 - ε) * (1 - ε) * (1 - ε)) ^ j := by
      rw [show 2 * k + c + 3 * j = k + k + c + 3 * j by ring, pow_add, pow_add, pow_add,
        show (1 - ε) * (1 - ε) * (1 - ε) = (1 - ε) ^ 3 by ring, ← pow_mul]
    rw [e]
    have g2 := pow_le_pow_left₀ hb h2 k
    have g2' := pow_le_pow_left₀ hb h2 c
    have g3 := pow_le_pow_left₀ hb h3 k
    have n1 := hb.trans h1
    have n2 := hb.trans h2
    have n3 := hb.trans h3
    have p3 : (1 - ε) * (1 - ε) * (1 - ε) ≤
        (1 - q ^ k) * (1 - q ^ c) * (1 - q ^ j) :=
      mul_le_mul (mul_le_mul h1 h2 hb n1) h3 hb (mul_nonneg n1 n2)
    have g4 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb hb) hb) p3 j
    exact mul_le_mul (mul_le_mul (mul_le_mul g2 g3 (pow_nonneg hb _) (pow_nonneg n2 _)) g2'
      (pow_nonneg hb _) (mul_nonneg (pow_nonneg n2 _) (pow_nonneg n3 _))) g4
      (pow_nonneg (mul_nonneg (mul_nonneg hb hb) hb) _)
      (mul_nonneg (mul_nonneg (pow_nonneg n2 _) (pow_nonneg n3 _)) (pow_nonneg n2 _))
  have h1 : (1 - ε) ^ (14 * (k + c + j)) ≤
      e0 q k c j ^ (2 * (k + c + j)) * iota q k c j ^ 2 := by
    have hE := F.e0_ge
    have hE0 : 0 ≤ (1 - ε) ^ 4 := pow_nonneg hb 4
    calc (1 - ε) ^ (14 * (k + c + j))
        ≤ (1 - ε) ^ (4 * (2 * (k + c + j)) + 2 * (2 * k + c + 3 * j)) :=
          pow_le_pow_of_le_one hb hb1 (by omega)
      _ = ((1 - ε) ^ 4) ^ (2 * (k + c + j)) * ((1 - ε) ^ (2 * k + c + 3 * j)) ^ 2 := by
          rw [pow_add, pow_mul (1 - ε) 4, pow_mul' (1 - ε) 2]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hE0 hE _) (pow_le_pow_left₀ (pow_nonneg hb _) hι 2)
          (sq_nonneg _) (pow_nonneg (hE0.trans hE) _)
  have h2 := Modal.S045.one_sub_pow_ge (x := ε) (by linarith) (14 * (k + c + j))
  have h3 : ((14 * (k + c + j) : ℕ) : ℝ) * ε ≤ s052bH q⁻¹ M L := by
    unfold s052bH
    have hεe : ε = M * L * q⁻¹ ^ (-L) := by
      rw [hεdef, ← F.inv_n]; ring
    rw [← hεe]
    have := F.ht
    push_cast at this ⊢
    nlinarith
  linarith

lemma S052BFacts.nt_ge : (n : ℝ) / 2 ≤ ((n - (k + c + j) : ℕ) : ℝ) := by
  have := F.hnt
  have h : (n : ℝ) ≤ 2 * ((n - (k + c + j) : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - (k + c + j)) := by omega
    exact_mod_cast this
  linarith

lemma S052BFacts.t_sq : ((k + c + j : ℕ) : ℝ) ^ 2 ≤ (3 * L + 3) ^ 2 :=
  pow_le_pow_left₀ (by positivity) F.ht 2

/-- `t² A/(n-t) ≤ 2 (3L+3)² A / n`. -/
lemma S052BFacts.t_sq_div {A : ℝ} (hA : 0 ≤ A) :
    ((k + c + j : ℕ) : ℝ) ^ 2 * A / ((n - (k + c + j) : ℕ) : ℝ) ≤ 2 * (3 * L + 3) ^ 2 * A / n := by
  have hn := F.npos
  have h1 := F.nt_ge
  have h2 : 0 < ((n - (k + c + j) : ℕ) : ℝ) := by linarith
  rw [div_le_div_iff₀ h2 hn]
  have := F.t_sq
  have h3 : 0 ≤ ((k + c + j : ℕ) : ℝ) ^ 2 * A := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this hA]

/-- `(1 + 16 q^k / e₀²)^n ≤ e^{64 M L}` (the `D_b` factor). -/
lemma S052BFacts.Gb : (1 + 16 * q ^ min k (min c j) / e0 q k c j ^ 2) ^ n ≤
    Real.exp (64 * M * L) := by
  rw [F.min_eq]
  have he := F.e0_half
  have hn := F.npos
  have hq0 := F.hq0
  have hM0 := F.M0
  have hL := F.L1
  have hx : 0 ≤ 16 * q ^ k / e0 q k c j ^ 2 := by positivity
  refine (Modal.S045.one_add_pow_le_exp hx n).trans (Real.exp_le_exp.2 ?_)
  have h1 : 16 * q ^ k / e0 q k c j ^ 2 ≤ 16 * (M * L / n) * 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := F.ak
    have h4 : 1 ≤ 4 * e0 q k c j ^ 2 := by nlinarith
    have h5 : 0 ≤ 16 * (M * L / n) := by positivity
    nlinarith
  calc (n : ℝ) * (16 * q ^ k / e0 q k c j ^ 2) ≤ n * (16 * (M * L / n) * 4) :=
        mul_le_mul_of_nonneg_left h1 hn.le
    _ = 64 * M * L := by field_simp; ring

/-- The term `A`. -/
lemma S052BFacts.SA :
    (1 + 16 * q ^ (2 * min k (min c j)) * q⁻¹ ^ l3 / e0 q k c j ^ 2) ^ n *
        E3 n k c j (q⁻¹ ^ l1) (q⁻¹ ^ l1) (q⁻¹ ^ l2) 1 ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        (Real.exp (64 * M ^ 2 * L ^ 2 * q⁻¹ ^ (-(3 / 4 * L))) *
          Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 2 * L)))) := by
  rw [F.min_eq]
  have he := F.e0_half
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hZ1 := F.Z1.le
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hl12 : q⁻¹ ^ l1 ≤ q⁻¹ ^ l2 := pow_le_pow_right₀ hZ1 F.l12
  have hE := E3_le ht (a := q⁻¹ ^ l1) (b := q⁻¹ ^ l1) (d := q⁻¹ ^ l2) (y := 1) (M := q⁻¹ ^ l2)
    (by positivity) (by positivity) (by positivity) zero_le_one hl12 hl12 le_rfl
    (one_le_pow₀ hZ1)
  have hx : 0 ≤ 16 * q ^ (2 * k) * q⁻¹ ^ l3 / e0 q k c j ^ 2 := by positivity
  have hΓ : (1 + 16 * q ^ (2 * k) * q⁻¹ ^ l3 / e0 q k c j ^ 2) ^ n ≤
      Real.exp (64 * M ^ 2 * L ^ 2 * q⁻¹ ^ (-(3 / 4 * L))) := by
    refine (Modal.S045.one_add_pow_le_exp hx n).trans (Real.exp_le_exp.2 ?_)
    have h3 : q⁻¹ ^ l3 ≤ q⁻¹ ^ (L / 4) := s052b_rpow_nat_le hZ1 F.l3le
    have hk2 : q ^ (2 * k) ≤ (M * L / n) ^ 2 := by
      rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) F.ak 2
    have h4 : 1 ≤ 4 * e0 q k c j ^ 2 := by nlinarith
    have h1 : 16 * q ^ (2 * k) * q⁻¹ ^ l3 / e0 q k c j ^ 2 ≤
        16 * (M * L / n) ^ 2 * q⁻¹ ^ (L / 4) * 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 16 * q ^ (2 * k) * q⁻¹ ^ l3 ≤ 16 * (M * L / n) ^ 2 * q⁻¹ ^ (L / 4) := by
        gcongr
      have h5 : 0 ≤ 16 * (M * L / n) ^ 2 * q⁻¹ ^ (L / 4) := by positivity
      nlinarith
    calc (n : ℝ) * (16 * q ^ (2 * k) * q⁻¹ ^ l3 / e0 q k c j ^ 2)
        ≤ n * (16 * (M * L / n) ^ 2 * q⁻¹ ^ (L / 4) * 4) := mul_le_mul_of_nonneg_left h1 hn.le
      _ = 64 * M ^ 2 * L ^ 2 * (q⁻¹ ^ (L / 4) / n) := by field_simp; ring
      _ = _ := by rw [F.div_n]; congr 2; ring
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * q⁻¹ ^ l2 / ((n - (k + c + j) : ℕ) : ℝ)) ≤
      Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 2 * L))) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have h2 : q⁻¹ ^ l2 ≤ q⁻¹ ^ (L / 2) := s052b_rpow_nat_le hZ1 F.l2le
    calc 2 * (3 * L + 3) ^ 2 * q⁻¹ ^ l2 / n ≤ 2 * (3 * L + 3) ^ 2 * (q⁻¹ ^ (L / 2) / n) :=
        by
          rw [mul_div_assoc]; gcongr
      _ = _ := by rw [F.div_n]; congr 2; ring
  have hCN : (0 : ℝ) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j := by positivity
  calc _ ≤ Real.exp (64 * M ^ 2 * L ^ 2 * q⁻¹ ^ (-(3 / 4 * L))) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * q⁻¹ ^ l2 / ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul hΓ hE (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ Real.exp (64 * M ^ 2 * L ^ 2 * q⁻¹ ^ (-(3 / 4 * L))) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 2 * L)))) := by gcongr
    _ = _ := by ring

/-- The term `B`. -/
lemma S052BFacts.SB :
    ((q⁻¹ ^ l3) ^ l3)⁻¹ *
        (1 + 16 * q ^ min k (min c j) / e0 q k c j ^ 2) ^ n *
        E3 n k c j (q⁻¹ ^ l1 * q⁻¹ ^ l3) (q⁻¹ ^ l1 * q⁻¹ ^ l3) (q⁻¹ ^ l2 * q⁻¹ ^ l3)
          (q⁻¹ ^ l3) ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        (q⁻¹ ^ (-(L / 4 - 1) ^ 2) * Real.exp (64 * M * L) *
          Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 4 * L)))) := by
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hZ0 := F.Z0
  have hZ1 := F.Z1.le
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hl12 : q⁻¹ ^ l1 ≤ q⁻¹ ^ l2 := pow_le_pow_right₀ hZ1 F.l12
  have h2l2 : (1 : ℝ) ≤ q⁻¹ ^ l2 := one_le_pow₀ hZ1
  have h3 : (0 : ℝ) < q⁻¹ ^ l3 := by positivity
  have hE := E3_le ht (a := q⁻¹ ^ l1 * q⁻¹ ^ l3) (b := q⁻¹ ^ l1 * q⁻¹ ^ l3)
    (d := q⁻¹ ^ l2 * q⁻¹ ^ l3)
    (y := q⁻¹ ^ l3) (M := q⁻¹ ^ l2 * q⁻¹ ^ l3) (by positivity) (by positivity) (by positivity)
    (by positivity) (by gcongr) (by gcongr) le_rfl (le_mul_of_one_le_left h3.le h2l2)
  have hpow : (q⁻¹ ^ l3) ^ l3 = q⁻¹ ^ (l3 * l3) := by rw [← pow_mul]
  have hinv : ((q⁻¹ ^ l3) ^ l3)⁻¹ ≤ q⁻¹ ^ (-(L / 4 - 1) ^ 2) := by
    rw [hpow]
    refine s052b_inv_pow_le hZ1 ?_
    have := F.l3ge
    push_cast
    have h0 : 0 ≤ L / 4 - 1 := by linarith [F.hL]
    nlinarith
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (q⁻¹ ^ l2 * q⁻¹ ^ l3) /
      ((n - (k + c + j) : ℕ) : ℝ)) ≤ Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 4 * L))) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have h2 : q⁻¹ ^ l2 * q⁻¹ ^ l3 ≤ q⁻¹ ^ (L / 2) * q⁻¹ ^ (L / 4) :=
      mul_le_mul (s052b_rpow_nat_le hZ1 F.l2le) (s052b_rpow_nat_le hZ1 F.l3le) (by positivity)
        (by positivity)
    calc 2 * (3 * L + 3) ^ 2 * (q⁻¹ ^ l2 * q⁻¹ ^ l3) / n ≤
          2 * (3 * L + 3) ^ 2 * (q⁻¹ ^ (L / 2) * q⁻¹ ^ (L / 4) / n) := by
          rw [mul_div_assoc]; gcongr
      _ = _ := by
          rw [← Real.rpow_add hZ0, F.div_n]; congr 2; ring
  have hCN : (0 : ℝ) ≤ n.choose k * (n - k).choose c * (n - k - c).choose j := by positivity
  calc _ ≤ q⁻¹ ^ (-(L / 4 - 1) ^ 2) * Real.exp (64 * M * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (q⁻¹ ^ l2 * q⁻¹ ^ l3) /
            ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul hinv F.Gb (by positivity) (by positivity)) hE
          (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ q⁻¹ ^ (-(L / 4 - 1) ^ 2) * Real.exp (64 * M * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (2 * (3 * L + 3) ^ 2 * q⁻¹ ^ (-(1 / 4 * L)))) := by gcongr
    _ = _ := by ring

/-- The term `C`. -/
lemma S052BFacts.SC :
    ((q⁻¹ ^ l1) ^ l2)⁻¹ *
        (1 + 16 * q ^ min k (min c j) / e0 q k c j ^ 2) ^ n *
        E3 n k c j (q⁻¹ ^ l1) (q⁻¹ ^ l1 * q⁻¹ ^ l1) (q⁻¹ ^ c) 1 ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        (q⁻¹ ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (136 * M * L)) := by
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hZ1 := F.Z1.le
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  have hM1 : (1 : ℝ) ≤ M * n / L := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := F.eps
    have h2 : (n : ℝ) ≤ M * n := le_mul_of_one_le_left hn.le F.hM
    have h3 : L ≤ 8 * M * L := by nlinarith [F.hM]
    linarith
  have h11 : q⁻¹ ^ l1 * q⁻¹ ^ l1 ≤ M * n / L := by rw [← pow_add, ← two_mul]; exact F.l1c
  have h1 : q⁻¹ ^ l1 ≤ M * n / L :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hZ1)) h11
  have hE := E3_le ht (a := q⁻¹ ^ l1) (b := q⁻¹ ^ l1 * q⁻¹ ^ l1) (d := q⁻¹ ^ c) (y := 1)
    (M := M * n / L) (by positivity) (by positivity) (by positivity) zero_le_one h1 h11 F.c2 hM1
  have hpow : (q⁻¹ ^ l1) ^ l2 = q⁻¹ ^ (l1 * l2) := by rw [← pow_mul]
  have hinv : ((q⁻¹ ^ l1) ^ l2)⁻¹ ≤ q⁻¹ ^ (-((L / 3 - 1) * (L / 2 - 1))) := by
    rw [hpow]
    refine s052b_inv_pow_le hZ1 ?_
    have := F.l1ge; have := F.l2ge
    push_cast
    have h0 : 0 ≤ L / 3 - 1 := by linarith [F.hL]
    have h0' : 0 ≤ L / 2 - 1 := by linarith [F.hL]
    exact mul_le_mul (by linarith) (by linarith) h0' (by positivity)
  have hE' : Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (M * n / L) /
      ((n - (k + c + j) : ℕ) : ℝ)) ≤ Real.exp (72 * M * L) := by
    refine Real.exp_le_exp.2 ((F.t_sq_div (by positivity)).trans ?_)
    have e : 2 * (3 * L + 3) ^ 2 * (M * n / L) / n = 2 * M * (3 * L + 3) ^ 2 / L := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    have h36 : (3 * L + 3) ^ 2 ≤ 36 * L ^ 2 := by nlinarith
    nlinarith
  calc _ ≤ q⁻¹ ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (64 * M * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          Real.exp (((k + c + j : ℕ) : ℝ) ^ 2 * (M * n / L) / ((n - (k + c + j) : ℕ) : ℝ))) :=
        mul_le_mul (mul_le_mul hinv F.Gb (by positivity) (by positivity)) hE
          (by unfold E3 wsum; positivity) (by positivity)
    _ ≤ q⁻¹ ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (64 * M * L) *
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) * Real.exp (72 * M * L)) := by
        gcongr
    _ = _ := by
        rw [show (136 : ℝ) * M * L = 64 * M * L + 72 * M * L by ring, Real.exp_add]; ring

/-- **The R3 term**: `T₃ (1 - h(L)) ≤ C(n,k) N π² g(L)`. -/
lemma S052BFacts.T3_le :
    T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) * (1 - s052bH q⁻¹ M L) ≤
      (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
        piG q n k c j ^ 2 * s052bG q⁻¹ M L := by
  have hq0 := F.hq0
  have hZ0 := F.Z0
  have he0 := F.e0_pos
  have hT0 : 0 ≤ T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) := by
    unfold T3 E3 wsum
    simp only [sub_sub_cancel]
    positivity
  have h1 := F.e0_iota_ge
  have hm := T3_mul (1 - q) (n := n) (k := k) (c := c) (j := j) l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3)
    F.hnt
  simp only [sub_sub_cancel] at hm
  have hS := add_le_add (add_le_add F.SA F.SB) F.SC
  calc T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) * (1 - s052bH q⁻¹ M L)
      ≤ T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) *
          (e0 q k c j ^ (2 * (k + c + j)) * iota q k c j ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hT0
    _ = _ := hm
    _ ≤ piG q n k c j ^ 2 * ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          s052bG q⁻¹ M L) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine hS.trans (le_of_eq ?_)
        unfold s052bG; ring
    _ = _ := by ring

lemma S052BFacts.iota_half : 1 / 2 ≤ iota q k c j := by
  have h1 := F.e0_iota_ge
  have h2 := F.hsmall
  have he0 : e0 q k c j ^ (2 * (k + c + j)) ≤ 1 :=
    pow_le_one₀ F.e0_pos.le F.e0_le
  have hι0 : 0 ≤ iota q k c j := by
    obtain ⟨h1, h2, h3, h0⟩ := F.one_sub_ge
    unfold iota
    have := h0.trans h1; have := h0.trans h2; have := h0.trans h3
    positivity
  have : 1 / 4 ≤ iota q k c j ^ 2 := by
    have := mul_le_mul_of_nonneg_right he0 (sq_nonneg (iota q k c j))
    linarith
  nlinarith

/-- `x^k/k! ≤ e^x`, used for `C(n,k) q^{k²} ≤ e^U ≤ e^{M L}`. -/
lemma S052BFacts.V_le : (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp (M * L) := by
  have hn := F.npos
  have hq0 := F.hq0
  have hM0 := F.M0
  have hL := F.L1
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, sq]
  have h3 : (n : ℝ) * q ^ k ≤ M * L := by
    have := F.ak; rw [le_div_iff₀ hn] at this; linarith
  calc (n.choose k : ℝ) * q ^ (k ^ 2) ≤ (n : ℝ) ^ k / k.factorial * (q ^ k) ^ k := by
        rw [h2]; gcongr
    _ = ((n : ℝ) * q ^ k) ^ k / k.factorial := by rw [mul_pow]; ring
    _ ≤ (M * L) ^ k / k.factorial := by gcongr
    _ ≤ Real.exp (M * L) := Real.pow_div_factorial_le_exp (M * L) (by positivity) k

/-- `cnt(m) q^{k²-m²} ≤ (k n q^{2k} Z^d)^d` with `d = k - m`. -/
lemma S052BFacts.X_le {d : ℕ} (hd : d ≤ k) :
    (k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) * q ^ (k ^ 2 - (k - d) ^ 2) ≤
      ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d := by
  have hn := F.npos
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hL := F.L1
  have e1 : k - (k - d) = d := by omega
  have e2 : k ^ 2 - (k - d) ^ 2 = 2 * k * d - d * d := by
    zify [hd, Nat.pow_le_pow_left (Nat.sub_le k d) 2, (by nlinarith : d * d ≤ 2 * k * d)]
    ring
  rw [e1, Nat.choose_symm hd, e2]
  have hc1 : (k.choose d : ℝ) ≤ (k : ℝ) ^ d := by exact_mod_cast Nat.choose_le_pow k d
  have hc2 : ((n - k).choose d : ℝ) ≤ (n : ℝ) ^ d := by
    have : (n - k).choose d ≤ n ^ d :=
      (Nat.choose_le_pow (n - k) d).trans (Nat.pow_le_pow_left (Nat.sub_le n k) d)
    exact_mod_cast this
  have hq : q ^ (2 * k * d - d * d) = (q ^ k) ^ (2 * d) * q⁻¹ ^ (d * d) := by
    have h : 2 * k * d - d * d + d * d = k * (2 * d) := by
      have : d * d ≤ 2 * k * d := by nlinarith
      rw [Nat.sub_add_cancel this]; ring
    have : q ^ (2 * k * d - d * d) * q ^ (d * d) = (q ^ k) ^ (2 * d) := by
      rw [← pow_add, h, pow_mul]
    have h3 : q ^ (d * d) * q⁻¹ ^ (d * d) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
    rw [← this, mul_assoc (q ^ (2 * k * d - d * d)), h3, mul_one]
  rw [hq]
  have hak : q ^ k ≤ M * L / n := F.ak
  have hk : (k : ℝ) ≤ L + 1 := by linarith [F.hkL]
  calc (k.choose d : ℝ) * ((n - k).choose d) * ((q ^ k) ^ (2 * d) * q⁻¹ ^ (d * d))
      ≤ (k : ℝ) ^ d * (n : ℝ) ^ d * (((M * L / n)) ^ (2 * d) * q⁻¹ ^ (d * d)) := by
        gcongr
    _ = ((k : ℝ) * (n * (M * L / n) ^ 2) * q⁻¹ ^ d) ^ d := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d d]; ring
    _ ≤ ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d := by
        have e : (n : ℝ) * (M * L / n) ^ 2 = M ^ 2 * L ^ 2 / n := by field_simp
        rw [e]; gcongr

/-- **The book's Lemma 49 range**: for `d = k - m ∈ [1, ℓ₃]`. -/
lemma S052BFacts.R1_term {d : ℕ} (hd : d ≤ l3) :
    (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        B1 (1 - q) n k c j (k - d) ≤
      s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) := by
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hZ1 := F.Z1.le
  have hdL : (d : ℝ) ≤ L / 4 := (Nat.cast_le.2 hd).trans F.l3le
  have hdk : d ≤ k := by
    have := F.kge
    exact_mod_cast (by linarith : (d : ℝ) ≤ k)
  have hkd : k - (k - d) = d := by omega
  have ht : k + c + j < n := by have := F.hnt; have := F.hk; omega
  set m0 : ℝ := ((n - (k + c + j) : ℕ) : ℝ) with hm0
  have hm0n := F.nt_ge
  have hm0p : 0 < m0 := by linarith
  -- the factor `W_c`
  set w : ℝ := ((n - k : ℕ) : ℝ) + (d : ℝ) * q⁻¹ ^ k with hw
  have hwm : w - m0 = (c + j : ℝ) + d * q⁻¹ ^ k := by
    rw [hw, hm0]
    have : n - k = (n - (k + c + j)) + (c + j) := by omega
    rw [this]; push_cast; ring
  have hWc : w ^ c / c.factorial ≤ (n - k).choose c * Real.exp (1 + 4 * M * d) := by
    have h1 := pow_div_fact_le (n - k) c hm0p
      (by rw [hm0]; exact_mod_cast (by omega : n - (k + c + j) ≤ n - k + 1 - c))
      (show m0 ≤ w by rw [← sub_nonneg, hwm]; positivity)
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    rw [hwm, div_le_iff₀ hm0p]
    have hc := F.hc1
    have hk2 := F.k2
    have hbig := F.big
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have hct : ((c + j : ℕ) : ℝ) ≤ 3 * L + 3 := by
      have := F.ht; push_cast at this ⊢; linarith
    have e1 : (c : ℝ) * (c + j) ≤ (3 * L + 3) ^ 2 := by
      have : (c : ℝ) ≤ 3 * L + 3 := by push_cast at hct; linarith
      push_cast at hct; nlinarith
    have e2 : (c : ℝ) * (d * q⁻¹ ^ k) ≤ (L + 1) * d * (M * n / L) := by
      calc (c : ℝ) * (d * q⁻¹ ^ k) ≤ (L + 1) * (d * (M * n / L)) := by gcongr
        _ = _ := by ring
    have e3 : (L + 1) * d * (M * n / L) ≤ 2 * M * d * n := by
      rw [show (L + 1) * d * (M * n / L) = M * d * n * ((L + 1) / L) by ring]
      have : (L + 1) / L ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have : (0 : ℝ) ≤ M * d * n := by positivity
      nlinarith
    have e4 : (3 * L + 3) ^ 2 ≤ m0 := by linarith
    have e5 : 2 * M * d * n ≤ 4 * M * d * m0 := by
      have : (0 : ℝ) ≤ M * d := by positivity
      nlinarith
    calc (c : ℝ) * ((c + j : ℝ) + d * q⁻¹ ^ k) = c * (c + j) + c * (d * q⁻¹ ^ k) := by ring
      _ ≤ m0 + 4 * M * d * m0 := by linarith
      _ = (1 + 4 * M * d) * m0 := by ring
  -- the factor `X`
  have hX := F.X_le hdk
  -- the pieces of `π`
  have hι := F.iota_half
  have he := F.e0_half
  have he0 := F.e0_pos
  have hed : (1 / 2 : ℝ) ^ d ≤ e0 q k c j ^ d := pow_le_pow_left₀ (by norm_num) he d
  have hpow : q⁻¹ ^ d ≤ q⁻¹ ^ (L / 4) := s052b_rpow_nat_le hZ1 hdL
  -- unfold
  unfold B1 s052bEW
  simp only [sub_sub_cancel]
  rw [hkd, piG_eq]
  have hexp1 : q ^ (2 * k ^ 2 - (k - d) ^ 2) =
      q ^ (k ^ 2) * q ^ (k ^ 2 - (k - d) ^ 2) := by
    have : (k - d) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k d) 2
    rw [← pow_add]; congr 1; omega
  have hdn : d ≤ n - (k + c + j) := by have := F.hnt; omega
  have hexp2 : e0 q k c j ^ (n - (k + c + j)) =
      e0 q k c j ^ (n - (k + c + j) - d) * e0 q k c j ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdn]
  rw [hexp1, hexp2, pow_add]
  rw [hkd] at hX
  set X := (k.choose (k - d) * (n - k).choose d : ℝ) * q ^ (k ^ 2 - (k - d) ^ 2) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hW0 : 0 ≤ w ^ c / c.factorial := by
    have : 0 ≤ w := by rw [hw]; positivity
    positivity
  have hgam0 : 0 ≤ s052bGam q⁻¹ M L := by unfold s052bGam; positivity
  have key : X * (w ^ c / c.factorial) ≤
      (n - k).choose c * (iota q k c j * e0 q k c j ^ d *
        (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d)) := by
    have hg : ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d * Real.exp (1 + 4 * M * d) ≤
        iota q k c j * e0 q k c j ^ d * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) := by
      have e1 : Real.exp (1 + 4 * M * d) = Real.exp 1 * (Real.exp (4 * M)) ^ d := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
      have e2 : (1 / 2 : ℝ) * (1 / 2) ^ d * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) =
          Real.exp 1 * (Real.exp (4 * M) * ((L + 1) * (M ^ 2 * L ^ 2 * q⁻¹ ^ (-L)) *
            q⁻¹ ^ (L / 4))) ^ d := by
        unfold s052bGam
        set G := (L + 1) * (M ^ 2 * L ^ 2 * q⁻¹ ^ (-L)) * q⁻¹ ^ (L / 4)
        have h2 : (1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by rw [← mul_pow]; norm_num
        rw [mul_pow, mul_pow (2 : ℝ), mul_pow (Real.exp (4 * M))]
        linear_combination (Real.exp 1 * (Real.exp (4 * M) ^ d * G ^ d)) * h2
      have e3 : ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d *
          (Real.exp 1 * (Real.exp (4 * M)) ^ d) ≤
          Real.exp 1 * (Real.exp (4 * M) * ((L + 1) * (M ^ 2 * L ^ 2 * q⁻¹ ^ (-L)) *
            q⁻¹ ^ (L / 4))) ^ d := by
        rw [show M ^ 2 * L ^ 2 / (n : ℝ) = M ^ 2 * L ^ 2 * q⁻¹ ^ (-L) by
          rw [← F.inv_n]; ring]
        rw [mul_comm, mul_assoc, ← mul_pow]
        gcongr
      have e4 : (1 / 2 : ℝ) * (1 / 2) ^ d * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) ≤
          iota q k c j * e0 q k c j ^ d * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) := by
        have : 0 ≤ 2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d := by positivity
        gcongr
      rw [e1]; linarith
    calc X * (w ^ c / c.factorial) ≤ ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d *
          ((n - k).choose c * Real.exp (1 + 4 * M * d)) := mul_le_mul hX hWc hW0 (by positivity)
      _ = (n - k).choose c * (((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d *
          Real.exp (1 + 4 * M * d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have hA : (0 : ℝ) ≤ n.choose k * ((n - k - c).choose j) * q ^ (k ^ 2) *
      q ^ (c * (k + j)) * e0 q k c j ^ (n - (k + c + j) - d) := by positivity
  calc _ = (n.choose k * ((n - k - c).choose j) * q ^ (k ^ 2) *
          q ^ (c * (k + j)) * e0 q k c j ^ (n - (k + c + j) - d)) *
          (X * (w ^ c / c.factorial)) := by rw [hXdef, hw]; ring
    _ ≤ (n.choose k * ((n - k - c).choose j) * q ^ (k ^ 2) *
          q ^ (c * (k + j)) * e0 q k c j ^ (n - (k + c + j) - d)) *
          ((n - k).choose c * (iota q k c j * e0 q k c j ^ d *
            (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d))) := mul_le_mul_of_nonneg_left key hA
    _ = _ := by ring

/-- The middle range, by `B_i ≤ 1`: for `d = k - m` with `m > ℓ₁`. -/
lemma S052BFacts.R2_term {d : ℕ} (hdk : d ≤ k) (hd : l1 < k - d) :
    (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        q ^ (2 * k ^ 2 - (k - d) ^ 2) ≤ Real.exp (M * L) * s052bBet q⁻¹ M L ^ d := by
  have hn := F.npos
  have hL := F.L1
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hZ1 := F.Z1.le
  have hX := F.X_le hdk
  have hexp1 : q ^ (2 * k ^ 2 - (k - d) ^ 2) =
      q ^ (k ^ 2) * q ^ (k ^ 2 - (k - d) ^ 2) := by
    have : (k - d) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k d) 2
    rw [← pow_add]; congr 1; omega
  have hd2 : (d : ℝ) ≤ 2 * L / 3 + 1 := by
    have h1 : d + l1 < k := by omega
    have h2 : ((d + l1 : ℕ) : ℝ) < k := by exact_mod_cast h1
    push_cast at h2
    have := F.l1ge; have := F.hkL
    linarith
  have hb : ((L + 1) * (M ^ 2 * L ^ 2 / n) * q⁻¹ ^ d) ^ d ≤ s052bBet q⁻¹ M L ^ d := by
    unfold s052bBet
    rw [show M ^ 2 * L ^ 2 / (n : ℝ) = M ^ 2 * L ^ 2 * q⁻¹ ^ (-L) by rw [← F.inv_n]; ring]
    gcongr
    exact s052b_rpow_nat_le hZ1 hd2
  have hV := F.V_le
  calc (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
        q ^ (2 * k ^ 2 - (k - d) ^ 2)
      = ((n.choose k : ℝ) * q ^ (k ^ 2)) *
        ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
          q ^ (k ^ 2 - (k - d) ^ 2)) := by rw [hexp1]; ring
    _ ≤ Real.exp (M * L) * s052bBet q⁻¹ M L ^ d :=
        mul_le_mul hV (hX.trans hb) (by positivity) (by positivity)

/-- **The pairs with `|S ∩ S'| > ℓ₁`, summed.** -/
lemma S052BFacts.R12_le (hg : s052bGam q⁻¹ M L ≤ 1) (hb : s052bBet q⁻¹ M L ≤ 1) :
    (n.choose k : ℝ) * ∑ m ∈ (Finset.range (k + 1)).filter (fun m => l1 < m),
      (k.choose m * (n - k).choose (k - m) : ℝ) * Fm (1 - q) n k c j m ≤
    s052bEW q n k c j * (1 + (k + 1) * (2 * Real.exp 1 * s052bGam q⁻¹ M L)) +
      (k + 1) * (Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) := by
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hL := F.L1
  have hEW0 : 0 ≤ s052bEW q n k c j := by
    unfold s052bEW; have := piG_nonneg (q := q) F.hq0.le F.hq1.le n k c j; positivity
  have hg0 : 0 ≤ s052bGam q⁻¹ M L := by unfold s052bGam; positivity
  have hb0 : 0 ≤ s052bBet q⁻¹ M L := by unfold s052bBet; positivity
  set R := (Finset.range (k + 1)).filter (fun m => l1 < m)
  have hterm : ∀ m ∈ R, (n.choose k : ℝ) * ((k.choose m * (n - k).choose (k - m) : ℝ) *
      Fm (1 - q) n k c j m) ≤ (if m = k then s052bEW q n k c j else 0) +
        (s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) +
          Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) := by
    intro m hm
    simp only [R, Finset.mem_filter, Finset.mem_range] at hm
    have hmk : m ≤ k := by omega
    unfold Fm
    by_cases hmk' : m = k
    · subst hmk'
      simp only [ite_true, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        one_mul, sub_sub_cancel]
      have : (n.choose m : ℝ) * (((n - m).choose c * (n - m - c).choose j : ℝ) *
          piG q n m c j) = s052bEW q n m c j := by unfold s052bEW; ring
      rw [this]
      have : 0 ≤ s052bEW q n m c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) +
          Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3 := by
        positivity
      linarith
    · simp only [hmk', ite_false, zero_add]
      obtain ⟨d, rfl⟩ : ∃ d, m = k - d := ⟨k - m, by omega⟩
      have hd1 : 1 ≤ d := by omega
      have hdk : d ≤ k := by omega
      by_cases hdl : d ≤ l3
      · -- Lemma 49
        have h1 := F.R1_term hdl
        have h2 : (n.choose k : ℝ) * ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
            min (B1 (1 - q) n k c j (k - d)) ((1 - (1 - q)) ^ (2 * k ^ 2 - (k - d) ^ 2))) ≤
            (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
              B1 (1 - q) n k c j (k - d) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        have h3 : s052bGam q⁻¹ M L ^ d ≤ s052bGam q⁻¹ M L := by
          calc s052bGam q⁻¹ M L ^ d ≤ s052bGam q⁻¹ M L ^ 1 := pow_le_pow_of_le_one hg0 hg hd1
            _ = s052bGam q⁻¹ M L := pow_one _
        have h4 : s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L ^ d) ≤
            s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) := by gcongr
        have : 0 ≤ Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3 := by positivity
        linarith
      · -- `B_i ≤ 1`
        push Not at hdl
        have h1 := F.R2_term (d := d) hdk (by omega)
        have h2 : (n.choose k : ℝ) * ((k.choose (k - d) * (n - k).choose (k - (k - d)) : ℝ) *
            min (B1 (1 - q) n k c j (k - d)) ((1 - (1 - q)) ^ (2 * k ^ 2 - (k - d) ^ 2))) ≤
            (n.choose k : ℝ) * (k.choose (k - d) * (n - k).choose (k - (k - d))) *
              q ^ (2 * k ^ 2 - (k - d) ^ 2) := by
          rw [← mul_assoc, sub_sub_cancel]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h3 : s052bBet q⁻¹ M L ^ d ≤ s052bBet q⁻¹ M L ^ l3 :=
          pow_le_pow_of_le_one hb0 hb hdl.le
        have h4 : Real.exp (M * L) * s052bBet q⁻¹ M L ^ d ≤
            Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3 := by gcongr
        have : 0 ≤ s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) := by positivity
        linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const]
  have hR : R.card ≤ k + 1 := by
    calc R.card ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
      _ = k + 1 := Finset.card_range _
  have h1 : ∑ m ∈ R, (if m = k then s052bEW q n k c j else 0) ≤ s052bEW q n k c j := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have h2 : (R.card : ℝ) ≤ k + 1 := by exact_mod_cast hR
  have h3 : 0 ≤ s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) +
      Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3 := by
    positivity
  calc ∑ m ∈ R, (if m = k then s052bEW q n k c j else 0) +
        R.card • (s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) +
          Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3)
      ≤ s052bEW q n k c j + (k + 1) *
          (s052bEW q n k c j * (2 * Real.exp 1 * s052bGam q⁻¹ M L) +
            Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) := by
        rw [nsmul_eq_mul]; gcongr
    _ = _ := by ring

/-- **The bound for the second-moment ratio** in terms of `g, h, γ, β` and `E W`. -/
lemma S052BFacts.bound_le (hg : s052bGam q⁻¹ M L ≤ 1) (hb : s052bBet q⁻¹ M L ≤ 1)
    (hEW : 0 < s052bEW q n k c j) :
    EW2 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) /
        ((n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) *
          piG q n k c j) ^ 2 - 1 ≤
    s052bG q⁻¹ M L / (1 - s052bH q⁻¹ M L) - 1 +
      (1 + (L + 2) * (2 * Real.exp 1 * s052bGam q⁻¹ M L)) / s052bEW q n k c j +
      (L + 2) * (Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) / s052bEW q n k c j ^ 2 := by
  have hq0 := F.hq0
  have hM0 := F.M0
  have hZ0 := F.Z0
  have hL := F.L1
  have hT := F.T3_le
  have hR := F.R12_le hg hb
  have hh : 0 < 1 - s052bH q⁻¹ M L := by linarith [F.hsmall]
  have hk : (k : ℝ) + 1 ≤ L + 2 := by linarith [F.hkL]
  set CN := (n.choose k * (n - k).choose c * (n - k - c).choose j : ℝ) with hCN
  set pv := piG q n k c j
  have hEWe : s052bEW q n k c j = CN * pv := rfl
  have hCNpv : 0 < CN * pv := hEWe ▸ hEW
  have hg0 : 0 ≤ s052bGam q⁻¹ M L := by unfold s052bGam; positivity
  have hb0 : 0 ≤ s052bBet q⁻¹ M L := by unfold s052bBet; positivity
  have hpv : 0 < pv := piG_pos F.hq0 F.hq1 n F.hk (F.hk.trans F.hkc) (F.hk.trans F.hkj)
  have hCN0 : 0 < CN := by
    have := hCNpv; rw [mul_comm] at this; exact pos_of_mul_pos_right this hpv.le
  -- split `EW2`
  set Sm := ∑ m ∈ (Finset.range (k + 1)).filter (fun m => l1 < m),
    (k.choose m * (n - k).choose (k - m) : ℝ) * Fm (1 - q) n k c j m
  have hsplit : EW2 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) / (CN * pv) ^ 2 =
      T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) / (CN * pv ^ 2) +
      (n.choose k : ℝ) * Sm / (CN * pv) ^ 2 := by
    have e : EW2 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) =
        CN * T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) + (n.choose k : ℝ) * Sm := by
      unfold EW2; rw [hCN]; ring
    rw [e, add_div]
    congr 1
    field_simp
  rw [hsplit]
  have e1 : T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) / (CN * pv ^ 2) ≤
      s052bG q⁻¹ M L / (1 - s052bH q⁻¹ M L) := by
    rw [div_le_div_iff₀ (by positivity) hh]
    calc T3 (1 - q) n k c j l1 l2 l3 (q⁻¹ ^ l1) (q⁻¹ ^ l3) * (1 - s052bH q⁻¹ M L)
        ≤ CN * pv ^ 2 * s052bG q⁻¹ M L := hT
      _ = s052bG q⁻¹ M L * (CN * pv ^ 2) := by ring
  have e2 : (n.choose k : ℝ) * Sm / (CN * pv) ^ 2 ≤
      (1 + (L + 2) * (2 * Real.exp 1 * s052bGam q⁻¹ M L)) / s052bEW q n k c j +
        (L + 2) * (Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) / s052bEW q n k c j ^ 2 := by
    rw [← hEWe, div_le_iff₀ (by positivity)]
    calc _ ≤ s052bEW q n k c j * (1 + (k + 1) * (2 * Real.exp 1 * s052bGam q⁻¹ M L)) +
          (k + 1) * (Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) := hR
      _ ≤ s052bEW q n k c j * (1 + (L + 2) * (2 * Real.exp 1 * s052bGam q⁻¹ M L)) +
          (L + 2) * (Real.exp (M * L) * s052bBet q⁻¹ M L ^ l3) := by gcongr
      _ = _ := by field_simp
  linarith

end facts

end Modal.S052B
