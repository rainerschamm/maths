import Maths.Random.S200Rows
import Maths.Random.S059Tools

/-!
# S200, part 2: the second moment of `W''`

`W''` is the number of independent `k`-sets `S` whose class `Z(S) \ S` (`s055cls`: the points
outside `S` that send no arrow into `S`) has exactly `c` points; `s055F'' c S` is that event and
`s059ratio p n k c = E[W''²]/E[W'']²` (as a double sum over pairs of sets).

* `s200_pair_small`, `s200_pair_large`: two bounds for `Pr(F''(S) ∧ F''(S'))` with
  `|S ∩ S'| = i`, from the row bounds of `S200Rows`:
  `≤ Pr(F''(S))² q^{-i²} (1 + 4 q^{2k-i})^n ((N + q^{-i}(k+c))/(N+1-c))^{2c}` and
  `≤ Pr(F''(S)) q^{k²-i²} ((N + q^{-i}(k-i))/(N+1-c))^c`, `N = n - k`.
* `s200_ratio_le`: at a fixed `n`, the ratio is at most
  `E*/(1-x) + Ψ₀/((1-yθ) E W'')` (the split of `s055_R_le` by `2i ≤ L`).
* `s200_ratio_ge`: the ratio is at least `1` (Cauchy–Schwarz).
-/

namespace Modal.Random

open Finset Real

variable {n : ℕ} {p : ℝ}

/-! ## Two counting lemmas -/

lemma s200_sum_pow_inter {α : Type*} [DecidableEq α] (X Z : Finset α) {R : ℝ} (hR : 0 ≤ R)
    (c : ℕ) :
    ∑ C ∈ X.powersetCard c, R ^ (C ∩ Z).card ≤
      ((X.card : ℝ) + R * Z.card) ^ c / (c.factorial : ℝ) := by
  classical
  have e : ∀ C ∈ X.powersetCard c, R ^ (C ∩ Z).card = ∏ v ∈ C, (if v ∈ Z then R else 1) := by
    intro C _
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter]
  rw [Finset.sum_congr rfl e]
  have hz : ∀ v, (0 : ℝ) ≤ if v ∈ Z then R else 1 := fun v => by
    split_ifs <;> linarith
  refine (Modal.S045.esymm_le _ hz X c).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hz v) ?_ c
  calc ∑ v ∈ X, (if v ∈ Z then R else 1) ≤ ∑ v ∈ X, (1 + if v ∈ X ∩ Z then R else 0) :=
        Finset.sum_le_sum fun v hv => by
          by_cases h : v ∈ Z
          · simp [h, hv]
          · simp [h]
    _ = (X.card : ℝ) + R * ((X.filter fun v => v ∈ X ∩ Z).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          Finset.sum_const_zero, add_zero, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        ring
    _ ≤ (X.card : ℝ) + R * Z.card := by
        have : (X.filter fun v => v ∈ X ∩ Z).card ≤ Z.card :=
          Finset.card_le_card fun v hv => (Finset.mem_inter.1 (Finset.mem_filter.1 hv).2).2
        have : ((X.filter fun v => v ∈ X ∩ Z).card : ℝ) ≤ Z.card := by exact_mod_cast this
        nlinarith

lemma s200_choose_ge (N c : ℕ) :
    ((N + 1 - c : ℕ) : ℝ) ^ c / (c.factorial : ℝ) ≤ (N.choose c : ℝ) := by
  have h1 : (N + 1 - c) ^ c ≤ N.descFactorial c := Nat.pow_sub_le_descFactorial N c
  have h2 : N.descFactorial c = c.factorial * N.choose c :=
    Nat.descFactorial_eq_factorial_mul_choose N c
  rw [div_le_iff₀ (by positivity)]
  have : ((N + 1 - c : ℕ) : ℝ) ^ c ≤ (c.factorial : ℝ) * N.choose c := by
    exact_mod_cast h1.trans h2.le
  linarith

/-! ## The pair bounds -/

variable {S S' : Finset (Fin n)} {k c : ℕ}

lemma s200_card_union_inter (hS : S.card = k) (hS' : S'.card = k) :
    (S ∪ S').card + (S ∩ S').card = 2 * k := by
  have := Finset.card_union_add_card_inter S S'
  omega

/-- The single probability as `C(N,c) ϖ`. -/
lemma s200_P1 (hS : S.card = k) (c : ℕ) :
    pr p (s055F'' c S) = ((n - k).choose c : ℝ) *
      ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c)) :=
  s200_pr_F hS c

/-- `ϖ ≤ Pr(F''(S)) c!/(N+1-c)^c`, in the form `ϖ B ≤ Pr(F'') B c!/(N+1-c)^c`. -/
lemma s200_pi_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : S.card = k) (hc : c ≤ n - k) {B : ℝ}
    (hB : 0 ≤ B) :
    ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c)) * B ≤
      pr p (s055F'' c S) * (B * (c.factorial : ℝ) / ((n - k + 1 - c : ℕ) : ℝ) ^ c) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqk : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have hϖ : 0 ≤ (1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c) := by
    have : 0 ≤ 1 - (1 - p) ^ k := by linarith
    positivity
  have hpos : (0 : ℝ) < ((n - k + 1 - c : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - k + 1 - c)
  have hch := s200_choose_ge (n - k) c
  rw [s200_P1 hS]
  set ϖ := (1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c)
  have hf : (0 : ℝ) < (c.factorial : ℝ) := by positivity
  have key : ((n - k + 1 - c : ℕ) : ℝ) ^ c ≤ ((n - k).choose c : ℝ) * c.factorial := by
    rw [div_le_iff₀ hf] at hch; exact hch
  rw [show ((n - k).choose c : ℝ) * ϖ * (B * (c.factorial : ℝ) / ((n - k + 1 - c : ℕ) : ℝ) ^ c)
    = ϖ * B * (((n - k).choose c : ℝ) * c.factorial / ((n - k + 1 - c : ℕ) : ℝ) ^ c) by ring]
  have h1 : 1 ≤ ((n - k).choose c : ℝ) * c.factorial / ((n - k + 1 - c : ℕ) : ℝ) ^ c := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : 0 ≤ ϖ * B := mul_nonneg hϖ hB
  nlinarith

/-- **The pair bound for small overlaps.** -/
theorem s200_pair_small (hp : 0 ≤ p) (hp1 : p < 1) (hS : S.card = k) (hS' : S'.card = k)
    (hc : c ≤ n - k) (hqk : (1 - p) ^ k ≤ 1 / 2) :
    pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) ≤
      pr p (s055F'' c S) ^ 2 * (((1 - p) ^ (S ∩ S').card)⁻¹ ^ (S ∩ S').card *
        ((1 + 4 * (1 - p) ^ (2 * k) * ((1 - p) ^ (S ∩ S').card)⁻¹) ^ n *
        ((((n - k : ℕ) : ℝ) + ((1 - p) ^ (S ∩ S').card)⁻¹ * (k + c)) /
          ((n - k + 1 - c : ℕ) : ℝ)) ^ (2 * c))) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set i := (S ∩ S').card with hi
  set R := (q ^ i)⁻¹ with hRdef
  have hqi : 0 < q ^ i := pow_pos hq0 i
  have hR1 : 1 ≤ R := one_le_inv₀ hqi |>.2 (pow_le_one₀ hq0.le hq1)
  have hR0 : 0 ≤ R := by linarith
  have hU := s200_card_union_inter hS hS'
  have hqU : q ^ (S ∪ S').card = q ^ k * q ^ k * R := by
    rw [hRdef, ← pow_add, eq_mul_inv_iff_mul_eq₀ hqi.ne', ← pow_add]
    congr 1; omega
  set E₀ := 1 + 4 * q ^ (2 * k) * R with hE₀def
  have hE₀ : E₀ = 1 + 4 * q ^ (S ∪ S').card := by
    rw [hE₀def, hqU, mul_assoc, ← pow_add, ← two_mul]
  have hE1 : 1 ≤ E₀ := by
    have : 0 ≤ q ^ (2 * k) * R := mul_nonneg (pow_nonneg hq0.le _) hR0
    linarith
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have hE : 1 - 2 * q ^ k + q ^ (S ∪ S').card ≤ (1 - q ^ k) ^ 2 * E₀ := by
    rw [hE₀]
    have hs : 0 ≤ q ^ (S ∪ S').card := pow_nonneg hq0.le _
    have h14 : 1 / 4 ≤ (1 - q ^ k) ^ 2 := by nlinarith
    nlinarith
  set ϖ := q ^ (k ^ 2) * (q ^ k) ^ c * (1 - q ^ k) ^ (n - k - c) with hϖdef
  have hϖ0 : 0 ≤ ϖ := by
    have : 0 ≤ 1 - q ^ k := by linarith
    positivity
  -- the double sum
  rw [s200_pr_pair_sum]
  have hterm : ∀ C ∈ Sᶜ.powersetCard c, ∀ C' ∈ S'ᶜ.powersetCard c,
      pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ (s055Ind S' x ∧ s055cls x S' = C')) ≤
        ϖ * ϖ * R ^ i * E₀ ^ n * (R ^ (C' ∩ S).card * R ^ (C ∩ (S' ∪ C')).card) := by
    intro C hC C' hC'
    have h := s200_pr_J_le hp hp1.le hS hS' (s200_disj_of_mem hC) (s200_disj_of_mem hC')
      hR1 (le_of_eq hqU) hE1 hE
    rw [(mem_powersetCard.1 hC).2, (mem_powersetCard.1 hC').2] at h
    refine h.trans (le_of_eq ?_)
    rw [← hϖdef, pow_add, pow_add]; ring
  refine (Finset.sum_le_sum fun C hC => Finset.sum_le_sum fun C' hC' =>
    hterm C hC C' hC').trans ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  set B : ℝ := (((n - k : ℕ) : ℝ) + R * (k + c)) ^ c / (c.factorial : ℝ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hScard : (Sᶜ.card : ℝ) = ((n - k : ℕ) : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hinner : ∀ C' ∈ S'ᶜ.powersetCard c,
      ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' ∪ C')).card ≤ B := by
    intro C' hC'
    refine (s200_sum_pow_inter Sᶜ (S' ∪ C') hR0 c).trans ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity)
    rw [hScard]
    have : ((S' ∪ C').card : ℝ) ≤ k + c := by
      have h1 := Finset.card_union_le S' C'
      rw [hS', (mem_powersetCard.1 hC').2] at h1
      exact_mod_cast h1
    nlinarith
  have houter : ∑ C' ∈ S'ᶜ.powersetCard c,
      R ^ (C' ∩ S).card * ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' ∪ C')).card ≤ B * B := by
    calc ∑ C' ∈ S'ᶜ.powersetCard c,
          R ^ (C' ∩ S).card * ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' ∪ C')).card
        ≤ ∑ C' ∈ S'ᶜ.powersetCard c, R ^ (C' ∩ S).card * B :=
          Finset.sum_le_sum fun C' hC' =>
            mul_le_mul_of_nonneg_left (hinner C' hC') (by positivity)
      _ = (∑ C' ∈ S'ᶜ.powersetCard c, R ^ (C' ∩ S).card) * B := by rw [Finset.sum_mul]
      _ ≤ B * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          refine (s200_sum_pow_inter S'ᶜ S hR0 c).trans ?_
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ c)
            (by positivity)
          rw [Finset.card_compl, Fintype.card_fin, hS', hS]
          have : (k : ℝ) ≤ k + c := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
          nlinarith
  have hfac := s200_pi_le hp hp1.le hS hc hB0
  have hpos : (0 : ℝ) < ((n - k + 1 - c : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - k + 1 - c)
  have hRE : 0 ≤ R ^ i * E₀ ^ n := by positivity
  calc ϖ * ϖ * R ^ i * E₀ ^ n * ∑ C' ∈ S'ᶜ.powersetCard c,
        R ^ (C' ∩ S).card * ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' ∪ C')).card
      ≤ ϖ * ϖ * R ^ i * E₀ ^ n * (B * B) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = (ϖ * B) * (ϖ * B) * (R ^ i * E₀ ^ n) := by ring
    _ ≤ (pr p (s055F'' c S) * (B * c.factorial / ((n - k + 1 - c : ℕ) : ℝ) ^ c)) *
          (pr p (s055F'' c S) * (B * c.factorial / ((n - k + 1 - c : ℕ) : ℝ) ^ c)) *
          (R ^ i * E₀ ^ n) := by
        have h0 : 0 ≤ ϖ * B := mul_nonneg hϖ0 hB0
        exact mul_le_mul_of_nonneg_right (mul_le_mul hfac hfac h0 (h0.trans hfac)) hRE
    _ = _ := by
        rw [hBdef]
        have hf : (c.factorial : ℝ) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hf, div_pow, two_mul, pow_add, pow_add]
        ring

lemma s200_pow_identity {q : ℝ} (hq : 0 < q) {k i j : ℕ} (hik : i + j ≤ k) :
    (q ^ (k - i)) ^ (i + j) * (q ^ k) ^ (k - i - j) =
      q ^ (k ^ 2) / q ^ (i ^ 2) * ((q ^ i)⁻¹) ^ j := by
  obtain ⟨l, rfl⟩ : ∃ l, k = i + j + l := ⟨k - i - j, by omega⟩
  have e1 : i + j + l - i = j + l := by omega
  rw [e1, Nat.add_sub_cancel_left]
  have key : (q ^ (j + l)) ^ (i + j) * (q ^ (i + j + l)) ^ l * (q ^ (i ^ 2) * (q ^ i) ^ j) =
      q ^ ((i + j + l) ^ 2) := by
    simp only [← pow_mul, ← pow_add]; congr 1; ring
  have hqi : 0 < q ^ i := pow_pos hq i
  rw [inv_pow, ← key]
  field_simp

/-- **The pair bound for large overlaps** (the class of `S'` dropped). -/
theorem s200_pair_large (hp : 0 ≤ p) (hp1 : p < 1) (hS : S.card = k) (hS' : S'.card = k)
    (hc : c ≤ n - k) :
    pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) ≤
      pr p (s055F'' c S) * ((1 - p) ^ (k ^ 2) / (1 - p) ^ ((S ∩ S').card ^ 2) *
        ((((n - k : ℕ) : ℝ) + ((1 - p) ^ (S ∩ S').card)⁻¹ * ((k - (S ∩ S').card : ℕ) : ℝ)) /
          ((n - k + 1 - c : ℕ) : ℝ)) ^ c) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set i := (S ∩ S').card with hi
  set R := (q ^ i)⁻¹ with hRdef
  have hqi : 0 < q ^ i := pow_pos hq0 i
  have hR0 : 0 ≤ R := by positivity
  have hik : i ≤ k := hS ▸ Finset.card_le_card Finset.inter_subset_left
  have hU := s200_card_union_inter hS hS'
  have ha : q ^ (S ∪ S').card ≤ q ^ k * q ^ (k - i) := by
    rw [← pow_add]; exact le_of_eq (by congr 1; omega)
  set ϖ := q ^ (k ^ 2) * (q ^ k) ^ c * (1 - q ^ k) ^ (n - k - c) with hϖdef
  have hϖ0 : 0 ≤ ϖ := by
    have : 0 ≤ 1 - q ^ k := by linarith [pow_le_one₀ hq0.le hq1 (n := k)]
    positivity
  have h1 : pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) ≤
      pr p (fun x => s055F'' c S x ∧ s055Ind S' x) :=
    pr_mono hp hp1.le fun x h => ⟨h.1, h.2.1⟩
  refine h1.trans ?_
  rw [s200_pr_pairD_sum]
  set Q := q ^ (k ^ 2) / q ^ (i ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hterm : ∀ C ∈ Sᶜ.powersetCard c,
      pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s055Ind S' x) ≤
        ϖ * Q * R ^ (C ∩ (S' \ S)).card := by
    intro C hC
    have hCS := s200_disj_of_mem hC
    have h := s200_pr_JD_le hp hp1.le hS hS' hCS ha
    rw [(mem_powersetCard.1 hC).2] at h
    refine h.trans (le_of_eq ?_)
    set j := (C ∩ (S' \ S)).card with hj
    have hCS' : C ∩ (S' \ S) = S' ∩ C := by
      ext u; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, fun h => Finset.disjoint_left.1 hCS h1 h⟩
    have hunion : S' ∩ (S ∪ C) = (S' ∩ S) ∪ (S' ∩ C) := Finset.inter_union_distrib_left _ _ _
    have hdisj : Disjoint (S' ∩ S) (S' ∩ C) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      exact Finset.disjoint_left.1 hCS (Finset.mem_inter.1 hu').2 (Finset.mem_inter.1 hu).2
    have hc1 : (S' ∩ (S ∪ C)).card = i + j := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hj, hCS', hi, Finset.inter_comm S' S]
    have hc2 : (S' \ (S ∪ C)).card = k - i - j := by
      have := Finset.card_sdiff_add_card_inter S' (S ∪ C)
      omega
    have hij : i + j ≤ k := by
      have := Finset.card_le_card (Finset.inter_subset_left : S' ∩ (S ∪ C) ⊆ S')
      rw [hc1, hS'] at this; exact this
    rw [hc1, hc2, s200_pow_identity hq0 hij]
    rw [← hRdef, ← hQ, hϖdef]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  set B := (((n - k : ℕ) : ℝ) + R * ((k - i : ℕ) : ℝ)) ^ c / (c.factorial : ℝ) with hBdef
  have hsum : ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' \ S)).card ≤ B := by
    refine (s200_sum_pow_inter Sᶜ (S' \ S) hR0 c).trans ?_
    rw [Finset.card_compl, Fintype.card_fin, hS]
    have : (S' \ S).card = k - i := by
      have := Finset.card_sdiff_add_card_inter S' S
      rw [Finset.inter_comm] at this; omega
    rw [this]
  have hB0 : 0 ≤ B := by positivity
  have hfac := s200_pi_le hp hp1.le hS hc (mul_nonneg hQ0 hB0)
  calc ϖ * Q * ∑ C ∈ Sᶜ.powersetCard c, R ^ (C ∩ (S' \ S)).card ≤ ϖ * (Q * B) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum hQ0) hϖ0
    _ ≤ pr p (s055F'' c S) * (Q * B * (c.factorial : ℝ) / ((n - k + 1 - c : ℕ) : ℝ) ^ c) := hfac
    _ = _ := by
        rw [hBdef]
        have hf : (c.factorial : ℝ) ≠ 0 := by positivity
        rw [div_pow]
        field_simp

/-! ## The ratio at a fixed `n` -/

lemma s200_Psi_le {N D R R' m c : ℝ} (hD : 0 < D) (hND : N + 1 ≤ D + c) (hR : 0 ≤ R)
    (hRR : R ≤ R') (hm : 0 ≤ m) (hN : 0 ≤ N) (j : ℕ) (hc : (j : ℝ) = c) (mm : ℕ)
    (hmm : (mm : ℝ) = m) :
    ((N + R * m) / D) ^ j ≤ Real.exp (c ^ 2 / D) * Real.exp (c * R' / D) ^ mm := by
  have h1 : (N + R * m) / D ≤ Real.exp ((R' * m + c) / D) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_add_one hD.ne', div_le_div_iff_of_pos_right hD]
    nlinarith
  have h0 : 0 ≤ (N + R * m) / D := by positivity
  calc ((N + R * m) / D) ^ j ≤ Real.exp ((R' * m + c) / D) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = Real.exp (c ^ 2 / D) * Real.exp (c * R' / D) ^ mm := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hc, hmm]
        congr 1; field_simp; ring

lemma s200_aux_large {A Cn I Q Y : ℝ} (hI : 0 < I) (hCn : 0 < Cn) (hQ : 0 < Q)
    (h : A / I / Cn ≤ Y / (Cn * Q)) : A * (Q / I) ≤ Y := by
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [mul_div_assoc', div_le_iff₀ hI]
  have h' : (A * Q) * Cn ≤ (Y * I) * Cn := by
    calc (A * Q) * Cn = A * (Cn * Q) := by ring
      _ ≤ Y * (I * Cn) := h
      _ = (Y * I) * Cn := by ring
  exact le_of_mul_le_mul_right h' hCn

/-- The common value of `Pr(F''(S))` for `k`-sets. -/
noncomputable def s200P1 (p : ℝ) (n k c : ℕ) : ℝ :=
  ((n - k).choose c : ℝ) * ((1 - p) ^ (k ^ 2) * ((1 - p) ^ k) ^ c * (1 - (1 - p) ^ k) ^ (n - k - c))

/-- `E W''`. -/
noncomputable def s200EW (p : ℝ) (n k c : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, pr p (s055F'' c S)

lemma s200_EW_eq (p : ℝ) (n k c : ℕ) : s200EW p n k c = (n.choose k : ℝ) * s200P1 p n k c := by
  unfold s200EW
  rw [Finset.sum_congr rfl fun S hS => s200_pr_F (mem_powersetCard.1 hS).2 c, Finset.sum_const,
    card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- **The second-moment ratio at a fixed `n`.** With `N = n - k`, `D = N + 1 - c`,
`x = k² r/(n-2k)`, `y = k n q^{2k} r`, `θ = exp(c q^{-k}/D)`:
`E[W''²]/E[W'']² ≤ (1 + 4q^{2k} r)^n ((N + r(k+c))/D)^{2c}/(1-x) + e^{c²/D}/((1-yθ) E W'')`. -/
theorem s200_ratio_le (hp : 0 ≤ p) (hp1 : p < 1) {n k c : ℕ} (h2k : 2 * k < n)
    (hc : c ≤ n - k) (hqk : (1 - p) ^ k ≤ 1 / 2) {L r : ℝ} (hkL : (k : ℝ) ≤ L)
    (hr : ∀ j : ℕ, 2 * (j : ℝ) ≤ L → ((1 - p) ^ j)⁻¹ ≤ r)
    (hx : (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ) < 1)
    (hy : (k : ℝ) * n * (1 - p) ^ (2 * k) * r *
      Real.exp (c * ((1 - p) ^ k)⁻¹ / ((n - k + 1 - c : ℕ) : ℝ)) < 1)
    (hEW : 0 < s200EW p n k c) :
    s059ratio p n k c ≤
      (1 + 4 * (1 - p) ^ (2 * k) * r) ^ n *
          ((((n - k : ℕ) : ℝ) + r * (k + c)) / ((n - k + 1 - c : ℕ) : ℝ)) ^ (2 * c) /
        (1 - (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ)) +
      Real.exp ((c : ℝ) ^ 2 / ((n - k + 1 - c : ℕ) : ℝ)) /
        ((1 - (k : ℝ) * n * (1 - p) ^ (2 * k) * r *
          Real.exp (c * ((1 - p) ^ k)⁻¹ / ((n - k + 1 - c : ℕ) : ℝ))) * s200EW p n k c) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set D : ℝ := ((n - k + 1 - c : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by rw [hD]; exact_mod_cast (by omega : 0 < n - k + 1 - c)
  have hND : ((n - k : ℕ) : ℝ) + 1 = D + c := by
    rw [hD]
    have : ((n - k + 1 - c : ℕ) : ℝ) + c = ((n - k + 1 - c + c : ℕ) : ℝ) := by push_cast; ring
    rw [this, show n - k + 1 - c + c = n - k + 1 by omega]; push_cast; ring
  set x := (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ) with hxdef
  set θ := Real.exp (c * (q ^ k)⁻¹ / D) with hθ
  set y := (k : ℝ) * n * q ^ (2 * k) * r with hydef
  set Ψ₀ := Real.exp ((c : ℝ) ^ 2 / D) with hΨ₀
  set Estar := (1 + 4 * q ^ (2 * k) * r) ^ n * ((((n - k : ℕ) : ℝ) + r * (k + c)) / D) ^ (2 * c)
    with hEstar
  set EW := s200EW p n k c with hEWdef
  set P1 := s200P1 p n k c with hP1
  have hr0 : 0 ≤ r :=
    le_trans (by positivity) (hr 0 (by simpa using le_trans (Nat.cast_nonneg k) hkL))
  have hnk : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y * θ := by positivity
  have hEWeq : EW = (n.choose k : ℝ) * P1 := s200_EW_eq p n k c
  have hCnk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hP1pos : 0 < P1 := by
    rw [hEWeq] at hEW; exact pos_of_mul_pos_right hEW hCnk.le
  -- the function of the overlap
  let f : ℕ → ℝ := fun i => if 2 * (i : ℝ) ≤ L then
      P1 ^ 2 * (((q ^ i)⁻¹) ^ i * ((1 + 4 * q ^ (2 * k) * (q ^ i)⁻¹) ^ n *
        ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * (k + c)) / D) ^ (2 * c)))
    else P1 * (q ^ (k ^ 2) / q ^ (i ^ 2) *
        ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * ((k - i : ℕ) : ℝ)) / D) ^ c)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [f]; split_ifs <;> positivity
  have hpair : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∀ S' ∈ (univ : Finset (Fin n)).powersetCard k,
      pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) ≤ f (S ∩ S').card := by
    intro S hS S' hS'
    have hSk := (mem_powersetCard.1 hS).2
    have hS'k := (mem_powersetCard.1 hS').2
    have hP : pr p (s055F'' c S) = P1 := s200_pr_F hSk c
    simp only [f]
    split_ifs with h
    · have := s200_pair_small hp hp1 hSk hS'k hc hqk
      rwa [hP] at this
    · have := s200_pair_large hp hp1 hSk hS'k hc
      rwa [hP] at this
  have hnum : ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k,
        pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) ≤
      (n.choose k : ℝ) * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * f i := by
    calc _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, f (S ∩ S').card :=
          Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun S' hS' => hpair S hS S' hS'
      _ ≤ ∑ _S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * f i := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSk := (mem_powersetCard.1 hS).2
          have := s055_sum_inter_le S f hf0
          rw [hSk] at this
          exact this
      _ = _ := by
          rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  -- each term
  have hterm : ∀ i ∈ range (k + 1),
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * f i ≤
        (n.choose k : ℝ) * P1 ^ 2 * (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hqi : 0 < q ^ i := pow_pos hq0 i
    have hA : 0 ≤ x ^ i * Estar := by positivity
    have hB : 0 ≤ (y * θ) ^ (k - i) * Ψ₀ / EW := by positivity
    simp only [f]
    split_ifs with hsmall
    · have hRi : (q ^ i)⁻¹ ≤ r := hr i hsmall
      have ht := s055_term_small hq0 n k i hik h2k hRi
      -- `C(k,i) C(n-k,k-i) q^{-i²} ≤ C(n,k) x^i`
      have ht' : (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ((q ^ i)⁻¹) ^ i ≤
          (n.choose k : ℝ) * x ^ i := by
        have e : ((q ^ i)⁻¹) ^ i = (q ^ (i ^ 2))⁻¹ := by rw [inv_pow, ← pow_mul, sq]
        rw [e]
        rw [div_div, div_le_iff₀ (by positivity)] at ht
        rw [← div_eq_mul_inv]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hE : (1 + 4 * q ^ (2 * k) * (q ^ i)⁻¹) ^ n *
          ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * (k + c)) / D) ^ (2 * c) ≤ Estar := by
        rw [hEstar]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ n)
          (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
        · have : 0 ≤ 4 * q ^ (2 * k) := by positivity
          nlinarith
        · refine div_le_div_of_nonneg_right ?_ hD0.le
          have : (0 : ℝ) ≤ k + c := by positivity
          nlinarith
      calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (P1 ^ 2 * (((q ^ i)⁻¹) ^ i * ((1 + 4 * q ^ (2 * k) * (q ^ i)⁻¹) ^ n *
              ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * (k + c)) / D) ^ (2 * c))))
          = P1 ^ 2 * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ((q ^ i)⁻¹) ^ i) *
              ((1 + 4 * q ^ (2 * k) * (q ^ i)⁻¹) ^ n *
              ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * (k + c)) / D) ^ (2 * c)) := by ring
        _ ≤ P1 ^ 2 * ((n.choose k : ℝ) * x ^ i) * Estar := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ht' (by positivity)) hE (by positivity)
              (by positivity)
        _ ≤ (n.choose k : ℝ) * P1 ^ 2 * (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) := by
            have : 0 ≤ (n.choose k : ℝ) * P1 ^ 2 * ((y * θ) ^ (k - i) * Ψ₀ / EW) := by positivity
            rw [mul_add]; linarith
    · push Not at hsmall
      have hm : 2 * ((k - i : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_sub hik]; linarith
      have hRm : (q ^ (k - i))⁻¹ ≤ r := hr (k - i) hm
      have ht := s055_term_large hq0 n k i hik (by omega) hRm
      -- `C(k,i) C(n-k,k-i) q^{k²}/q^{i²} ≤ y^m`
      have ht' : (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (q ^ (k ^ 2) / q ^ (i ^ 2)) ≤
          y ^ (k - i) := by
        exact s200_aux_large (pow_pos hq0 _) hCnk (pow_pos hq0 _) ht
      have hΨ : ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * ((k - i : ℕ) : ℝ)) / D) ^ c ≤
          Ψ₀ * θ ^ (k - i) := by
        refine s200_Psi_le hD0 hND.le (by positivity) ?_ (by positivity) (by positivity) c rfl
          (k - i) rfl
        exact inv_anti₀ (pow_pos hq0 k) (pow_le_pow_of_le_one hq0.le hq1 hik)
      have hEWP : (n.choose k : ℝ) * P1 ^ 2 / EW = P1 := by
        rw [hEWeq]; field_simp
      calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (P1 * (q ^ (k ^ 2) / q ^ (i ^ 2) *
              ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * ((k - i : ℕ) : ℝ)) / D) ^ c))
          = P1 * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (q ^ (k ^ 2) / q ^ (i ^ 2))) *
              ((((n - k : ℕ) : ℝ) + (q ^ i)⁻¹ * ((k - i : ℕ) : ℝ)) / D) ^ c := by ring
        _ ≤ P1 * y ^ (k - i) * (Ψ₀ * θ ^ (k - i)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht' hP1pos.le) hΨ (by positivity)
              (by positivity)
        _ = (n.choose k : ℝ) * P1 ^ 2 / EW * ((y * θ) ^ (k - i) * Ψ₀) := by
            rw [hEWP, mul_pow]; ring
        _ ≤ (n.choose k : ℝ) * P1 ^ 2 * (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) := by
            have : 0 ≤ (n.choose k : ℝ) * P1 ^ 2 * (x ^ i * Estar) := by positivity
            have e : (n.choose k : ℝ) * P1 ^ 2 / EW * ((y * θ) ^ (k - i) * Ψ₀) =
                (n.choose k : ℝ) * P1 ^ 2 * ((y * θ) ^ (k - i) * Ψ₀ / EW) := by ring
            rw [e, mul_add]; linarith
  -- sum up
  have hsum : ∑ i ∈ range (k + 1), (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) ≤
      Estar / (1 - x) + Ψ₀ / ((1 - y * θ) * EW) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
    have h1 := s055_geom_le hx0 hx (k + 1)
    have h2 : ∑ i ∈ range (k + 1), (y * θ) ^ (k - i) ≤ 1 / (1 - y * θ) := by
      have := Finset.sum_range_reflect (fun i => (y * θ) ^ i) (k + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [this]
      exact s055_geom_le hy0 hy (k + 1)
    have hE0 : 0 ≤ Estar := by positivity
    have hΨ0 : 0 ≤ Ψ₀ := by positivity
    have e1 : Estar / (1 - x) = 1 / (1 - x) * Estar := by ring
    have e2 : Ψ₀ / ((1 - y * θ) * EW) = 1 / (1 - y * θ) * Ψ₀ / EW := by
      field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h1 hE0
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hΨ0) hEW.le
    linarith
  -- conclude
  unfold s059ratio
  have hden : (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, pr p (s055F'' c S)) = EW := rfl
  rw [hden]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (n.choose k : ℝ) * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * f i := hnum
    _ ≤ (n.choose k : ℝ) * ∑ i ∈ range (k + 1),
        (n.choose k : ℝ) * P1 ^ 2 * (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hCnk.le
    _ = EW ^ 2 * ∑ i ∈ range (k + 1), (x ^ i * Estar + (y * θ) ^ (k - i) * Ψ₀ / EW) := by
        rw [← Finset.mul_sum, hEWeq]; ring
    _ ≤ EW ^ 2 * (Estar / (1 - x) + Ψ₀ / ((1 - y * θ) * EW)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- **The ratio is at least `1`** (Cauchy–Schwarz: `E[W''²] ≥ E[W'']²`). -/
theorem s200_ratio_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {n k c : ℕ} (hEW : 0 < s200EW p n k c) :
    1 ≤ s059ratio p n k c := by
  classical
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k with h𝒮
  let W : (Fin n × Fin n → Bool) → ℝ := fun x => ∑ S ∈ 𝒮, if s055F'' c S x then 1 else 0
  have h1 : s200EW p n k c = ∑ x, wt p x * W x := by
    unfold s200EW
    simp only [W, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => pr_eq_sum_ind _
  have h2 : ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) =
      ∑ x, wt p x * W x ^ 2 := by
    have hpp : ∀ S S' : Finset (Fin n), pr p (fun x => s055F'' c S x ∧ s055F'' c S' x) =
        ∑ x, wt p x * ((if s055F'' c S x then (1 : ℝ) else 0) *
          (if s055F'' c S' x then (1 : ℝ) else 0)) := by
      intro S S'
      rw [pr_eq_sum_ind]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases a : s055F'' c S x <;> by_cases b : s055F'' c S' x <;> simp [a, b]
    have hW2 : ∀ x, wt p x * W x ^ 2 = ∑ S ∈ 𝒮, ∑ S' ∈ 𝒮, wt p x *
        ((if s055F'' c S x then (1 : ℝ) else 0) * (if s055F'' c S' x then (1 : ℝ) else 0)) := by
      intro x
      simp only [W]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
    simp only [hpp, hW2]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
  unfold s059ratio
  have hden : (∑ S ∈ 𝒮, pr p (s055F'' c S)) = s200EW p n k c := rfl
  rw [hden, h2, le_div_iff₀ (by positivity), one_mul, h1]
  set μ := ∑ x, wt p x * W x
  have hv : 0 ≤ ∑ x, wt p x * (W x - μ) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have e : ∑ x, wt p x * (W x - μ) ^ 2 =
      ∑ x, wt p x * W x ^ 2 - 2 * μ * μ + μ ^ 2 * ∑ x : Fin n × Fin n → Bool, wt p x := by
    have e1 : ∀ x, wt p x * (W x - μ) ^ 2 =
        wt p x * W x ^ 2 - 2 * μ * (wt p x * W x) + μ ^ 2 * wt p x := fun x => by ring
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_wt] at e
  nlinarith

end Modal.Random
