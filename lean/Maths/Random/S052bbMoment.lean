import Maths.Random.S052bTerms
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Theorem 52(b) in the book's form, part 2: the first moment at one size

`s052bb_EY_le`: at a size `n = q^{-L}`, if `P` bounds `Φ₁(n q^k / L) + G(n q^c / L)` for all
natural `k, c` (so every lattice pair, as `Ψ(n)` does), then the sum of Proposition 30 is at most
`L (exp (ℓ L²) Z₁ + (X + 1) M + 2 exp B) + 2 exp (L (1 - log L))`, with
`M = exp (L P + E) + exp (2 log 2 · L + E - L²)` (`s052bbE`, `s052bbB` of `S052bTerms`) and
`Z₁ = exp (-exp (ℓ X)) + exp (-(1/2) exp (ℓ (L/2 - 1))) + exp (ℓ (L - n/2))`,
under explicit conditions on `L` and the auxiliary width `X`.

The proof follows the book's Steps 0 to 5 with a different split:
* `k > L`: the number of independent sets alone (`s054I_le_pow` with `ρ₀ = e/L`);
* `k ≤ L`, `c ≤ L - X`: `w ≤ exp (-μ_c) ≤ exp (-exp (ℓ X))` against `a_k ≤ n^L`;
* `k ≤ L`, `L - X < c ≤ L`: `s052bb_main_term`, at most `X + 1` values of `c`;
* `k ≤ L`, `c > L`, `2c ≤ n`: `s052bb_high_term`, a geometric series in `c`;
* `k ≤ L`, `2c > n`: `D ≤ n q^c`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S052bB

open Modal.S054 Finset

/-- `Z₁`, the sum of three tiny terms. -/
noncomputable def s052bbZ (q L X : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-Real.exp (-Real.log q * X)) +
    Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1)))) +
    Real.exp (-Real.log q * (L - (n : ℝ) / 2))

/-- `M`, the bound for one term of the main range. -/
noncomputable def s052bbM (q L X P : ℝ) : ℝ :=
  Real.exp (L * P + s052bbE q L X) + Real.exp (2 * Real.log 2 * L + s052bbE q L X - L ^ 2)

/-! ## Counting -/

/-- At most `X + 1` natural numbers `c` with `L - X < c ≤ L`. -/
lemma s052bb_count_mid (n : ℕ) {L X M : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X) (hM : 0 ≤ M) :
    ∑ c ∈ Icc 1 n, (if L - X < (c : ℝ) ∧ (c : ℝ) ≤ L then M else 0) ≤
      (X + 1) * M := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  have hsub : (Icc 1 n).filter (fun c : ℕ => L - X < (c : ℝ) ∧ (c : ℝ) ≤ L) ⊆
      Icc ⌈L - X⌉₊ ⌊L⌋₊ := by
    intro c hc
    rw [mem_filter] at hc
    exact mem_Icc.2 ⟨Nat.ceil_le.2 hc.2.1.le, Nat.le_floor hc.2.2⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 :
      (((Icc 1 n).filter (fun c : ℕ => L - X < (c : ℝ) ∧ (c : ℝ) ≤ L)).card : ℝ) ≤
      ((⌊L⌋₊ + 1 - ⌈L - X⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
  refine h2.trans ?_
  rcases le_total ⌈L - X⌉₊ (⌊L⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    have := Nat.floor_le hL
    have := Nat.le_ceil (L - X)
    linarith
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero]
    linarith

/-- The geometric tail: `∑_{c > L} r^c ≤ 2 r^{⌊L⌋₊ + 1}` for `0 ≤ r ≤ 1/2`. -/
lemma s052bb_geom (n : ℕ) {L r : ℝ} (hL : 0 ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then r ^ c else 0) ≤ 2 * r ^ (⌊L⌋₊ + 1) := by
  rw [← sum_filter]
  have hsub : (Icc 1 n).filter (fun c : ℕ => L < (c : ℝ)) ⊆ Ico (⌊L⌋₊ + 1) (n + 1) := by
    intro c hc
    rw [mem_filter, mem_Icc] at hc
    have := (Nat.floor_lt hL).2 hc.2
    exact mem_Ico.2 ⟨by omega, by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => pow_nonneg hr0 c).trans ?_
  refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg hr0 (⌊L⌋₊ + 1)
  nlinarith

/-- `r^m ≤ exp (L log r)` for `0 < r ≤ 1` and `m ≥ L`. -/
lemma s052bb_pow_le {r L : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {m : ℕ} (hm : L ≤ m) :
    r ^ m ≤ Real.exp (L * Real.log r) := by
  rw [← Real.exp_log (pow_pos hr0 m), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_nonpos hr0.le hr1
  nlinarith

/-! ## One `k ≤ L` -/

lemma s052bb_a_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} {L : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hkL : (k : ℝ) ≤ L) (hL0 : 0 ≤ L) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp (-Real.log q * L ^ 2) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h2 : q ^ (k ^ 2) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h3 : (n : ℝ) ^ k = Real.exp (k * (-Real.log q * L)) := by
    rw [hnL, ← Real.exp_natCast_mul]
  calc (n.choose k : ℝ) * q ^ (k ^ 2) ≤ (n : ℝ) ^ k * 1 :=
        mul_le_mul h1 h2 (pow_nonneg hq0.le _) (by positivity)
    _ = Real.exp (k * (-Real.log q * L)) := by rw [mul_one, h3]
    _ ≤ Real.exp (-Real.log q * L ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hkL (mul_nonneg hl.le hL0)
        nlinarith

/-- **The sum over `c` for one `k ≤ L`.** -/
lemma s052bb_I_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} {L X P : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkL : (k : ℝ) ≤ L)
    (hL1 : 1 ≤ L) (hX1 : 1 ≤ X) (hXL : 2 * X ≤ L) (hXlog : 2 * X ≤ L * Real.log L)
    (hj : 2 * L ^ 2 ≤ Real.exp (-Real.log q * (X - 1))) (hn2 : 2 * L ≤ n)
    (hLe : 1 ≤ Real.log (L / 2)) (hLl : 3 ≤ L * -Real.log q)
    (hP : ∀ c : ℕ, s054Φ1 ((n : ℝ) * q ^ k / L) + s052bbG ((n : ℝ) * q ^ c / L) ≤ P) :
    s054I q n k ≤ Real.exp (-Real.log q * L ^ 2) * s052bbZ q L X n +
      (X + 1) * s052bbM q L X P + 2 * Real.exp (s052bbB q L) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ0 : 0 < (n : ℝ) * q ^ k / L := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set a := (n.choose k : ℝ) * q ^ (k ^ 2) with ha
  have ha0 : 0 ≤ a := s054_a_nonneg hq0 n k
  have haL := s052bb_a_le hq0 hq1 hnL hkL hL0.le
  rw [← ha] at haL
  set Z := s052bbZ q L X n with hZ
  set M := s052bbM q L X P with hM
  set B := s052bbB q L with hB
  have hρ0 := pow_nonneg hq0.le k
  have hρ1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hZ1 : Real.exp (-Real.exp (-Real.log q * X)) ≤ Z := by
    rw [hZ]; unfold s052bbZ
    have := Real.exp_pos (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1))))
    have := Real.exp_pos (-Real.log q * (L - (n : ℝ) / 2))
    linarith
  have hZ2 : Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1)))) ≤ Z := by
    rw [hZ]; unfold s052bbZ
    have := Real.exp_pos (-Real.exp (-Real.log q * X))
    have := Real.exp_pos (-Real.log q * (L - (n : ℝ) / 2))
    linarith
  have hZ3 : Real.exp (-Real.log q * (L - (n : ℝ) / 2)) ≤ Z := by
    rw [hZ]; unfold s052bbZ
    have := Real.exp_pos (-Real.exp (-Real.log q * X))
    have := Real.exp_pos (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1))))
    linarith
  have hZ0 : 0 ≤ Z := le_trans (Real.exp_pos _).le hZ1
  have hM0 : 0 ≤ M := by rw [hM]; unfold s052bbM; positivity
  -- the pointwise bound
  have hterm : ∀ c ∈ Icc 1 n, a * (s054bin (n - k) (q ^ k) c *
      ((1 - q ^ c) ^ n * s054D q n k c)) ≤
      a * (s054bin (n - k) (q ^ k) c * Z) +
        (if L - X < (c : ℝ) ∧ (c : ℝ) ≤ L then M else 0) +
        (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c else 0) := by
    intro c hcmem
    have hc := (mem_Icc.1 hcmem).1
    have hb0 := s054bin_nonneg (n - k) hρ0 hρ1 c
    have hw0 := s052bb_w_nonneg hq0 hq1 n k c
    have hfirst0 : 0 ≤ a * (s054bin (n - k) (q ^ k) c * Z) := mul_nonneg ha0 (mul_nonneg hb0 hZ0)
    have hi1 : 0 ≤ (if L - X < (c : ℝ) ∧ (c : ℝ) ≤ L then M else 0) := by
      split_ifs
      · exact hM0
      · exact le_rfl
    have hi2 : 0 ≤ (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    -- a weight below `Z` gives the first summand
    have crude : (1 - q ^ c) ^ n * s054D q n k c ≤ Z →
        a * (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤
        a * (s054bin (n - k) (q ^ k) c * Z) := fun hw =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hb0) ha0
    by_cases hc1 : (c : ℝ) ≤ L - X
    · have hw := s052bb_w_le_exp hq0 hq1 n k c
      rw [s052bb_mu_eq hq0 hnL c] at hw
      have h2 : Real.exp (-Real.exp (-Real.log q * (L - c))) ≤
          Real.exp (-Real.exp (-Real.log q * X)) := by
        refine Real.exp_le_exp.2 (neg_le_neg (Real.exp_le_exp.2 ?_))
        exact mul_le_mul_of_nonneg_left (by linarith) hl.le
      linarith [crude (by linarith)]
    · push Not at hc1
      by_cases hc2 : (c : ℝ) ≤ L
      · have hmid : (L - X < (c : ℝ) ∧ (c : ℝ) ≤ L) := ⟨hc1, hc2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmid)]
        have h1 := s052bb_main_term hq0 hq1 hnL hn hk hc hkL hc1 hc2 hL1 hX1 hXL hXlog hj hn2
        rw [← ha] at h1
        have h2 := hP c
        have h3 := s052bb_Φ1_le hγ0
        have h4 : Real.exp (L * (s054Φ1 ((n : ℝ) * q ^ k / L) +
            s052bbG ((n : ℝ) * q ^ c / L)) + s052bbE q L X) ≤
            Real.exp (L * P + s052bbE q L X) :=
          Real.exp_le_exp.2 (by nlinarith)
        have h5 : Real.exp (L * s054Φ1 ((n : ℝ) * q ^ k / L) + s052bbE q L X - L ^ 2) ≤
            Real.exp (2 * Real.log 2 * L + s052bbE q L X - L ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith)
        have h6 : a * (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤ M := by
          rw [hM]; unfold s052bbM; linarith
        linarith
      · push Not at hc2
        have hnot : ¬ (L - X < (c : ℝ) ∧ (c : ℝ) ≤ L) := fun h => by linarith [h.2]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_true hc2)]
        have hgeo : Real.exp (B - (c - L)) = Real.exp (B + L) * Real.exp (-1) ^ c := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
        by_cases h2c : 2 * c ≤ n
        · have h1 := s052bb_high_term hq0 hq1 hnL hn hk hc2 h2c hL0 hLe hLl
          rw [← ha, ← hB, hgeo] at h1
          have h3 : a * (s054bin (n - k) (q ^ k) c *
              Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1))))) ≤
              a * (s054bin (n - k) (q ^ k) c * Z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ2 hb0) ha0
          linarith
        · push Not at h2c
          have hw : (1 - q ^ c) ^ n * s054D q n k c ≤ Z := by
            have he1 : (1 - q ^ c) ^ n ≤ 1 :=
              pow_le_one₀ (by linarith [pow_le_one₀ hq0.le hq1.le (n := c)])
                (by linarith [pow_nonneg hq0.le c])
            have h1 : (1 - q ^ c) ^ n * s054D q n k c ≤ s054D q n k c :=
              mul_le_of_le_one_left (s054D_nonneg hq0 hq1 n k c) he1
            have h2 := s054D_le_mu hq0 hq1 n k c
            rw [s052bb_mu_eq hq0 hnL c] at h2
            have h3 : Real.exp (-Real.log q * (L - c)) ≤
                Real.exp (-Real.log q * (L - (n : ℝ) / 2)) := by
              refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl.le)
              have : (n : ℝ) < 2 * c := by exact_mod_cast h2c
              linarith
            linarith
          have : 0 ≤ Real.exp (B + L) * Real.exp (-1) ^ c := by positivity
          linarith [crude hw]
  rw [s054I_eq, ← ha, mul_sum]
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr : Real.exp (-1) ≤ 1 / 2 := by
    have h1 := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num at h1 ⊢; linarith
  have hgeo := s052bb_geom n hL0.le hr0 hr
  have hpow : Real.exp (-1) ^ (⌊L⌋₊ + 1) ≤ Real.exp (L * Real.log (Real.exp (-1))) :=
    s052bb_pow_le (Real.exp_pos _) (by linarith) (by
      push_cast; linarith [Nat.lt_floor_add_one L])
  rw [Real.log_exp] at hpow
  have hsum3 : ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c
      else 0) ≤ 2 * Real.exp B := by
    have e : ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c
        else 0) = Real.exp (B + L) *
          ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then Real.exp (-1) ^ c else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [e]
    calc Real.exp (B + L) * ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then Real.exp (-1) ^ c else 0)
        ≤ Real.exp (B + L) * (2 * Real.exp (L * -1)) :=
          mul_le_mul_of_nonneg_left (hgeo.trans (by linarith)) (Real.exp_pos _).le
      _ = 2 * Real.exp B := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  calc ∑ c ∈ Icc 1 n, a * (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c))
      ≤ ∑ c ∈ Icc 1 n, (a * (s054bin (n - k) (q ^ k) c * Z) +
          (if L - X < (c : ℝ) ∧ (c : ℝ) ≤ L then M else 0) +
          (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c else 0)) := sum_le_sum hterm
    _ = a * ∑ c ∈ Icc 1 n, s054bin (n - k) (q ^ k) c * Z +
          ∑ c ∈ Icc 1 n, (if L - X < (c : ℝ) ∧ (c : ℝ) ≤ L then M else 0) +
          ∑ c ∈ Icc 1 n, (if L < (c : ℝ) then Real.exp (B + L) * Real.exp (-1) ^ c
            else 0) := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ ≤ Real.exp (-Real.log q * L ^ 2) * Z + (X + 1) * M + 2 * Real.exp B := by
        refine add_le_add (add_le_add ?_ (s052bb_count_mid n hL0.le (by linarith) hM0)) hsum3
        exact mul_le_mul haL (s054_bin_wsum_le _ hρ0 hρ1 _ _ hZ0 fun _ _ => le_rfl)
          (sum_nonneg fun c _ => mul_nonneg (s054bin_nonneg _ hρ0 hρ1 c) hZ0)
          (Real.exp_pos _).le

/-! ## All `k` -/

/-- **The first moment at one size.** -/
theorem s052bb_EY_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} {L X P : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hn : 1 ≤ n)
    (hL1 : 1 ≤ L) (hX1 : 1 ≤ X) (hXL : 2 * X ≤ L) (hXlog : 2 * X ≤ L * Real.log L)
    (hj : 2 * L ^ 2 ≤ Real.exp (-Real.log q * (X - 1))) (hn2 : 2 * L ≤ n)
    (hLe : 1 ≤ Real.log (L / 2)) (hLl : 3 ≤ L * -Real.log q) (hLe2 : 2 * Real.exp 1 ≤ L)
    (hP : ∀ k c : ℕ, s054Φ1 ((n : ℝ) * q ^ k / L) + s052bbG ((n : ℝ) * q ^ c / L) ≤ P) :
    s054EY q n ≤ L * (Real.exp (-Real.log q * L ^ 2) * s052bbZ q L X n +
      (X + 1) * s052bbM q L X P + 2 * Real.exp (s052bbB q L)) +
      2 * Real.exp (L * (1 - Real.log L)) := by
  have hL0 : 0 < L := by linarith
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  set V := Real.exp (-Real.log q * L ^ 2) * s052bbZ q L X n +
      (X + 1) * s052bbM q L X P + 2 * Real.exp (s052bbB q L) with hV
  set ρ0 := Real.exp 1 / L with hρ0
  have hρpos : 0 < ρ0 := by positivity
  have hρhalf : ρ0 ≤ 1 / 2 := by
    rw [hρ0, div_le_iff₀ hL0]; linarith
  have hk_le : ∀ k ∈ Icc 1 n, s054I q n k ≤
      (if (k : ℝ) ≤ L then V else 0) + (if L < (k : ℝ) then ρ0 ^ k else 0) := by
    intro k hkmem
    have hk := (mem_Icc.1 hkmem).1
    by_cases hkL : (k : ℝ) ≤ L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkL),
        ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 hkL)), add_zero]
      exact s052bb_I_le hq0 hq1 hnL hn hk hkL hL1 hX1 hXL hXlog hj hn2 hLe hLl (hP k)
    · push Not at hkL
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 hkL)),
        ite_eq_left_of_eq_true _ _ (eq_true hkL), zero_add]
      refine s054I_le_pow hq0 hq1 hn hk ?_
      have h1 : (n : ℝ) * q ^ k ≤ 1 := by
        rw [s052bb_mu_eq hq0 hnL k, ← Real.exp_zero]
        exact Real.exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith))
      have h2 : Real.exp 1 ≤ ρ0 * k := by
        rw [hρ0, div_mul_eq_mul_div, le_div_iff₀ hL0]
        exact mul_le_mul_of_nonneg_left hkL.le (Real.exp_pos 1).le
      have := Real.exp_pos 1
      nlinarith
  have hV0 : 0 ≤ V := by
    rw [hV]; unfold s052bbZ s052bbM
    have : 0 ≤ X + 1 := by linarith
    positivity
  have hpow : ρ0 ^ (⌊L⌋₊ + 1) ≤ Real.exp (L * Real.log ρ0) :=
    s052bb_pow_le hρpos (by linarith) (by push_cast; linarith [Nat.lt_floor_add_one L])
  have hlogρ : Real.log ρ0 = 1 - Real.log L := by
    rw [hρ0, Real.log_div (Real.exp_pos 1).ne' hL0.ne', Real.log_exp]
  rw [hlogρ] at hpow
  unfold s054EY
  calc ∑ k ∈ Icc 1 n, s054I q n k
      ≤ ∑ k ∈ Icc 1 n, ((if (k : ℝ) ≤ L then V else 0) +
          (if L < (k : ℝ) then ρ0 ^ k else 0)) := sum_le_sum hk_le
    _ = ∑ k ∈ Icc 1 n, (if (k : ℝ) ≤ L then V else 0) +
          ∑ k ∈ Icc 1 n, (if L < (k : ℝ) then ρ0 ^ k else 0) := sum_add_distrib
    _ ≤ L * V + 2 * ρ0 ^ (⌊L⌋₊ + 1) :=
        add_le_add (s054_count n hL0.le hV0) (s052bb_geom n hL0.le hρpos.le hρhalf)
    _ ≤ L * V + 2 * Real.exp (L * (1 - Real.log L)) := by linarith

end Modal.S052bB
