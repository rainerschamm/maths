import Maths.Random.S044BFixed
import Maths.Random.S044BPoint

/-!
# S44 (monograph Theorem 7.10) for frame `48623`: the sizes and the limit

The book's sizes: `ks` (the book's `k*`) with `(9/10) q L < n q^ks ≤ (9/10) L`; `kr` (the book's
`k_r`) with `q ks < n q^kr ≤ ks`; `M = ⌊n^{ω'}⌋` candidates with `ω' = (1 + ω)/2`,
`ω = 1 - (1-q)/ln(1/q)` (here `s = (1-q)/ln(1/q)`, `ω = 1 - s`, `ω' = 1 - s/2`).

* `s044b_pr_succ_ge'`: a candidate is successful with probability at least
  `(4/5) (q e^{1-q})^ks / (e √ks)` (the book: `n^{-ω}/(4√L)`; note `(q e^{1-q})^L = n^{-ω}`,
  `s044b_beta_pow`).
* `s044b_final_fixed`: for fixed `n`, under explicit inequalities between `n`, `L` and the
  sizes, `Pr(no 48623-partition) ≤ ε`.
* `s044b_ev_sizes`, `s044b_eventually`: the inequalities hold for all large `n`.
* `s044b_book_candidate`: the book's bound `n^{-ω}/(4√L)` for one candidate, for large `n`.
-/

namespace Modal.S044B

open Modal Modal.Random Finset Filter Topology

variable {p : ℝ}

/-- The exponent `s = (1-q)/ln(1/q)`; the book's `ω` is `1 - s`. -/
noncomputable def s044b_s (p : ℝ) : ℝ := p / Real.log (1 / (1 - p))

/-- The size `k*` of the cluster of `t`. -/
noncomputable def s044b_ks (p : ℝ) (n : ℕ) : ℕ := rhoN p (9 / 10 * (1 - p)) n

/-- The size `k_r` of a candidate. -/
noncomputable def s044b_kr (p : ℝ) (n : ℕ) : ℕ :=
  rhoN p ((1 - p) * s044b_ks p n / coverL p n) n

/-- The number of candidates, `⌊n^{ω'}⌋`. -/
noncomputable def s044b_M (p : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 - s044b_s p / 2)⌋₊

lemma s044b_s_pos_lt (hp0 : 0 < p) (hp1 : p < 1) : 0 < s044b_s p ∧ s044b_s p < 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have h1 : Real.log (1 - p) < -p := by
    have := Real.log_lt_sub_one_of_pos hq0 (by linarith)
    linarith
  have h2 : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by rw [one_div, Real.log_inv]
  have h3 : p < Real.log (1 / (1 - p)) := by rw [h2]; linarith
  unfold s044b_s
  exact ⟨div_pos hp0 (by linarith), (div_lt_one (by linarith)).2 h3⟩

/-- `q^{cL} = n^{-c}`. -/
lemma s044b_qpow (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (1 - p) ^ (c * coverL p n) = (n : ℝ) ^ (-c) := by
  have hq0 : 0 < 1 - p := by linarith
  rw [mul_comm, Real.rpow_mul hq0.le, qpow_coverL hp0 hp1 hn, Real.inv_rpow (Nat.cast_nonneg n),
    ← Real.rpow_neg (Nat.cast_nonneg n)]

/-- `q < n q^k` forces `k < L + 1`. -/
lemma s044b_lt_L (hp0 : 0 < p) (hp1 : p < 1) {n k : ℕ} (hn : 0 < n)
    (h : 1 - p < n * (1 - p) ^ k) : (k : ℝ) < coverL p n + 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 - p) ^ (coverL p n + 1) = (n : ℝ)⁻¹ * (1 - p) := by
    rw [Real.rpow_add hq0, Real.rpow_one, qpow_coverL hp0 hp1 hn]
  have h2 : (1 - p) ^ (coverL p n + 1) < (1 - p) ^ (k : ℝ) := by
    rw [h1, Real.rpow_natCast, inv_mul_lt_iff₀ hn0]
    exact h
  exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one hq0 hq1).1 h2

/-- `(q e^{1-q})^L = n^{s-1} = n^{-ω}`. -/
lemma s044b_beta_pow (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 0 < n) :
    ((1 - p) * Real.exp (1 - (1 - p))) ^ coverL p n = (n : ℝ) ^ (s044b_s p - 1) := by
  have hq0 : 0 < 1 - p := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.exp (1 - (1 - p)) ^ coverL p n = (n : ℝ) ^ s044b_s p := by
    rw [← Real.exp_mul, Real.rpow_def_of_pos hn0]
    congr 1
    unfold coverL Real.logb s044b_s
    ring
  rw [Real.mul_rpow hq0.le (Real.exp_pos _).le, qpow_coverL hp0 hp1 hn, h1,
    Real.rpow_sub_one hn0.ne']
  field_simp

/-- `(L + 1)^k ≤ δ n^a` for all large `n`. -/
lemma s044b_ev_log (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (coverL p n + 1) ^ k ≤ δ * (n : ℝ) ^ a := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb
  set c : ℝ := 1 / Real.log (1 / (1 - p)) + 1 with hc
  have hc0 : 0 < c := by positivity
  have ht : Tendsto (fun x : ℝ => Real.log x ^ (k : ℝ) / x ^ a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero
  have ht' := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpos : 0 < δ / c ^ k := by positivity
  filter_upwards [(tendsto_order.1 ht').2 _ hpos, eventually_ge_atTop 3] with n hn hn3
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlog1 : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : Real.exp 1 ≤ n := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hL : coverL p n + 1 ≤ c * Real.log n := by
    have e : coverL p n = 1 / Real.log (1 / (1 - p)) * Real.log n := by
      unfold coverL Real.logb; ring
    rw [e, hc]; nlinarith
  have hL0 : 0 ≤ coverL p n + 1 := by
    have : 0 ≤ coverL p n := by
      unfold coverL
      exact Real.logb_nonneg hb (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn0 a
  simp only [Function.comp_apply, Real.rpow_natCast] at hn
  rw [div_lt_div_iff₀ hna (by positivity)] at hn
  calc (coverL p n + 1) ^ k ≤ (c * Real.log n) ^ k := pow_le_pow_left₀ hL0 hL k
    _ = Real.log n ^ k * c ^ k := by rw [mul_pow]; ring
    _ ≤ δ * (n : ℝ) ^ a := hn.le

/-- **A candidate is successful** with probability at least `(4/5)(q e^{1-q})^ks/(e√ks)`. -/
theorem s044b_pr_succ_ge' (hp0 : 0 < p) (hp1 : p < 1) {n kr M ks j : ℕ} (hks : 1 ≤ ks)
    (htot : M * kr + ks ≤ n) (hB : ((M * kr + ks : ℕ) : ℝ) * ks ≤ n / 40)
    (hlo : (1 - p) * ks < n * (1 - p) ^ kr) (hhi : (n : ℝ) * (1 - p) ^ kr ≤ ks) (hj : j < M) :
    4 / 5 * (((1 - p) * Real.exp (1 - (1 - p))) ^ ks / (Real.exp 1 * √ks)) ≤
      pr p (s044b_Succ (n := n) kr M ks j) := by
  have hq0 : 0 < 1 - p := by linarith
  have hM : M * kr ≤ n := by omega
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hksR : (1 : ℝ) ≤ ks := by exact_mod_cast hks
  have hBks : (ks : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left ks (M * kr)
  have hBM : (M : ℝ) * kr ≤ ((M * kr + ks : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (M * kr) ks
  have hBn : ((M * kr + ks : ℕ) : ℝ) ≤ n := by exact_mod_cast htot
  have hN1 : ((n - M * kr - ks : ℕ) : ℝ) = n - ((M * kr + ks : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub htot]
  generalize ((M * kr + ks : ℕ) : ℝ) = B at hB hBks hBM hBn hN1
  have hB0 : 0 ≤ B := by linarith
  set w : ℝ := (1 - p) ^ kr with hw
  have hw0 : 0 < w := pow_pos hq0 _
  have hBk : B * ks ≤ n / 40 := hB
  have hkk : (ks : ℝ) * ks ≤ n / 40 := by nlinarith
  have hkw : (ks : ℝ) * (n * w) ≤ n / 40 := by nlinarith
  have hksw : (ks : ℝ) * w ≤ 1 / 40 := by
    have : (ks : ℝ) * w * n ≤ 1 / 40 * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  have hw40 : w ≤ 1 / 40 := by nlinarith
  have hMw : (M : ℝ) * kr * w ≤ 1 / 40 := by
    have h1 : (M : ℝ) * kr * (n * w) ≤ B * ks :=
      mul_le_mul hBM hhi (by positivity) hB0
    have : (M : ℝ) * kr * w * n ≤ 1 / 40 * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  set d : ℝ := B / n with hd
  have hd0 : 0 ≤ d := by positivity
  have hdn : d * n = B := by rw [hd]; field_simp
  have hd1 : d ≤ 1 := by rw [hd, div_le_one hn0]; exact hBn
  have hksd : (ks : ℝ) * d ≤ 1 / 40 := by
    have : (ks : ℝ) * d * n ≤ 1 / 40 * n := by
      calc (ks : ℝ) * d * n = B * ks := by rw [mul_assoc, hdn]; ring
        _ ≤ 1 / 40 * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  have hNB : (n : ℝ) - B = n * (1 - d) := by rw [mul_sub, mul_one, mul_comm, hdn]
  have hpt := s044b_point (N := n - M * kr) (k := ks) (w := w) (q := 1 - p) (d := d) hks
    (by omega) hq0 hw0.le (by linarith) hd0 (by linarith) (by linarith)
    (by
      rw [hN1, hNB]
      have : (1 - p) * ks * (1 - d) ≤ n * w * (1 - d) :=
        mul_le_mul_of_nonneg_right hlo.le (by linarith)
      linarith)
    (by
      rw [hN1]
      have : B * w ≥ 0 := by positivity
      linarith)
  have hmain := s044b_pr_succ_ge (p := p) (n := n) hp0.le hp1.le (ks := ks) hM hj
  refine le_trans ?_ hmain
  set Y : ℝ := ((1 - p) * Real.exp (1 - (1 - p))) ^ ks / (Real.exp 1 * √ks) with hY
  have hY0 : 0 ≤ Y := by positivity
  set bin : ℝ := ((n - M * kr).choose ks : ℝ) * ((1 - p) ^ kr) ^ ks *
      (1 - (1 - p) ^ kr) ^ (n - M * kr - ks) with hbin
  have h1 : Y * ((39 / 40) * (19 / 20)) ≤ bin := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hY0) hpt
    refine mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hbin0 : 0 ≤ bin := le_trans (by positivity) h1
  calc 4 / 5 * Y ≤ 39 / 40 * (Y * ((39 / 40) * (19 / 20))) := by nlinarith
    _ ≤ (1 - M * kr * w) * bin := mul_le_mul (by linarith) h1 (by positivity) (by linarith)

/-- **The bound for fixed `n`**, under explicit inequalities between `n`, `L` and the sizes. -/
theorem s044b_final_fixed (hp0 : 0 < p) (hp1 : p < 1) {n ks kr M : ℕ} {ε δ A : ℝ}
    (hδ1 : δ ≤ 1 / 40) (hδ2 : δ ≤ ε / 6) (hA : Real.exp (-A) ≤ ε / 6)
    (hL1 : 400 ≤ (1 - p) * coverL p n) (hL2 : 3000 ≤ ε * ((1 - p) * coverL p n))
    (hks1 : 1 ≤ ks) (hksL : (ks : ℝ) ≤ coverL p n + 1)
    (hUt_lo : 9 / 10 * (1 - p) * coverL p n < n * (1 - p) ^ ks)
    (hUt_hi : (n : ℝ) * (1 - p) ^ ks ≤ 9 / 10 * coverL p n)
    (hkr1 : 1 ≤ kr) (hkrL : (kr : ℝ) ≤ coverL p n + 1)
    (hUr_lo : (1 - p) * ks < n * (1 - p) ^ kr) (hUr_hi : (n : ℝ) * (1 - p) ^ kr ≤ ks)
    (hXM : (n : ℝ) ^ (1 - s044b_s p / 2) / 2 ≤ M)
    (htot : M * kr + ks ≤ n) (hB : ((M * kr + ks : ℕ) : ℝ) * (coverL p n + 1) ≤ δ * n)
    (hE2 : 16 * (coverL p n + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 20))
    (hE3 : 3 * (coverL p n + 1) ≤ ε / 6 * (n : ℝ) ^ (2 / 5 * (1 - p)))
    (hE6 : 2 ≤ (n : ℝ) ^ (2 / 5 * (1 - p)))
    (hE4 : (coverL p n + 1) * A ≤
      2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) * (n : ℝ) ^ (s044b_s p / 2)) :
    pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 4 48623)) ≤ ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqa := s044b_qpow hp0 hp1 hn (2 / 5 * (1 - p))
  have hqb := s044b_qpow hp0 hp1 hn (19 / 20)
  have hqc := s044b_qpow hp0 hp1 hn 2
  have hβL := s044b_beta_pow hp0 hp1 hn
  generalize coverL p n = L at *
  have hL0 : 0 < L := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  have hqL : (1 - p) * L ≤ L := mul_le_of_le_one_left hL0.le hq1.le
  have hε : 0 < ε := by
    by_contra h
    rw [not_lt] at h
    have : ε * ((1 - p) * L) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (by linarith only [hL1])
    linarith only [this, hL2]
  have hεL : 3000 ≤ ε * L := hL2.trans (mul_le_mul_of_nonneg_left hqL hε.le)
  have hL400 : 400 ≤ L := hL1.trans hqL
  have hksR : (1 : ℝ) ≤ ks := by exact_mod_cast hks1
  have hBks : (ks : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left ks (M * kr)
  have hBcast : ((M * kr : ℕ) : ℝ) + ks = ((M * kr + ks : ℕ) : ℝ) := by push_cast; ring
  have hN1 : ((n - M * kr - ks : ℕ) : ℝ) = n - ((M * kr + ks : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub htot]
  have hB0 : (0 : ℝ) ≤ ((M * kr + ks : ℕ) : ℝ) := Nat.cast_nonneg _
  have hδn : δ * n ≤ n / 40 := by
    have := mul_le_mul_of_nonneg_right hδ1 hn0.le
    linarith only [this]
  have hεn : δ * n ≤ ε / 6 * n := mul_le_mul_of_nonneg_right hδ2 hn0.le
  have hBk40 : ((M * kr + ks : ℕ) : ℝ) * ks ≤ n / 40 := by
    have h1 := mul_le_mul_of_nonneg_left hksL hB0
    linarith only [h1, hB, hδn]
  have hnone := s044b_pr_none_le (p := p) (n := n) hp0.le hp1.le kr M ks
    (ρ := 4 / 5 * (((1 - p) * Real.exp (1 - (1 - p))) ^ ks / (Real.exp 1 * √ks)))
    fun j hj => s044b_pr_succ_ge' hp0 hp1 hks1 htot hBk40 hUr_lo hUr_hi hj
  set cl := ⌈2 / 5 * (1 - p) * L⌉₊ with hcl
  set ch := ⌊19 / 20 * L⌋₊ with hch
  set m := ⌈2 * L⌉₊ with hm
  have hqLpos : 0 < (1 - p) * L := by linarith only [hL1]
  have hcl_lo : 2 / 5 * (1 - p) * L ≤ cl := Nat.le_ceil _
  have hcl_hi : (cl : ℝ) < 2 / 5 * (1 - p) * L + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hqLpos])
  have hch_hi : (ch : ℝ) ≤ 19 / 20 * L := Nat.floor_le (by linarith only [hL0])
  have hch_lo : 19 / 20 * L - 1 < ch := Nat.sub_one_lt_floor _
  have hm_lo : 2 * L ≤ m := Nat.le_ceil _
  have hm_hi : (m : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith only [hL0])
  have hcl1 : 1 ≤ cl := by
    have : (1 : ℝ) ≤ cl := by linarith only [hcl_lo, hL1]
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith only [hm_lo, hL400]
    exact_mod_cast this
  have hmain := s044b_pr_not_maps_le (p := p) (n := n) hp0 hp1 (kr := kr) (M := M) (ks := ks)
    (m := m) (cl := cl) (ch := ch) hkr1 hks1 hm1 hcl1 (by omega)
  rw [hN1, hBcast] at hmain
  clear hN1 hBcast hBk40
  generalize ((M * kr + ks : ℕ) : ℝ) = B at hB hBks hmain hB0
  clear_value cl ch m
  have hB1 : 1 ≤ B := hksR.trans hBks
  have hBle : B ≤ B * (L + 1) := le_mul_of_one_le_right hB0 (by linarith only [hL0])
  have hLle : L + 1 ≤ B * (L + 1) := le_mul_of_one_le_left (by linarith only [hL0]) hB1
  have hBn : B ≤ n / 40 := (hBle.trans hB).trans hδn
  have hLn : L + 1 ≤ n / 40 := (hLle.trans hB).trans hδn
  have hqks0 : 0 < (1 - p) ^ ks := pow_pos hq0 _
  -- the mean of `|C|`
  have hμ_hi : (n - B) * (1 - p) ^ ks ≤ 9 / 10 * L := by
    have : (n - B) * (1 - p) ^ ks ≤ n * (1 - p) ^ ks :=
      mul_le_mul_of_nonneg_right (by linarith only [hB0]) hqks0.le
    exact this.trans hUt_hi
  have hμ_lo : 39 / 40 * (9 / 10 * (1 - p) * L) ≤ (n - B) * (1 - p) ^ ks := by
    have h1 : 39 / 40 * n * (1 - p) ^ ks ≤ (n - B) * (1 - p) ^ ks :=
      mul_le_mul_of_nonneg_right (by linarith only [hBn]) hqks0.le
    linarith only [h1, hUt_lo]
  -- the powers of `q`
  have hna0 : 0 < (n : ℝ) ^ (2 / 5 * (1 - p)) := Real.rpow_pos_of_pos hn0 _
  have hqcl : (1 - p) ^ cl ≤ ((n : ℝ) ^ (2 / 5 * (1 - p)))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le, ← hqa]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith only [hcl_lo])
  have hqch : (n : ℝ) ^ (-((19 : ℝ) / 20)) ≤ (1 - p) ^ ch := by
    rw [← Real.rpow_natCast, ← hqb]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hch_hi
  have hqm : (1 - p) ^ m ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hn0.le, Real.rpow_two]
    rw [← Real.rpow_natCast, ← h1, ← hqc]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hm_lo
  have hsplit : (n : ℝ) * (n : ℝ) ^ (-((19 : ℝ) / 20)) = (n : ℝ) ^ ((1 : ℝ) / 20) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ), ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  have hn19 : 0 < (n : ℝ) ^ (-((19 : ℝ) / 20)) := Real.rpow_pos_of_pos hn0 _
  have harg3 : (1 - p) ^ cl ≤ 1 / 2 := by
    refine hqcl.trans ?_
    rw [inv_le_comm₀ hna0 (by norm_num)]
    linarith only [hE6]
  have harg4 : 4 * (m : ℝ) ≤ (n - B - ch) * (1 - p) ^ ch := by
    have h1 : (n : ℝ) / 2 ≤ n - B - ch := by linarith only [hBn, hch_hi, hLn]
    have h2 : (n : ℝ) / 2 * (n : ℝ) ^ (-((19 : ℝ) / 20)) ≤ (n - B - ch) * (1 - p) ^ ch :=
      mul_le_mul h1 hqch hn19.le (by linarith only [h1, hn0])
    have h3 : (n : ℝ) / 2 * (n : ℝ) ^ (-((19 : ℝ) / 20)) = (n : ℝ) ^ ((1 : ℝ) / 20) / 2 := by
      rw [← hsplit]; ring
    linarith only [h2, h3, hm_hi, hE2]
  have hmain' := hmain (by linarith only [hcl_hi, hμ_lo, hL1])
    (by linarith only [hμ_hi, hch_lo, hL400]) harg3 harg4
  clear hmain
  refine hmain'.trans ?_
  clear hmain'
  -- the candidates
  have hT1 : pr p (fun x => ∀ j ∈ range M, ¬ s044b_Succ (n := n) kr M ks j x) ≤ ε / 6 := by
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
    have hsq0 : 0 < √(ks : ℝ) := Real.sqrt_pos.2 (by linarith only [hksR])
    have hns0 : 0 < (n : ℝ) ^ (s044b_s p - 1) := Real.rpow_pos_of_pos hn0 _
    have hL1pos : 0 < L + 1 := by linarith only [hL0]
    have he0 := Real.exp_pos 1
    have hρ : 4 / 5 * (β * (n : ℝ) ^ (s044b_s p - 1) / (Real.exp 1 * (L + 1))) ≤
        4 / 5 * (β ^ ks / (Real.exp 1 * √ks)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact div_le_div₀ (pow_nonneg hβ0.le _) hβks (mul_pos he0 hsq0)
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
  have hT2 : B * (1 - p) ^ ks ≤ ε / 6 := by
    have h1 : B * (1 - p) ^ ks * n ≤ B * (9 / 10 * L) := by
      calc B * (1 - p) ^ ks * n = B * (n * (1 - p) ^ ks) := by ring
        _ ≤ B * (9 / 10 * L) := mul_le_mul_of_nonneg_left hUt_hi hB0
    have h2 : B * (1 - p) ^ ks * n ≤ ε / 6 * n := by
      linarith only [h1, hB, hεn, hB0, mul_nonneg hB0 hL0.le]
    exact le_of_mul_le_mul_right h2 hn0
  have hμ0 : 0 < (n - B) * (1 - p) ^ ks := by linarith only [hμ_lo, hqLpos]
  have hT3 : 400 / ((n - B) * (1 - p) ^ ks) ≤ ε / 6 := by
    rw [div_le_iff₀ hμ0]
    have := mul_le_mul_of_nonneg_left hμ_lo hε.le
    linarith only [this, hL2]
  have hT4 : ((kr : ℝ) + ks + ch) * (1 - p) ^ cl ≤ ε / 6 := by
    have h1 : (kr : ℝ) + ks + ch ≤ 3 * (L + 1) := by
      linarith only [hkrL, hksL, hch_hi, hL0]
    calc ((kr : ℝ) + ks + ch) * (1 - p) ^ cl
        ≤ 3 * (L + 1) * ((n : ℝ) ^ (2 / 5 * (1 - p)))⁻¹ :=
          mul_le_mul h1 hqcl (pow_nonneg hq0.le _) (by linarith only [hL0])
      _ ≤ ε / 6 * (n : ℝ) ^ (2 / 5 * (1 - p)) * ((n : ℝ) ^ (2 / 5 * (1 - p)))⁻¹ :=
          mul_le_mul_of_nonneg_right hE3 (inv_nonneg.2 hna0.le)
      _ = ε / 6 := by field_simp
  have hmR : (0 : ℝ) < m := by linarith only [hm_lo, hL0]
  have hT5 : 1 / (m : ℝ) ≤ ε / 6 := by
    rw [div_le_iff₀ hmR]
    have := mul_le_mul_of_nonneg_left hm_lo hε.le
    linarith only [this, hεL]
  have hT6 : (n : ℝ) * (1 - p) ^ m + n * (1 - p) ^ m ≤ ε / 6 := by
    have h1 : (n : ℝ) * (1 - p) ^ m ≤ 1 / n := by
      calc (n : ℝ) * (1 - p) ^ m ≤ n * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hqm hn0.le
        _ = 1 / n := by field_simp
    have h2 : 1 / (n : ℝ) ≤ ε / 12 := by
      rw [div_le_iff₀ hn0]
      have := mul_le_mul_of_nonneg_left hLn hε.le
      linarith only [this, hεL, hε]
    linarith only [h1, h2]
  linarith only [hT1, hT2, hT3, hT4, hT5, hT6]

/-- The size `ks`: `(9/10) q L < n q^ks ≤ (9/10) L`, and `1 ≤ ks < L + 1`. -/
lemma s044b_ks_spec (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hL : 10 / 9 ≤ coverL p n)
    (hLn : coverL p n + 1 ≤ n) :
    1 ≤ s044b_ks p n ∧ (s044b_ks p n : ℝ) < coverL p n + 1 ∧
      9 / 10 * (1 - p) * coverL p n < n * (1 - p) ^ s044b_ks p n ∧
      (n : ℝ) * (1 - p) ^ s044b_ks p n ≤ 9 / 10 * coverL p n := by
  have hq0 : 0 < 1 - p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hn0
  have e : 9 / 10 * (1 - p) * coverL p n / (1 - p) = 9 / 10 * coverL p n := by field_simp
  have hks := rhoN_spec hp0 hp1 (γ := 9 / 10 * (1 - p)) (n := n)
    (mul_pos (by positivity) (by linarith)) (by rw [e]; linarith)
  rw [e] at hks
  have hlo : 9 / 10 * (1 - p) * coverL p n < n * (1 - p) ^ s044b_ks p n := hks.1
  have hhi : (n : ℝ) * (1 - p) ^ s044b_ks p n ≤ 9 / 10 * coverL p n := hks.2
  refine ⟨?_, s044b_lt_L hp0 hp1 hn (lt_of_le_of_lt ?_ hlo), hlo, hhi⟩
  · by_contra h
    have h0 : s044b_ks p n = 0 := by omega
    rw [h0, pow_zero, mul_one] at hhi
    linarith
  · have := mul_le_mul_of_nonneg_left hL hq0.le
    linarith

/-- The size `kr`: `q ks < n q^kr ≤ ks`, and `1 ≤ kr < L + 1`. -/
lemma s044b_kr_spec (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hL : 10 / 9 ≤ coverL p n)
    (hLn : coverL p n + 1 ≤ n) :
    1 ≤ s044b_kr p n ∧ (s044b_kr p n : ℝ) < coverL p n + 1 ∧
      (1 - p) * s044b_ks p n < n * (1 - p) ^ s044b_kr p n ∧
      (n : ℝ) * (1 - p) ^ s044b_kr p n ≤ s044b_ks p n := by
  have hq0 : 0 < 1 - p := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hn0
  obtain ⟨hks1, hksL, -, -⟩ := s044b_ks_spec hp0 hp1 hL hLn
  have hksR : (1 : ℝ) ≤ s044b_ks p n := by exact_mod_cast hks1
  have hL0 : coverL p n ≠ 0 := by linarith
  have hγ : (1 - p) * s044b_ks p n / coverL p n * coverL p n = (1 - p) * s044b_ks p n := by
    field_simp
  have e : (1 - p) * s044b_ks p n / (1 - p) = s044b_ks p n := by field_simp
  have hkr := rhoN_spec hp0 hp1 (γ := (1 - p) * s044b_ks p n / coverL p n) (n := n)
    (by rw [hγ]; exact mul_pos hq0 (by linarith)) (by rw [hγ, e]; linarith)
  rw [hγ, e] at hkr
  have hlo : (1 - p) * s044b_ks p n < n * (1 - p) ^ s044b_kr p n := hkr.1
  have hhi : (n : ℝ) * (1 - p) ^ s044b_kr p n ≤ s044b_ks p n := hkr.2
  refine ⟨?_, s044b_lt_L hp0 hp1 hn (lt_of_le_of_lt ?_ hlo), hlo, hhi⟩
  · by_contra h
    have h0 : s044b_kr p n = 0 := by omega
    rw [h0, pow_zero, mul_one] at hhi
    linarith
  · have := mul_le_mul_of_nonneg_left hksR hq0.le
    linarith

/-- **The sizes for large `n`**: for every `0 < δ ≤ 1/40`, eventually `q L ≥ 400`, the sizes
`ks`, `kr` are as in the book, `M ≥ n^{ω'}/2`, and `(M kr + ks)(L + 1) ≤ δ n`. -/
theorem s044b_ev_sizes (hp0 : 0 < p) (hp1 : p < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 40) :
    ∀ᶠ n : ℕ in atTop, 400 ≤ (1 - p) * coverL p n ∧
      (1 ≤ s044b_ks p n ∧ (s044b_ks p n : ℝ) < coverL p n + 1 ∧
        9 / 10 * (1 - p) * coverL p n < n * (1 - p) ^ s044b_ks p n ∧
        (n : ℝ) * (1 - p) ^ s044b_ks p n ≤ 9 / 10 * coverL p n) ∧
      (1 ≤ s044b_kr p n ∧ (s044b_kr p n : ℝ) < coverL p n + 1 ∧
        (1 - p) * s044b_ks p n < n * (1 - p) ^ s044b_kr p n ∧
        (n : ℝ) * (1 - p) ^ s044b_kr p n ≤ s044b_ks p n) ∧
      (n : ℝ) ^ (1 - s044b_s p / 2) / 2 ≤ s044b_M p n ∧
      s044b_M p n * s044b_kr p n + s044b_ks p n ≤ n ∧
      ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) * (coverL p n + 1) ≤ δ * n := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  obtain ⟨hs0, hs1⟩ := s044b_s_pos_lt hp0 hp1
  have hX : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - s044b_s p / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_coverL hp0 hp1).eventually_ge_atTop (400 / (1 - p)),
    s044b_ev_log hp0 hp1 (a := s044b_s p / 2) (by linarith) 2 (δ := δ / 2) (by linarith),
    hX.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hF1 hF2 hF3 hn1
  have hn : 0 < n := hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 400 ≤ (1 - p) * coverL p n := by
    rw [div_le_iff₀ hq0] at hF1; linarith only [hF1]
  have hL0 : 0 < coverL p n := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  have hqL : (1 - p) * coverL p n ≤ coverL p n := mul_le_of_le_one_left hL0.le hq1.le
  have hXdef : (n : ℝ) ^ (1 - s044b_s p / 2) * (n : ℝ) ^ (s044b_s p / 2) = n := by
    rw [← Real.rpow_add hn0]
    have : 1 - s044b_s p / 2 + s044b_s p / 2 = 1 := by ring
    rw [this, Real.rpow_one]
  have hMX : (s044b_M p n : ℝ) ≤ (n : ℝ) ^ (1 - s044b_s p / 2) :=
    Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hXM' : (n : ℝ) ^ (1 - s044b_s p / 2) - 1 < s044b_M p n := Nat.sub_one_lt_floor _
  have hns0 : 0 < (n : ℝ) ^ (s044b_s p / 2) := Real.rpow_pos_of_pos hn0 _
  -- `(L + 1)² (X + 1) ≤ δ n`
  have hEF1 : (coverL p n + 1) ^ 2 * ((n : ℝ) ^ (1 - s044b_s p / 2) + 1) ≤ δ * n := by
    calc (coverL p n + 1) ^ 2 * ((n : ℝ) ^ (1 - s044b_s p / 2) + 1)
        ≤ δ / 2 * (n : ℝ) ^ (s044b_s p / 2) * (2 * (n : ℝ) ^ (1 - s044b_s p / 2)) :=
          mul_le_mul hF2 (by linarith only [hF3]) (by linarith only [hF3]) (by positivity)
      _ = δ * ((n : ℝ) ^ (1 - s044b_s p / 2) * (n : ℝ) ^ (s044b_s p / 2)) := by ring
      _ = δ * n := by rw [hXdef]
  have h3 : δ * n ≤ 1 / 40 * n := mul_le_mul_of_nonneg_right hδ1 hn0.le
  have hLn : coverL p n + 1 ≤ n := by
    have h1 : coverL p n + 1 ≤ (coverL p n + 1) ^ 2 := by nlinarith only [hL0]
    have h2 : (coverL p n + 1) ^ 2 ≤
        (coverL p n + 1) ^ 2 * ((n : ℝ) ^ (1 - s044b_s p / 2) + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith only [hF3])
    linarith only [h1, h2, h3, hEF1, hn0]
  have hks := s044b_ks_spec hp0 hp1 (by linarith only [hL1, hqL]) hLn
  have hkr := s044b_kr_spec hp0 hp1 (by linarith only [hL1, hqL]) hLn
  obtain ⟨hks1, hksL, hks_lo, hks_hi⟩ := hks
  obtain ⟨hkr1, hkrL, hkr_lo, hkr_hi⟩ := hkr
  have hBle : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) ≤
      ((n : ℝ) ^ (1 - s044b_s p / 2) + 1) * (coverL p n + 1) := by
    push_cast
    have : (s044b_M p n : ℝ) * s044b_kr p n ≤
        (n : ℝ) ^ (1 - s044b_s p / 2) * (coverL p n + 1) :=
      mul_le_mul hMX hkrL.le (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
    linarith only [this, hksL]
  have hB : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) * (coverL p n + 1) ≤
      δ * n := by
    calc _ ≤ ((n : ℝ) ^ (1 - s044b_s p / 2) + 1) * (coverL p n + 1) * (coverL p n + 1) :=
          mul_le_mul_of_nonneg_right hBle (by linarith only [hL0])
      _ = (coverL p n + 1) ^ 2 * ((n : ℝ) ^ (1 - s044b_s p / 2) + 1) := by ring
      _ ≤ δ * n := hEF1
  have htot : s044b_M p n * s044b_kr p n + s044b_ks p n ≤ n := by
    have h1 : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) ≤
        ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) * (coverL p n + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hL0])
    have h2 : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) ≤ n := by
      linarith only [h1, hB, h3, hn0]
    exact_mod_cast h2
  exact ⟨hL1, ⟨hks1, hksL, hks_lo, hks_hi⟩, ⟨hkr1, hkrL, hkr_lo, hkr_hi⟩,
    by linarith only [hXM', hF3], htot, hB⟩

/-- **The book's bound for a candidate**: for all large `n` every candidate is successful with
probability at least `n^{-ω}/(4√L)`, `ω = 1 - (1-q)/ln(1/q)`. -/
theorem s044b_book_candidate (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ j < s044b_M p n,
      (n : ℝ) ^ (-(1 - s044b_s p)) / (4 * √(coverL p n)) ≤
        pr p (s044b_Succ (n := n) (s044b_kr p n) (s044b_M p n) (s044b_ks p n) j) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  filter_upwards [s044b_ev_sizes hp0 hp1 (δ := 1 / 40) (by norm_num) le_rfl] with n hsz j hj
  obtain ⟨hL1, ⟨hks1, hksL, hks_lo, -⟩, ⟨-, -, hkr_lo, hkr_hi⟩, -, htot, hB⟩ := hsz
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < coverL p n := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  have hksR : (1 : ℝ) ≤ s044b_ks p n := by exact_mod_cast hks1
  have hBk : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) * s044b_ks p n ≤ n / 40 := by
    have h1 := mul_le_mul_of_nonneg_left hksL.le
      (Nat.cast_nonneg (s044b_M p n * s044b_kr p n + s044b_ks p n) : (0 : ℝ) ≤ _)
    linarith only [h1, hB]
  refine le_trans ?_ (s044b_pr_succ_ge' hp0 hp1 hks1 htot hBk hkr_lo hkr_hi hj)
  -- `ks < L`
  have hksL' : (s044b_ks p n : ℝ) ≤ coverL p n := by
    have h1 : (1 - p) ^ coverL p n < (1 - p) ^ (s044b_ks p n : ℝ) := by
      rw [qpow_coverL hp0 hp1 hn, Real.rpow_natCast, inv_lt_iff_one_lt_mul₀ hn0]
      linarith only [hks_lo, hL1]
    exact ((Real.rpow_lt_rpow_left_iff_of_base_lt_one hq0 hq1).1 h1).le
  have hβ0 : 0 < (1 - p) * Real.exp (1 - (1 - p)) := mul_pos hq0 (Real.exp_pos _)
  have hβ1 : (1 - p) * Real.exp (1 - (1 - p)) ≤ 1 := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
    have h2 : Real.exp (1 - (1 - p)) = Real.exp p := by congr 1; ring
    calc (1 - p) * Real.exp (1 - (1 - p)) = (1 - p) * Real.exp p := by rw [h2]
      _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hβL := s044b_beta_pow hp0 hp1 hn
  have he : (n : ℝ) ^ (-(1 - s044b_s p)) = (n : ℝ) ^ (s044b_s p - 1) := by congr 1; ring
  rw [he, ← hβL]
  generalize (1 - p) * Real.exp (1 - (1 - p)) = β at hβ0 hβ1
  have hβks : β ^ coverL p n ≤ β ^ s044b_ks p n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 hksL'
  have hsq : √(s044b_ks p n : ℝ) ≤ √(coverL p n) := Real.sqrt_le_sqrt hksL'
  have hsq0 : 0 < √(s044b_ks p n : ℝ) := Real.sqrt_pos.2 (by linarith only [hksR])
  have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have he0 := Real.exp_pos 1
  have hpow0 : 0 ≤ β ^ coverL p n := Real.rpow_nonneg hβ0.le _
  calc β ^ coverL p n / (4 * √(coverL p n))
      ≤ β ^ s044b_ks p n / (4 * √(s044b_ks p n : ℝ)) :=
        div_le_div₀ (pow_nonneg hβ0.le _) hβks (by positivity)
          (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ ≤ 4 / 5 * (β ^ s044b_ks p n / (Real.exp 1 * √(s044b_ks p n : ℝ))) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 4 / 5 * (β ^ s044b_ks p n / (Real.exp 1 * √(s044b_ks p n : ℝ))) *
            (4 * √(s044b_ks p n : ℝ)) = β ^ s044b_ks p n * (16 / (5 * Real.exp 1)) := by
          field_simp
          ring
        rw [h1]
        have h2 : 1 ≤ 16 / (5 * Real.exp 1) := by
          rw [le_div_iff₀ (by positivity)]; linarith only [he3]
        exact le_mul_of_one_le_right (pow_nonneg hβ0.le _) h2

/-- For every `ε > 0`, eventually `Pr(𝒢_n has no 48623-partition) ≤ ε`. -/
theorem s044b_eventually (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, pr p (fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 4 48623)) ≤ ε := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  obtain ⟨hs0, hs1⟩ := s044b_s_pos_lt hp0 hp1
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 40 ∧ δ ≤ ε / 6 :=
    ⟨min (1 / 40) (ε / 6), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, Real.exp (-A) ≤ ε / 6 :=
    ⟨Real.log (6 / ε), by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]⟩
  have hc0 : 0 < 2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) := by positivity
  have hY : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 5 * (1 - p))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [s044b_ev_sizes hp0 hp1 hδ0 hδ1,
    (tendsto_coverL hp0 hp1).eventually_ge_atTop (3000 / (ε * (1 - p))),
    s044b_ev_log hp0 hp1 (a := 1 / 20) (by norm_num) 1 (δ := 1 / 16) (by norm_num),
    s044b_ev_log hp0 hp1 (a := 2 / 5 * (1 - p)) (by positivity) 1 (δ := ε / 18) (by positivity),
    hY.eventually_ge_atTop 2,
    s044b_ev_log hp0 hp1 (a := s044b_s p / 2) (by linarith) 1
      (δ := 2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) / (|A| + 1))
      (by positivity)] with n hsz hF1' hF4 hF5 hF6 hF7
  obtain ⟨hL1, ⟨hks1, hksL, hks_lo, hks_hi⟩, ⟨hkr1, hkrL, hkr_lo, hkr_hi⟩, hXM, htot, hB⟩ := hsz
  have hL2 : 3000 ≤ ε * ((1 - p) * coverL p n) := by
    rw [div_le_iff₀ (by positivity)] at hF1'; linarith only [hF1']
  have hL0 : 0 < coverL p n := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  rw [pow_one] at hF4 hF5 hF7
  have hE4 : (coverL p n + 1) * A ≤
      2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) *
        (n : ℝ) ^ (s044b_s p / 2) := by
    have hA1 : 0 < |A| + 1 := by positivity
    have h1 : (coverL p n + 1) * A ≤ (coverL p n + 1) * (|A| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [le_abs_self A]) (by linarith only [hL0])
    have h2 := mul_le_mul_of_nonneg_right hF7 hA1.le
    have h3 : 2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) / (|A| + 1) *
        (n : ℝ) ^ (s044b_s p / 2) * (|A| + 1) =
        2 * ((1 - p) * Real.exp (1 - (1 - p))) / (5 * Real.exp 1) *
          (n : ℝ) ^ (s044b_s p / 2) := by
      field_simp
    rw [h3] at h2
    exact h1.trans h2
  have hE2 : 16 * (coverL p n + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by linarith only [hF4]
  have hE3 : 3 * (coverL p n + 1) ≤ ε / 6 * (n : ℝ) ^ (2 / 5 * (1 - p)) := by
    linarith only [hF5]
  exact s044b_final_fixed hp0 hp1 hδ1 hδ2 hA hL1 hL2 hks1 hksL.le hks_lo hks_hi hkr1 hkrL.le
    hkr_lo hkr_hi hXM htot hB hE2 hE3 hF6 hE4

end Modal.S044B
