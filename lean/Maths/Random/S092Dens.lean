import Maths.Random.S092Cycle
import Maths.Random.S071Dens

/-!
# S92: the sizes where `g(n)` is small have density `0`

`g(n) = min(c₅, inf_{k ∈ ℤ} φ(n q^k/(2K)))` (`s092g`). If `g(n) < δ` with `δ` small, some
`x = n q^m/(2K)` (`m ∈ ℕ`) lies within `r` of `1`, so `n` lies within `r c` of `c = 2κ q^{-m}`,
`κ = K(n)`, and `|m - κ| ≤ c₄` (a constant depending on `q`). Counting these intervals for
`κ ≤ K(N)`: at most `C₁ r N + C₂ (K(N) + 1)` sizes below `N` (`s092_count`). Hence
(`s092_density`): for every `δ_n → 0`, the sizes with `g(n) < δ_n` have density `0` (the book's
"these are all sizes outside a set of density `0`", proof of `thm:ties-almost-absent`, with the
book's window `√(3δ_L)` replaced by any `r > 0`).
-/

namespace Modal.Random

open Real Finset Filter Topology

/-! ## `φ` near `1` -/

lemma s092_phi_pos {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) : 0 < s087phi x := by
  unfold s087phi; have := Real.log_lt_sub_one_of_pos hx h1; linarith

/-- `φ` decreases on `(0, 1]`. -/
lemma s092_phi_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    s087phi y ≤ s087phi x := by
  unfold s087phi
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < y / x by positivity)
  rw [Real.log_div hy0.ne' hx.ne', inv_div] at h
  have : y - x ≤ 1 - x / y := by
    rw [show 1 - x / y = (y - x) / y by field_simp, le_div_iff₀ hy0]
    nlinarith
  linarith

/-- If `φ(x) < min(φ(1+r), φ(1-r))`, then `|x - 1| < r`. -/
lemma s092_phi_window {r x : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) (hx : 0 < x)
    (h : s087phi x < min (s087phi (1 + r)) (s087phi (1 - r))) : |x - 1| < r := by
  by_contra hc
  push Not at hc
  rcases le_or_gt 1 x with h1 | h1
  · rw [abs_of_nonneg (by linarith)] at hc
    have := s087phi_mono (by linarith : (1 : ℝ) ≤ 1 + r) (by linarith : 1 + r ≤ x)
    linarith [min_le_left (s087phi (1 + r)) (s087phi (1 - r))]
  · rw [abs_of_neg (by linarith)] at hc
    have := s092_phi_anti hx (by linarith : x ≤ 1 - r) (by linarith)
    linarith [min_le_right (s087phi (1 + r)) (s087phi (1 - r))]

lemma s092_delta0_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < min (s087phi (1 + r)) (s087phi (1 - r)) :=
  lt_min (s092_phi_pos (by linarith) (by linarith)) (s092_phi_pos (by linarith) (by linarith))

/-! ## Facts about `L` and `K` for large `n` -/

/-- `L ↦ L - log L/ω` is monotone on `[1/ω, ∞)`. -/
lemma s092_h_mono {ω x y : ℝ} (hω : 0 < ω) (hx : 1 / ω ≤ x) (hxy : x ≤ y) :
    x - Real.log x / ω ≤ y - Real.log y / ω := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have h := Real.log_le_sub_one_of_pos (show 0 < y / x by positivity)
  rw [Real.log_div hy0.ne' hx0.ne'] at h
  have h2 : y / x - 1 ≤ (y - x) * ω := by
    rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
    have : 1 ≤ x * ω := by rwa [div_le_iff₀ hω] at hx
    nlinarith
  have : (Real.log y - Real.log x) / ω ≤ y - x := by
    rw [div_le_iff₀ hω]; linarith
  rw [sub_div] at this
  linarith

lemma s092_ev {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ s087K q n ∧ s087L q n ≤ 2 * s087K q n ∧
      (s087K q n : ℝ) ≤ s087L q n - Real.log (s087L q n) / Real.log (1 / q) ∧
      s087L q n - Real.log (s087L q n) / Real.log (1 / q) < s087K q n + 1 ∧
      1 / Real.log (1 / q) ≤ s087L q n ∧ 1 ≤ s087L q n ∧ 4 * s087L q n ≤ n := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hlogn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (s087_log_le_eps (ε := ω / 4) (by positivity))
  filter_upwards [s087_eventually hq0 hq1 (c0 := 1) zero_le_one 0, eventually_ge_atTop 1,
    (s087_L_tendsto hq0 hq1).eventually (eventually_ge_atTop (1 / ω)),
    hlogn] with n hK hn1 hLω hlog
  obtain ⟨hL1, hK1, hKh, -, -, -, -, -⟩ := hK
  have hlog' : Real.log n ≤ ω / 4 * n := hlog
  have hKdef : s087K q n = ⌊s087L q n - Real.log (s087L q n) / ω⌋₊ := rfl
  have harg : 1 ≤ s087L q n - Real.log (s087L q n) / ω := by
    have : 0 < s087K q n := hK1
    rw [hKdef] at this
    exact Nat.floor_pos.1 this
  refine ⟨hn1, hK1, by linarith, ?_, ?_, hLω, hL1, ?_⟩
  · rw [hKdef]; exact Nat.floor_le (by linarith)
  · rw [hKdef]; exact Nat.lt_floor_add_one _
  · have : s087L q n = Real.log n / ω := rfl
    rw [this, mul_div_assoc', div_le_iff₀ hω]; linarith

/-! ## Counting -/

/-- `∑_{κ ≤ K} t^κ ≤ t^K · t/(t-1)` for `t > 1`. -/
lemma s092_geom {t : ℝ} (ht : 1 < t) (K : ℕ) :
    ∑ κ ∈ range (K + 1), t ^ κ ≤ t ^ K * (t / (t - 1)) := by
  have ht1 : 0 < t - 1 := by linarith
  induction K with
  | zero => simp; rw [le_div_iff₀ ht1]; linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have : t ^ K * (t / (t - 1)) + t ^ (K + 1) = t ^ (K + 1) * (t / (t - 1)) := by
      field_simp; ring
    linarith

/-- The constant `c₄ = ⌈1 + log 3/ω⌉`. -/
noncomputable def s092c4 (q : ℝ) : ℕ := ⌈1 + Real.log 3 / Real.log (1 / q)⌉₊

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The count.** For `0 < r ≤ 1/2` there is `N₀` such that for every `N` at most
`C₁ r N + C₂ (K(N) + 1)` sizes `n ∈ [N₀, N)` have some `m` with `|n q^m/(2K(n)) - 1| < r`, where
`C₁ = 4(2c₄+1)/(q^{c₄}(1-q))`, `C₂ = 2c₄ + 1`. -/
lemma s092_count {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    ∃ N0 : ℕ, ∀ N : ℕ, ((((range N).filter fun n => N0 ≤ n ∧
      ∃ m : ℕ, |(n : ℝ) * q ^ m / (2 * s087K q n) - 1| < r).card : ℕ) : ℝ) ≤
        4 * (2 * s092c4 q + 1) / (q ^ s092c4 q * (1 - q)) * r * N +
          (2 * s092c4 q + 1) * (s087K q N + 1) := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  set c4 := s092c4 q with hc4
  have hc4ge : 1 + Real.log 3 / ω ≤ c4 := Nat.le_ceil _
  have hlog23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (s092_ev hq0 hq1)
  refine ⟨N0, fun N => ?_⟩
  set W := (range N).filter fun n => N0 ≤ n ∧
    ∃ m : ℕ, |(n : ℝ) * q ^ m / (2 * s087K q n) - 1| < r with hW
  have hRHS0 : 0 ≤ 4 * (2 * (c4 : ℝ) + 1) / (q ^ c4 * (1 - q)) * r * N +
      (2 * c4 + 1) * (s087K q N + 1) := by
    have : 0 < 1 - q := by linarith
    positivity
  rcases le_or_gt N N0 with hNN | hNN
  · have : W = ∅ := by
      ext n; simp only [hW, mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2; omega
    rw [this]; simpa using hRHS0
  obtain ⟨hN1, hKN1, hLKN, hKNle, -, hLNω, hLN1, -⟩ := hN0 N hNN.le
  have hKNle : (s087K q N : ℝ) ≤ s087L q N - Real.log (s087L q N) / ω := hKNle
  set KN := s087K q N with hKN
  set cc : ℕ → ℕ → ℝ := fun κ m => 2 * κ / q ^ m with hcc
  set T : ℕ → ℕ → Finset ℕ := fun κ m =>
    (range N).filter fun n : ℕ => |(n : ℝ) - cc κ m| < r * cc κ m
  have hsub : W ⊆ (Icc 1 KN).biUnion fun κ => (Icc (κ - c4) (κ + c4)).biUnion fun m => T κ m := by
    intro n hn
    obtain ⟨hnN, hN0n, m, hm⟩ := by simpa [hW] using hn
    obtain ⟨hn1, hK1, hLK, hKle, hKgt, hLω, hL1, -⟩ := hN0 n hN0n
    have hKle : (s087K q n : ℝ) ≤ s087L q n - Real.log (s087L q n) / ω := hKle
    have hKgt : s087L q n - Real.log (s087L q n) / ω < s087K q n + 1 := hKgt
    have hLω : 1 / ω ≤ s087L q n := hLω
    set κ := s087K q n with hκ
    have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hK1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hqm : 0 < q ^ m := pow_pos hq0 m
    set L := s087L q n with hL
    -- `κ < n q^m < 3κ`
    have hx := abs_lt.1 hm
    have hlo : κ < n * q ^ m := by
      have : (1 : ℝ) / 2 < n * q ^ m / (2 * κ) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this; linarith
    have hhi : n * q ^ m < 3 * κ := by
      have : n * q ^ m / (2 * κ) < 3 / 2 := by linarith
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    -- logarithms
    have hlogn : Real.log n = ω * L := by
      rw [hL, s087L, ← hωdef, mul_div_cancel₀ _ hω.ne']
    have hlogq : Real.log (q ^ m) = -(m * ω) := by
      rw [Real.log_pow, hωdef, one_div, Real.log_inv]; ring
    have hl1 := Real.log_lt_log hκ0 hlo
    have hl2 := Real.log_lt_log (by positivity) hhi
    rw [Real.log_mul hn0.ne' hqm.ne', hlogn, hlogq] at hl1 hl2
    rw [Real.log_mul (by norm_num) hκ0.ne'] at hl2
    have hLpos : 0 < L := by linarith
    have hlogL0 : 0 ≤ Real.log L / ω := div_nonneg (Real.log_nonneg hL1) hω.le
    have hlogLκ : Real.log κ ≤ Real.log L := Real.log_le_log hκ0 (by linarith)
    have hlogL2 : Real.log L ≤ Real.log 2 + Real.log κ := by
      rw [← Real.log_mul (by norm_num) hκ0.ne']; exact Real.log_le_log hLpos hLK
    have hKle' : ω * κ + Real.log L ≤ ω * L := by
      have := mul_le_mul_of_nonneg_left hKle hω.le
      rw [mul_sub, mul_div_cancel₀ _ hω.ne'] at this; linarith
    have hKgt' : ω * L < ω * κ + ω + Real.log L := by
      have := mul_lt_mul_of_pos_left hKgt hω
      rw [mul_sub, mul_div_cancel₀ _ hω.ne', mul_add, mul_one] at this; linarith
    -- `κ - c₄ ≤ m ≤ κ + c₄`
    have hmup : (m : ℝ) ≤ κ + c4 := by
      have h1 : (m : ℝ) * ω < (κ + 1 + Real.log 3 / ω) * ω := by
        rw [add_mul, div_mul_cancel₀ _ hω.ne']; nlinarith
      have := lt_of_mul_lt_mul_right h1 hω.le
      linarith
    have hmlo : (κ : ℝ) ≤ m + c4 := by
      have h1 : (κ - Real.log 3 / ω) * ω < m * ω := by
        rw [sub_mul, div_mul_cancel₀ _ hω.ne']; nlinarith
      have := lt_of_mul_lt_mul_right h1 hω.le
      linarith
    have hmup' : m ≤ κ + c4 := by exact_mod_cast hmup
    have hmlo' : κ ≤ m + c4 := by exact_mod_cast hmlo
    -- `κ ≤ K(N)`
    have hκN : κ ≤ KN := by
      have hLnN : L ≤ s087L q N := by
        have : Real.log n ≤ Real.log N := Real.log_le_log hn0 (by exact_mod_cast hnN.le)
        exact div_le_div_of_nonneg_right this hω.le
      have hmono := s092_h_mono hω hLω hLnN
      have : (κ : ℝ) ≤ s087L q N - Real.log (s087L q N) / ω := hKle.trans hmono
      have : κ ≤ ⌊s087L q N - Real.log (s087L q N) / ω⌋₊ := Nat.le_floor this
      exact this
    -- the interval
    have hint : |(n : ℝ) - cc κ m| < r * cc κ m := by
      have hc0 : 0 < cc κ m := by simp only [hcc]; positivity
      have e : (n : ℝ) - cc κ m = cc κ m * ((n : ℝ) * q ^ m / (2 * κ) - 1) := by
        simp only [hcc]; field_simp
      rw [e, abs_mul, abs_of_pos hc0]
      nlinarith [abs_nonneg ((n : ℝ) * q ^ m / (2 * κ) - 1)]
    refine mem_biUnion.2 ⟨κ, mem_Icc.2 ⟨hK1, hκN⟩, mem_biUnion.2 ⟨m, mem_Icc.2 ⟨by omega, hmup'⟩,
      ?_⟩⟩
    simp only [T, mem_filter, mem_range]; exact ⟨hnN, hint⟩
  -- the sum
  have hq1' : 0 < 1 - q := by linarith
  have hT : ∀ κ ∈ Icc 1 KN, ∀ m ∈ Icc (κ - c4) (κ + c4),
      (((T κ m).card : ℕ) : ℝ) ≤ 4 * r * κ / q ^ (κ + c4) + 1 := by
    intro κ _ m hm
    have hc0 : 0 ≤ cc κ m := by simp only [hcc]; positivity
    refine (s071_interval_card N (cc κ m) (r * cc κ m) (by positivity)).trans ?_
    have hmle : m ≤ κ + c4 := (mem_Icc.1 hm).2
    have : 1 / q ^ m ≤ 1 / q ^ (κ + c4) :=
      one_div_le_one_div_of_le (pow_pos hq0 _) (pow_le_pow_of_le_one hq0.le hq1.le hmle)
    simp only [hcc]
    have e1 : 2 * (r * (2 * (κ : ℝ) / q ^ m)) = 4 * r * κ * (1 / q ^ m) := by ring
    have e2 : 4 * r * (κ : ℝ) / q ^ (κ + c4) = 4 * r * κ * (1 / q ^ (κ + c4)) := by ring
    rw [e1, e2]
    have : (0 : ℝ) ≤ 4 * r * κ := by positivity
    nlinarith
  have hcardIcc : ∀ κ : ℕ, (((Icc (κ - c4) (κ + c4)).card : ℕ) : ℝ) ≤ 2 * c4 + 1 := by
    intro κ
    rw [Nat.card_Icc]
    have : κ + c4 + 1 - (κ - c4) ≤ 2 * c4 + 1 := by omega
    exact_mod_cast this
  have hinner : ∀ κ ∈ Icc 1 KN, ∑ m ∈ Icc (κ - c4) (κ + c4), (((T κ m).card : ℕ) : ℝ) ≤
      (2 * c4 + 1) * (4 * r * κ / q ^ (κ + c4) + 1) := by
    intro κ hκ
    calc _ ≤ ∑ m ∈ Icc (κ - c4) (κ + c4), (4 * r * κ / q ^ (κ + c4) + 1) :=
          Finset.sum_le_sum (hT κ hκ)
      _ = ((Icc (κ - c4) (κ + c4)).card : ℝ) * (4 * r * κ / q ^ (κ + c4) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcardIcc κ) (by positivity)
  -- `∑_{κ ≤ K(N)} κ q^{-κ} ≤ K(N) q^{-K(N)}/(1-q) ≤ N/(1-q)`
  have hgeom : ∑ κ ∈ Icc 1 KN, (κ : ℝ) * (1 / q) ^ κ ≤ KN * ((1 / q) ^ KN * (1 / (1 - q))) := by
    have ht : 1 < 1 / q := by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1
    have hg := s092_geom ht KN
    have e : (1 / q) / (1 / q - 1) = 1 / (1 - q) := by field_simp
    rw [e] at hg
    calc ∑ κ ∈ Icc 1 KN, (κ : ℝ) * (1 / q) ^ κ ≤ ∑ κ ∈ Icc 1 KN, (KN : ℝ) * (1 / q) ^ κ := by
          refine Finset.sum_le_sum fun κ hκ => ?_
          have : (κ : ℝ) ≤ KN := by exact_mod_cast (mem_Icc.1 hκ).2
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = KN * ∑ κ ∈ Icc 1 KN, (1 / q) ^ κ := by rw [Finset.mul_sum]
      _ ≤ KN * ∑ κ ∈ range (KN + 1), (1 / q) ^ κ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun κ hκ => by simp only [mem_range]; have := (mem_Icc.1 hκ).2; omega)
            (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have hKNN : (KN : ℝ) * (1 / q) ^ KN ≤ N := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hLpos : 0 < s087L q N := by linarith
    have h1 : (1 / q) ^ KN = Real.exp (ω * KN) := by
      rw [← Real.exp_log (show 0 < 1 / q by positivity), ← Real.exp_natCast_mul, hωdef]
      ring_nf
    have h2 : Real.exp (ω * KN) ≤ N / s087L q N := by
      rw [le_div_iff₀ hLpos]
      have hNe : (N : ℝ) = Real.exp (ω * s087L q N) := by
        rw [s087L, ← hωdef, mul_div_cancel₀ _ hω.ne', Real.exp_log hNpos]
      have hLe : s087L q N = Real.exp (Real.log (s087L q N)) := (Real.exp_log hLpos).symm
      have : ω * KN + Real.log (s087L q N) ≤ ω * s087L q N := by
        have := mul_le_mul_of_nonneg_left hKNle hω.le
        rw [mul_sub, mul_div_cancel₀ _ hω.ne'] at this; linarith
      calc Real.exp (ω * KN) * s087L q N = Real.exp (ω * KN + Real.log (s087L q N)) := by
            rw [Real.exp_add, ← hLe]
        _ ≤ Real.exp (ω * s087L q N) := Real.exp_le_exp.2 this
        _ = N := hNe.symm
    rw [h1]
    have hKL : (KN : ℝ) ≤ s087L q N := by
      have := div_nonneg (Real.log_nonneg hLN1) hω.le; linarith
    calc (KN : ℝ) * Real.exp (ω * KN) ≤ s087L q N * (N / s087L q N) :=
          mul_le_mul hKL h2 (by positivity) hLpos.le
      _ = N := by field_simp
  have hcardW := (card_le_card hsub).trans (card_biUnion_le.trans
    (Finset.sum_le_sum fun κ _ => card_biUnion_le))
  have hq0c : 0 < q ^ c4 := pow_pos hq0 c4
  calc ((W.card : ℕ) : ℝ) ≤ ∑ κ ∈ Icc 1 KN, ∑ m ∈ Icc (κ - c4) (κ + c4),
        (((T κ m).card : ℕ) : ℝ) := by exact_mod_cast hcardW
    _ ≤ ∑ κ ∈ Icc 1 KN, (2 * c4 + 1) * (4 * r * κ / q ^ (κ + c4) + 1) :=
        Finset.sum_le_sum hinner
    _ = (2 * c4 + 1) * (4 * r / q ^ c4) * ∑ κ ∈ Icc 1 KN, (κ : ℝ) * (1 / q) ^ κ +
          (2 * c4 + 1) * KN := by
        rw [Finset.mul_sum]
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, mul_one]
        congr 1
        · refine Finset.sum_congr rfl fun κ _ => ?_
          rw [pow_add, one_div_pow]; field_simp
        · push_cast; ring
    _ ≤ (2 * c4 + 1) * (4 * r / q ^ c4) * (KN * ((1 / q) ^ KN * (1 / (1 - q)))) +
          (2 * c4 + 1) * KN := by gcongr
    _ ≤ (2 * c4 + 1) * (4 * r / q ^ c4) * (N * (1 / (1 - q))) + (2 * c4 + 1) * (KN + 1) := by
        have h1 : (KN : ℝ) * ((1 / q) ^ KN * (1 / (1 - q))) ≤ N * (1 / (1 - q)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKNN (by positivity)
        have h2 : (0 : ℝ) ≤ (2 * c4 + 1) * (4 * r / q ^ c4) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    _ = _ := by field_simp

open Classical in
/-- **Density zero.** For every `δ_n → 0`, the sizes `n` with `g(n) < δ_n` have density `0`. -/
theorem s092_density {q c5 : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc5 : 0 < c5) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) : DensityZero {n | s092g q c5 n < δ n} := by
  unfold DensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c4 := s092c4 q
  set C1 : ℝ := 4 * (2 * c4 + 1) / (q ^ c4 * (1 - q)) with hC1
  have hq1' : 0 < 1 - q := by linarith
  have hC1pos : 0 < C1 := by positivity
  set r : ℝ := min (1 / 2) (ε / (4 * C1)) with hr
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr12 : r ≤ 1 / 2 := min_le_left _ _
  have hrC : C1 * r ≤ ε / 4 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (4 * C1))
    rw [← hr] at this
    calc C1 * r ≤ C1 * (ε / (4 * C1)) := mul_le_mul_of_nonneg_left this hC1pos.le
      _ = ε / 4 := by field_simp
  set δ0 := min (s087phi (1 + r)) (s087phi (1 - r)) with hδ0
  have hδ0pos : 0 < δ0 := s092_delta0_pos hr0 (by linarith)
  obtain ⟨N0, hN0⟩ := s092_count hq0 hq1 hr0 hr12
  -- for large `n`, `g(n) < δ_n` gives a witness `m`
  have hev : ∀ᶠ n : ℕ in atTop, δ n < min c5 δ0 := hδ.eventually (gt_mem_nhds (lt_min hc5 hδ0pos))
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hev.and (s092_ev hq0 hq1))
  set N2 := max N0 N1 with hN2
  have hwit : ∀ n, N2 ≤ n → s092g q c5 n < δ n →
      ∃ m : ℕ, |(n : ℝ) * q ^ m / (2 * s087K q n) - 1| < r := by
    intro n hn hg
    obtain ⟨hδn, hn1, hK1, -, -, -, -, hL1, h4L⟩ := hN1 n (le_trans (le_max_right _ _) hn)
    have hI : (⨅ k : ℤ, s087phi ((n : ℝ) * q ^ k / (2 * s087K q n))) < δ0 := by
      by_contra h
      push Not at h
      have : min c5 δ0 ≤ s092g q c5 n := min_le_min le_rfl h
      linarith
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hI
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hK0 : (0 : ℝ) < s087K q n := by exact_mod_cast hK1
    have hwin := s092_phi_window hr0 (by linarith) (by positivity) hk
    -- `k ≥ 0`
    rcases le_or_gt 0 k with hk0 | hk0
    · refine ⟨k.toNat, ?_⟩
      have : (q : ℝ) ^ k = q ^ k.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hk0]
      rwa [← this]
    · exfalso
      have hq1k : 1 ≤ q ^ k := one_le_zpow_of_nonpos₀ hq0 hq1.le hk0.le
      have hKL : (s087K q n : ℝ) ≤ s087L q n := by
        obtain ⟨-, -, -, hKle, -, -, -, -⟩ := (hN1 n (le_trans (le_max_right _ _) hn)).2
        have hω : 0 < Real.log (1 / q) :=
          Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
        have := div_nonneg (Real.log_nonneg hL1) hω.le
        linarith
      have hx2 : 2 ≤ (n : ℝ) * q ^ k / (2 * s087K q n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have := (abs_lt.1 hwin).2
      linarith
  have hlim1 : Tendsto (fun N : ℕ => (N2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlim2 : Tendsto (fun N : ℕ => ((2 * c4 + 1) * (s087K q N + 1) : ℝ) / N) atTop (𝓝 0) := by
    have hKL : ∀ᶠ N : ℕ in atTop, ((2 * c4 + 1) * (s087K q N + 1) : ℝ) / N ≤
        (2 * c4 + 1) * (2 * (Real.log N / Real.log (1 / q)) / N) := by
      filter_upwards [s092_ev hq0 hq1] with N hN
      obtain ⟨hN1', hK1', -, hKle, -, -, hL1', -⟩ := hN
      have hω : 0 < Real.log (1 / q) :=
        Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
      have hKL : (s087K q N : ℝ) + 1 ≤ 2 * (Real.log N / Real.log (1 / q)) := by
        have := div_nonneg (Real.log_nonneg hL1') hω.le
        have : (s087K q N : ℝ) ≤ s087L q N := by linarith
        have hL : s087L q N = Real.log N / Real.log (1 / q) := rfl
        rw [← hL]; linarith
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1'
      rw [mul_div_assoc]
      gcongr
    have h0 : Tendsto (fun N : ℕ => (2 * c4 + 1) * (2 * (Real.log N / Real.log (1 / q)) / N))
        atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      have h2 := (h.const_mul (2 / Real.log (1 / q))).const_mul ((2 * c4 + 1 : ℝ))
      simp only [mul_zero] at h2
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, pow_one, one_mul, add_zero]
      ring
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) hKL h0
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.1 hlim1 (ε / 4) (by linarith)
  obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.1 hlim2 (ε / 4) (by linarith)
  refine ⟨max (max M1 M2) 1, fun N hN => ?_⟩
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hb1 := hM1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hb2 := hM2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb1 hb2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityFrac_nonneg _ _)]
  unfold densityFrac
  rw [s071_ncard_eq]
  have hsub : (range N).filter (· ∈ {n | s092g q c5 n < δ n}) ⊆ range N2 ∪
      (range N).filter (fun n => N0 ≤ n ∧
        ∃ m : ℕ, |(n : ℝ) * q ^ m / (2 * s087K q n) - 1| < r) := by
    intro n hn
    simp only [mem_filter, mem_range, Set.mem_setOf_eq] at hn
    rcases lt_or_ge n N2 with h | h
    · exact mem_union_left _ (mem_range.2 h)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 hn.1,
        le_trans (le_max_left _ _) h, hwit n h hn.2⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hcR : (((range N).filter (· ∈ {n | s092g q c5 n < δ n})).card : ℝ) ≤
      N2 + (C1 * r * N + (2 * c4 + 1) * (s087K q N + 1)) := by
    have := hN0 N
    have hc' : (((range N).filter (· ∈ {n | s092g q c5 n < δ n})).card : ℝ) ≤
        ((range N2).card : ℝ) + (((range N).filter (fun n => N0 ≤ n ∧
          ∃ m : ℕ, |(n : ℝ) * q ^ m / (2 * s087K q n) - 1| < r)).card : ℝ) := by
      exact_mod_cast hc
    rw [card_range] at hc'
    linarith
  calc (((range N).filter (· ∈ {n | s092g q c5 n < δ n})).card : ℝ) / N
      ≤ (N2 + (C1 * r * N + (2 * c4 + 1) * (s087K q N + 1))) / N :=
        div_le_div_of_nonneg_right hcR hNr.le
    _ = (N2 : ℝ) / N + C1 * r + ((2 * c4 + 1) * (s087K q N + 1)) / N := by
        field_simp; ring
    _ < ε := by linarith

end Modal.Random
