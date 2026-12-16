import Maths.Random.S062F30639
import Maths.Random.S062A15831

/-!
# S062, frame 30639: the sizes and the asymptotics at `p = 1/2`

The book's sizes (`L = log₂ n`): `n 2^{-k} ∈ [√2 L, 2√2 L]`, `n 2^{-c} ∈ [L/√2, √2 L]`,
`n 2^{-b} ∈ [L/(2√2), L/√2]`, `j = ⌈L⌉`; thresholds `i₁ = ⌊L/10⌋`, `i₂ = ⌈3L/5⌉`. The first
moment: `log E W ≥ L (Φ₁(γ) + (1 + ln β' - β') + (1 + ln β - 2β)) - O(log L)` with the book's
bounds `1.25`, `-0.07`, `-0.762` on the three windows (concavity and the values at the ends).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## Numbers -/

lemma s062_sqrt2_bounds : (141421 / 100000 : ℝ) ≤ √2 ∧ √2 ≤ 141422 / 100000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma s062_log_sqrt2 : Real.log √2 = Real.log 2 / 2 := by
  rw [Real.log_sqrt (by norm_num)]

/-- `1 + ln x - a x` is concave. -/
lemma s062_g_concave {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => 1 + Real.log x - a * x) := by
  have h1 := strictConcaveOn_log_Ioi.concaveOn.sub ((convexOn_id (convex_Ioi (0 : ℝ))).smul ha)
  have h2 := h1.add (concaveOn_const (1 : ℝ) (convex_Ioi 0))
  refine h2.congr fun x _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, id, smul_eq_mul]
  ring

lemma s062_g_min {a lo hi x : ℝ} (ha : 0 ≤ a) (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (1 + Real.log lo - a * lo) (1 + Real.log hi - a * hi) ≤ 1 + Real.log x - a * x :=
  (s062_g_concave ha).min_le_of_mem_Icc (Set.mem_Ioi.2 hlo)
    (Set.mem_Ioi.2 (hlo.trans_le (h1.trans h2))) ⟨h1, h2⟩

/-- `Φ₁ = 2 + 2 ln γ - γ ≥ 1.25` on `[√2, 2√2]`. -/
lemma s062_f1_ge {γ : ℝ} (h1 : √2 ≤ γ) (h2 : γ ≤ 2 * √2) :
    125 / 100 ≤ 2 + 2 * Real.log γ - γ := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hm := s062_g_min (a := 1 / 2) (by norm_num) (by positivity) h1 h2
  rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2] at hm
  have : 125 / 200 ≤ 1 + Real.log γ - 1 / 2 * γ := by
    refine le_trans ?_ hm
    rw [le_min_iff]; constructor <;> linarith
  linarith

/-- `1 + ln β' - β' ≥ -0.07` on `[1/√2, √2]`. -/
lemma s062_f2_ge {x : ℝ} (h1 : √2 / 2 ≤ x) (h2 : x ≤ √2) : -7 / 100 ≤ 1 + Real.log x - x := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hm := s062_g_min (a := 1) (by norm_num) (by positivity) h1 h2
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  rw [e1, s062_log_sqrt2] at hm
  simp only [one_mul] at hm ⊢
  refine le_trans ?_ hm
  rw [le_min_iff]; constructor <;> linarith

/-- `1 + ln β - 2β ≥ -0.762` on `[1/(2√2), 1/√2]`. -/
lemma s062_f3_ge {x : ℝ} (h1 : √2 / 4 ≤ x) (h2 : x ≤ √2 / 2) :
    -762 / 1000 ≤ 1 + Real.log x - 2 * x := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hm := s062_g_min (a := 2) (by norm_num) (by positivity) h1 h2
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  have e2 : Real.log (√2 / 4) = -(3 * Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [e1, e2] at hm
  refine le_trans ?_ hm
  rw [le_min_iff]; constructor <;> linarith

/-! ## Sizes -/

noncomputable def s062k30639 (n : ℕ) : ℕ := s059cw n (2 * √2 * s059L n)
noncomputable def s062c30639 (n : ℕ) : ℕ := s059cw n (√2 * s059L n)
noncomputable def s062b30639 (n : ℕ) : ℕ := s059cw n (√2 / 2 * s059L n)
noncomputable def s062j30639 (n : ℕ) : ℕ := ⌈s059L n⌉₊
noncomputable def s062i1_30639 (n : ℕ) : ℕ := ⌊s059L n / 10⌋₊
noncomputable def s062i2_30639 (n : ℕ) : ℕ := ⌈3 / 5 * s059L n⌉₊

lemma s062_w_facts (a A : ℝ) (ha : 0 < a) (hA : Real.log a ≤ A) (h2 : 2 ≤ 4 * a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ a * s059L n ∧ Real.log (a * s059L n) ≤ A + 1 * Real.log (s059L n) := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 4] with n hL
  refine ⟨by nlinarith, ?_⟩
  rw [Real.log_mul ha.ne' (by linarith)]; linarith

lemma s062_sizes30639 : ∀ᶠ n : ℕ in atTop,
    (1 ≤ s062k30639 n ∧ (s062k30639 n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (2 + 1 * Real.log (s059L n)) ≤ s062k30639 n ∧
      2 * √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s062k30639 n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s062k30639 n ≤ 2 * √2 * s059L n) ∧
    (1 ≤ s062c30639 n ∧ (s062c30639 n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (1 + 1 * Real.log (s059L n)) ≤ s062c30639 n ∧
      √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s062c30639 n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s062c30639 n ≤ √2 * s059L n) ∧
    (1 ≤ s062b30639 n ∧ (s062b30639 n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (0 + 1 * Real.log (s059L n)) ≤ s062b30639 n ∧
      √2 / 2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s062b30639 n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s062b30639 n ≤ √2 / 2 * s059L n) ∧
    (s059L n ≤ s062j30639 n ∧ (s062j30639 n : ℝ) < s059L n + 1) := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_lt_d9
  have hk := s062_cw_facts (fun n => 2 * √2 * s059L n) 2 1 (s062_w_facts (2 * √2) 2
    (by positivity) (by
      rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]; linarith) (by linarith))
  have hc := s062_cw_facts (fun n => √2 * s059L n) 1 1 (s062_w_facts √2 1
    (by positivity) (by rw [s062_log_sqrt2]; linarith) (by linarith))
  have hb := s062_cw_facts (fun n => √2 / 2 * s059L n) 0 1 (s062_w_facts (√2 / 2) 0
    (by positivity) (by
      rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]
      have := Real.log_two_gt_d9; linarith) (by linarith))
  filter_upwards [hk, hc, hb, s059_tendsto_L.eventually_ge_atTop 1] with n hk hc hb hL
  refine ⟨hk, hc, hb, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩

/-! ## The first moment -/

def s062α30639 (k c b j : ℕ) : ℕ := k ^ 2 + c * k + b * (c + j)
noncomputable def s062ι30639 (n k c b j : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (5 * (k + c + b + j))

lemma s062_e0_30639 (n k c b j : ℕ) :
    s062e0 (1 - 1 / 2) (s062D30639 n k c b j).s (s062D30639 n k c b j).rq =
      (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2 : ℝ) ^ c) * (1 - (1 - 1 / 2 : ℝ) ^ b) *
        (1 - (1 - 1 / 2 : ℝ) ^ j) * (1 - (1 - 1 / 2 : ℝ) ^ b) := by
  simp [s062e0, s062D30639, Fin.prod_univ_five]

lemma s062_t_30639 (n k c b j : ℕ) : ∑ a, (s062D30639 n k c b j).s a = k + c + b + j := by
  simp [s062D30639, Fin.sum_univ_four]

/-- `E_low ≥ (1 - t²/n) ι ∏ C(n, s) x^s · e₀^n`. -/
lemma s062_Elow30639_ge {n k c b j : ℕ} (hn : 1 ≤ n)
    (ht2 : ((k + c + b + j : ℕ) : ℝ) ^ 2 ≤ n) (hι : 0 ≤ s062ι30639 n k c b j) :
    (1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n) * s062ι30639 n k c b j *
      ((n.choose k : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ k) *
      ((n.choose c : ℝ) * ((1 - 1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose b : ℝ) * ((1 - 1 / 2 : ℝ) ^ c) ^ b) *
      ((n.choose j : ℝ) * ((1 - 1 / 2 : ℝ) ^ b) ^ j) *
      s062e0 (1 - 1 / 2) (s062D30639 n k c b j).s (s062D30639 n k c b j).rq ^ n ≤
      s062Elow (1 / 2) (s062D30639 n k c b j) (s062α30639 k c b j) (s062ι30639 n k c b j) := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q (s062D30639 n k c b j).s (s062D30639 n k c b j).rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s062D30639 n k c b j).s hn
  have hprod : ∏ a, (n.choose ((s062D30639 n k c b j).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose b * n.choose j := by
    simp [s062D30639, Fin.prod_univ_four]
  have hsum : ∑ a, ((s062D30639 n k c b j).s a : ℝ) = ((k + c + b + j : ℕ) : ℝ) := by
    simp [s062D30639, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  rw [s062_t_30639]
  have hα : q ^ s062α30639 k c b j = (q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ b * (q ^ b) ^ j := by
    unfold s062α30639
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [hα]
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + b + j)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s062D30639 n k c b j).s).card : ℝ)
  set P := (q ^ k) ^ k * (q ^ k) ^ c * (q ^ c) ^ b * (q ^ b) ^ j
  have hP : 0 ≤ P := by positivity
  set X := (n.choose k : ℝ) * n.choose c * n.choose b * n.choose j
  set F := 1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n
  calc F * s062ι30639 n k c b j * ((n.choose k : ℝ) * (q ^ k) ^ k) * ((n.choose c : ℝ) *
        (q ^ k) ^ c) * ((n.choose b : ℝ) * (q ^ c) ^ b) * ((n.choose j : ℝ) * (q ^ b) ^ j) * e0 ^ n
      = (X * F) * (P * s062ι30639 n k c b j * e0 ^ n) := by ring
    _ ≤ N * (P * s062ι30639 n k c b j * e0 ^ (n - (k + c + b + j))) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- `C(n, s) x^s ≥ (e n x / s)^s / (2 e s)` when `2 s² ≤ n`. -/
lemma s062_choose_pow_ge {n s : ℕ} {x : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (hsn : 2 * s ^ 2 ≤ n) :
    (Real.exp 1 * (n * x) / s) ^ s / (2 * Real.exp 1 * s) ≤ (n.choose s : ℝ) * x ^ s := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hch := s062_choose_ge n s
  have hfac := fact_le s hs
  have hsn' : (2 : ℝ) * s ^ 2 ≤ n := by exact_mod_cast hsn
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hss : (s : ℝ) ≤ s ^ 2 := by nlinarith
  have h1 : (n : ℝ) - s ≤ ((n + 1 - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; linarith
  have h2 : (n : ℝ) ^ s / 2 ≤ ((n : ℝ) - s) ^ s := by
    have hb := one_sub_pow_ge (x := (s : ℝ) / n) (by rw [div_le_one hn]; linarith) s
    have e : ((n : ℝ) - s) ^ s = (n : ℝ) ^ s * (1 - s / n) ^ s := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    have : (s : ℝ) * (s / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    have hpos : 0 < (n : ℝ) ^ s := by positivity
    nlinarith
  have h3 : (n : ℝ) ^ s / 2 ≤ ((n + 1 - s : ℕ) : ℝ) ^ s :=
    h2.trans (pow_le_pow_left₀ (by linarith) h1 s)
  have hfac0 : (0 : ℝ) < s.factorial := by positivity
  calc (Real.exp 1 * (n * x) / s) ^ s / (2 * Real.exp 1 * s)
      = (n : ℝ) ^ s / 2 * x ^ s / (Real.exp 1 * s * (s / Real.exp 1) ^ s) := by
        rw [div_pow, div_pow, mul_pow, mul_pow]
        field_simp
    _ ≤ ((n + 1 - s : ℕ) : ℝ) ^ s * x ^ s / (s.factorial : ℝ) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h3 (by positivity))
          hfac0 hfac
    _ = ((n + 1 - s : ℕ) : ℝ) ^ s / (s.factorial : ℝ) * x ^ s := by ring
    _ ≤ (n.choose s : ℝ) * x ^ s := mul_le_mul_of_nonneg_right hch (by positivity)

/-- `(1 - x)^n ≥ e^{-n(x + 2x²)}` for `0 ≤ x ≤ 1/2`. -/
lemma s062_one_sub_pow_ge' {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(n * (x + 2 * x ^ 2))) ≤ (1 - x) ^ n := by
  have h := log_one_sub_ge hx
  have h1 : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
    calc Real.exp (-(x + 2 * x ^ 2)) ≤ Real.exp (Real.log (1 - x)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 - x := Real.exp_log (by linarith)
  calc Real.exp (-(n * (x + 2 * x ^ 2))) = Real.exp (-(x + 2 * x ^ 2)) ^ n := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ (1 - x) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- One factor: `C(n, s) x^s ≥ e^{s (1 + ln ρ) - ln(2 e s)}` when `n x = ρ L`, `s ≤ L`. -/
lemma s062_T_ge {n s : ℕ} {x ρ L : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (hsn : 2 * s ^ 2 ≤ n)
    (hρ : 0 < ρ) (hnx : (n : ℝ) * x = ρ * L) (hsL : (s : ℝ) ≤ L) :
    Real.exp (s * (1 + Real.log ρ) - Real.log (2 * Real.exp 1 * s)) ≤ (n.choose s : ℝ) * x ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hL : 0 < L := lt_of_lt_of_le hs0 hsL
  refine le_trans ?_ (s062_choose_pow_ge hx hs hsn)
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [hnx]
  calc Real.exp (s * (1 + Real.log ρ)) = (Real.exp 1 * ρ) ^ s := by
        rw [← Real.exp_log hρ, ← Real.exp_add, ← Real.exp_natCast_mul, Real.exp_log hρ]
    _ ≤ (Real.exp 1 * (ρ * L) / s) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [le_div_iff₀ hs0]
        have : 0 < Real.exp 1 * ρ := by positivity
        nlinarith

/-- The factor of `P` (`s = j ∈ [L, L+1)`): `≥ e^{j (1 + ln ρ) - 2 - ln(2 e j)}`. -/
lemma s062_Tj_ge {n s : ℕ} {x ρ L : ℝ} (hx : 0 ≤ x) (hs : 1 ≤ s) (hsn : 2 * s ^ 2 ≤ n)
    (hρ : 0 < ρ) (hnx : (n : ℝ) * x = ρ * L) (hL1 : 1 ≤ L) (hsL : L ≤ s) (hsL' : (s : ℝ) < L + 1) :
    Real.exp (s * (1 + Real.log ρ) - 2 - Real.log (2 * Real.exp 1 * s)) ≤
      (n.choose s : ℝ) * x ^ s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  refine le_trans ?_ (s062_choose_pow_ge hx hs hsn)
  rw [sub_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity)]
  have hdiv : Real.exp (s * (1 + Real.log ρ)) / (Real.exp 2 * (2 * Real.exp 1 * s)) ≤
      Real.exp (s * (1 + Real.log ρ)) / Real.exp 2 / (2 * Real.exp 1 * s) := by
    rw [div_div]
  refine le_trans (le_of_eq (by rw [div_div])) (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [hnx]
  -- `(e ρ L / s)^s = e^{s (1 + ln ρ + ln (L/s))}` and `s ln(L/s) ≥ -2`
  have hLs : 0 < L / s := by positivity
  have hlog : -2 ≤ s * Real.log (L / s) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hLs
    have h2 : 1 - (L / s)⁻¹ = (L - s) / L := by field_simp
    rw [h2] at h1
    have h3 : (s : ℝ) * ((L - s) / L) ≥ -2 := by
      rw [ge_iff_le, mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
    nlinarith
  calc Real.exp (s * (1 + Real.log ρ)) / Real.exp 2
      ≤ Real.exp (s * (1 + Real.log ρ) + s * Real.log (L / s)) := by
        rw [← Real.exp_sub]; exact Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 1 * (ρ * L) / s) ^ s := by
        rw [← mul_add, ← Real.exp_log (by positivity : (0 : ℝ) < Real.exp 1 * (ρ * L) / s),
          ← Real.exp_natCast_mul]
        have e : Real.log (Real.exp 1 * (ρ * L) / s) = 1 + Real.log ρ + Real.log (L / s) := by
          rw [Real.log_div (by positivity) hs0.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul hρ.ne' (by linarith), Real.log_exp, Real.log_div (by linarith) hs0.ne']
          ring
        rw [e]

/-- The exponent of `E W` (real-number step). -/
lemma s062_exp30639 {L ℓ k c b j γ β' β : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * (1 + ℓ) ≤ c) (hb : L - 2 * ℓ ≤ b)
    (hj : L ≤ j) (hj' : j ≤ L + 1)
    (g1 : 1 ≤ 1 + Real.log γ) (g3 : 1 + Real.log γ ≤ 3) (b0 : 0 ≤ 1 + Real.log β')
    (b2 : 1 + Real.log β' ≤ 2) (c1 : -1 ≤ 1 + Real.log β)
    (f1 : 125 / 100 ≤ 2 + 2 * Real.log γ - γ) (f2 : -7 / 100 ≤ 1 + Real.log β' - β')
    (f3 : -762 / 1000 ≤ 1 + Real.log β - 2 * β) :
    4 / 10 * L - 20 * ℓ - 20 ≤ (k + c) * (1 + Real.log γ) + b * (1 + Real.log β') +
      j * (1 + Real.log β) - (γ + β' + 2 * β) * L := by
  have h1 : 0 ≤ (k + c - (2 * L - 6 - 4 * ℓ)) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (b - (L - 2 * ℓ)) * (1 + Real.log β') := mul_nonneg (by linarith) b0
  have h3 : 0 ≤ (j - L) * (1 + Real.log β + 1) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ L * ((2 + 2 * Real.log γ - γ) + (1 + Real.log β' - β') +
    (1 + Real.log β - 2 * β) - 418 / 1000) := mul_nonneg hL (by linarith)
  have h5 : 0 ≤ (6 + 4 * ℓ) * (3 - (1 + Real.log γ)) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (2 * ℓ) * (2 - (1 + Real.log β')) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Abbreviations for the sizes at `n`. -/
noncomputable def s062D30639n (n : ℕ) : S062Data n 4 5 :=
  s062D30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)
noncomputable def s062Elow30639 (n : ℕ) : ℝ :=
  s062Elow (1 / 2) (s062D30639n n)
    (s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n))
    (s062ι30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n))

lemma s062_Lg_le {L : ℝ} (hL : 1 ≤ L) :
    Real.log (2 * Real.exp 1 * (L + 1)) ≤ 3 + Real.log L := by
  rw [← Real.log_exp 3, ← Real.log_mul (by positivity) (by linarith)]
  refine Real.log_le_log (by positivity) ?_
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have he := Real.exp_one_gt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [h3]
  have : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  have : 2 * (L + 1) ≤ Real.exp 1 ^ 2 * L := by nlinarith
  nlinarith

lemma s062_Ybound {A1 A2 A3 j L γ β' β Lg s2 lg4 : ℝ} (h1 : 0 ≤ A1) (h2 : 0 ≤ A2)
    (hj0 : 0 ≤ j) (hjL : j ≤ L + 1) (hA3 : -(1 / 20 : ℝ) ≤ A3) (hγ0 : 0 ≤ γ) (hβ'0 : 0 ≤ β')
    (hβ0 : 0 ≤ β) (hγ : γ ≤ 2 * s2) (hβ' : β' ≤ s2) (hβ : β ≤ s2 / 2)
    (hs2 : s2 ≤ 141422 / 100000) (hL : 100 ≤ L) (hLg : Lg ≤ 1 / 100 * L) (h4 : lg4 ≤ 2) :
    -6 * L ≤ A1 + A2 + j * A3 - (γ + β' + 2 * β) * L - 3 * Lg - 4 - lg4 := by
  have h3 : -(L + 1) / 20 ≤ j * A3 := by nlinarith
  have hsum : γ + β' + 2 * β ≤ 4 * s2 := by linarith
  have h5 : (γ + β' + 2 * β) * L ≤ 4 * s2 * L := mul_le_mul_of_nonneg_right hsum (by linarith)
  nlinarith

lemma s062_Fι_ge {n t : ℕ} {L : ℝ} (hn0 : (0 : ℝ) < n) (hL : 100 ≤ L) (hLn : 200 * L ^ 2 ≤ n)
    (ht : (t : ℝ) ≤ 5 * L) :
    1 / 4 ≤ (1 - (t : ℝ) ^ 2 / n) * (1 - 3 * L / n) ^ (5 * t) := by
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht2 : (t : ℝ) ^ 2 ≤ n / 2 := by nlinarith
  have h3L : 3 * L / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
  have hb' := one_sub_pow_ge h3L (5 * t)
  have h5 : ((5 * t : ℕ) : ℝ) * (3 * L / n) ≤ 1 / 2 := by
    push_cast
    rw [mul_div_assoc', div_le_iff₀ hn0]
    nlinarith
  have hι : 1 / 2 ≤ (1 - 3 * L / n) ^ (5 * t) := by linarith
  have : 1 / 2 ≤ 1 - (t : ℝ) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul this hι (by norm_num) (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The first moment of frame 30639**, split as `E_low ≥ C(n,k) 2^{-k²} e^Y` with
`Y ≥ -6L` and `C(n,k) 2^{-k²} e^Y ≥ e^{0.4L - 24 (ln L)² - 38}`. -/
theorem s062_Elow30639_ev : ∀ᶠ n : ℕ in atTop, ∃ Y : ℝ, -6 * s059L n ≤ Y ∧
    (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n * Real.exp Y ≤
      s062Elow30639 n ∧
    Real.exp (4 / 10 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38) ≤
      (n.choose (s062k30639 n) : ℝ) * ((1 / 2 : ℝ) ^ s062k30639 n) ^ s062k30639 n *
        Real.exp Y := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e1 := s062_ev_small 2 (b := 1) one_pos 200 (c := 1) one_pos
  have hlogL : Tendsto (fun L : ℝ => Real.log (2 * Real.exp 1 * (L + 1)) / L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun L : ℝ => (Real.log (4 * Real.exp 1) + Real.log L) / L) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := Real.log (4 * Real.exp 1))).div_atTop tendsto_id
      simpa [add_div] using this.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact div_nonneg (Real.log_nonneg (by nlinarith [Real.add_one_le_exp 1])) (by linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
  have e2 : ∀ᶠ n : ℕ in atTop, Real.log (2 * Real.exp 1 * (s059L n + 1)) ≤ 1 / 100 * s059L n := by
    filter_upwards [s059_tendsto_L.eventually (hlogL.eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 100))), s059_tendsto_L.eventually_ge_atTop 1] with n h hL
    rwa [div_le_iff₀ (by linarith)] at h
  filter_upwards [s062_sizes30639, e1, e2, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hs h1 hlog hL100 hn
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨c1, c2, c3, c4, c5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨j1, j2⟩⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s062b30639 n
  set j := s062j30639 n
  have h1' : 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : 200 * L ^ 2 ≤ n := by
    have e : 200 * L ^ 2 = 200 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; linarith)
  -- the sizes as reals
  have hjL : (j : ℝ) ≤ L + 1 := j2.le
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L + 1 → 2 * s ^ 2 ≤ n := by
    intro s hs
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast; nlinarith
    exact_mod_cast this
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  -- the parameters
  set γ := (n : ℝ) * (1 / 2 : ℝ) ^ k / L with hγ
  set β' := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hβ'
  set β := (n : ℝ) * (1 / 2 : ℝ) ^ b / L with hβ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hβ'1 : √2 / 2 ≤ β' := by rw [hβ', le_div_iff₀ hL0]; linarith
  have hβ'2 : β' ≤ √2 := by rw [hβ', div_le_iff₀ hL0]; linarith
  have hβ1 : √2 / 4 ≤ β := by rw [hβ, le_div_iff₀ hL0]; linarith
  have hβ2 : β ≤ √2 / 2 := by rw [hβ, div_le_iff₀ hL0]; linarith
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ]; field_simp
  have hβ'n : (n : ℝ) * (1 / 2 : ℝ) ^ c = β' * L := by rw [hβ']; field_simp
  have hβn : (n : ℝ) * (1 / 2 : ℝ) ^ b = β * L := by rw [hβ]; field_simp
  -- logs
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lb0 : 0 ≤ 1 + Real.log β' := by
    have h := Real.log_le_log (by positivity) hβ'1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at h; linarith
  have lb2 : 1 + Real.log β' ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β'); linarith
  have lc1 : -1 ≤ 1 + Real.log β := by
    have h := Real.log_le_log (by positivity) hβ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h; linarith
  have lc0 : 1 + Real.log β ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β); linarith
  -- the factors
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hγn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    c1 (hsn c (by linarith)) (by linarith) hγn c2
  have Tb := s062_T_ge (n := n) (s := b) (x := (1 / 2 : ℝ) ^ c) (ρ := β') (L := L)
    (by positivity) b1 (hsn b (by linarith)) (by linarith) hβ'n b2
  have Tj := s062_Tj_ge (n := n) (s := j) (x := (1 / 2 : ℝ) ^ b) (ρ := β) (L := L)
    (by positivity) hj1 (hsn j hjL) (by linarith) hβn (by linarith) j1 j2
  -- `e₀^n`
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L → (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤
      1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ 9 * L ^ 2 := by
      have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
      nlinarith
    nlinarith
  have hnj : (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 1 := by
    have := s062_half_pow_le (i := j) (x := L) j1
    rw [hq] at this
    rw [← hinv] at this
    calc (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 := by field_simp
  have hE0 : Real.exp (-(γ + β' + 2 * β) * L - 2) ≤
      s062e0 (1 - 1 / 2) (s062D30639n n).s (s062D30639n n).rq ^ n := by
    rw [s062D30639n, s062_e0_30639, hq, mul_pow, mul_pow, mul_pow, mul_pow]
    have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
    have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c c1) n
    have a3 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ b) (by positivity) (hx b b1) n
    have a4 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ j) (by positivity) (hx j hj1) n
    have q1 := hx3 k (by nlinarith)
    have q2 := hx3 c (by nlinarith)
    have q3 := hx3 b (by nlinarith)
    have q4 := hx3 j (by nlinarith)
    have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
      intro s
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) n
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (Real.exp_pos _).le
      (hp k)) a3 (Real.exp_pos _).le (mul_nonneg (hp k) (hp c))) a4 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp b))) a3 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (mul_nonneg (hp k) (hp c)) (hp b)) (hp j))
    refine le_trans ?_ hprod
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    have hγL : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := hγn
    nlinarith [hγn, hβ'n, hβn, hnj, q1, q2, q3, q4]
  -- `(1 - t²/n) ι ≥ 1/4`
  have ht : ((k + c + b + j : ℕ) : ℝ) ≤ 5 * L := by push_cast; linarith
  have hFι : 1 / 4 ≤ (1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n) * s062ι30639 n k c b j :=
    s062_Fι_ge (t := k + c + b + j) hn0 hL100 hLn ht
  have ht2' : ((k + c + b + j : ℕ) : ℝ) ^ 2 ≤ n := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    linarith
  have hι0 : 0 ≤ s062ι30639 n k c b j := by
    unfold s062ι30639
    have h3 : 3 * L ≤ 100 * L ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 100 * L by linarith) hL0.le
      linarith
    have : 3 * L / n ≤ 1 := by rw [div_le_one hn0]; linarith
    exact pow_nonneg (by linarith) _
  have hlow := s062_Elow30639_ge (k := k) (c := c) (b := b) (j := j) hn ht2' hι0
  rw [hq] at hlow
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (L + 1))
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlb : Real.log (2 * Real.exp 1 * b) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlj : Real.log (2 * Real.exp 1 * j) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have h5 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  refine ⟨c * (1 + Real.log γ) + b * (1 + Real.log β') + j * (1 + Real.log β) -
    (γ + β' + 2 * β) * L - 3 * Lg - 4 - Real.log 4, ?_, ?_, ?_⟩
  · -- `Y ≥ -6L`
    have h1 : 0 ≤ (c : ℝ) * (1 + Real.log γ) := by positivity
    have h2 : 0 ≤ (b : ℝ) * (1 + Real.log β') := mul_nonneg (by positivity) lb0
    have hlb20 : -(1 / 20 : ℝ) ≤ 1 + Real.log β := by
      have h := Real.log_le_log (by positivity) hβ1
      rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h
      linarith
    exact s062_Ybound h1 h2 (by positivity) hjL hlb20 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) s2 hL100 hlog h5
  · -- `C(n,k) 2^{-k²} e^Y ≤ E_low`
    set E0 := s062e0 (1 / 2) (s062D30639 n k c b j).s (s062D30639 n k c b j).rq ^ n
    set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k
    set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
    set Tb' := (n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b
    set Tj' := (n.choose j : ℝ) * ((1 / 2 : ℝ) ^ b) ^ j
    have hE0'' : Real.exp (-(γ + β' + 2 * β) * L - 2) ≤ E0 := by
      have h := hE0
      simp only [hq] at h
      exact h
    have hE0' : 0 ≤ E0 := le_trans (Real.exp_pos _).le hE0''
    have hY : Real.exp (c * (1 + Real.log γ) + b * (1 + Real.log β') + j * (1 + Real.log β) -
        (γ + β' + 2 * β) * L - 3 * Lg - 4 - Real.log 4) ≤ 1 / 4 * (Tc' * Tb' * Tj' * E0) := by
      have := mul_le_mul (mul_le_mul (mul_le_mul Tc Tb (Real.exp_pos _).le (by positivity)) Tj
        (Real.exp_pos _).le (by positivity)) hE0'' (Real.exp_pos _).le (by positivity)
      rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
      simp only [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hTk0 : 0 ≤ Tk' := by positivity
    have hP : 0 ≤ Tk' * (Tc' * Tb' * Tj') * E0 := by positivity
    have hlow' : (1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n) * s062ι30639 n k c b j *
        (Tk' * (Tc' * Tb' * Tj') * E0) ≤ s062Elow30639 n := by
      refine le_trans (le_of_eq ?_) hlow
      ring
    calc Tk' * Real.exp (c * (1 + Real.log γ) + b * (1 + Real.log β') + j * (1 + Real.log β) -
          (γ + β' + 2 * β) * L - 3 * Lg - 4 - Real.log 4)
        ≤ Tk' * (1 / 4 * (Tc' * Tb' * Tj' * E0)) := mul_le_mul_of_nonneg_left hY hTk0
      _ = 1 / 4 * (Tk' * (Tc' * Tb' * Tj') * E0) := by ring
      _ ≤ (1 - ((k + c + b + j : ℕ) : ℝ) ^ 2 / n) * s062ι30639 n k c b j *
          (Tk' * (Tc' * Tb' * Tj') * E0) := mul_le_mul_of_nonneg_right hFι hP
      _ ≤ s062Elow30639 n := hlow'
  · -- the exponent
    have hex := s062_exp30639 (L := L) (ℓ := Real.log L) (k := k) (c := c) (b := b) (j := j)
      (γ := γ) (β' := β') (β := β) hL0.le (by linarith only [hlog1]) (by linarith only [k3])
      (by linarith only [c3]) (by linarith only [b3]) j1 hjL lg1 lg3 lb0 lb2 lc1
      (s062_f1_ge hγ1 hγ2) (s062_f2_ge hβ'1 hβ'2) (s062_f3_ge hβ1 hβ2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Tk (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hLg := s062_Lg_le (L := L) (by linarith only [hL100])
    have hsq : Real.log L ≤ Real.log L ^ 2 := le_self_pow₀ hlog1 (by norm_num)
    linarith only [hex, hlk, hLg, h5, hsq]

/-! ## The middle range -/

/-- `C(k,i) C(n-k,k-i) / C(n,k) ≤ 2 (k²/n)^i` when `2k² ≤ n`. -/
lemma s062_meet_ratio {n k i : ℕ} (hik : i ≤ k) (hk : 1 ≤ k) (hkn : 2 * k ^ 2 ≤ n) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) ≤
      2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ) := by
  have hn : (0 : ℝ) < n := by
    have : 0 < n := by nlinarith
    exact_mod_cast this
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (2 : ℝ) * k ^ 2 ≤ n := by exact_mod_cast hkn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the three bounds
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  have h2 : ((n - k).choose (k - i) : ℝ) ≤ (n : ℝ) ^ (k - i) / (k - i).factorial := by
    refine (Nat.choose_le_pow_div (k - i) (n - k)).trans ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    exact_mod_cast Nat.sub_le n k
  have h3 := s062_choose_ge n k
  -- `k!/(k-i)! ≤ k^i`
  have h4 : (k.factorial : ℝ) ≤ (k : ℝ) ^ i * (k - i).factorial := by
    have e := Nat.factorial_mul_descFactorial hik
    have d := Nat.descFactorial_le_pow k i
    have : k.factorial ≤ k ^ i * (k - i).factorial := by
      rw [← e, mul_comm]; exact Nat.mul_le_mul_right _ d
    exact_mod_cast this
  -- `(n / (n+1-k))^k ≤ 2`
  have h5 : (n : ℝ) ^ k ≤ 2 * ((n + 1 - k : ℕ) : ℝ) ^ k := by
    have hss : (k : ℝ) ≤ k ^ 2 := by nlinarith
    have hb := one_sub_pow_ge (x := (k : ℝ) / n) (by rw [div_le_one hn]; nlinarith) k
    have e : ((n : ℝ) - k) ^ k = (n : ℝ) ^ k * (1 - k / n) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    have : (k : ℝ) * (k / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    have h6 : (n : ℝ) ^ k / 2 ≤ ((n : ℝ) - k) ^ k := by
      rw [e]; have hpos : 0 < (n : ℝ) ^ k := by positivity
      nlinarith
    have h7 : (n : ℝ) - k ≤ ((n + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; linarith
    have := h6.trans (pow_le_pow_left₀ (by nlinarith) h7 k)
    linarith
  -- combine
  have hfi : (0 : ℝ) < (k - i).factorial := by positivity
  have hfk : (0 : ℝ) < k.factorial := by positivity
  have hnk : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by
      have : k ≤ n := by nlinarith
      omega
    exact_mod_cast this
  have hnpow : (n : ℝ) ^ k = (n : ℝ) ^ i * (n : ℝ) ^ (k - i) := by
    rw [← pow_add]; congr 1; omega
  calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ)
      ≤ (k : ℝ) ^ i * ((n : ℝ) ^ (k - i) / (k - i).factorial) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (k : ℝ) ^ (2 * i) * (n : ℝ) ^ (k - i) / k.factorial := by
        rw [mul_div_assoc', div_le_div_iff₀ hfi hfk]
        have : (k : ℝ) ^ i * (n : ℝ) ^ (k - i) * k.factorial ≤
            (k : ℝ) ^ i * (n : ℝ) ^ (k - i) * ((k : ℝ) ^ i * (k - i).factorial) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        refine this.trans (le_of_eq ?_)
        ring
    _ = 2 * ((k : ℝ) ^ 2 / n) ^ i * ((n : ℝ) ^ k / (2 * k.factorial)) := by
        rw [hnpow, div_pow, ← pow_mul]; field_simp
    _ ≤ 2 * ((k : ℝ) ^ 2 / n) ^ i * (((n + 1 - k : ℕ) : ℝ) ^ k / k.factorial) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) hfk]
        nlinarith
    _ ≤ 2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

set_option maxHeartbeats 1600000 in
/-- **The middle range of frame 30639 is negligible**: `Mid / E_low² → 0`. -/
theorem s062_Mid30639_tendsto : Tendsto (fun n => s062Mid (1 / 2) n (s062k30639 n)
    (s062i1_30639 n) (s062i2_30639 n) / s062Elow30639 n ^ 2) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < Real.log 2 / 40 := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.exp (13 * s059L n + 0 - Real.log 2 / 40 * s059L n ^ 2))
      atTop (𝓝 0) := (tendsto_exp_quad 13 0 hc).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s062Mid
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
      (sq_nonneg _)
  have ez := s062_ev_small 2 (b := 3 / 20) (by norm_num) 2 (c := 1) one_pos
  filter_upwards [s062_Elow30639_ev, s062_sizes30639, ez, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hE hs hz hL100 hn
  obtain ⟨Y, hY6, hYE, -⟩ := hE
  obtain ⟨⟨k1, k2, -, -, -⟩, -, -, -⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set i₁ := s062i1_30639 n
  set i₂ := s062i2_30639 n
  have hz' : 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 20 * L))) ≤ 1 := hz
  have h2L : 2 * L ^ 2 ≤ (2 : ℝ) ^ (3 / 20 * L) := by
    have := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 * L))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)] at this
    simpa using this
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set Tk := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k with hTk
  have hk2 : 2 * k ^ 2 ≤ n := by
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
      have h1 := h2L
      have h2 : (2 : ℝ) ^ (3 / 20 * L) ≤ (2 : ℝ) ^ L :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hnL]; linarith
    exact_mod_cast this
  have hchk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by nlinarith)
  have hTk0 : 0 < Tk := by positivity
  have hEpos : 0 < Tk * Real.exp Y := by positivity
  have hE0 : 0 < s062Elow30639 n := lt_of_lt_of_le hEpos hYE
  -- the parameter `z`
  set z := L ^ 2 * (2 : ℝ) ^ (3 / 5 * L + 1) / n with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [hzdef, div_le_iff₀ hn0, hnL]
    have e1 : (2 : ℝ) ^ (3 / 5 * L + 1) = 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have e2 : (2 : ℝ) ^ (-(1 / 4 * L)) * (2 : ℝ) ^ L =
        (2 : ℝ) ^ (3 / 20 * L) * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h2L (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L))
    linarith
  have hz1 : z ≤ 1 := hzq.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  -- the terms
  have hi₂L : (i₂ : ℝ) ≤ 3 / 5 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi₁L : L / 10 ≤ (i₁ : ℝ) + 1 := (Nat.lt_floor_add_one (L / 10)).le
  have hterm : ∀ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) *
      ((n - k).choose (k - i) : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)) ≤
      2 * Tk ^ 2 * z ^ (i₁ + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    by_cases hik : i ≤ k
    · have hr := s062_meet_ratio hik k1 hk2
      have hq : (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2) := by
        have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) =
            (1 / 2) ^ (2 * k ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (1 / 2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h3 : (1 / 2 : ℝ) ^ (2 * k ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)
            = (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * ((1 / 2) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2)) := by
              rw [h2, mul_one]
          _ = (1 / 2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (i ^ 2) := by rw [← mul_assoc, h1]
          _ = _ := by rw [h3]
      have hki : (k : ℝ) ^ 2 * (2 : ℝ) ^ i / n ≤ z := by
        rw [hzdef]
        refine div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) k2 2)
          ?_ (by positivity) (by positivity)) hn0.le
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ i₂ := by exact_mod_cast hi2
          linarith)
      have hzi : ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i ≤ z ^ (i₁ + 1) :=
        (pow_le_pow_left₀ (by positivity) hki i).trans (pow_le_pow_of_le_one hz0 hz1 hi1)
      rw [hq]
      have e : ((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2) = ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, sq i]; ring
      calc (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2)))
          ≤ (n.choose k : ℝ) * ((2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ)) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2))) := by
            gcongr
        _ = 2 * Tk ^ 2 * (((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2)) := by rw [hTk]; ring
        _ ≤ 2 * Tk ^ 2 * z ^ (i₁ + 1) := by rw [e]; gcongr
    · push Not at hik
      rw [Nat.choose_eq_zero_of_lt hik]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
  -- the sum
  have hsum : s062Mid (1 / 2) n k i₁ i₂ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
    unfold s062Mid
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2))
        ≤ ∑ _i ∈ Ioc i₁ i₂, 2 * Tk ^ 2 * z ^ (i₁ + 1) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℕ) : ℝ) * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((i₂ - i₁ : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast Nat.sub_le _ _
          linarith
  -- conclude
  have hzp : z ^ (i₁ + 1) ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
    calc z ^ (i₁ + 1) ≤ ((2 : ℝ) ^ (-(1 / 4 * L))) ^ (i₁ + 1) :=
          pow_le_pow_left₀ hz0 hzq _
      _ = (2 : ℝ) ^ (-(1 / 4 * L) * ((i₁ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
  have hYe : Real.exp (-(2 * Y)) ≤ Real.exp (12 * L) := Real.exp_le_exp.2 (by linarith)
  calc s062Mid (1 / 2) n k i₁ i₂ / s062Elow30639 n ^ 2
      ≤ s062Mid (1 / 2) n k i₁ i₂ / (Tk * Real.exp Y) ^ 2 := by
        refine div_le_div_of_nonneg_left (by
          unfold s062Mid
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (by positivity) (pow_le_pow_left₀ hEpos.le hYE 2)
    _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) / (Tk * Real.exp Y) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * L * z ^ (i₁ + 1) * Real.exp (-(2 * Y)) := by
        have hT : Tk ≠ 0 := hTk0.ne'
        rw [show Real.exp (-(2 * Y)) = (Real.exp Y ^ 2)⁻¹ by
          rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num]
        field_simp
    _ ≤ 2 * L * (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) * Real.exp (12 * L) := by
        gcongr
    _ ≤ Real.exp (13 * L + 0 - Real.log 2 / 40 * L ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog : Real.log (2 * L) ≤ L := by
          have := Real.log_le_sub_one_of_pos hL0
          rw [Real.log_mul (by norm_num) hL0.ne']
          have := Real.log_two_lt_d9
          linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * L), ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : Real.log 2 * (-(1 / 4 * L) * (L / 10)) = -(Real.log 2 / 40 * L ^ 2) := by ring
        rw [e]; linarith

/-! ## The remaining hypotheses -/

theorem s062_Elow30639_tendsto : Tendsto s062Elow30639 atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := 4 / 10) (by norm_num) 24 38).comp s059_tendsto_L
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hg)
  filter_upwards [s062_Elow30639_ev] with n hE
  obtain ⟨Y, -, h1, h2⟩ := hE
  exact h2.trans h1

theorem s062_ι30639_tendsto : Tendsto (fun n => s062ι30639 n (s062k30639 n) (s062c30639 n)
    (s062b30639 n) (s062j30639 n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 75 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (s062_tendsto_L_pow 2 one_pos 75)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1]
      with n hs hL h3 hn
    obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
    have hinv := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < s059L n := by linarith
    have hx : 3 * s059L n / n = 3 * s059L n * (2 : ℝ) ^ (-s059L n) := by rw [div_eq_mul_inv, hinv]
    have hx1 : 3 * s059L n / n ≤ 1 := by
      rw [hx]
      have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
      simp only [one_mul] at this
      have h : s059L n ≤ s059L n ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
      linarith
    unfold s062ι30639
    refine le_trans ?_ (one_sub_pow_ge hx1 _)
    have ht : ((5 * (s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n) : ℕ) : ℝ) ≤
        25 * s059L n := by push_cast; linarith
    rw [hx]
    simp only [one_mul]
    have := mul_le_mul_of_nonneg_right ht
      (by positivity : (0 : ℝ) ≤ 3 * s059L n * (2 : ℝ) ^ (-s059L n))
    nlinarith
  · filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1]
      with n hs hL h3 hn
    have hinv := s062_inv_n hn
    have hL0 : 0 < s059L n := by linarith
    have hx1 : 3 * s059L n / n ≤ 1 := by
      rw [div_eq_mul_inv, hinv]
      have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
      simp only [one_mul] at this
      have h : s059L n ≤ s059L n ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
      linarith
    unfold s062ι30639
    exact pow_le_one₀ (by linarith) (by
      have : 0 ≤ 3 * s059L n / n := by positivity
      linarith)

/-- The far pairs of frame 30639. -/
theorem s062_Λ30639_ev : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s062D30639n n).s,
    ∀ ω' ∈ s062Cfg n (s062D30639n n).s, (ω (s062D30639n n).a0 ∩ ω' (s062D30639n n).a0).card ≤
      s062i1_30639 n →
      (2 : ℝ) ^ ((s062D30639n n).A ω ∩ (s062D30639n n).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
  intro ω hω ω' hω' hi
  have hΛ := s062_Lam_30639 hω hω' (L := s059L n) (by linarith) b2 (by push_cast; linarith)
    (by linarith)
  have hi' : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s059L n / 10 := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i1_30639 n := by exact_mod_cast hi
    exact this.trans (Nat.floor_le (by positivity))
  unfold s062θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine hΛ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

/-- **A good configuration gives a partition of frame 30639** when every point has a successor
outside every `t`-set, `t ≥ k + c + b + j`. -/
theorem s062_map30639 {n k c b j t : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hb : 1 ≤ b) (hj : 1 ≤ j)
    (ht : k + c + b + j ≤ t) (htn : t ≤ n) {x : Fin n × Fin n → Bool}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s062D30639 n k c b j).s)
    (hG : (s062D30639 n k c b j).Good ω x) (hD : Modal.S045.Deg t x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) frame30639 := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [s062D30639, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3 hG
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_30639 (Finset.disjoint_left.2 d01) (Finset.disjoint_left.2 d02)
    (Finset.disjoint_left.2 d03) (Finset.disjoint_left.2 d12) (Finset.disjoint_left.2 d13)
    (Finset.disjoint_left.2 d23) (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega))
    (ne _ (by omega)) hG (s059_out_of_deg htn hD _ ?_)
  have := s059_card_union4_le (ω 0) (ω 1) (ω 2) (ω 3)
  omega

end Modal.Random
