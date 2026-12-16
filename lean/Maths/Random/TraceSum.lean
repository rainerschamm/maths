import Mathlib

/-!
# The trace of `Π^k` tends to zero

Monograph, Theorem 173 (S173), the last step of "the frames `Z_k` are absent". For
`0 < q < 1` and `t, s ∈ {1, …, n}` let

  `Π(t, s) = Pr(Bin(n, q^t) = s) = C(n, s) q^{ts} (1 - q^t)^{n-s}`   (`PiMat q n t s`).

We prove `tr(Π^k) → 0` as `n → ∞` for every `k ≥ 1` (`trace_tendsto_zero`), where
`tr(Π^k) = ∑_{t_0, …, t_{k-1} ∈ {1..n}} ∏_j Π(t_j, t_{j+1})` with indices mod `k`. The rate
`O(1/log n)` of the book is not stated, but the proof gives `O(1/√(log n))`.

## Proof

* `trace_pow_succ_eq`: the cycle sum is `tr(A^k)` for the matrix `A = Π` on `Icc 1 n`.
* Every row of `Π` sums to at most `1` (binomial theorem), so `Π` and its powers are
  substochastic (`SubStoch`). Let `τ` be the fixed point `n q^τ = τ` (`exists_fixed`),
  `θ = √(8 log τ)` and `T₁ = τ + 2 log_{1/q} τ`. A step `a → b` is *normal*
  (`NormalStep`) if `a ≤ T₁` and `|b - n q^a| ≤ θ (√(n q^a) + θ)`. Split `Π = G + B` into
  normal and other steps; then `tr(Π^k) ≤ tr(G^k) + k ∑ B` (`trace_pow_mul_le`, using that
  products of substochastic matrices have entries at most `1`).
* `∑ B` (`bad_sum_le`): for `a ≤ T₁` the row of `B` is a binomial tail, at most
  `2 e^{-θ²/4} = 2/τ²` by an exponential-moment (Bernstein-type) bound (`binom_tail_le`);
  for `a > T₁` it is at most `n q^a`, and these sum to at most `n q^{T₁}/(1-q) = 1/((1-q)τ)`.
* `tr(G^k)`: a non-zero diagonal entry of `G^k` starts three consecutive normal steps
  (`three_steps`), which force `|t - τ| < 1` (`normal_near_fixed`: if `t ≥ τ + 1` the next
  point is so small that the one after it exceeds `T₁`; if `t ≤ τ - 1` the next point
  already exceeds `T₁`). So only the at most two integers within `1` of `τ` contribute, and
  there `Π(s, t) ≤ e^{q^s t}/√t ≤ e/√(τ - 1)` (Poisson bound and Stirling,
  `piMat_le_inv_sqrt`), giving `tr(G^k) ≤ 2e/√(τ - 1)` (`trace_pow_le_of_support`).
* The finitely many inequalities used hold for large `τ` (`eventually_conds`), and `τ → ∞`
  as `n → ∞` (`fixed_ge`).
-/

namespace Modal.Random

open Finset Filter Real Topology Matrix
open scoped Nat

section Paths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entries of `A^(m+1)` as sums over paths `v 0 → v 1 → ⋯ → v m → j`. -/
lemma pow_succ_apply_path (f : ι → ι → ℝ) :
    ∀ (m : ℕ) (i j : ι), (Matrix.of f ^ (m + 1)) i j = ∑ v : Fin (m + 1) → ι,
      (if v 0 = i then (1 : ℝ) else 0) *
        ∏ l : Fin (m + 1), f (v l) (Fin.snoc (α := fun _ => ι) v j l.succ) := by
  intro m
  induction m with
  | zero =>
    intro i j
    rw [pow_one, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Fin.snoc]
  | succ m ih =>
    intro i j
    have key : ∀ (a : ι) (v : Fin (m + 1) → ι),
        ∏ l : Fin (m + 2), f (Fin.cons (α := fun _ => ι) a v l)
          (Fin.snoc (α := fun _ => ι) (Fin.cons (α := fun _ => ι) a v) j l.succ) =
        f a (v 0) * ∏ l : Fin (m + 1), f (v l) (Fin.snoc (α := fun _ => ι) v j l.succ) := by
      intro a v
      rw [Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 2
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    conv_rhs => rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, key, Matrix.of_apply]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, one_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The trace of `A^(m+1)` as a sum over cycles. -/
lemma trace_pow_succ_eq (f : ι → ι → ℝ) (m : ℕ) :
    (Matrix.of f ^ (m + 1)).trace =
      ∑ t : Fin (m + 1) → ι, ∏ j : Fin (m + 1), f (t j) (t (finRotate (m + 1) j)) := by
  simp only [Matrix.trace, Matrix.diag, pow_succ_apply_path]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  refine Finset.prod_congr rfl fun l _ => ?_
  congr 1
  induction l using Fin.lastCases with
  | last => simp
  | cast l =>
    rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    congr 1
    ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last l).ne]
    simp

/-- Nonnegative entries and row sums at most one. -/
def SubStoch (M : Matrix ι ι ℝ) : Prop := (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j ≤ 1

omit [DecidableEq ι] in
lemma SubStoch.le_one {M : Matrix ι ι ℝ} (h : SubStoch M) (i j : ι) : M i j ≤ 1 :=
  (single_le_sum (fun j _ => h.1 i j) (mem_univ j)).trans (h.2 i)

lemma SubStoch.one : SubStoch (1 : Matrix ι ι ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> norm_num
  · simp [Matrix.one_apply]

omit [DecidableEq ι] in
lemma SubStoch.mul {M N : Matrix ι ι ℝ} (hM : SubStoch M) (hN : SubStoch N) :
    SubStoch (M * N) := by
  refine ⟨fun i j => sum_nonneg fun r _ => mul_nonneg (hM.1 _ _) (hN.1 _ _), fun i => ?_⟩
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  calc ∑ r, ∑ j, M i r * N r j = ∑ r, M i r * ∑ j, N r j := by simp [mul_sum]
    _ ≤ ∑ r, M i r * 1 := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hN.2 r) (hM.1 i r)
    _ ≤ 1 := by simpa using hM.2 i

lemma SubStoch.pow {M : Matrix ι ι ℝ} (h : SubStoch M) : ∀ m : ℕ, SubStoch (M ^ m)
  | 0 => by rw [pow_zero]; exact SubStoch.one
  | m + 1 => by rw [pow_succ]; exact (SubStoch.pow h m).mul h

omit [DecidableEq ι] in
lemma SubStoch.of_le {M N : Matrix ι ι ℝ} (hM : SubStoch M)
    (hN : ∀ i j, 0 ≤ N i j ∧ N i j ≤ M i j) : SubStoch N :=
  ⟨fun i j => (hN i j).1, fun i => (sum_le_sum fun j _ => (hN i j).2).trans (hM.2 i)⟩

omit [DecidableEq ι] in
/-- `tr(B Y) ≤ ∑ B` when `0 ≤ B` and `Y` is substochastic. -/
lemma trace_mul_le_sum {B Y : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (hY : SubStoch Y) :
    (B * Y).trace ≤ ∑ i, ∑ j, B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_of_le_one_right (hB i j) (hY.le_one j i)

/-- Splitting `A = G + B`: `tr(A^m X) ≤ tr(G^m X) + m ∑ B`. -/
lemma trace_pow_mul_le {A G B : Matrix ι ι ℝ} (hA : A = G + B) (hAs : SubStoch A)
    (hG : SubStoch G) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ (m : ℕ) (X : Matrix ι ι ℝ), SubStoch X →
      (A ^ m * X).trace ≤ (G ^ m * X).trace + m * ∑ i, ∑ j, B i j := by
  intro m
  induction m with
  | zero => intro X _; simp
  | succ m ih =>
    intro X hX
    have h1 : A ^ (m + 1) * X = A ^ m * (G * X) + A ^ m * (B * X) := by
      rw [pow_succ, mul_assoc, show A * X = G * X + B * X by rw [hA, add_mul], mul_add]
    have h2 : (A ^ m * (B * X)).trace = (B * (X * A ^ m)).trace := by
      rw [Matrix.trace_mul_comm, mul_assoc]
    have h3 := ih (G * X) (hG.mul hX)
    have h4 := trace_mul_le_sum hB (hX.mul (hAs.pow m))
    have h5 : G ^ m * (G * X) = G ^ (m + 1) * X := by rw [pow_succ, mul_assoc]
    rw [h5] at h3
    rw [h1, Matrix.trace_add, h2]
    push_cast
    linarith

omit [DecidableEq ι] in
lemma exists_of_mul_apply_ne_zero {G Y : Matrix ι ι ℝ} {i j : ι} (h : (G * Y) i j ≠ 0) :
    ∃ s, G i s ≠ 0 ∧ Y s j ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩

omit [DecidableEq ι] in
lemma mul_apply_ge {G Y : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j) (hY : ∀ i j, 0 ≤ Y i j)
    (i s j : ι) : G i s * Y s j ≤ (G * Y) i j := by
  rw [Matrix.mul_apply]
  exact single_le_sum (f := fun r => G i r * Y r j) (fun r _ => mul_nonneg (hG _ _) (hY _ _))
    (mem_univ s)

lemma pow_nonneg' {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j) (m : ℕ) (i j : ι) :
    0 ≤ (G ^ m) i j :=
  Matrix.pow_apply_nonneg hG m i j

/-- A diagonal entry of `G^(m+1)` that is not zero starts three consecutive steps of `G`. -/
lemma three_steps {G : Matrix ι ι ℝ} (hG : ∀ i j, 0 ≤ G i j) (m : ℕ) (t : ι)
    (ht : (G ^ (m + 1)) t t ≠ 0) :
    ∃ s r u, G t s ≠ 0 ∧ G s r ≠ 0 ∧ G r u ≠ 0 := by
  have hp := pow_nonneg' hG
  have hpos : 0 < (G ^ (m + 1)) t t := lt_of_le_of_ne (hp _ t t) (Ne.symm ht)
  have h3 : (G ^ (m + 1)) t t * (G ^ (m + 1)) t t * (G ^ (m + 1)) t t ≤
      (G ^ (3 * m + 3)) t t := by
    have he : G ^ (3 * m + 3) = G ^ (m + 1) * G ^ (m + 1) * G ^ (m + 1) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [he]
    calc (G ^ (m + 1)) t t * (G ^ (m + 1)) t t * (G ^ (m + 1)) t t
        ≤ (G ^ (m + 1) * G ^ (m + 1)) t t * (G ^ (m + 1)) t t := by
          exact mul_le_mul_of_nonneg_right (mul_apply_ge (hp _) (hp _) t t t) (hp _ t t)
      _ ≤ _ := mul_apply_ge (fun i j => by rw [← pow_add]; exact hp _ i j) (hp _) t t t
  have hne : (G * (G * (G * G ^ (3 * m)))) t t ≠ 0 := by
    rw [← pow_succ', ← pow_succ', ← pow_succ']
    exact (lt_of_lt_of_le (by positivity) h3).ne'
  obtain ⟨s, hs, h1⟩ := exists_of_mul_apply_ne_zero hne
  obtain ⟨r, hr, h2⟩ := exists_of_mul_apply_ne_zero h1
  obtain ⟨u, hu, -⟩ := exists_of_mul_apply_ne_zero h2
  exact ⟨s, r, u, hs, hr, hu⟩

/-- If every diagonal entry of `G^(m+1)` that is not zero lies in `P`, and `G s t ≤ c t`
for `s, t ∈ P`, then `tr(G^(m+1)) ≤ ∑_{t ∈ P} c t`. -/
lemma trace_pow_le_of_support {G : Matrix ι ι ℝ} (hG : SubStoch G) (m : ℕ) (P : ι → Prop)
    [DecidablePred P] (hP : ∀ t, (G ^ (m + 1)) t t ≠ 0 → P t) (c : ι → ℝ)
    (hc0 : ∀ t, 0 ≤ c t) (hc : ∀ s t, P s → P t → G s t ≤ c t) :
    (G ^ (m + 1)).trace ≤ ∑ t, if P t then c t else 0 := by
  have hp := pow_nonneg' hG.1
  refine sum_le_sum fun t _ => ?_
  simp only [Matrix.diag]
  split_ifs with ht
  · rw [pow_succ, Matrix.mul_apply]
    calc ∑ s, (G ^ m) t s * G s t ≤ ∑ s, (G ^ m) t s * c t := by
          refine sum_le_sum fun s _ => ?_
          by_cases h0 : (G ^ m) t s * G s t = 0
          · rw [h0]; exact mul_nonneg (hp m t s) (hc0 t)
          · have hs : P s := by
              apply hP
              have hle := mul_apply_ge hG.1 (hp m) s t s
              rw [← pow_succ'] at hle
              have : 0 < G s t * (G ^ m) t s :=
                lt_of_le_of_ne (mul_nonneg (hG.1 s t) (hp m t s))
                  (by rw [mul_comm]; exact Ne.symm h0)
              exact (lt_of_lt_of_le this hle).ne'
            exact mul_le_mul_of_nonneg_left (hc s t hs ht) (hp m t s)
      _ = (∑ s, (G ^ m) t s) * c t := by rw [sum_mul]
      _ ≤ 1 * c t := mul_le_mul_of_nonneg_right ((hG.pow m).2 t) (hc0 t)
      _ = c t := one_mul _
  · by_contra hne
    exact ht (hP t (fun h => hne (by rw [h])))

end Paths

/-! ### Binomial probabilities -/

/-- Π(t,s) = Pr(Bin(n, q^t) = s). -/
noncomputable def PiMat (q : ℝ) (n t s : ℕ) : ℝ :=
  (n.choose s : ℝ) * q ^ (t * s) * (1 - q ^ t) ^ (n - s)

lemma piMat_eq (q : ℝ) (n t s : ℕ) :
    PiMat q n t s = (q ^ t) ^ s * (1 - q ^ t) ^ (n - s) * n.choose s := by
  unfold PiMat; rw [pow_mul]; ring

lemma piMat_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n t s : ℕ) : 0 ≤ PiMat q n t s := by
  have : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1
  have : 0 ≤ 1 - q ^ t := by linarith
  unfold PiMat; positivity

lemma range_succ_eq_insert (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by
  ext x; simp only [mem_range, mem_insert, mem_Icc]; omega

lemma sum_range_piMat (q : ℝ) (n t : ℕ) : ∑ s ∈ range (n + 1), PiMat q n t s = 1 := by
  have h := (add_pow (q ^ t) (1 - q ^ t) n).symm
  rw [add_sub_cancel, one_pow] at h
  simpa only [piMat_eq] using h

lemma row_sum_eq {q : ℝ} (n t : ℕ) :
    ∑ s ∈ Icc 1 n, PiMat q n t s = 1 - (1 - q ^ t) ^ n := by
  have h := sum_range_piMat q n t
  rw [range_succ_eq_insert, sum_insert (by simp)] at h
  have h0 : PiMat q n t 0 = (1 - q ^ t) ^ n := by simp [PiMat]
  linarith

lemma row_sum_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n t : ℕ) :
    ∑ s ∈ Icc 1 n, PiMat q n t s ≤ 1 := by
  rw [row_sum_eq]
  have : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1
  have : 0 ≤ (1 - q ^ t) ^ n := pow_nonneg (by linarith) n
  linarith

lemma row_sum_le_mean {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n t : ℕ) :
    ∑ s ∈ Icc 1 n, PiMat q n t s ≤ n * q ^ t := by
  rw [row_sum_eq]
  have : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q ^ t by linarith) n
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
  linarith

/-- `∑_s Pr(Bin(n,p) = s) e^{c s} ≤ e^{n p (c + c²)}` for `|c| ≤ 1`. -/
lemma binom_mgf_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {c : ℝ} (hc : |c| ≤ 1) :
    ∑ s ∈ range (n + 1), p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (c * s) ≤
      exp (n * p * (c + c ^ 2)) := by
  have h1 : ∑ s ∈ range (n + 1), p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (c * s) =
      (p * exp c + (1 - p)) ^ n := by
    rw [add_pow]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have h2 : exp c - 1 - c ≤ c ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hc)
  have h3 : p * exp c + (1 - p) ≤ exp (p * (c + c ^ 2)) := by
    have := Real.add_one_le_exp (p * (c + c ^ 2))
    nlinarith
  rw [h1]
  calc (p * exp c + (1 - p)) ^ n ≤ exp (p * (c + c ^ 2)) ^ n :=
        pow_le_pow_left₀ (by nlinarith [Real.exp_pos c]) h3 n
    _ = exp (n * p * (c + c ^ 2)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- A Bernstein-type bound: `Pr(|X - μ| > θ(√μ + θ)) ≤ 2 e^{-θ²/4}` for `X ~ Bin(n,p)`. -/
lemma binom_tail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∑ s ∈ range (n + 1), (if θ * (√(n * p) + θ) < |(s : ℝ) - n * p| then
      p ^ s * (1 - p) ^ (n - s) * n.choose s else 0) ≤ 2 * exp (-(θ ^ 2 / 4)) := by
  set μ : ℝ := n * p with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set r := √μ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = μ := Real.sq_sqrt hμ0
  set u := θ * (r + θ) with hu
  set l := θ / (2 * (r + θ)) with hl
  have hrθ : 0 < r + θ := by linarith
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]; linarith
  have hlu : l * u = θ ^ 2 / 2 := by rw [hl, hu]; field_simp
  have hml : μ * l ^ 2 ≤ θ ^ 2 / 4 := by
    rw [hl, div_pow, ← hrr]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : r ^ 2 ≤ (r + θ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg θ]
  have hw : ∀ s : ℕ, 0 ≤ p ^ s * (1 - p) ^ (n - s) * n.choose s := fun s => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hterm : ∀ s ∈ range (n + 1), (if u < |(s : ℝ) - μ| then
      p ^ s * (1 - p) ^ (n - s) * n.choose s else 0) ≤
      exp (-(l * (μ + u))) * (p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (l * s)) +
      exp (l * (μ - u)) * (p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (-l * s)) := by
    intro s _
    have hws := hw s
    have e1 : exp (-(l * (μ + u))) * exp (l * s) = exp (l * (s - μ - u)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : exp (l * (μ - u)) * exp (-l * s) = exp (l * (μ - u - s)) := by
      rw [← Real.exp_add]; ring_nf
    have hrw : exp (-(l * (μ + u))) * (p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (l * s)) +
        exp (l * (μ - u)) * (p ^ s * (1 - p) ^ (n - s) * n.choose s * exp (-l * s)) =
        p ^ s * (1 - p) ^ (n - s) * n.choose s * (exp (l * (s - μ - u)) +
          exp (l * (μ - u - s))) := by
      rw [← e1, ← e2]; ring
    rw [hrw]
    split_ifs with h
    · refine le_mul_of_one_le_right hws ?_
      rcases le_abs'.1 h.le with h' | h'
      · have : 1 ≤ exp (l * (μ - u - s)) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (l * (s - μ - u))]
      · have : 1 ≤ exp (l * (s - μ - u)) := Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (l * (μ - u - s))]
    · positivity
  have hup := binom_mgf_le hp0 hp1 n (c := l) (by rw [abs_of_pos hl0]; exact hl1)
  have hlo := binom_mgf_le hp0 hp1 n (c := -l) (by rw [abs_neg, abs_of_pos hl0]; exact hl1)
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hb1 : exp (-(l * (μ + u))) * exp (μ * (l + l ^ 2)) ≤ exp (-(θ ^ 2 / 4)) := by
    rw [← Real.exp_add]; gcongr; nlinarith
  have hb2 : exp (l * (μ - u)) * exp (μ * (-l + (-l) ^ 2)) ≤ exp (-(θ ^ 2 / 4)) := by
    rw [← Real.exp_add]; gcongr; nlinarith
  calc _ ≤ _ := hsum
    _ ≤ exp (-(l * (μ + u))) * exp (μ * (l + l ^ 2)) +
        exp (l * (μ - u)) * exp (μ * (-l + (-l) ^ 2)) := by
        gcongr
    _ ≤ _ := by linarith

/-- The Poisson weight `U^t e^{-U} / t!`, at most `t^t e^{-t} / t!`. -/
lemma poisson_le_peak (t : ℕ) {U : ℝ} (hU : 0 ≤ U) (ht : 1 ≤ t) :
    U ^ t * exp (-U) / t ! ≤ (t : ℝ) ^ t * exp (-t) / t ! := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (U / t) ^ t ≤ exp (U / t - 1) ^ t := by
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (U / t - 1)]) t
  rw [← Real.exp_natCast_mul, div_pow] at h1
  have h2 : (t : ℝ) * (U / t - 1) = U - t := by field_simp
  rw [h2, div_le_iff₀ (by positivity)] at h1
  calc U ^ t * exp (-U) ≤ exp (U - t) * t ^ t * exp (-U) := by gcongr
    _ = t ^ t * exp (-t) := by rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]; ring_nf

/-- Stirling: `t^t e^{-t} / t! ≤ 1/√t`. -/
lemma peak_le_inv_sqrt' {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ t * exp (-t) / t ! ≤ 1 / √(t : ℝ) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hf : (0 : ℝ) < t ! := by exact_mod_cast Nat.factorial_pos t
  set X : ℝ := ((t : ℝ) / exp 1) ^ t with hX
  have hX0 : 0 < X := by positivity
  have hXe : (t : ℝ) ^ t * exp (-t) = X := by
    rw [hX, div_pow, Real.exp_one_pow, Real.exp_neg, div_eq_mul_inv]
  have hs := Stirling.sqrt_pi_le_stirlingSeq (show t ≠ 0 by omega)
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at hs
  have hpi : (1 : ℝ) ≤ √π := by
    rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
  have h2t : √(t : ℝ) ≤ √(2 * t : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hst : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  have hle : √(t : ℝ) * X ≤ t ! := by
    calc √(t : ℝ) * X ≤ √π * (√(2 * t : ℝ) * X) := by
          rw [← mul_assoc]; gcongr; nlinarith [Real.sqrt_nonneg (2 * t : ℝ)]
      _ ≤ t ! := hs
  rw [hXe]
  calc X / t ! ≤ X / (√(t : ℝ) * X) := div_le_div_of_nonneg_left hX0.le (by positivity) hle
    _ = 1 / √(t : ℝ) := by field_simp

/-- `Π(s,t) ≤ e^{q^s t} / √t`. -/
lemma piMat_le_inv_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n s t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) : PiMat q n s t ≤ exp (q ^ s * t) / √(t : ℝ) := by
  set p := q ^ s with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hf : (0 : ℝ) < t ! := by exact_mod_cast Nat.factorial_pos t
  have h1 : (1 - p) ^ (n - t) ≤ exp (-(n * p)) * exp (p * t) := by
    rw [← Real.exp_add]
    calc (1 - p) ^ (n - t) ≤ exp (-p) ^ (n - t) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = exp (-(n * p) + p * t) := by
          rw [← Real.exp_natCast_mul, Nat.cast_sub htn]; ring_nf
  have h2 : (n.choose t : ℝ) * p ^ t ≤ (n * p) ^ t / t ! := by
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div t n) (by positivity)
  have hpeak := (poisson_le_peak t (show 0 ≤ (n : ℝ) * p by positivity) ht).trans
    (peak_le_inv_sqrt' ht)
  calc PiMat q n s t = (n.choose t : ℝ) * p ^ t * (1 - p) ^ (n - t) := by
        rw [piMat_eq]; ring
    _ ≤ (n * p) ^ t / t ! * (exp (-(n * p)) * exp (p * t)) := by
        gcongr
    _ = ((n * p) ^ t * exp (-(n * p)) / t !) * exp (p * t) := by ring
    _ ≤ 1 / √(t : ℝ) * exp (p * t) := by gcongr
    _ = exp (p * t) / √(t : ℝ) := by ring

/-! ### Cycles of normal steps stay at the fixed point -/

lemma sqrt_mul_le_quarter {θ m : ℝ} (hm : 0 ≤ m) : θ * √m ≤ m / 4 + θ ^ 2 := by
  have h := Real.sq_sqrt hm
  nlinarith [sq_nonneg (√m / 2 - θ)]

lemma sqrt_mul_le_eps {θ m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    θ * √m ≤ ε * m + θ ^ 2 / (4 * ε) := by
  have h := Real.sq_sqrt hm
  have h2 : 0 ≤ (ε * √m - θ / 2) ^ 2 := sq_nonneg _
  have h2' : ε ^ 2 * √m ^ 2 = ε ^ 2 * m := by rw [h]
  have h3 : ε * (θ * √m) ≤ ε * (ε * m + θ ^ 2 / (4 * ε)) := by
    have : ε * (θ ^ 2 / (4 * ε)) = θ ^ 2 / 4 := by field_simp
    rw [mul_add, this]
    nlinarith
  exact le_of_mul_le_mul_left h3 hε

/-- Three consecutive normal steps `x → y → z → ·` force `|x - τ| < 1`, where `τ` is the fixed
point of `t ↦ n q^t` (the step `y → z` and `z ≤ T₁` bound `x` from above; the step `x → y` and
`y ≤ T₁` from below). -/
lemma normal_near_fixed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n τ θ T1 : ℝ}
    (hn : 0 ≤ n) (hτ : n * q ^ τ = τ) (hτ0 : 0 < τ) (hθ : 0 ≤ θ)
    (hcb : T1 < (1 - (1 - q) / 2) * (τ / q) - θ ^ 2 * (1 + 1 / (4 * ((1 - q) / 2))))
    (hcc : 4 / 3 * (T1 + 2 * θ ^ 2) <
      τ * (1 + (-Real.log q) * ((1 - q) * τ - θ * √τ - θ ^ 2)))
    {x y z : ℝ}
    (hxy : |y - n * q ^ x| ≤ θ * (√(n * q ^ x) + θ)) (hy : y ≤ T1)
    (hyz : |z - n * q ^ y| ≤ θ * (√(n * q ^ y) + θ)) (hz : z ≤ T1) :
    |x - τ| < 1 := by
  by_contra hcon
  push Not at hcon
  have hμx : 0 ≤ n * q ^ x := by positivity
  have hμy : 0 ≤ n * q ^ y := by positivity
  rcases le_abs'.1 hcon with h | h
  · -- `x ≤ τ - 1`
    have hqx : q ^ τ / q ≤ q ^ x := by
      rw [← Real.rpow_sub_one hq0.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
    have hmx : τ / q ≤ n * q ^ x := by
      calc τ / q = n * (q ^ τ / q) := by rw [mul_div_assoc', hτ]
        _ ≤ n * q ^ x := mul_le_mul_of_nonneg_left hqx hn
    set ε := (1 - q) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have h1 := sqrt_mul_le_eps (θ := θ) hμx hε0
    have h2 := (abs_le.1 hxy).1
    have h3 : (1 - ε) * (τ / q) ≤ (1 - ε) * (n * q ^ x) :=
      mul_le_mul_of_nonneg_left hmx (by rw [hε]; linarith)
    have h4 : θ ^ 2 / (4 * ε) = θ ^ 2 * (1 / (4 * ε)) := by ring
    nlinarith
  · -- `x ≥ τ + 1`
    have hqx : q ^ x ≤ q ^ τ * q := by
      rw [← Real.rpow_add_one hq0.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
    have hmx : n * q ^ x ≤ τ * q := by
      calc n * q ^ x ≤ n * (q ^ τ * q) := mul_le_mul_of_nonneg_left hqx hn
        _ = τ * q := by rw [← mul_assoc, hτ]
    have hsx : √(n * q ^ x) ≤ √τ := Real.sqrt_le_sqrt (by nlinarith)
    set σ := τ * q + θ * √τ + θ ^ 2 with hσ
    have hyσ : y ≤ σ := by
      have := (abs_le.1 hxy).2
      have : θ * √(n * q ^ x) ≤ θ * √τ := mul_le_mul_of_nonneg_left hsx hθ
      nlinarith
    have hqy : q ^ σ ≤ q ^ y := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hyσ
    have hexp : 1 + Real.log q * (σ - τ) ≤ q ^ (σ - τ) := by
      rw [Real.rpow_def_of_pos hq0]; linarith [Real.add_one_le_exp (Real.log q * (σ - τ))]
    have hsplit : q ^ σ = q ^ τ * q ^ (σ - τ) := by
      rw [← Real.rpow_add hq0]; ring_nf
    have hlow : τ * (1 + Real.log q * (σ - τ)) ≤ n * q ^ y := by
      calc τ * (1 + Real.log q * (σ - τ)) ≤ τ * q ^ (σ - τ) :=
            mul_le_mul_of_nonneg_left hexp hτ0.le
        _ = n * q ^ σ := by rw [hsplit, ← mul_assoc, hτ]
        _ ≤ n * q ^ y := mul_le_mul_of_nonneg_left hqy hn
    have hup : n * q ^ y ≤ 4 / 3 * (T1 + 2 * θ ^ 2) := by
      have h1 := sqrt_mul_le_quarter (θ := θ) hμy
      have h2 := (abs_le.1 hyz).1
      nlinarith
    have : τ * (1 + Real.log q * (σ - τ)) =
        τ * (1 + (-Real.log q) * ((1 - q) * τ - θ * √τ - θ ^ 2)) := by rw [hσ]; ring
    linarith

/-! ### The bound for one `n` -/

/-- A step `a → b` is *normal* if `a ≤ T₁` and `|b - n q^a| ≤ θ (√(n q^a) + θ)`. -/
def NormalStep (q : ℝ) (n : ℕ) (θ T1 : ℝ) (a b : ℕ) : Prop :=
  (a : ℝ) ≤ T1 ∧ |(b : ℝ) - n * q ^ a| ≤ θ * (√(n * q ^ a) + θ)

noncomputable instance (q : ℝ) (n : ℕ) (θ T1 : ℝ) (a b : ℕ) :
    Decidable (NormalStep q n θ T1 a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma card_filter_le_floor (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (((Icc 1 n).filter fun a : ℕ => (a : ℝ) ≤ T).card : ℝ) ≤ T := by
  have hsub : (Icc 1 n).filter (fun a : ℕ => (a : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := by
    intro a ha
    simp only [mem_filter, mem_Icc] at ha
    simp only [mem_Icc]
    exact ⟨ha.1.1, Nat.le_floor ha.2⟩
  calc (((Icc 1 n).filter fun a : ℕ => (a : ℝ) ≤ T).card : ℝ) ≤ (Icc 1 ⌊T⌋₊).card := by
        exact_mod_cast card_le_card hsub
    _ = ⌊T⌋₊ := by simp
    _ ≤ T := Nat.floor_le hT

lemma tail_geom_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ¬ (a : ℝ) ≤ T), (n : ℝ) * q ^ a ≤
      n * q ^ T / (1 - q) := by
  set m := ⌊T⌋₊ + 1
  have hsub : (Icc 1 n).filter (fun a : ℕ => ¬ (a : ℝ) ≤ T) ⊆ Ico m (n + 1) := by
    intro a ha
    simp only [mem_filter, mem_Icc, not_le] at ha
    simp only [mem_Ico]
    refine ⟨?_, by omega⟩
    have : ⌊T⌋₊ < a := Nat.floor_lt hT |>.2 ha.2
    omega
  have hm : q ^ m ≤ q ^ T := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
    have := (Nat.lt_floor_add_one T).le
    simp only [m]; push_cast; exact this
  calc ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ¬ (a : ℝ) ≤ T), (n : ℝ) * q ^ a
      ≤ ∑ a ∈ Ico m (n + 1), (n : ℝ) * q ^ a :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = n * ∑ a ∈ Ico m (n + 1), q ^ a := by rw [mul_sum]
    _ ≤ n * (q ^ m / (1 - q)) := by
        gcongr; exact geom_sum_Ico_le_of_lt_one hq0.le hq1
    _ ≤ n * (q ^ T / (1 - q)) := by
        gcongr
    _ = n * q ^ T / (1 - q) := by ring

/-- The total weight of the steps that are not normal. -/
lemma bad_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) {θ T1 : ℝ} (hθ : 0 < θ)
    (hT1 : 0 ≤ T1) :
    ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
      (if NormalStep q n θ T1 a b then 0 else PiMat q n a b) ≤
      T1 * (2 * exp (-(θ ^ 2 / 4))) + n * q ^ T1 / (1 - q) := by
  have hrow : ∀ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
      (if NormalStep q n θ T1 a b then 0 else PiMat q n a b) ≤
      if (a : ℝ) ≤ T1 then 2 * exp (-(θ ^ 2 / 4)) else n * q ^ a := by
    intro a _
    split_ifs with ha
    · set p := q ^ a with hp
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hcongr : ∀ b ∈ Icc 1 n, (if NormalStep q n θ T1 a b then 0 else PiMat q n a b) =
          if θ * (√(n * p) + θ) < |(b : ℝ) - n * p| then
            p ^ b * (1 - p) ^ (n - b) * n.choose b else 0 := by
        intro b _
        simp only [NormalStep, ha, true_and, piMat_eq, ← hp]
        by_cases h : |(b : ℝ) - n * p| ≤ θ * (√(n * p) + θ)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
            ite_eq_right_of_eq_false _ _ (eq_false (not_lt.2 h))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_left_of_eq_true _ _ (eq_true (not_le.1 h))]
      rw [sum_congr rfl hcongr]
      refine le_trans ?_ (binom_tail_le hp0 hp1 n hθ)
      rw [range_succ_eq_insert, sum_insert (by simp)]
      have : 0 ≤ if θ * (√(n * p) + θ) < |((0 : ℕ) : ℝ) - n * p| then
          p ^ 0 * (1 - p) ^ (n - 0) * (n.choose 0 : ℝ) else 0 := by
        split_ifs
        · have : 0 ≤ 1 - p := by linarith
          positivity
        · exact le_rfl
      linarith
    · have hcongr : ∀ b ∈ Icc 1 n,
          (if NormalStep q n θ T1 a b then 0 else PiMat q n a b) = PiMat q n a b := by
        intro b _
        simp [NormalStep, ha]
      rw [sum_congr rfl hcongr]
      exact row_sum_le_mean hq0.le hq1.le n a
  calc _ ≤ ∑ a ∈ Icc 1 n, (if (a : ℝ) ≤ T1 then 2 * exp (-(θ ^ 2 / 4)) else n * q ^ a) :=
        sum_le_sum hrow
    _ = ((Icc 1 n).filter fun a : ℕ => (a : ℝ) ≤ T1).card * (2 * exp (-(θ ^ 2 / 4))) +
        ∑ a ∈ (Icc 1 n).filter (fun a : ℕ => ¬ (a : ℝ) ≤ T1), (n : ℝ) * q ^ a := by
        rw [sum_ite, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        · exact card_filter_le_floor n hT1
        · exact tail_geom_le hq0 hq1 n hT1

lemma card_near_le_two (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((Icc 1 n).filter fun t : ℕ => |(t : ℝ) - τ| < 1).card ≤ 2 := by
  have hsub : (Icc 1 n).filter (fun t : ℕ => |(t : ℝ) - τ| < 1) ⊆ {⌊τ⌋₊, ⌊τ⌋₊ + 1} := by
    intro t ht
    simp only [mem_filter, mem_Icc, abs_lt] at ht
    simp only [mem_insert, mem_singleton]
    have h1 : ⌊τ⌋₊ ≤ t := by
      have : (⌊τ⌋₊ : ℝ) < t + 1 := by linarith [Nat.floor_le hτ]
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have h2 : t ≤ ⌊τ⌋₊ + 1 := by
      have : t - 1 ≤ ⌊τ⌋₊ := Nat.le_floor (by push_cast [ht.1.1]; linarith)
      omega
    omega
  exact (card_le_card hsub).trans (card_insert_le _ _)

lemma rpow_natCast_eq (q : ℝ) (a : ℕ) : q ^ (a : ℝ) = q ^ a := Real.rpow_natCast q a

/-- The cycle sum for one `n`, bounded via the fixed point `τ` of `t ↦ n q^t`. -/
lemma cycle_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℕ) {τ θ T1 : ℝ}
    (hτ : (n : ℝ) * q ^ τ = τ) (hτ2 : 2 ≤ τ) (hθ : 0 < θ) (hT1 : 0 ≤ T1)
    (hcb : T1 < (1 - (1 - q) / 2) * (τ / q) - θ ^ 2 * (1 + 1 / (4 * ((1 - q) / 2))))
    (hcc : 4 / 3 * (T1 + 2 * θ ^ 2) <
      τ * (1 + (-Real.log q) * ((1 - q) * τ - θ * √τ - θ ^ 2)))
    (hcd : (τ + 1) * q ^ (τ - 1) ≤ 1) :
    ∑ t : Fin (m + 1) → Icc 1 n, ∏ j : Fin (m + 1),
      PiMat q n (t j) (t (finRotate (m + 1) j)) ≤
      2 * (exp 1 / √(τ - 1)) +
        (m + 1) * (T1 * (2 * exp (-(θ ^ 2 / 4))) + n * q ^ T1 / (1 - q)) := by
  set I := ↥(Icc 1 n)
  set f : I → I → ℝ := fun a b => PiMat q n a b with hf
  set g : I → I → ℝ := fun a b =>
    if NormalStep q n θ T1 a b then PiMat q n a b else 0 with hg
  set h : I → I → ℝ := fun a b =>
    if NormalStep q n θ T1 a b then 0 else PiMat q n a b with hh
  have hPi := piMat_nonneg hq0.le hq1.le n
  have hA : Matrix.of f = Matrix.of g + Matrix.of h := by
    ext a b
    simp only [Matrix.add_apply, Matrix.of_apply, hf, hg, hh]
    split_ifs <;> simp
  have hAs : SubStoch (Matrix.of f) := by
    refine ⟨fun a b => hPi _ _, fun a => ?_⟩
    simp only [Matrix.of_apply, hf]
    rw [Finset.sum_coe_sort (Icc 1 n) (fun b => PiMat q n a b)]
    exact row_sum_le_one hq0.le hq1.le n a
  have hGs : SubStoch (Matrix.of g) := hAs.of_le fun a b => by
    simp only [Matrix.of_apply, hf, hg]
    split_ifs
    · exact ⟨hPi _ _, le_rfl⟩
    · exact ⟨le_rfl, hPi _ _⟩
  have hB : ∀ a b, 0 ≤ Matrix.of h a b := fun a b => by
    simp only [Matrix.of_apply, hh]
    split_ifs
    · exact le_rfl
    · exact hPi _ _
  have htr := trace_pow_mul_le hA hAs hGs hB (m + 1) 1 SubStoch.one
  rw [mul_one, mul_one] at htr
  have hbad : ∑ a : I, ∑ b : I, Matrix.of h a b ≤
      T1 * (2 * exp (-(θ ^ 2 / 4))) + n * q ^ T1 / (1 - q) := by
    refine le_trans (le_of_eq ?_) (bad_sum_le hq0 hq1 n hθ hT1)
    simp only [Matrix.of_apply, hh]
    rw [← Finset.sum_coe_sort (Icc 1 n)]
    refine sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort (Icc 1 n)]
  -- the cycles of normal steps
  have hgn : ∀ a b : I, Matrix.of g a b ≠ 0 → NormalStep q n θ T1 a b := by
    intro a b hab
    by_contra hn
    simp [Matrix.of_apply, hg, hn] at hab
  have hnorm : ∀ x y : ℕ, NormalStep q n θ T1 x y →
      |(y : ℝ) - n * q ^ (x : ℝ)| ≤ θ * (√(n * q ^ (x : ℝ)) + θ) := by
    intro x y hxy
    rw [rpow_natCast_eq]; exact hxy.2
  set c : ℝ := exp 1 / √(τ - 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsupp : ∀ t : I, ((Matrix.of g) ^ (m + 1)) t t ≠ 0 → |((t : ℕ) : ℝ) - τ| < 1 := by
    intro t ht
    obtain ⟨s, r, u, hs, hr, hu⟩ := three_steps hGs.1 m t ht
    have h1 := hgn _ _ hs
    have h2 := hgn _ _ hr
    have h3 := hgn _ _ hu
    exact normal_near_fixed hq0 hq1 (Nat.cast_nonneg n) hτ (by linarith) hθ.le hcb hcc
      (hnorm _ _ h1) h2.1 (hnorm _ _ h2) h3.1
  have hcbound : ∀ s t : I, |((s : ℕ) : ℝ) - τ| < 1 → |((t : ℕ) : ℝ) - τ| < 1 →
      Matrix.of g s t ≤ c := by
    intro s t hs ht
    have hgf : Matrix.of g s t ≤ PiMat q n s t := by
      simp only [Matrix.of_apply, hg]
      split_ifs
      · exact le_rfl
      · exact hPi _ _
    have ht1 : 1 ≤ (t : ℕ) := (mem_Icc.1 t.2).1
    have htn : (t : ℕ) ≤ n := (mem_Icc.1 t.2).2
    refine hgf.trans ((piMat_le_inv_sqrt hq0 hq1 ht1 htn).trans ?_)
    rw [abs_lt] at hs ht
    have hqs : q ^ (s : ℕ) ≤ q ^ (τ - 1) := by
      rw [← rpow_natCast_eq]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
    have hqt : q ^ (s : ℕ) * ((t : ℕ) : ℝ) ≤ 1 := by
      have : q ^ (s : ℕ) * ((t : ℕ) : ℝ) ≤ q ^ (τ - 1) * (τ + 1) := by
        gcongr; linarith
      linarith
    have hsq : √(τ - 1) ≤ √((t : ℕ) : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hsq0 : 0 < √(τ - 1) := Real.sqrt_pos.2 (by linarith)
    rw [hc]
    gcongr
  have htrG := trace_pow_le_of_support hGs m (fun t : I => |((t : ℕ) : ℝ) - τ| < 1) hsupp
    (fun _ => c) (fun _ => hc0) hcbound
  have hcount : (∑ t : I, if |((t : ℕ) : ℝ) - τ| < 1 then c else 0) ≤ 2 * c := by
    rw [Finset.sum_coe_sort (Icc 1 n) (fun t => if |((t : ℕ) : ℝ) - τ| < 1 then c else 0),
      ← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_near_le_two n (by linarith)
  rw [← trace_pow_succ_eq f m]
  calc _ ≤ _ := htr
    _ ≤ 2 * c + ((m + 1 : ℕ) : ℝ) * (T1 * (2 * exp (-(θ ^ 2 / 4))) + n * q ^ T1 / (1 - q)) := by
        gcongr
        exact htrG.trans hcount
    _ = _ := by push_cast; ring

/-! ### The conditions hold for large `τ` -/

lemma log_le_mul_sqrt {c : ℝ} (hc : 0 < c) : ∀ᶠ τ : ℝ in atTop, Real.log τ ≤ c * √τ := by
  have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound hc
  filter_upwards [this, eventually_ge_atTop 1] with τ h hτ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hτ),
    abs_of_nonneg (by positivity)] at h
  rwa [Real.sqrt_eq_rpow]

lemma eventually_conds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ τ : ℝ in atTop, 2 ≤ τ ∧
      τ + 2 * Real.log τ / (-Real.log q) < (1 - (1 - q) / 2) * (τ / q) -
        √(8 * Real.log τ) ^ 2 * (1 + 1 / (4 * ((1 - q) / 2))) ∧
      4 / 3 * (τ + 2 * Real.log τ / (-Real.log q) + 2 * √(8 * Real.log τ) ^ 2) <
        τ * (1 + (-Real.log q) * ((1 - q) * τ - √(8 * Real.log τ) * √τ -
          √(8 * Real.log τ) ^ 2)) ∧
      (τ + 1) * q ^ (τ - 1) ≤ 1 := by
  set β := -Real.log q with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith [Real.log_neg hq0 hq1]
  have h1q : 0 < 1 - q := by linarith
  set a := (1 - q) / (2 * q) with ha
  have ha0 : 0 < a := by positivity
  set K1 := 8 * (1 + 1 / (2 * (1 - q))) + 2 / β with hK1
  have hK10 : 0 < K1 := by positivity
  set c := min (a / (2 * K1)) ((1 - q) / 64) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hca : c * K1 ≤ a / 2 := by
    have := min_le_left (a / (2 * K1)) ((1 - q) / 64)
    rw [← hc] at this
    calc c * K1 ≤ a / (2 * K1) * K1 := by gcongr
      _ = a / 2 := by field_simp
  have hcq : c ≤ (1 - q) / 64 := min_le_right _ _
  set K2 := 8 / 3 * (17 + 2 / β) / (β * (1 - q)) with hK2
  filter_upwards [log_le_mul_sqrt hc0, eventually_ge_atTop (max (max 3 (1 + 4 / β ^ 2))
    (max (16 / (1 - q) ^ 2) (K2 + 1)))] with τ hlog hτ
  simp only [max_le_iff] at hτ
  obtain ⟨⟨hτ3, hτβ⟩, hτq, hτK2⟩ := hτ
  have hτ0 : 0 < τ := by linarith
  set Lg := Real.log τ with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg (by linarith)
  have hLgτ : Lg ≤ τ := by linarith [Real.log_le_sub_one_of_pos hτ0]
  have hθsq : √(8 * Lg) ^ 2 = 8 * Lg := Real.sq_sqrt (by positivity)
  set r := √τ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 (by linarith)
  have hrτ : r ≤ τ := by nlinarith
  have hLgr : Lg ≤ c * r := hlog
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · -- the lower condition
    rw [hθsq]
    have e1 : (1 - (1 - q) / 2) * (τ / q) = τ + a * τ := by rw [ha]; field_simp; ring
    have e2 : 8 * Lg * (1 + 1 / (4 * ((1 - q) / 2))) + 2 * Lg / β = K1 * Lg := by
      rw [hK1]; field_simp; ring
    have : K1 * Lg ≤ a / 2 * τ := by
      calc K1 * Lg ≤ K1 * (c * r) := by gcongr
        _ = c * K1 * r := by ring
        _ ≤ a / 2 * τ := by gcongr
    rw [e1]; nlinarith
  · -- the upper condition
    rw [hθsq]
    have hθ1 : √(8 * Lg) ≤ 1 + 8 * Lg := by nlinarith [Real.sqrt_nonneg (8 * Lg)]
    have hθr : √(8 * Lg) * r ≤ r + 8 * c * τ := by
      calc √(8 * Lg) * r ≤ (1 + 8 * Lg) * r := by gcongr
        _ = r + 8 * (Lg * r) := by ring
        _ ≤ r + 8 * (c * r * r) := by gcongr
        _ = r + 8 * c * τ := by rw [← hrr]; ring
    have hr4 : r ≤ (1 - q) * τ / 4 := by
      have : 4 / (1 - q) ≤ r := by
        rw [hr]
        apply Real.le_sqrt_of_sq_le
        rw [div_pow]; norm_num; exact hτq
      have h4 : 4 ≤ (1 - q) * r := by rwa [div_le_iff₀ h1q, mul_comm] at this
      nlinarith
    have hcτ : c * τ ≤ (1 - q) / 64 * τ := mul_le_mul_of_nonneg_right hcq hτ0.le
    have hLc : Lg ≤ c * τ := hLgr.trans (mul_le_mul_of_nonneg_left hrτ hc0.le)
    have hE : (1 - q) * τ / 2 ≤ (1 - q) * τ - √(8 * Lg) * r - 8 * Lg := by
      linarith
    have hK2' : 4 / 3 * (17 + 2 / β) < β * (1 - q) * τ / 2 := by
      have e : K2 * (β * (1 - q)) = 8 / 3 * (17 + 2 / β) := by rw [hK2]; field_simp
      have := mul_lt_mul_of_pos_right (show K2 < τ by linarith) (mul_pos hβ0 h1q)
      linarith
    have hLHS : 4 / 3 * (τ + 2 * Lg / β + 2 * (8 * Lg)) ≤ 4 / 3 * (17 + 2 / β) * τ := by
      have : 2 * Lg / β ≤ 2 / β * τ := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ0]; linarith
      linarith
    have hRHS : τ + β * ((1 - q) * τ / 2) * τ ≤
        τ * (1 + β * ((1 - q) * τ - √(8 * Lg) * r - 8 * Lg)) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hβ0.le) hτ0.le
      calc τ + β * ((1 - q) * τ / 2) * τ
          ≤ τ + β * ((1 - q) * τ - √(8 * Lg) * r - 8 * Lg) * τ := by linarith
        _ = _ := by ring
    have hmul := mul_lt_mul_of_pos_right hK2' hτ0
    have e3 : β * (1 - q) * τ / 2 * τ = β * ((1 - q) * τ / 2) * τ := by ring
    linarith
  · -- `(τ + 1) q^(τ - 1) ≤ 1`
    set x := β * (τ - 1) with hx
    have hx0 : 0 ≤ x := by rw [hx]; nlinarith
    have hq : q ^ (τ - 1) = exp (-x) := by
      rw [Real.rpow_def_of_pos hq0, hx, hβ]; ring_nf
    have hex := Real.quadratic_le_exp_of_nonneg hx0
    have hτx : τ + 1 ≤ x ^ 2 / 2 := by
      have h4 : 4 ≤ β ^ 2 * (τ - 1) := by
        have : 4 / β ^ 2 ≤ τ - 1 := by linarith
        rwa [div_le_iff₀ (by positivity), mul_comm] at this
      have : x ^ 2 = (β ^ 2 * (τ - 1)) * (τ - 1) := by rw [hx]; ring
      nlinarith
    rw [hq, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith

/-! ### The limit -/

lemma finRotate_eq_mod (m : ℕ) (j : Fin (m + 1)) :
    finRotate (m + 1) j = ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
  ext
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : j.val < m := Fin.val_lt_last h
    simp [Nat.mod_eq_of_lt (show j.val + 1 < m + 1 by omega)]

/-- The fixed point `τ ∈ [0, n]` of `t ↦ n q^t`. -/
lemma exists_fixed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ (n : ℝ) * q ^ τ = τ := by
  set f : ℝ → ℝ := fun x => n * q ^ x - x with hf
  have hc : ContinuousOn f (Set.Icc 0 n) :=
    (continuous_const.mul (continuous_const.rpow continuous_id
      fun _ => Or.inl hq0.ne')).sub continuous_id |>.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (f n) (f 0) := by
    simp only [hf, Set.mem_Icc, Real.rpow_zero, mul_one, sub_zero]
    refine ⟨?_, Nat.cast_nonneg n⟩
    have : q ^ (n : ℝ) ≤ 1 := Real.rpow_le_one hq0.le hq1.le (Nat.cast_nonneg n)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc' (Nat.cast_nonneg (α := ℝ) n) hc h0
  exact ⟨τ, hτ.1, by simp only [hf] at hfτ; linarith⟩

/-- If `n > T / q^T` then the fixed point is at least `T`. -/
lemma fixed_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} {τ T : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : (n : ℝ) * q ^ τ = τ) (hn : T / q ^ T < n) : T ≤ τ := by
  by_contra h
  push Not at h
  have hqτ : 0 < q ^ τ := Real.rpow_pos_of_pos hq0 τ
  have hle : q ^ T ≤ q ^ τ := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le h.le
  have hn' : (n : ℝ) = τ / q ^ τ := by rw [eq_div_iff hqτ.ne', hτ]
  have : τ / q ^ τ ≤ T / q ^ T :=
    div_le_div₀ (by linarith) h.le (Real.rpow_pos_of_pos hq0 T) hle
  linarith

/-- The explicit bound in terms of `τ`. -/
lemma bad_terms_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} {τ : ℝ} (hτ2 : 2 ≤ τ)
    (hτ : (n : ℝ) * q ^ τ = τ) :
    (τ + 2 * Real.log τ / (-Real.log q)) * (2 * exp (-(√(8 * Real.log τ) ^ 2 / 4))) +
      n * q ^ (τ + 2 * Real.log τ / (-Real.log q)) / (1 - q) ≤
      (2 * (1 + 2 / (-Real.log q)) + 1 / (1 - q)) / τ := by
  set β := -Real.log q with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith [Real.log_neg hq0 hq1]
  have hτ0 : 0 < τ := by linarith
  have hLg0 : 0 ≤ Real.log τ := Real.log_nonneg (by linarith)
  have hLgτ : Real.log τ ≤ τ := by linarith [Real.log_le_sub_one_of_pos hτ0]
  have hexp2 : exp (-(2 * Real.log τ)) = 1 / τ ^ 2 := by
    have e : 2 * Real.log τ = Real.log (τ ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [Real.exp_neg, e, Real.exp_log (by positivity), one_div]
  have h1 : exp (-(√(8 * Real.log τ) ^ 2 / 4)) = 1 / τ ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← hexp2]; ring_nf
  have h2 : (n : ℝ) * q ^ (τ + 2 * Real.log τ / β) = 1 / τ := by
    rw [Real.rpow_add hq0, ← mul_assoc, hτ, Real.rpow_def_of_pos hq0]
    have : Real.log q * (2 * Real.log τ / β) = -(2 * Real.log τ) := by
      have hlq : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
      rw [hβ]; field_simp
    rw [this, hexp2]; field_simp
  have h3 : 2 * Real.log τ / β ≤ 2 / β * τ := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ0]; linarith
  rw [h1, h2]
  have e : (2 * (1 + 2 / β) + 1 / (1 - q)) / τ =
      (1 + 2 / β) * τ * (2 * (1 / τ ^ 2)) + 1 / τ / (1 - q) := by
    field_simp
  rw [e]
  gcongr
  linarith

lemma tendsto_bound (C D : ℝ) :
    Tendsto (fun τ : ℝ => 2 * (exp 1 / √(τ - 1)) + C * (D / τ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun τ : ℝ => √(τ - 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have h1 : Tendsto (fun τ : ℝ => exp 1 / √(τ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h2 : Tendsto (fun τ : ℝ => D / τ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (h1.const_mul 2).add (h2.const_mul C)

/-- **Theorem 173.** For `0 < q < 1` and `k ≥ 1`, `tr(Π^k) → 0` as `n → ∞`, where `Π` is the
matrix `Π(t, s) = Pr(Bin(n, q^t) = s)` on `{1, …, n}` (`PiMat`) and the sum is over all cycles
`t_0, …, t_{k-1}` in `{1, …, n}` of the product `∏_j Π(t_j, t_{j+1 mod k})`, i.e. exactly
`tr(Π^k)`. -/
theorem trace_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ => ∑ t : Fin k → Finset.Icc 1 n,
      ∏ j : Fin k, PiMat q n (t j) (t ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩))
      Filter.atTop (nhds 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrot : ∀ n : ℕ, (∑ t : Fin (m + 1) → Finset.Icc 1 n, ∏ j : Fin (m + 1),
      PiMat q n (t j) (t ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩)) =
      ∑ t : Fin (m + 1) → Finset.Icc 1 n, ∏ j : Fin (m + 1),
        PiMat q n (t j) (t (finRotate (m + 1) j)) := by
    intro n
    simp_rw [finRotate_eq_mod]
  simp_rw [hrot]
  set β := -Real.log q with hβ
  set K := 2 * (1 + 2 / β) + 1 / (1 - q) with hK
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (sum_nonneg fun t _ => prod_nonneg fun j _ =>
      piMat_nonneg hq0.le hq1.le _ _ _), fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_conds hq0 hq1).and
    ((tendsto_order.1 (tendsto_bound ((m : ℝ) + 1) K)).2 ε hε))
  set T' := max T 0 with hT'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (T' / q ^ T')] with n hn
  obtain ⟨τ, hτ0, hτ⟩ := exists_fixed hq0 hq1 n
  have hτT : T' ≤ τ := fixed_ge hq0 hq1 hτ0 hτ hn
  obtain ⟨⟨hτ2, hcb, hcc, hcd⟩, hB⟩ := hT τ (le_trans (le_max_left _ _) hτT)
  have hlog : 0 < Real.log τ := Real.log_pos (by linarith)
  have hmain := cycle_sum_le hq0 hq1 m n hτ hτ2 (θ := √(8 * Real.log τ))
    (T1 := τ + 2 * Real.log τ / β) (Real.sqrt_pos.2 (by positivity))
    (by have : 0 < β := by rw [hβ]; linarith [Real.log_neg hq0 hq1]
        positivity) hcb hcc hcd
  have hbad := bad_terms_le hq0 hq1 hτ2 hτ
  calc _ ≤ _ := hmain
    _ ≤ 2 * (exp 1 / √(τ - 1)) + ((m : ℝ) + 1) * (K / τ) := by gcongr
    _ < ε := hB

end Modal.Random
