import Maths.Random.S075Sum

/-!
# S76 (monograph chapter 4, `thm:two-clusters`), part 1: the expected number

Source: `thesis/statements/076-class-feeding-two-clusters.md` and the monograph, chapter 4,
Theorem `thm:two-clusters`. `p = 1/2`.

For sets `S, C, B` of sizes `k, c, b` the book's bound (2) is a sum of
`s076T n k c b = a_k Π'(k,c) (1-2^{-c})^n Π''(c,b) M_b(c)` with `a_k = C(n,k) 2^{-k²}`,
`Π'(k,c) = Pr(Bin(n-k, 2^{-k}) = c)`, `Π''(c,b) = Pr(Bin(n-k-c, 2^{-c}) = b)` and
`M_b(c) = min(1, 4^b exp(-2(n-c)2^{-b/2}))` for `b ≥ 2`, `0` for `b ≤ 1` (the book has `3^b`, the
number of disjoint pairs; `4^b` counts all pairs and changes nothing). `s076E n` is the sum over
`k, c ≥ 1`; `s076E_tendsto` proves `s076E n → 0`. Limit only: the book's `300/L` is not verified.

## Route

The book's steps 1–3, with these changes. `L = log₂ n`, `U = n 2^{-k}`.

* Step 1 (`U < 1`, `s076_step1`): `a_k ≤ U/k ≤ U/L`, total `≤ 2/L`.
* Step 2 (`U ≥ 4096 L`, `s076_step2`; the book uses `100 L` with a sharper Chernoff bound): a
  binomial tail of `Π'` below `U/2` (`binom_tail_le`) and `G ≤ (n 2^{-c})²` above, with
  `a_k ≤ exp(L/2 + L log(1 + 2U/L))` (`s076_a_le_exp`) and a tangent bound for the logarithm;
  each row is `≤ 3 e^{-38L}`.
* Main range (`1 ≤ U < 4096 L`, `s076_main_row`): `c < L/2` costs `e^{-√n}`, `c > n/32` costs
  `n² 2^{-n/16}`, `b < b* = 2L - 2 log₂ L - 8` costs `e^{-28L}` (`s076_M4`), and for `b ≥ ⌈b*⌉`
  the exact identities `a_k Π'(k,c) = C(k+c,k) Π(k,k+c)` (`s076_aPx`),
  `(1-2^{-c})^n Π''(c,b) ≤ 2^{-b} Π_{n+N}(c,b)` (`s076_Pb_le`) and
  `s Π_N(t,s) = N 2^{-t} Π_{N-1}(t,s-1)` (`s076_piMat_shift`) replace the book's Poisson
  approximations and identities (1): the term is `≤ 512 · 2^{-(b-⌈b*⌉)} Π Π` (`s076_M1`), and the
  Poisson peak `Π ≤ e^{x t}/√t` gives `O(1/√L)` per row (`s076_M2`). There are at most
  `log₂(4096 L) + 1` such rows (`s076_card_main`), so this part is `O(log L/√L)` (the book sums
  more carefully and gets `O(1/L)`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-! ### Binomial identities -/

lemma s076_choose_mul (n k c : ℕ) :
    (n.choose k : ℝ) * ((n - k).choose c : ℝ) =
      (n.choose (k + c) : ℝ) * ((k + c).choose k : ℝ) := by
  by_cases h : k + c ≤ n
  · have := Nat.choose_mul (n := n) (k := k + c) (s := k) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  · rw [Nat.choose_eq_zero_of_lt (show n < k + c by omega)]
    by_cases h1 : k ≤ n
    · rw [Nat.choose_eq_zero_of_lt (show n - k < c by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (show n < k by omega)]; simp

/-- `a_k Π'(k,c) = C(k+c,k) Π(k,k+c)`. -/
lemma s076_aPx (q : ℝ) (n k c : ℕ) :
    (n.choose k : ℝ) * q ^ (k * k) * PiMat q (n - k) k c =
      ((k + c).choose k : ℝ) * PiMat q n k (k + c) := by
  unfold PiMat
  have e : n - k - c = n - (k + c) := by omega
  rw [e]
  calc (n.choose k : ℝ) * q ^ (k * k) * (((n - k).choose c : ℝ) * q ^ (k * c) *
        (1 - q ^ k) ^ (n - (k + c)))
      = ((n.choose k : ℝ) * ((n - k).choose c : ℝ)) * (q ^ (k * k) * q ^ (k * c)) *
        (1 - q ^ k) ^ (n - (k + c)) := by ring
    _ = _ := by rw [s076_choose_mul, ← pow_add, ← Nat.mul_add]; ring

/-- `C(N,b) 2^b ≤ C(N+n,b)` for `N ≤ n`. -/
lemma s076_choose_two_pow {N n : ℕ} (h : N ≤ n) :
    ∀ b : ℕ, (N.choose b : ℝ) * 2 ^ b ≤ ((N + n).choose b : ℝ)
  | 0 => by simp
  | b + 1 => by
    have ih := s076_choose_two_pow h b
    have e1 : ((N.choose (b + 1) : ℕ) : ℝ) * (b + 1) = (N.choose b : ℝ) * ((N - b : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N b
    have e2 : (((N + n).choose (b + 1) : ℕ) : ℝ) * (b + 1) =
        ((N + n).choose b : ℝ) * ((N + n - b : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (N + n) b
    have hb : (0 : ℝ) < b + 1 := by positivity
    by_cases hbN : b ≤ N
    · have h2 : 2 * ((N - b : ℕ) : ℝ) ≤ ((N + n - b : ℕ) : ℝ) := by
        rw [Nat.cast_sub hbN, Nat.cast_sub (by omega)]; push_cast
        have : (N : ℝ) ≤ n := by exact_mod_cast h
        linarith
      have h0 : (0 : ℝ) ≤ ((N - b : ℕ) : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (N.choose b : ℝ) * 2 ^ b := by positivity
      have key : (N.choose (b + 1) : ℝ) * 2 ^ (b + 1) * (b + 1) ≤
          ((N + n).choose (b + 1) : ℝ) * (b + 1) := by
        rw [e2]
        calc (N.choose (b + 1) : ℝ) * 2 ^ (b + 1) * (b + 1)
            = ((N.choose (b + 1) : ℝ) * (b + 1)) * 2 ^ (b + 1) := by ring
          _ = (N.choose b : ℝ) * 2 ^ b * (2 * ((N - b : ℕ) : ℝ)) := by
              rw [e1]; ring
          _ ≤ ((N + n).choose b : ℝ) * ((N + n - b : ℕ) : ℝ) := by
              gcongr
      exact le_of_mul_le_mul_right key hb
    · rw [Nat.choose_eq_zero_of_lt (show N < b + 1 by omega)]
      simp

/-- `(1 - q^c)^n Π_N(c, b) ≤ 2^{-b} Π_{n+N}(c, b)` for `N ≤ n`. -/
lemma s076_Pb_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N n : ℕ} (h : N ≤ n) (c b : ℕ) :
    (1 - q ^ c) ^ n * PiMat q N c b ≤ (1 / 2) ^ b * PiMat q (N + n) c b := by
  have hx : q ^ c ≤ 1 := pow_le_one₀ hq0 hq1
  have hx0 : 0 ≤ 1 - q ^ c := by linarith
  unfold PiMat
  by_cases hb : b ≤ N
  · have e : (1 - q ^ c) ^ (N + n - b) = (1 - q ^ c) ^ n * (1 - q ^ c) ^ (N - b) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have hc := s076_choose_two_pow h b
    have h2 : (N.choose b : ℝ) ≤ (1 / 2) ^ b * ((N + n).choose b : ℝ) := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact hc
    have h3 : 0 ≤ q ^ (c * b) * ((1 - q ^ c) ^ n * (1 - q ^ c) ^ (N - b)) := by positivity
    calc (1 - q ^ c) ^ n * ((N.choose b : ℝ) * q ^ (c * b) * (1 - q ^ c) ^ (N - b))
        = (N.choose b : ℝ) * (q ^ (c * b) * ((1 - q ^ c) ^ n * (1 - q ^ c) ^ (N - b))) := by ring
      _ ≤ (1 / 2) ^ b * ((N + n).choose b : ℝ) *
          (q ^ (c * b) * ((1 - q ^ c) ^ n * (1 - q ^ c) ^ (N - b))) := by gcongr
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (show N < b by omega)]
    have : 0 ≤ (1 / 2 : ℝ) ^ b * (((N + n).choose b : ℝ) * q ^ (c * b) *
        (1 - q ^ c) ^ (N + n - b)) := by positivity
    simpa using this

/-- `s Π_N(t, s) = N q^t Π_{N-1}(t, s-1)` for `s ≥ 1`. -/
lemma s076_piMat_shift (q : ℝ) (N t s : ℕ) (hs : 1 ≤ s) :
    PiMat q N t s * s = N * q ^ t * PiMat q (N - 1) t (s - 1) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; unfold PiMat; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hc : ((N' + 1).choose (s' + 1) : ℝ) * (s' + 1) = (N' + 1) * (N'.choose s' : ℝ) := by
    have := Nat.add_one_mul_choose_eq N' s'
    have e : (N' + 1) * N'.choose s' = (N' + 1).choose (s' + 1) * (s' + 1) := this
    exact_mod_cast e.symm
  unfold PiMat
  simp only [Nat.add_sub_cancel]
  have e1 : N' + 1 - (s' + 1) = N' - s' := by omega
  rw [e1]
  push_cast
  calc ((N' + 1).choose (s' + 1) : ℝ) * q ^ (t * (s' + 1)) * (1 - q ^ t) ^ (N' - s') * (s' + 1)
      = (((N' + 1).choose (s' + 1) : ℝ) * (s' + 1)) * q ^ (t * (s' + 1)) *
          (1 - q ^ t) ^ (N' - s') := by ring
    _ = _ := by rw [hc, Nat.mul_succ, pow_add]; ring

lemma s076_piMat_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M t K : ℕ) :
    ∑ m ∈ range K, PiMat q M t m ≤ 1 := by
  have hP := piMat_nonneg hq0 hq1 M t
  calc ∑ m ∈ range K, PiMat q M t m ≤ ∑ m ∈ range (M + 1 + K), PiMat q M t m :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun m _ _ => hP m
    _ = ∑ m ∈ range (M + 1), PiMat q M t m + ∑ m ∈ Ico (M + 1) (M + 1 + K), PiMat q M t m :=
        (sum_range_add_sum_Ico _ (by omega)).symm
    _ = 1 := by
        rw [sum_range_piMat, sum_eq_zero fun m hm => s075_piMat_zero (by simp at hm; omega),
          add_zero]

lemma s076_shift_le (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) (d K : ℕ) :
    ∑ b ∈ range K, (if d ≤ b then g (b - d) else 0) ≤ ∑ m ∈ range K, g m := by
  classical
  rw [← sum_filter]
  calc ∑ b ∈ (range K).filter (fun b => d ≤ b), g (b - d)
      = ∑ m ∈ ((range K).filter (fun b => d ≤ b)).image (fun b => b - d), g m := by
        rw [sum_image fun a ha b hb h => by simp at ha hb; omega]
    _ ≤ ∑ m ∈ range K, g m := sum_le_sum_of_subset_of_nonneg
        (fun m hm => by simp at hm ⊢; omega) fun m _ _ => hg m

/-- `Pr(Bin(N, x) ≥ 2) ≤ (N x)²`, with a weight `f ≤ 1` vanishing below `2`. -/
lemma s076_tail2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N t : ℕ) (f : ℕ → ℝ)
    (hf1 : ∀ b, f b ≤ 1) (hf2 : ∀ b, b < 2 → f b = 0) (K : ℕ) :
    ∑ b ∈ range K, PiMat q N t b * f b ≤ ((N : ℝ) * q ^ t) ^ 2 := by
  have hP := piMat_nonneg hq0 hq1
  have hx0 : 0 ≤ q ^ t := pow_nonneg hq0 t
  set A := ((N : ℝ) * q ^ t) * (((N - 1 : ℕ) : ℝ) * q ^ t) with hA
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ b ∈ range K, PiMat q N t b * f b ≤
      A / 2 * (if 2 ≤ b then PiMat q (N - 1 - 1) t (b - 2) else 0) := by
    intro b _
    by_cases hb : b < 2
    · rw [hf2 b hb, mul_zero]
      have : ¬ 2 ≤ b := by omega
      simp [this]
    · push Not at hb
      simp only [hb, ↓reduceIte]
      have h1 := s076_piMat_shift q N t b (by omega)
      have h2 := s076_piMat_shift q (N - 1) t (b - 1) (by omega)
      rw [show b - 1 - 1 = b - 2 by omega] at h2
      have hb2 : (2 : ℝ) ≤ (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        nlinarith
      have hPb := hP N t b
      have key : PiMat q N t b * ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) =
          A * PiMat q (N - 1 - 1) t (b - 2) := by
        calc PiMat q N t b * ((b : ℝ) * ((b - 1 : ℕ) : ℝ))
            = (PiMat q N t b * b) * ((b - 1 : ℕ) : ℝ) := by ring
          _ = N * q ^ t * (PiMat q (N - 1) t (b - 1) * ((b - 1 : ℕ) : ℝ)) := by rw [h1]; ring
          _ = _ := by rw [h2, hA]; ring
      have hPb2 : 2 * PiMat q N t b ≤ A * PiMat q (N - 1 - 1) t (b - 2) := by
        rw [← key]; nlinarith
      have := mul_le_mul_of_nonneg_left (hf1 b) hPb
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hrow := (s076_shift_le _ (hP (N - 1 - 1) t) 2 K).trans
    (s076_piMat_range_le hq0 hq1 (N - 1 - 1) t K)
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hAle : A ≤ ((N : ℝ) * q ^ t) ^ 2 := by
    rw [hA, sq]; gcongr
  calc A / 2 * ∑ b ∈ range K, (if 2 ≤ b then PiMat q (N - 1 - 1) t (b - 2) else 0)
      ≤ A / 2 * 1 := by gcongr
    _ ≤ ((N : ℝ) * q ^ t) ^ 2 := by linarith

/-! ### The terms -/

/-- `min(1, V_b)` with `V_b = 4^b exp(-2(n-c) 2^{-b/2})`, and `0` for `b < 2`. (The book has
`3^b`, the number of disjoint pairs; `4^b` counts all pairs of subsets and costs nothing.) -/
noncomputable def s076M (n c b : ℕ) : ℝ :=
  if 2 ≤ b then min 1 ((4 : ℝ) ^ b * exp (-(2 * ((n : ℝ) - c) * (1 / 2 : ℝ) ^ ((b : ℝ) / 2))))
  else 0

lemma s076M_nonneg (n c b : ℕ) : 0 ≤ s076M n c b := by
  unfold s076M; split_ifs
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

lemma s076M_le_one (n c b : ℕ) : s076M n c b ≤ 1 := by
  unfold s076M; split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

lemma s076M_zero (n c b : ℕ) (hb : b < 2) : s076M n c b = 0 := by
  unfold s076M; simp only [show ¬ (2 ≤ b) by omega, ↓reduceIte]

/-- The term for the sizes `|S| = k`, `|C| = c`, `|B| = b`. -/
noncomputable def s076T (n k c b : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) * PiMat (1 / 2) (n - k) k c *
    (1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b * s076M n c b

/-- The row of `k`. -/
noncomputable def s076Row (n k : ℕ) : ℝ :=
  ∑ c ∈ range (n + 1), ∑ b ∈ range (n + 1), (if 1 ≤ c then s076T n k c b else 0)

/-- The bound for the expected number of sets `S`. -/
noncomputable def s076E (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (if 1 ≤ k then s076Row n k else 0)

lemma s076_half0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
lemma s076_half1 : (1 / 2 : ℝ) ≤ 1 := by norm_num

lemma s076T_nonneg (n k c b : ℕ) : 0 ≤ s076T n k c b := by
  unfold s076T
  have h1 := piMat_nonneg s076_half0 s076_half1 (n - k) k c
  have h2 := piMat_nonneg s076_half0 s076_half1 (n - k - c) c b
  have h3 := s076M_nonneg n c b
  have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
  positivity

lemma s076Row_nonneg (n k : ℕ) : 0 ≤ s076Row n k :=
  sum_nonneg fun c _ => sum_nonneg fun b _ => by
    split_ifs
    · exact s076T_nonneg _ _ _ _
    · exact le_rfl

/-- The `b`-sum for given `c`: `G(c) = (1 - 2^{-c})^n ∑_b Π'(c,b) M`. -/
noncomputable def s076G (n k c : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ c) ^ n * ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b

lemma s076G_nonneg (n k c : ℕ) : 0 ≤ s076G n k c := by
  have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
  exact mul_nonneg (by positivity) (sum_nonneg fun b _ => mul_nonneg
    (piMat_nonneg s076_half0 s076_half1 _ _ _) (s076M_nonneg _ _ _))

lemma s076Row_eq (n k : ℕ) : s076Row n k = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
    ∑ c ∈ range (n + 1), (if 1 ≤ c then PiMat (1 / 2) (n - k) k c * s076G n k c else 0) := by
  unfold s076Row s076G
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    unfold s076T; ring
  · simp

/-- The general row bound: `Row(k) ≤ a_k ∑_c Π'(k,c) g(c)` for `g ≥ G` on `c ≥ 1`. -/
lemma s076Row_le (n k : ℕ) (g : ℕ → ℝ) (hg : ∀ c, 1 ≤ c → s076G n k c ≤ g c)
    (hg0 : ∀ c, 0 ≤ g c) :
    s076Row n k ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
      ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * g c := by
  rw [s076Row_eq]
  gcongr with c
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hg c h) (piMat_nonneg s076_half0 s076_half1 _ _ _)
  · exact mul_nonneg (piMat_nonneg s076_half0 s076_half1 _ _ _) (hg0 c)

lemma s076G_le_one (n k c : ℕ) : s076G n k c ≤ 1 := by
  unfold s076G
  have h1 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
  have hp : (1 - (1 / 2 : ℝ) ^ c) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hs : ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b ≤ 1 :=
    (sum_le_sum fun b _ => mul_le_of_le_one_right (piMat_nonneg s076_half0 s076_half1 _ _ _)
      (s076M_le_one n c b)).trans (s076_piMat_range_le s076_half0 s076_half1 _ _ _)
  have hs0 : 0 ≤ ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b :=
    sum_nonneg fun b _ => mul_nonneg (piMat_nonneg s076_half0 s076_half1 _ _ _)
      (s076M_nonneg _ _ _)
  nlinarith

lemma s076G_le_sq (n k c : ℕ) : s076G n k c ≤ ((n : ℝ) * (1 / 2) ^ c) ^ 2 := by
  unfold s076G
  have h1 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
  have hp : (1 - (1 / 2 : ℝ) ^ c) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hs := s076_tail2 s076_half0 s076_half1 (n - k - c) c (s076M n c) (s076M_le_one n c)
    (s076M_zero n c) (n + 1)
  have hN : ((n - k - c : ℕ) : ℝ) * (1 / 2) ^ c ≤ n * (1 / 2) ^ c := by
    gcongr; exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hsq : (((n - k - c : ℕ) : ℝ) * (1 / 2) ^ c) ^ 2 ≤ ((n : ℝ) * (1 / 2) ^ c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hN 2
  have hs0 : 0 ≤ ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b :=
    sum_nonneg fun b _ => mul_nonneg (piMat_nonneg s076_half0 s076_half1 _ _ _)
      (s076M_nonneg _ _ _)
  nlinarith

lemma s076G_le_exp (n k c : ℕ) : s076G n k c ≤ exp (-((n : ℝ) * (1 / 2) ^ c)) := by
  have h := s076G_le_one n k c
  unfold s076G at h ⊢
  have h1 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
  have hp : (1 - (1 / 2 : ℝ) ^ c) ^ n ≤ exp (-((n : ℝ) * (1 / 2) ^ c)) := by
    calc (1 - (1 / 2 : ℝ) ^ c) ^ n ≤ exp (-(1 / 2 : ℝ) ^ c) ^ n :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hs : ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b ≤ 1 :=
    (sum_le_sum fun b _ => mul_le_of_le_one_right (piMat_nonneg s076_half0 s076_half1 _ _ _)
      (s076M_le_one n c b)).trans (s076_piMat_range_le s076_half0 s076_half1 _ _ _)
  have hs0 : 0 ≤ ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b :=
    sum_nonneg fun b _ => mul_nonneg (piMat_nonneg s076_half0 s076_half1 _ _ _)
      (s076M_nonneg _ _ _)
  have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := pow_nonneg (by linarith) _
  nlinarith

lemma s076_a_le (n k : ℕ) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) ≤ ((n : ℝ) * (1 / 2) ^ k) ^ k / k ! := by
  rw [mul_pow, pow_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (by positivity)

lemma s076_rowsum_px (n k : ℕ) :
    ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c ≤ 1 :=
  s076_piMat_range_le s076_half0 s076_half1 _ _ _

/-- `L = log₂ n`. -/
noncomputable def s076L (n : ℕ) : ℝ := Real.logb 2 n

lemma s076_half_L {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ s076L n = 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, s076L,
    Real.rpow_logb (by norm_num) (by norm_num) hn0]

lemma s076_U_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * (1 / 2 : ℝ) ^ x = (1 / 2 : ℝ) ^ (x - s076L n) := by
  rw [Real.rpow_sub (by norm_num), s076_half_L hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma s076_U_lt_one {n k : ℕ} (hn : 1 ≤ n) : (n : ℝ) * (1 / 2) ^ k < 1 ↔ s076L n < k := by
  rw [← Real.rpow_natCast, s076_U_eq hn]
  constructor
  · intro h
    by_contra h'; push Not at h'
    have : (1 : ℝ) ≤ (1 / 2) ^ ((k : ℝ) - s076L n) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by linarith)
    linarith
  · intro h
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

/-- **Step 1**: the rows with `n 2^{-k} < 1` contribute at most `2/L`. -/
lemma s076_step1 {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k => 1 ≤ k ∧ (n : ℝ) * (1 / 2) ^ k < 1), s076Row n k ≤
      2 / s076L n := by
  have hn1 : 1 ≤ n := by omega
  have hL : 0 < s076L n := by
    unfold s076L; exact Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  have hrow : ∀ k ∈ (range (n + 1)).filter (fun k => 1 ≤ k ∧ (n : ℝ) * (1 / 2) ^ k < 1),
      s076Row n k ≤ (if 1 ≤ k ∧ ¬ (k : ℝ) ≤ s076L n then (n : ℝ) * (1 / 2) ^ k else 0) /
        s076L n := by
    intro k hk
    simp only [mem_filter] at hk
    obtain ⟨-, hk1, hU⟩ := hk
    have hLk : s076L n < k := (s076_U_lt_one hn1).1 hU
    have hc : 1 ≤ k ∧ ¬ (k : ℝ) ≤ s076L n := ⟨hk1, not_le.2 hLk⟩
    simp only [hc, and_self, not_false_eq_true, ↓reduceIte]
    set U := (n : ℝ) * (1 / 2) ^ k with hUdef
    have hU0 : 0 ≤ U := by positivity
    have h1 := s076Row_le n k (fun _ => 1) (fun c _ => s076G_le_one n k c) (fun _ => zero_le_one)
    simp only [mul_one] at h1
    have h2 := s076_rowsum_px n k
    have ha := s076_a_le n k
    have ha0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) := by positivity
    have hUk : U ^ k / k ! ≤ U / s076L n := by
      have hpow : U ^ k ≤ U := pow_le_of_le_one hU0 hU.le (by omega)
      have hfact : (k : ℝ) ≤ k ! := by exact_mod_cast Nat.self_le_factorial k
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      calc U ^ k / k ! ≤ U / k := by
            gcongr
      _ ≤ U / s076L n := by gcongr
    calc s076Row n k ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 ha0)
      _ ≤ U ^ k / k ! := by rw [mul_one]; exact ha
      _ ≤ U / s076L n := hUk
  refine (sum_le_sum hrow).trans ?_
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ hL.le
  calc ∑ k ∈ (range (n + 1)).filter (fun k => 1 ≤ k ∧ (n : ℝ) * (1 / 2) ^ k < 1),
        (if 1 ≤ k ∧ ¬ (k : ℝ) ≤ s076L n then (n : ℝ) * (1 / 2) ^ k else 0)
      ≤ ∑ k ∈ range (n + 1), (if 1 ≤ k ∧ ¬ (k : ℝ) ≤ s076L n then (n : ℝ) * (1 / 2) ^ k else 0) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by
          split_ifs <;> positivity
    _ = ∑ k ∈ (Icc 1 n).filter (fun a : ℕ => ¬ (a : ℝ) ≤ s076L n), (n : ℝ) * (1 / 2) ^ k := by
        rw [← sum_filter]
        congr 1
        ext k; simp only [mem_filter, mem_range, mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩
    _ ≤ n * (1 / 2 : ℝ) ^ s076L n / (1 - 1 / 2) :=
        tail_geom_le (by norm_num) (by norm_num) n hL.le
    _ = 2 := by
        rw [s076_half_L hn1]
        have : (0 : ℝ) < n := by exact_mod_cast hn1
        field_simp; norm_num

/-- `a_k ≤ exp(L/2 + L log(1 + 2U/L))` for `1 ≤ k ≤ L`, `U = n 2^{-k}`. -/
lemma s076_a_le_exp {n k : ℕ} {L : ℝ} (hL : 0 < L) (hkL : (k : ℝ) ≤ L) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) ≤
      exp (L / 2 + L * Real.log (1 + 2 * ((n : ℝ) * (1 / 2) ^ k) / L)) := by
  set U := (n : ℝ) * (1 / 2) ^ k with hU
  have hU0 : 0 ≤ U := by positivity
  refine (s076_a_le n k).trans ?_
  have hy : 1 ≤ 1 + 2 * U / L := by have : 0 ≤ 2 * U / L := by positivity
                                    linarith
  have e : U ^ k / k ! = (L / 2) ^ k / k ! * (2 * U / L) ^ k := by
    rw [← mul_div_right_comm, ← mul_pow]; congr 1; field_simp
  rw [e]
  have h1 : (L / 2) ^ k / k ! ≤ exp (L / 2) := Real.pow_div_factorial_le_exp _ (by positivity) k
  have h2 : (2 * U / L) ^ k ≤ (1 + 2 * U / L) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have h3 : (1 + 2 * U / L) ^ k ≤ exp (L * Real.log (1 + 2 * U / L)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hkL (Real.log_nonneg hy)
  calc (L / 2) ^ k / k ! * (2 * U / L) ^ k ≤ exp (L / 2) * exp (L * Real.log (1 + 2 * U / L)) :=
        mul_le_mul h1 (h2.trans h3) (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]

/-- The tangent bound `L log(1 + 2U/L) ≤ L log(1+2K) + U/K`. -/
lemma s076_log_tangent {L U K : ℝ} (hL : 0 < L) (hU : 0 ≤ U) (hK : 0 < K) :
    L * Real.log (1 + 2 * U / L) ≤ L * Real.log (1 + 2 * K) + U / K := by
  have ha : 0 < 1 + 2 * K := by linarith
  have hx : 0 < 1 + 2 * U / L := by have : 0 ≤ 2 * U / L := by positivity
                                    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have h2 : (1 + 2 * U / L) / (1 + 2 * K) - 1 ≤ U / (K * L) := by
    rw [div_sub_one ha.ne', div_le_div_iff₀ ha (by positivity)]
    have e : (1 + 2 * U / L - (1 + 2 * K)) * (K * L) = 2 * U * K - 2 * K * (K * L) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_nonneg hU hL.le, mul_nonneg hU hK.le, mul_pos hK (mul_pos hK hL)]
  have h3 : L * (U / (K * L)) = U / K := by field_simp
  nlinarith

lemma s076_log8193 : Real.log (1 + 2 * 4096) ≤ 14 * Real.log 2 := by
  rw [show (14 : ℝ) * Real.log 2 = Real.log (2 ^ 14) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by norm_num) (by norm_num)

lemma s076_log2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
lemma s076_log2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9

/-- `a_k ≤ exp((1/2 + 14 log 2) L + U/4096)` for `1 ≤ k ≤ L`. -/
lemma s076_a_le_K {n k : ℕ} {L : ℝ} (hL : 0 < L) (hkL : (k : ℝ) ≤ L) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) ≤
      exp ((1 / 2 + 14 * Real.log 2) * L + (n : ℝ) * (1 / 2) ^ k / 4096) := by
  refine (s076_a_le_exp hL hkL).trans (Real.exp_le_exp.2 ?_)
  have h1 := s076_log_tangent (U := (n : ℝ) * (1 / 2) ^ k) hL (by positivity)
    (show (0 : ℝ) < 4096 by norm_num)
  have h2 : L * Real.log (1 + 2 * 4096) ≤ L * (14 * Real.log 2) :=
    mul_le_mul_of_nonneg_left s076_log8193 hL.le
  have e : (1 / 2 + 14 * Real.log 2) * L = L / 2 + L * (14 * Real.log 2) := by ring
  rw [e]
  generalize L * Real.log (1 + 2 * ((n : ℝ) * (1 / 2) ^ k) / L) = A at h1 ⊢
  generalize L * Real.log (1 + 2 * 4096) = B at h1 h2
  generalize L * (14 * Real.log 2) = C at h2 ⊢
  linarith

lemma s076_L_pos {n : ℕ} (hn : 2 ≤ n) : 0 < s076L n := by
  unfold s076L; exact Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))

lemma s076_n_eq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) = exp (Real.log 2 * s076L n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_def_of_pos (by norm_num), s076L, Real.rpow_logb (by norm_num) (by norm_num) hn0]

/-- Moving the sum over `c` to the support of `Π'(k, ·)`. -/
lemma s076_sum_px (n k : ℕ) (f : ℕ → ℝ) :
    ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * f c =
      ∑ c ∈ range (n - k + 1), PiMat (1 / 2) (n - k) k c * f c := by
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun c hc hc' => ?_
  simp only [mem_range, not_lt] at hc'
  rw [s075_piMat_zero (by omega), zero_mul]

/-- **Step 2**: a row with `n 2^{-k} ≥ 4096 L` is at most `3 e^{-38 L}`. -/
lemma s076_step2 {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hk5 : 5 * k ≤ n)
    (hU : 4096 * s076L n ≤ (n : ℝ) * (1 / 2) ^ k) :
    s076Row n k ≤ 3 * exp (-(38 * s076L n)) := by
  set L := s076L n with hLdef
  have hL := s076_L_pos hn
  set U := (n : ℝ) * (1 / 2) ^ k with hUdef
  have hn1 : 1 ≤ n := by omega
  have hUpos : 0 < U := by positivity
  have hL1 : 1 ≤ L := by
    rw [hLdef, s076L, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one, Nat.ofNat_le_cast]; exact hn
  have hkL : (k : ℝ) ≤ L := by
    by_contra h; push Not at h
    have := (s076_U_lt_one hn1).2 h
    rw [← hUdef] at this
    linarith
  -- the weight
  set g : ℕ → ℝ := fun c => if (c : ℝ) < U / 2 then 1 else ((n : ℝ) * (1 / 2) ^ c) ^ 2 with hg
  have hg0 : ∀ c, 0 ≤ g c := fun c => by simp only [hg]; split_ifs <;> positivity
  have hrow := s076Row_le n k g (fun c _ => by
    simp only [hg]; split_ifs
    · exact s076G_le_one n k c
    · exact s076G_le_sq n k c) hg0
  -- the sum over `c`
  have hsum : ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * g c ≤
      2 * exp (-(U / 80)) + (n : ℝ) ^ 2 * (1 / 2) ^ U := by
    set f1 : ℕ → ℝ := fun c => if (c : ℝ) < U / 2 then 1 else 0 with hf1
    have hsplit : ∀ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * g c ≤
        PiMat (1 / 2) (n - k) k c * f1 c +
          PiMat (1 / 2) (n - k) k c * ((n : ℝ) ^ 2 * (1 / 2) ^ U) := by
      intro c _
      have hP := piMat_nonneg s076_half0 s076_half1 (n - k) k c
      simp only [hg, hf1]
      split_ifs with h
      · have : 0 ≤ PiMat (1 / 2) (n - k) k c * ((n : ℝ) ^ 2 * (1 / 2) ^ U) := by positivity
        linarith
      · push Not at h
        have h1 : ((n : ℝ) * (1 / 2) ^ c) ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 2) ^ U := by
          rw [mul_pow, ← pow_mul, show (1 / 2 : ℝ) ^ (c * 2) = (1 / 2 : ℝ) ^ ((c * 2 : ℕ) : ℝ) by
            rw [Real.rpow_natCast]]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num)
            (by norm_num) (by push_cast; linarith)) (by positivity)
        have := mul_le_mul_of_nonneg_left h1 hP
        linarith
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib, ← sum_mul]
    have h2 := s076_rowsum_px n k
    have hpow : 0 ≤ (n : ℝ) ^ 2 * (1 / 2) ^ U := by positivity
    have h3 : (∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c) * ((n : ℝ) ^ 2 * (1 / 2) ^ U) ≤
        (n : ℝ) ^ 2 * (1 / 2) ^ U := by nlinarith
    -- the tail
    set μ := ((n - k : ℕ) : ℝ) * (1 / 2) ^ k with hμ
    have hμU : 4 / 5 * U ≤ μ := by
      rw [hμ, hUdef, Nat.cast_sub (by omega)]
      have : (5 : ℝ) * k ≤ n := by exact_mod_cast hk5
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      nlinarith
    have hμ0 : 0 < μ := by linarith
    set θ := √μ / 4 with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ2 : θ ^ 2 = μ / 16 := by rw [hθ, div_pow, Real.sq_sqrt hμ0.le]; norm_num
    have htail := s075_split s076_half0 s076_half1 (n - k) k hθ0 f1
      (fun c => by simp only [hf1]; split_ifs <;> norm_num) (Mb := 1) (Mg := 0) le_rfl
      (fun c => by simp only [hf1]; split_ifs <;> norm_num) (fun c hc => by
        have h1 := s075_good_lower (by positivity) le_rfl (show (0 : ℝ) < 1 / 4 by norm_num)
          (by norm_num) hc
        rw [hθ2] at h1
        simp only [hf1]
        rw [← hμ] at h1
        have : ¬ ((c : ℝ) < U / 2) := by push Not; linarith
        simp only [this, ↓reduceIte, le_refl])
    rw [← s076_sum_px] at htail
    have he : exp (-(θ ^ 2 / 4)) ≤ exp (-(U / 80)) := by
      rw [hθ2]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  -- combine
  have ha := s076_a_le_K (n := n) hL hkL
  have ha0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) := by positivity
  set c1 := 1 / 2 + 14 * Real.log 2 with hc1
  have hc1le : c1 ≤ 10.21 := by rw [hc1]; linarith [s076_log2_lt]
  have hl2 : 0.69 ≤ Real.log 2 := by linarith [s076_log2_gt]
  have hnL : (n : ℝ) ^ 2 = exp (2 * Real.log 2 * L) := by
    rw [s076_n_eq hn1, ← Real.exp_natCast_mul, ← hLdef]; push_cast; ring_nf
  have hhalfU : (1 / 2 : ℝ) ^ U = exp (-(Real.log 2 * U)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; ring_nf
  have e1 : exp (c1 * L + U / 4096) * (2 * exp (-(U / 80))) ≤ 2 * exp (-(38 * L)) := by
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith
  have e2 : exp (c1 * L + U / 4096) * ((n : ℝ) ^ 2 * (1 / 2) ^ U) ≤ exp (-(38 * L)) := by
    rw [hnL, hhalfU, ← Real.exp_add, ← Real.exp_add]
    gcongr
    nlinarith
  calc s076Row n k ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
        (2 * exp (-(U / 80)) + (n : ℝ) ^ 2 * (1 / 2) ^ U) :=
        hrow.trans (mul_le_mul_of_nonneg_left hsum ha0)
    _ ≤ exp (c1 * L + U / 4096) * (2 * exp (-(U / 80)) + (n : ℝ) ^ 2 * (1 / 2) ^ U) := by
        gcongr
    _ ≤ 3 * exp (-(38 * L)) := by rw [mul_add]; linarith

/-! ### The main range -/

/-- The cut `b* = 2L - 2 log₂ L - 8`. -/
noncomputable def s076bs (n : ℕ) : ℝ := 2 * s076L n - 2 * Real.logb 2 (s076L n) - 8

lemma s076_nsq_bs {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s076bs n = 256 * s076L n ^ 2 := by
  have hL := s076_L_pos hn
  have hn1 : 1 ≤ n := by omega
  rw [s076_n_eq hn1, ← Real.exp_natCast_mul, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlb : Real.logb 2 (s076L n) * Real.log 2 = Real.log (s076L n) := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  rw [hl, s076bs]
  have e : ((2 : ℕ) : ℝ) * (Real.log 2 * s076L n) +
      -Real.log 2 * (2 * s076L n - 2 * Real.logb 2 (s076L n) - 8) =
      2 * Real.log (s076L n) + 8 * Real.log 2 := by
    rw [← hlb]; push_cast; ring
  rw [e, Real.exp_add, show 2 * Real.log (s076L n) = Real.log (s076L n ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity),
    show 8 * Real.log 2 = Real.log (2 ^ 8) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by norm_num)]
  ring

/-- **(M1)** One term of the main range with `b ≥ B₀ ≥ b*`. -/
lemma s076_M1 {n k c b B0 : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkL : s076L n / 2 ≤ k)
    (hcL : s076L n / 2 ≤ c) (hB0 : s076bs n ≤ B0) (hbs : s076L n ≤ s076bs n) (hb : B0 ≤ b) :
    (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) * PiMat (1 / 2) (n - k) k c *
        ((1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b * s076M n c b) ≤
      512 * (1 / 2 : ℝ) ^ (b - B0) * PiMat (1 / 2) (n - 1) k (k + c - 1) *
        PiMat (1 / 2) (n - k - c + n - 1) c (b - 1) := by
  set L := s076L n with hLdef
  have hL := s076_L_pos hn
  have hP := piMat_nonneg s076_half0 s076_half1
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by
      have : (B0 : ℝ) ≤ b := by exact_mod_cast hb
      have hL1 : 1 ≤ L := by
        rw [hLdef, s076L, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        simp only [Real.rpow_one, Nat.ofNat_le_cast]; exact hn
      linarith
    exact_mod_cast this
  set s := k + c with hs
  have hs1 : 1 ≤ s := by omega
  -- the two identities
  rw [s076_aPx]
  have hPb := s076_Pb_le s076_half0 s076_half1 (show n - k - c ≤ n by omega) c b
  have hM := s076M_le_one n c b
  have hM0 := s076M_nonneg n c b
  have hx : (1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b * s076M n c b ≤
      (1 / 2) ^ b * PiMat (1 / 2) (n - k - c + n) c b := by
    have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b := by
      have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
      have : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
      exact mul_nonneg (by positivity) (hP _ _ _)
    calc _ ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b * 1 :=
          mul_le_mul_of_nonneg_left hM h0
      _ ≤ _ := by rw [mul_one]; exact hPb
  have h1 := s076_piMat_shift (1 / 2) n k s hs1
  have h2 := s076_piMat_shift (1 / 2) (n - k - c + n) c b hb1
  have hch : ((s.choose k : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.choose_le_two_pow s k
  -- the product times `s b`
  set P1 := PiMat (1 / 2) n k s
  set P2 := PiMat (1 / 2) (n - k - c + n) c b
  set Q1 := PiMat (1 / 2) (n - 1) k (k + c - 1)
  set Q2 := PiMat (1 / 2) (n - k - c + n - 1) c (b - 1)
  have hQ1 := hP (n - 1) k (k + c - 1)
  have hQ2 := hP (n - k - c + n - 1) c (b - 1)
  have hP1 := hP n k s
  have hP2 := hP (n - k - c + n) c b
  have hNn : ((n - k - c + n : ℕ) : ℝ) ≤ 2 * n := by
    have : n - k - c + n ≤ 2 * n := by omega
    exact_mod_cast this
  have hsb : L * L ≤ (s : ℝ) * b := by
    have hs' : L ≤ (s : ℝ) := by rw [hs]; push_cast; linarith
    have hb' : L ≤ (b : ℝ) := by
      have : (B0 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    exact mul_le_mul hs' hb' hL.le (by linarith)
  have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ s076bs n * (1 / 2) ^ (b - B0) := by
    have e : (1 / 2 : ℝ) ^ b = (1 / 2) ^ B0 * (1 / 2) ^ (b - B0) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hB0
  have hnb := s076_nsq_bs hn
  rw [← hLdef] at hnb
  have h2s : (2 : ℝ) ^ s * (1 / 2) ^ k * (1 / 2) ^ c = 1 := by
    calc (2 : ℝ) ^ s * (1 / 2) ^ k * (1 / 2) ^ c = ((2 : ℝ) * (1 / 2)) ^ k * ((2 : ℝ) * (1 / 2)) ^ c
          := by rw [hs, pow_add, mul_pow, mul_pow]; ring
      _ = 1 := by norm_num
  have key : ((s.choose k : ℕ) : ℝ) * P1 * ((1 / 2) ^ b * P2) * ((s : ℝ) * b) ≤
      2 * (n : ℝ) ^ 2 * (1 / 2) ^ b * (Q1 * Q2) := by
    calc ((s.choose k : ℕ) : ℝ) * P1 * ((1 / 2) ^ b * P2) * ((s : ℝ) * b)
        = ((s.choose k : ℕ) : ℝ) * (1 / 2) ^ b * ((P1 * s) * (P2 * b)) := by ring
      _ = ((s.choose k : ℕ) : ℝ) * (1 / 2) ^ b * ((n * (1 / 2) ^ k * Q1) *
          ((n - k - c + n : ℕ) * (1 / 2) ^ c * Q2)) := by rw [h1, h2]
      _ ≤ (2 : ℝ) ^ s * (1 / 2) ^ b * ((n * (1 / 2) ^ k * Q1) *
          ((2 * n) * (1 / 2) ^ c * Q2)) := by gcongr
      _ = 2 * (n : ℝ) ^ 2 * (1 / 2) ^ b * (Q1 * Q2) *
          ((2 : ℝ) ^ s * (1 / 2) ^ k * (1 / 2) ^ c) := by ring
      _ = _ := by rw [h2s, mul_one]
  have hsb0 : 0 < (s : ℝ) * b := by
    have : (0 : ℝ) < L * L := by positivity
    linarith
  calc ((s.choose k : ℕ) : ℝ) * P1 * ((1 - (1 / 2 : ℝ) ^ c) ^ n *
        PiMat (1 / 2) (n - k - c) c b * s076M n c b)
      ≤ ((s.choose k : ℕ) : ℝ) * P1 * ((1 / 2) ^ b * P2) := by gcongr
    _ ≤ 2 * (n : ℝ) ^ 2 * (1 / 2) ^ b * (Q1 * Q2) / ((s : ℝ) * b) := by
        rw [le_div_iff₀ hsb0]; exact key
    _ ≤ 2 * ((n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ s076bs n * (1 / 2) ^ (b - B0))) * (Q1 * Q2) /
        (L * L) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hsb
        have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by positivity)
        have hQ : 0 ≤ Q1 * Q2 := mul_nonneg hQ1 hQ2
        nlinarith
    _ = 512 * (1 / 2 : ℝ) ^ (b - B0) * Q1 * Q2 := by
        rw [← mul_assoc ((n : ℝ) ^ 2), hnb]
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring

lemma s076_exp_half : exp (1 / 2 : ℝ) ≤ 1.7 := by
  have h : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

/-- **(M2)** The sum over `b ≥ B₀`. -/
lemma s076_M2 {N c B0 K : ℕ} {δ : ℝ} (hB0 : 2 ≤ B0) (hδ : (1 / 2 : ℝ) ^ c ≤ δ)
    (hδB : δ * ((B0 : ℝ) - 1) ≤ 1) (hδ2 : δ ≤ 1 / 2) :
    ∑ b ∈ range K, (if B0 ≤ b then (1 / 2 : ℝ) ^ (b - B0) * PiMat (1 / 2) N c (b - 1) else 0) ≤
      7 * exp 1 / √((B0 : ℝ) - 1) := by
  set g : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m * PiMat (1 / 2) N c (B0 - 1 + m) with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (by positivity)
    (piMat_nonneg s076_half0 s076_half1 _ _ _)
  have e : ∀ b ∈ range K, (if B0 ≤ b then (1 / 2 : ℝ) ^ (b - B0) * PiMat (1 / 2) N c (b - 1)
      else 0) = (if B0 ≤ b then g (b - B0) else 0) := by
    intro b _
    split_ifs with h
    · simp only [hg]; congr 2; omega
    · rfl
  rw [sum_congr rfl e]
  refine (s076_shift_le g hg0 B0 K).trans ?_
  have hB1 : (1 : ℝ) ≤ (B0 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ B0 := by exact_mod_cast hB0
    linarith
  have hsq : 0 < √((B0 : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hed : exp δ ≤ 1.7 := (Real.exp_le_exp.2 hδ2).trans s076_exp_half
  have hterm : ∀ m ∈ range K, g m ≤ exp 1 / √((B0 : ℝ) - 1) * (0.85 : ℝ) ^ m := by
    intro m _
    simp only [hg]
    by_cases hm : B0 - 1 + m ≤ N
    · have hP := piMat_le_inv_sqrt (q := 1 / 2) (n := N) (s := c) (by norm_num) (by norm_num)
        (show 1 ≤ B0 - 1 + m by omega) hm
      have hcast : ((B0 - 1 + m : ℕ) : ℝ) = ((B0 : ℝ) - 1) + m := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at hP
      have hx : (1 / 2 : ℝ) ^ c * (((B0 : ℝ) - 1) + m) ≤ 1 + δ * m := by
        have h1 : (1 / 2 : ℝ) ^ c * (((B0 : ℝ) - 1) + m) ≤ δ * (((B0 : ℝ) - 1) + m) :=
          mul_le_mul_of_nonneg_right hδ (by positivity)
        nlinarith
      have hs2 : √((B0 : ℝ) - 1) ≤ √(((B0 : ℝ) - 1) + m) := Real.sqrt_le_sqrt (by linarith)
      have hexp : exp ((1 / 2 : ℝ) ^ c * (((B0 : ℝ) - 1) + m)) ≤ exp 1 * exp δ ^ m := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hpm : (1 / 2 : ℝ) ^ m * exp δ ^ m ≤ (0.85 : ℝ) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      calc (1 / 2 : ℝ) ^ m * PiMat (1 / 2) N c (B0 - 1 + m)
          ≤ (1 / 2 : ℝ) ^ m * (exp 1 * exp δ ^ m / √((B0 : ℝ) - 1)) := by
            gcongr
            exact hP.trans (div_le_div₀ (by positivity) hexp hsq hs2)
        _ = exp 1 / √((B0 : ℝ) - 1) * ((1 / 2 : ℝ) ^ m * exp δ ^ m) := by ring
        _ ≤ exp 1 / √((B0 : ℝ) - 1) * (0.85 : ℝ) ^ m := by gcongr
    · rw [s075_piMat_zero (by omega), mul_zero]; positivity
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hgeo := s075_geom_le (x := (0.85 : ℝ)) (by norm_num) (by norm_num) K
  calc exp 1 / √((B0 : ℝ) - 1) * ∑ m ∈ range K, (0.85 : ℝ) ^ m
      ≤ exp 1 / √((B0 : ℝ) - 1) * (1 / (1 - 0.85)) := by gcongr
    _ ≤ 7 * exp 1 / √((B0 : ℝ) - 1) := by
        have e : exp 1 / √((B0 : ℝ) - 1) * (1 / (1 - 0.85)) =
            (1 / (1 - 0.85)) * exp 1 / √((B0 : ℝ) - 1) := by ring
        rw [e]
        gcongr
        norm_num

lemma s076_L_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ s076L n := by
  rw [s076L, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  simp only [Real.rpow_one, Nat.ofNat_le_cast]; exact hn

/-- `n 2^{-b*/2} = 16 L`. -/
lemma s076_n_half_bs {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (s076bs n / 2) = 16 * s076L n := by
  have h := s076_nsq_bs hn
  have hL := s076_L_pos hn
  have h0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (s076bs n / 2) := by positivity
  have hsq : ((n : ℝ) * (1 / 2 : ℝ) ^ (s076bs n / 2)) ^ 2 = (16 * s076L n) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (s076bs n / 2)), ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show s076bs n / 2 * 2 = s076bs n by ring, h]; ring
  exact (pow_left_inj₀ h0 (by positivity) two_ne_zero).1 hsq

/-- **(M4)** For `2 ≤ b < b*` and `c ≤ n/32`, `M ≤ e^{-28 L}`. -/
lemma s076_M4 {n c b : ℕ} (hn : 2 ≤ n) (hb : (b : ℝ) < s076bs n) (hc : (c : ℝ) ≤ n / 32) :
    s076M n c b ≤ exp (-(28 * s076L n)) := by
  set L := s076L n with hLdef
  have hL1 := s076_L_ge_one hn
  unfold s076M
  split_ifs with h2
  swap
  · positivity
  refine (min_le_right _ _).trans ?_
  have hlb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hb2 : (b : ℝ) ≤ 2 * L := by
    have : s076bs n ≤ 2 * L := by rw [s076bs, ← hLdef]; linarith
    linarith
  -- `2^{-b/2} ≥ 16 L / n`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhalf : (1 / 2 : ℝ) ^ (s076bs n / 2) ≤ (1 / 2 : ℝ) ^ ((b : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h16 := s076_n_half_bs hn
  rw [← hLdef] at h16
  have hexpo : 31 * L ≤ 2 * ((n : ℝ) - c) * (1 / 2 : ℝ) ^ ((b : ℝ) / 2) := by
    have h1 : (31 / 32 : ℝ) * n ≤ (n : ℝ) - c := by linarith
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (s076bs n / 2) := by positivity
    have h2 : 2 * ((31 / 32 : ℝ) * n) * (1 / 2 : ℝ) ^ (s076bs n / 2) ≤
        2 * ((n : ℝ) - c) * (1 / 2 : ℝ) ^ ((b : ℝ) / 2) := by
      gcongr
      · linarith
    have e : 2 * ((31 / 32 : ℝ) * n) * (1 / 2 : ℝ) ^ (s076bs n / 2) =
        31 / 16 * ((n : ℝ) * (1 / 2 : ℝ) ^ (s076bs n / 2)) := by ring
    rw [e, h16] at h2
    linarith
  have h3 : (4 : ℝ) ^ b ≤ exp (2 * L * (2 * Real.log 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl3 : Real.log 4 ≤ 2 * Real.log 2 := by
      rw [show 2 * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; push_cast; ring]
      norm_num
    have hl2p : 0 ≤ 2 * Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hmul := mul_le_mul hl3 hb2 (Nat.cast_nonneg b) hl2p
    calc Real.log 4 * b ≤ (2 * Real.log 2) * (2 * L) := hmul
      _ = _ := by ring
  have hl2 := s076_log2_lt
  calc (4 : ℝ) ^ b * exp (-(2 * ((n : ℝ) - c) * (1 / 2) ^ ((b : ℝ) / 2)))
      ≤ exp (2 * L * (2 * Real.log 2)) * exp (-(31 * L)) := by
        gcongr
    _ = exp (2 * L * (2 * Real.log 2) - 31 * L) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(28 * L)) := Real.exp_le_exp.2 (by nlinarith)

/-- The `b`-sum split at `⌈b*⌉`: the part below costs at most `e^{-28 L}`. -/
lemma s076_bsplit {n k c : ℕ} (hn : 2 ≤ n) (h2 : (c : ℝ) ≤ n / 32) :
    ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b ≤
      exp (-(28 * s076L n)) + ∑ b ∈ range (n + 1),
        (if ⌈s076bs n⌉₊ ≤ b then PiMat (1 / 2) (n - k - c) c b * s076M n c b else 0) := by
  have hb : ∀ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b ≤
      PiMat (1 / 2) (n - k - c) c b * exp (-(28 * s076L n)) +
        (if ⌈s076bs n⌉₊ ≤ b then PiMat (1 / 2) (n - k - c) c b * s076M n c b else 0) := by
    intro b _
    have hP0 := piMat_nonneg s076_half0 s076_half1 (n - k - c) c b
    split_ifs with hb
    · have : 0 ≤ PiMat (1 / 2) (n - k - c) c b * exp (-(28 * s076L n)) := by positivity
      linarith
    · push Not at hb
      have hM : s076M n c b ≤ exp (-(28 * s076L n)) := by
        by_cases hb2 : b < 2
        · rw [s076M_zero n c b hb2]; positivity
        · exact s076_M4 hn (Nat.lt_ceil.1 hb) h2
      have := mul_le_mul_of_nonneg_left hM hP0
      linarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  have := s076_piMat_range_le s076_half0 s076_half1 (n - k - c) c (n + 1)
  have : (∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b) * exp (-(28 * s076L n)) ≤
      exp (-(28 * s076L n)) := by nlinarith [Real.exp_pos (-(28 * s076L n))]
  linarith

/-- **A row of the main range.** -/
lemma s076_main_row {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkL : (k : ℝ) ≤ s076L n)
    (hk2 : s076L n / 2 ≤ k) (hbs : s076L n ≤ s076bs n) (hL2 : 2 ≤ s076L n)
    (hsq : 2 * s076L n ≤ √(n : ℝ)) :
    s076Row n k ≤ exp ((1 / 2 + 14 * Real.log 2) * s076L n + (n : ℝ) * (1 / 2) ^ k / 4096) *
        (exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) + exp (-(28 * s076L n))) +
      512 * (7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1)) := by
  set L := s076L n with hLdef
  have hL := s076_L_pos (show 2 ≤ n by omega)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set B0 := ⌈s076bs n⌉₊ with hB0
  have hB0bs : s076bs n ≤ B0 := Nat.le_ceil _
  have hB02 : 2 ≤ B0 := by
    have : (2 : ℝ) ≤ B0 := by linarith
    exact_mod_cast this
  have hB0lt : (B0 : ℝ) - 1 < s076bs n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s076bs n by linarith)
    rw [← hB0] at this; linarith
  set δ := 1 / √(n : ℝ) with hδ
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn2 : 2 ≤ √(n : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hbsL : s076bs n ≤ 2 * L := by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    rw [s076bs, ← hLdef]; linarith
  -- `2^{-c} ≤ δ` for `c ≥ L/2`, and `n 2^{-c} ≥ √n` for `c < L/2`
  have hhalfL2 : (1 / 2 : ℝ) ^ (L / 2) = δ := by
    rw [show L / 2 = L * (1 / 2) by ring, Real.rpow_mul (by norm_num), hLdef, s076_half_L hn1,
      ← Real.sqrt_eq_rpow, hδ, one_div, one_div, Real.sqrt_inv]
  have hδ0 : 0 ≤ δ := by positivity
  have hxδ : ∀ c : ℕ, L / 2 ≤ c → (1 / 2 : ℝ) ^ c ≤ δ := fun c hc => by
    rw [← hhalfL2, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc
  have hnδ : (n : ℝ) * δ = √(n : ℝ) := by
    rw [hδ, mul_one_div, div_eq_iff hsn.ne', Real.mul_self_sqrt hn0.le]
  have hxsmall : ∀ c : ℕ, (c : ℝ) < L / 2 → √(n : ℝ) ≤ (n : ℝ) * (1 / 2) ^ c := fun c hc => by
    rw [← hnδ, ← hhalfL2, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num)
      (by norm_num) hc.le) hn0.le
  -- the constant part and the middle part
  set E1 := exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) + exp (-(28 * L))
    with hE1
  have hE1a : 0 ≤ exp (-√(n : ℝ)) := (Real.exp_pos _).le
  have hE1b : 0 ≤ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) := by positivity
  have hE1c : 0 ≤ exp (-(28 * L)) := (Real.exp_pos _).le
  set Gm : ℕ → ℝ := fun c => if L / 2 ≤ c ∧ (c : ℝ) ≤ n / 32 then
    (1 - (1 / 2 : ℝ) ^ c) ^ n * ∑ b ∈ range (n + 1),
      (if B0 ≤ b then PiMat (1 / 2) (n - k - c) c b * s076M n c b else 0) else 0 with hGm
  have hPb := piMat_nonneg s076_half0 s076_half1
  have hGm0 : ∀ c, 0 ≤ Gm c := fun c => by
    simp only [hGm]
    split_ifs
    · have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
      have : 0 ≤ 1 - (1 / 2 : ℝ) ^ c := by linarith
      exact mul_nonneg (by positivity) (sum_nonneg fun b _ => by
        split_ifs
        · exact mul_nonneg (hPb _ _ _) (s076M_nonneg _ _ _)
        · exact le_rfl)
    · exact le_rfl
  have hG : ∀ c, 1 ≤ c → s076G n k c ≤ E1 + Gm c := by
    intro c _
    by_cases h1 : (c : ℝ) < L / 2
    · have : s076G n k c ≤ exp (-√(n : ℝ)) :=
        (s076G_le_exp n k c).trans (Real.exp_le_exp.2 (by linarith [hxsmall c h1]))
      have := hGm0 c
      linarith
    · push Not at h1
      by_cases h2 : (n : ℝ) / 32 < c
      · have h3 : ((n : ℝ) * (1 / 2) ^ c) ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) := by
          rw [mul_pow, ← pow_mul, show (1 / 2 : ℝ) ^ (c * 2) = (1 / 2 : ℝ) ^ ((c * 2 : ℕ) : ℝ) by
            rw [Real.rpow_natCast]]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num)
            (by norm_num) (by push_cast; linarith)) (by positivity)
        have := (s076G_le_sq n k c).trans h3
        have := hGm0 c
        linarith
      · push Not at h2
        simp only [hGm, h1, h2, and_self, ↓reduceIte]
        unfold s076G
        have hsplit := s076_bsplit (k := k) (show 2 ≤ n by omega) h2
        rw [← hLdef, ← hB0] at hsplit
        have hx1 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ s076_half0 s076_half1
        have hx0 : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
        have hp1 : (1 - (1 / 2 : ℝ) ^ c) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hp0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := pow_nonneg (by linarith) n
        have hS0 : 0 ≤ ∑ b ∈ range (n + 1), PiMat (1 / 2) (n - k - c) c b * s076M n c b :=
          sum_nonneg fun b _ => mul_nonneg (hPb _ _ _) (s076M_nonneg _ _ _)
        have hS1 : 0 ≤ ∑ b ∈ range (n + 1),
            (if B0 ≤ b then PiMat (1 / 2) (n - k - c) c b * s076M n c b else 0) :=
          sum_nonneg fun b _ => by
            split_ifs
            · exact mul_nonneg (hPb _ _ _) (s076M_nonneg _ _ _)
            · exact le_rfl
        have h4 : (1 - (1 / 2 : ℝ) ^ c) ^ n * exp (-(28 * L)) ≤ exp (-(28 * L)) := by nlinarith
        nlinarith
  have hrow := s076Row_le n k (fun c => E1 + Gm c) hG (fun c => by
    have := hGm0 c; positivity)
  -- the constant part
  have ha := s076_a_le_K (n := n) hL hkL
  rw [← hLdef] at ha
  set A := exp ((1 / 2 + 14 * Real.log 2) * L + (n : ℝ) * (1 / 2) ^ k / 4096) with hA
  have ha0 : 0 ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) := by positivity
  have hpx := s076_rowsum_px n k
  rw [show ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * (E1 + Gm c) =
      E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c +
        ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * Gm c by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring] at hrow
  set W := 7 * exp 1 / √((B0 : ℝ) - 1) with hW
  have hW0 : 0 ≤ W := by positivity
  have hδB : δ * ((B0 : ℝ) - 1) ≤ 1 := by
    rw [hδ, one_div_mul_eq_div, div_le_one hsn]; linarith
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) hsn2
  have hmid : ∀ c ∈ range (n + 1),
      (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) * (PiMat (1 / 2) (n - k) k c * Gm c) ≤
        512 * W * (if 1 ≤ c then PiMat (1 / 2) (n - 1) k (k + c - 1) else 0) := by
    intro c _
    simp only [hGm]
    split_ifs with hc h1
    · -- the middle `c`
      have hcL : L / 2 ≤ c := hc.1
      rw [mul_sum, mul_sum, mul_sum]
      have hterm : ∀ b ∈ range (n + 1), (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
          (PiMat (1 / 2) (n - k) k c * ((1 - (1 / 2 : ℝ) ^ c) ^ n *
            (if B0 ≤ b then PiMat (1 / 2) (n - k - c) c b * s076M n c b else 0))) ≤
          512 * PiMat (1 / 2) (n - 1) k (k + c - 1) *
            (if B0 ≤ b then (1 / 2 : ℝ) ^ (b - B0) *
              PiMat (1 / 2) (n - k - c + n - 1) c (b - 1) else 0) := by
        intro b _
        split_ifs with hb
        · have := s076_M1 (show 2 ≤ n by omega) hk1 hk2 hcL hB0bs hbs hb
          calc _ = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) * PiMat (1 / 2) (n - k) k c *
                ((1 - (1 / 2 : ℝ) ^ c) ^ n * PiMat (1 / 2) (n - k - c) c b * s076M n c b) := by
                ring
            _ ≤ _ := this
            _ = _ := by ring
        · simp
      refine (sum_le_sum hterm).trans ?_
      rw [← mul_sum]
      have hm2 := s076_M2 (N := n - k - c + n - 1) (K := n + 1) hB02 (hxδ c hcL) hδB hδ2
      have hQ := hPb (n - 1) k (k + c - 1)
      calc 512 * PiMat (1 / 2) (n - 1) k (k + c - 1) * ∑ b ∈ range (n + 1),
            (if B0 ≤ b then (1 / 2 : ℝ) ^ (b - B0) *
              PiMat (1 / 2) (n - k - c + n - 1) c (b - 1) else 0)
          ≤ 512 * PiMat (1 / 2) (n - 1) k (k + c - 1) * W := by gcongr
        _ = _ := by ring
    · exfalso
      have : (1 : ℝ) ≤ L / 2 := by linarith
      have : (c : ℝ) < 1 := by exact_mod_cast (show c < 1 by omega)
      linarith [hc.1]
    · simp only [mul_zero]
      have := hPb (n - 1) k (k + c - 1)
      positivity
    · simp only [mul_zero]
      positivity
  have hQsum : ∑ c ∈ range (n + 1), (if 1 ≤ c then PiMat (1 / 2) (n - 1) k (k + c - 1) else 0)
      ≤ 1 := by
    have e : ∀ c ∈ range (n + 1), (if 1 ≤ c then PiMat (1 / 2) (n - 1) k (k + c - 1) else 0) =
        (if 1 ≤ c then PiMat (1 / 2) (n - 1) k ((k - 1) + c) else 0) := by
      intro c _
      split_ifs
      · congr 1; omega
      · rfl
    rw [sum_congr rfl e]
    exact (s075_shift_sum_le _ (hPb (n - 1) k) (n - 1) (k - 1) (n + 1)
      fun m hm => s075_piMat_zero hm).trans (row_sum_le_one s076_half0 s076_half1 _ _)
  have hsecond : (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
      ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * Gm c ≤ 512 * W := by
    rw [mul_sum]
    refine (sum_le_sum hmid).trans ?_
    rw [← mul_sum]
    calc 512 * W * ∑ c ∈ range (n + 1),
          (if 1 ≤ c then PiMat (1 / 2) (n - 1) k (k + c - 1) else 0) ≤ 512 * W * 1 := by gcongr
      _ = 512 * W := mul_one _
  have hE10 : 0 ≤ E1 := by positivity
  have hfirst : (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
      (E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c) ≤ A * E1 := by
    have h1 : E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c ≤ E1 := by nlinarith
    have h2 : 0 ≤ E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c :=
      mul_nonneg hE10 (sum_nonneg fun c _ => hPb _ _ _)
    calc _ ≤ A * (E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c) := by gcongr
      _ ≤ A * E1 := by gcongr
  calc s076Row n k ≤ _ := hrow
    _ = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
          (E1 * ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c) +
        (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k * k) *
          ∑ c ∈ range (n + 1), PiMat (1 / 2) (n - k) k c * Gm c := by ring
    _ ≤ A * E1 + 512 * W := add_le_add hfirst hsecond

/-- `n 2^{-k} < 4096 L` forces `k > L - log₂(4096 L)`. -/
lemma s076_k_gt {n k : ℕ} (hn : 2 ≤ n) (hU : (n : ℝ) * (1 / 2) ^ k < 4096 * s076L n) :
    s076L n - Real.logb 2 (4096 * s076L n) < k := by
  have hn1 : 1 ≤ n := by omega
  have hL := s076_L_pos hn
  by_contra h; push Not at h
  have hpos : 0 < 4096 * s076L n := by positivity
  have h2 : (4096 * s076L n) ≤ (n : ℝ) * (1 / 2) ^ k := by
    rw [← Real.rpow_natCast, s076_U_eq hn1]
    rw [show (1 / 2 : ℝ) ^ ((k : ℝ) - s076L n) = (2 : ℝ) ^ (s076L n - k) by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div,
        ← Real.rpow_neg (by norm_num)]; ring_nf]
    calc 4096 * s076L n = (2 : ℝ) ^ Real.logb 2 (4096 * s076L n) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
      _ ≤ (2 : ℝ) ^ (s076L n - k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- The number of the rows of the main range. -/
lemma s076_card_main {n : ℕ} (hn : 2 ≤ n) (hD : Real.logb 2 (4096 * s076L n) ≤ s076L n) :
    (((range (n + 1)).filter (fun k => 1 ≤ k ∧ 1 ≤ (n : ℝ) * (1 / 2) ^ k ∧
      (n : ℝ) * (1 / 2) ^ k < 4096 * s076L n)).card : ℝ) ≤
      Real.logb 2 (4096 * s076L n) + 1 := by
  set L := s076L n
  set D := Real.logb 2 (4096 * L)
  have hn1 : 1 ≤ n := by omega
  have hsub : (range (n + 1)).filter (fun k => 1 ≤ k ∧ 1 ≤ (n : ℝ) * (1 / 2) ^ k ∧
      (n : ℝ) * (1 / 2) ^ k < 4096 * L) ⊆ Icc (⌊L - D⌋₊ + 1) ⌊L⌋₊ := by
    intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨-, hk1, hU1, hU2⟩ := hk
    have hkL : (k : ℝ) ≤ L := by
      by_contra h; push Not at h
      have := (s076_U_lt_one hn1).2 h
      linarith
    have hk2 := s076_k_gt hn hU2
    rw [mem_Icc]
    constructor
    · have : ⌊L - D⌋₊ < k := (Nat.floor_lt (by linarith)).2 hk2
      omega
    · exact Nat.le_floor hkL
  calc _ ≤ ((Icc (⌊L - D⌋₊ + 1) ⌊L⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = ((⌊L⌋₊ + 1 - (⌊L - D⌋₊ + 1) : ℕ) : ℝ) := by rw [Nat.card_Icc]
    _ ≤ D + 1 := by
        have hL0 : 0 ≤ L := (s076_L_pos hn).le
        have h1 := Nat.floor_le hL0
        have h2 := Nat.lt_floor_add_one (L - D)
        have hD0 : 0 ≤ D := Real.logb_nonneg (by norm_num) (by
          have := s076_L_ge_one hn; linarith)
        have h3 : ⌊L - D⌋₊ ≤ ⌊L⌋₊ := Nat.floor_le_floor (by linarith)
        rw [show ⌊L⌋₊ + 1 - (⌊L - D⌋₊ + 1) = ⌊L⌋₊ - ⌊L - D⌋₊ by omega, Nat.cast_sub h3]
        linarith

lemma s076_U_ge_sqrt {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ s076L n / 2) :
    √(n : ℝ) ≤ (n : ℝ) * (1 / 2) ^ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 / 2 : ℝ) ^ (s076L n / 2) ≤ (1 / 2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk
  have h2 : (1 / 2 : ℝ) ^ (s076L n / 2) = 1 / √(n : ℝ) := by
    rw [show s076L n / 2 = s076L n * (1 / 2) by ring, Real.rpow_mul (by norm_num),
      s076_half_L hn, ← Real.sqrt_eq_rpow, one_div, one_div, Real.sqrt_inv]
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h3 : (n : ℝ) * (1 / √(n : ℝ)) = √(n : ℝ) := by
    rw [mul_one_div, div_eq_iff hsn.ne', Real.mul_self_sqrt hn0.le]
  rw [← h3, ← h2]
  exact mul_le_mul_of_nonneg_left h1 hn0.le

/-- **The bound for one `n`.** -/
theorem s076E_le {n : ℕ} (hn : 4 ≤ n) (hL2 : 2 ≤ s076L n) (hbs : s076L n ≤ s076bs n)
    (hsq : 4096 * s076L n ≤ √(n : ℝ)) (hL5 : 5 * s076L n ≤ n)
    (hD : Real.logb 2 (4096 * s076L n) ≤ s076L n) :
    s076E n ≤ 2 / s076L n + ((n : ℝ) + 1) * (3 * exp (-(38 * s076L n))) +
      (Real.logb 2 (4096 * s076L n) + 1) *
        (exp ((1 / 2 + 14 * Real.log 2 + 1) * s076L n) *
          (exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) +
            exp (-(28 * s076L n))) + 512 * (7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1))) := by
  classical
  set L := s076L n with hLdef
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hL := s076_L_pos hn2
  set R3 := exp ((1 / 2 + 14 * Real.log 2 + 1) * L) *
    (exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) + exp (-(28 * L))) +
      512 * (7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1)) with hR3
  unfold s076E
  rw [← sum_filter]
  set U : ℕ → ℝ := fun k => (n : ℝ) * (1 / 2) ^ k with hU
  set S := (range (n + 1)).filter (fun k => 1 ≤ k) with hS
  rw [← sum_filter_add_sum_filter_not S (fun k => U k < 1),
    ← sum_filter_add_sum_filter_not (S.filter fun k => ¬ U k < 1) (fun k => 4096 * L ≤ U k)]
  have hrow0 := s076Row_nonneg n
  -- step 1
  have h1 : ∑ k ∈ S.filter (fun k => U k < 1), s076Row n k ≤ 2 / L := by
    have e : S.filter (fun k => U k < 1) = (range (n + 1)).filter
        (fun k => 1 ≤ k ∧ (n : ℝ) * (1 / 2) ^ k < 1) := by
      rw [hS, filter_filter]
    rw [e]; exact s076_step1 hn2
  -- step 2
  have h2 : ∑ k ∈ (S.filter fun k => ¬ U k < 1).filter (fun k => 4096 * L ≤ U k), s076Row n k ≤
      ((n : ℝ) + 1) * (3 * exp (-(38 * L))) := by
    have hb : ∀ k ∈ (S.filter fun k => ¬ U k < 1).filter (fun k => 4096 * L ≤ U k),
        s076Row n k ≤ 3 * exp (-(38 * L)) := by
      intro k hk
      simp only [hS, mem_filter, mem_range, not_lt] at hk
      obtain ⟨⟨⟨-, hk1⟩, hU1⟩, hU2⟩ := hk
      have hkL : (k : ℝ) ≤ L := by
        by_contra h; push Not at h
        have := (s076_U_lt_one hn1).2 h
        simp only [hU] at hU1
        linarith
      have h5 : 5 * k ≤ n := by
        have : (5 : ℝ) * k ≤ n := by linarith
        exact_mod_cast this
      exact s076_step2 hn2 hk1 h5 hU2
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (((S.filter fun k => ¬ U k < 1).filter (fun k => 4096 * L ≤ U k)).card : ℝ) ≤
        n + 1 := by
      have hsub : (S.filter fun k => ¬ U k < 1).filter (fun k => 4096 * L ≤ U k) ⊆
          range (n + 1) := fun k hk => by
        simp only [hS, mem_filter] at hk; exact hk.1.1.1
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this
    have : 0 ≤ 3 * exp (-(38 * L)) := by positivity
    nlinarith
  -- the main range
  have h3 : ∑ k ∈ (S.filter fun k => ¬ U k < 1).filter (fun k => ¬ 4096 * L ≤ U k),
      s076Row n k ≤ (Real.logb 2 (4096 * L) + 1) * R3 := by
    have hb : ∀ k ∈ (S.filter fun k => ¬ U k < 1).filter (fun k => ¬ 4096 * L ≤ U k),
        s076Row n k ≤ R3 := by
      intro k hk
      simp only [hS, mem_filter, mem_range, not_lt, not_le] at hk
      obtain ⟨⟨⟨-, hk1⟩, hU1⟩, hU2⟩ := hk
      simp only [hU] at hU1 hU2
      have hkL : (k : ℝ) ≤ L := by
        by_contra h; push Not at h
        have := (s076_U_lt_one hn1).2 h
        linarith
      have hk2 : L / 2 ≤ k := by
        by_contra h; push Not at h
        have := s076_U_ge_sqrt hn1 h.le
        linarith
      have hmain := s076_main_row hn hk1 hkL hk2 hbs hL2 (by linarith)
      rw [← hLdef] at hmain
      refine hmain.trans ?_
      rw [hR3]
      have hA : exp ((1 / 2 + 14 * Real.log 2) * L + (n : ℝ) * (1 / 2) ^ k / 4096) ≤
          exp ((1 / 2 + 14 * Real.log 2 + 1) * L) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hE : 0 ≤ exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) +
          exp (-(28 * L)) := by positivity
      have := mul_le_mul_of_nonneg_right hA hE
      linarith
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (((S.filter fun k => ¬ U k < 1).filter (fun k => ¬ 4096 * L ≤ U k)).card : ℝ) ≤
        Real.logb 2 (4096 * L) + 1 := by
      refine le_trans ?_ (s076_card_main hn2 hD)
      refine Nat.cast_le.2 (card_le_card fun k hk => ?_)
      simp only [hS, mem_filter, mem_range, not_lt, not_le] at hk ⊢
      exact ⟨hk.1.1.1, hk.1.1.2, hk.1.2, hk.2⟩
    have hR30 : 0 ≤ R3 := by positivity
    nlinarith
  linarith

/-! ### The limit -/

lemma s076_L_tendsto : Tendsto (fun n : ℕ => s076L n) atTop atTop := by
  unfold s076L
  have : Tendsto (fun x : ℝ => Real.logb 2 x) atTop atTop :=
    Real.tendsto_logb_atTop (by norm_num)
  exact this.comp tendsto_natCast_atTop_atTop

lemma s076_L_le_sqrt (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, s076L n ≤ c * √(n : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := tendsto_natCast_atTop_atTop.eventually (log_le_mul_sqrt (mul_pos hc h2))
  filter_upwards [h] with n hn
  unfold s076L Real.logb
  rw [div_le_iff₀ h2]; linarith

lemma s076_conds : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 2 ≤ s076L n ∧ s076L n ≤ s076bs n ∧
    4096 * s076L n ≤ √(n : ℝ) ∧ 5 * s076L n ≤ n ∧
    Real.logb 2 (4096 * s076L n) ≤ s076L n := by
  have hLt := s076_L_tendsto
  -- `log₂ L ≤ L / 4` and `log₂(4096 L) ≤ L` for large `L`
  have hlogb : ∀ᶠ L : ℝ in atTop, Real.logb 2 L ≤ L / 4 ∧ 12 + Real.logb 2 L ≤ L / 2 ∧ 16 ≤ L :=
    by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlo := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity)
    filter_upwards [hlo, eventually_ge_atTop (64 : ℝ)] with L hL hL64
    have hL0 : 0 < L := by linarith
    simp only [Real.norm_eq_abs, id] at hL
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_pos hL0] at hL
    have hb : Real.logb 2 L ≤ L / 4 := by
      unfold Real.logb; rw [div_le_iff₀ h2]; linarith
    exact ⟨hb, by linarith, by linarith⟩
  filter_upwards [eventually_ge_atTop 4, hLt.eventually hlogb,
    s076_L_le_sqrt (1 / 4096) (by norm_num), s076_L_le_sqrt (1 / 5) (by norm_num),
    eventually_ge_atTop 1] with n hn4 hb hs1 hs5 hn1
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsqn : √(n : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  refine ⟨hn4, by linarith, ?_, by linarith, by nlinarith, ?_⟩
  · unfold s076bs; linarith
  · rw [Real.logb_mul (by norm_num) (by linarith)]
    have : Real.logb 2 4096 = 12 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one
        (by norm_num)]; norm_num
    linarith

lemma s076_HL_tendsto : Tendsto (fun L : ℝ => 2 / L + (13 + L) * exp (-L) +
    3584 * exp 1 * ((13 + Real.logb 2 L) / √(L - 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => 2 / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun L : ℝ => (13 + L) * exp (-L)) atTop (𝓝 0) := by
    have ha := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 13
    have hb := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have := ha.add hb
    simp only [mul_zero, add_zero, pow_one] at this
    exact this.congr fun L => by ring
  have h3 : Tendsto (fun L : ℝ => (13 + Real.logb 2 L) / √(L - 1)) atTop (𝓝 0) := by
    -- `√(L - 1) ≥ √L / 2` and `log L = o(√L)`
    have hs : Tendsto (fun L : ℝ => √(L - 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have hc : Tendsto (fun L : ℝ => 13 / √(L - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hs
    have hlo : Tendsto (fun L : ℝ => Real.log L / √L) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with L hL
      rw [Real.sqrt_eq_rpow]
    have hd : Tendsto (fun L : ℝ => 2 / Real.log 2 * (Real.log L / √L)) atTop (𝓝 0) := by
      simpa using hlo.const_mul (2 / Real.log 2)
    have hcd := hc.add hd
    rw [add_zero] at hcd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcd ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with L hL
      have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop 2] with L hL
      have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hsL : 0 < √L := Real.sqrt_pos.2 (by linarith)
      have hs1 : 0 < √(L - 1) := Real.sqrt_pos.2 (by linarith)
      have hsq : √L ≤ 2 * √(L - 1) := by
        rw [show 2 * √(L - 1) = √(4 * (L - 1)) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [add_div]
      refine add_le_add le_rfl ?_
      unfold Real.logb
      rw [div_div, div_le_iff₀ (by positivity)]
      have : Real.log L / √L * √L = Real.log L := div_mul_cancel₀ _ hsL.ne'
      calc Real.log L = 2 / Real.log 2 * (Real.log L / √L) * (Real.log 2 * √L / 2) := by
            field_simp
        _ ≤ 2 / Real.log 2 * (Real.log L / √L) * (Real.log 2 * √(L - 1)) := by
            gcongr
            have := mul_le_mul_of_nonneg_left (show √L / 2 ≤ √(L - 1) by linarith) h2.le
            have e : Real.log 2 * √L / 2 = Real.log 2 * (√L / 2) := by ring
            linarith
  have := (h1.add h2).add (h3.const_mul (3584 * exp 1))
  simpa using this

lemma s076_Hn_tendsto : Tendsto (fun n : ℕ => 3 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 +
    28 * ((n : ℝ) ^ 20 * exp (-√(n : ℝ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 3 * ((n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => 3 * (1 / (n : ℝ)) + 3 * (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (this.const_mul 3).add ((this.pow 2).const_mul 3)
    refine ha.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 20 * exp (-√(n : ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 40).comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [show (40 : ℕ) = 2 * 20 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa using h1.add (h2.const_mul 28)

/-- **The expected number tends to `0`** (at `p = 1/2`). -/
theorem s076E_tendsto : Tendsto s076E atTop (𝓝 0) := by
  have hH := (s076_HL_tendsto.comp s076_L_tendsto).add s076_Hn_tendsto
  rw [add_zero] at hH
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH
    (Eventually.of_forall fun n => sum_nonneg fun k _ => by
      split_ifs
      · exact s076Row_nonneg n k
      · exact le_rfl) ?_
  filter_upwards [s076_conds, eventually_ge_atTop 625] with n hc hn625
  obtain ⟨hn, hL2, hbs, hsq, hL5, hD⟩ := hc
  set L := s076L n with hLdef
  have hn1 : 1 ≤ n := by omega
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL := s076_L_pos (show 2 ≤ n by omega)
  refine (s076E_le hn hL2 hbs hsq hL5 hD).trans ?_
  simp only [Function.comp]
  rw [← hLdef]
  have hl2 := s076_log2_lt
  have hl2' := s076_log2_gt
  have hnexp : (n : ℝ) = exp (Real.log 2 * L) := s076_n_eq hn1
  -- the second term
  have hT2 : ((n : ℝ) + 1) * (3 * exp (-(38 * L))) ≤ 3 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) ^ 2 * exp (-(38 * L)) ≤ 1 := by
      rw [hnexp, ← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by push_cast; nlinarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-(38 * L))]
  -- `D + 1 = 13 + log₂ L`
  have hD1 : Real.logb 2 (4096 * L) + 1 = 13 + Real.logb 2 L := by
    rw [Real.logb_mul (by norm_num) hL.ne']
    have : Real.logb 2 4096 = 12 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one
        (by norm_num)]; norm_num
    linarith
  have hlbL : Real.logb 2 L ≤ L := by linarith
  have hlb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  -- the pieces of the third term
  have hc2 : exp ((1 / 2 + 14 * Real.log 2 + 1) * L) ≤ (n : ℝ) ^ 17 := by
    rw [hnexp, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hc3 : exp ((1 / 2 + 14 * Real.log 2 + 1) * L) * exp (-(28 * L)) ≤ exp (-L) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hhalf : (1 / 2 : ℝ) ^ ((n : ℝ) / 16) ≤ exp (-√(n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    refine Real.exp_le_exp.2 ?_
    have hs25 : 25 ≤ √(n : ℝ) := by
      rw [show (25 : ℝ) = √625 by rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn625)
    have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hB0 : L - 1 ≤ (⌈s076bs n⌉₊ : ℝ) - 1 := by
    have := Nat.le_ceil (s076bs n); linarith
  have hW : 7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1) ≤ 7 * exp 1 / √(L - 1) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt hB0)
  set A := exp ((1 / 2 + 14 * Real.log 2 + 1) * L)
  have hA0 : 0 ≤ A := (Real.exp_pos _).le
  have hE1 : A * (exp (-√(n : ℝ)) + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16) +
      exp (-(28 * L))) ≤ 2 * ((n : ℝ) ^ 19 * exp (-√(n : ℝ))) + exp (-L) := by
    have h17 : (n : ℝ) ^ 17 ≤ (n : ℝ) ^ 19 := pow_le_pow_right₀ hn0 (by norm_num)
    have hes : 0 ≤ exp (-√(n : ℝ)) := (Real.exp_pos _).le
    have e1 : A * exp (-√(n : ℝ)) ≤ (n : ℝ) ^ 19 * exp (-√(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (hc2.trans h17) hes
    have e2 : A * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16)) ≤
        (n : ℝ) ^ 19 * exp (-√(n : ℝ)) := by
      calc A * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ((n : ℝ) / 16))
          ≤ (n : ℝ) ^ 17 * ((n : ℝ) ^ 2 * exp (-√(n : ℝ))) := by gcongr
        _ = (n : ℝ) ^ 19 * exp (-√(n : ℝ)) := by ring
    nlinarith
  have hW0 : 0 ≤ 7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1) := by positivity
  have hD0 : 0 ≤ 13 + Real.logb 2 L := by linarith
  rw [hD1]
  have k1 : (13 + Real.logb 2 L) * (2 * ((n : ℝ) ^ 19 * exp (-√(n : ℝ)))) ≤
      28 * ((n : ℝ) ^ 20 * exp (-√(n : ℝ))) := by
    have hL5' : L ≤ n := by linarith
    have : 13 + Real.logb 2 L ≤ 14 * n := by linarith
    have h0 : 0 ≤ (n : ℝ) ^ 19 * exp (-√(n : ℝ)) := by positivity
    calc (13 + Real.logb 2 L) * (2 * ((n : ℝ) ^ 19 * exp (-√(n : ℝ))))
        ≤ 14 * n * (2 * ((n : ℝ) ^ 19 * exp (-√(n : ℝ)))) := by gcongr
      _ = 28 * ((n : ℝ) ^ 20 * exp (-√(n : ℝ))) := by ring
  have k2 : (13 + Real.logb 2 L) * exp (-L) ≤ (13 + L) * exp (-L) := by
    gcongr
  have k3 : (13 + Real.logb 2 L) * (512 * (7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1))) ≤
      3584 * exp 1 * ((13 + Real.logb 2 L) / √(L - 1)) := by
    calc (13 + Real.logb 2 L) * (512 * (7 * exp 1 / √((⌈s076bs n⌉₊ : ℝ) - 1)))
        ≤ (13 + Real.logb 2 L) * (512 * (7 * exp 1 / √(L - 1))) := by gcongr
      _ = 3584 * exp 1 * ((13 + Real.logb 2 L) / √(L - 1)) := by ring
  have k0 := mul_le_mul_of_nonneg_left hE1 hD0
  nlinarith

end Modal.Random
