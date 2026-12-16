import Maths.Random.S091Tools
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# S91 (Theorem 5.21, `thm:chain-hosted-tie`): the sums

The analysis for the set `S₀ = {s, c, b, y}` of Theorem 91 at `p = 1/2`. Write `u_k = n 2^{-k}`
and `π(x, k) = x^k e^{-x}/k!` (`s091pi`). For the sizes `a = |P_s|`, `c = |P_c|`, `d = |P_b|`
(all in `[K₁, b]`) and `e = |P_y|`:

* `e = 1` (`s091_part2_pt`): the term is at most `2 π(u_a/2, a) π(u_a/2, c) π(u_c, d) e^{-1}`,
  because `n^a 2^{-a² - a} = (u_a/2)^a`, `n^c 2^{-ca - c} = (u_a/2)^c`,
  `n · n^d 2^{-cd - d} = u_c^d u_d` and `u_d e^{-u_d} ≤ 1/e`. Summing `d`, then `c`
  (`∑_k π(x, k) ≤ 1`), leaves `(2/e) ∑_a π(u_a/2, a)`; the terms with `a ≥ K + 6` are at most
  `2^{-a}` (`u_a/2 ≤ a/8`) and the others at most `1/√(2π K₁)` (Stirling), so the sum is at most
  `(2/e)((K + 6 - K₁)/√(2πK₁) + 2·2^{-K₁})`: of order `log log n / √log n`.
* `e ≥ 2` (`s091_chain_le`): the chain is at most `n²` (`u^m e^{-u}/m! ≤ u`), and the hosted
  point at most `∑_{e ≥ 2} n^e 2^{-2eK₁} (1 - 2^{-e})^{K₁} ≤ r² (3/4)^{K₁} + 2 r³` with
  `r = n 2^{-2K₁} ≤ τ²/n`: the sum is at most `2 b³ (τ⁴ (3/4)^{K₁} + 2 τ⁶/n)`.

This differs from the book in the bookkeeping, not in the structure: the book's part 1 uses the
paid-point machinery of Theorem 90, and its claim a finer analysis by offsets; here part 2 is
bounded by Poisson weights and a window, which gives the same order `1/√log n` up to a factor
`log log n`.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section analysis

/-- `u e^{-u} ≤ e^{-1}`. -/
lemma s091_mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  rcases le_or_gt u 0 with h | h
  · have : u * Real.exp (-u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith [Real.exp_pos (-1)]
  · have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

/-- `x^m e^{-x}/m! ≤ x` for `m ≥ 1`. -/
lemma s091_pow_exp_div_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m * Real.exp (-x) / (m ! : ℝ) ≤ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 m]
  have h1 := Real.pow_div_factorial_le_exp _ hx m
  have hf : (m ! : ℝ) ≤ ((m + 1) ! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have hf0 : (0 : ℝ) < m ! := by positivity
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hf0] at h1
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  calc x ^ (m + 1) * Real.exp (-x) = x * (x ^ m * Real.exp (-x)) := by ring
    _ ≤ x * (Real.exp x * m ! * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hx
    _ = x * m ! := by rw [mul_comm (Real.exp x), mul_assoc, he, mul_one]
    _ ≤ x * (m + 1)! := mul_le_mul_of_nonneg_left hf hx

/-- `1/(a! c!) ≤ 2^{a+c}/(a+c)!`. -/
lemma s091_inv_fact_mul (a c : ℕ) :
    1 / ((a ! : ℝ) * c !) ≤ 2 ^ (a + c) / ((a + c)! : ℝ) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial a c
  have hc : ((a + c).choose c : ℝ) ≤ 2 ^ (a + c) := by exact_mod_cast Nat.choose_le_two_pow _ _
  have h' : ((a + c)! : ℝ) = (a + c).choose c * a ! * c ! := by exact_mod_cast h.symm
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, h']
  have : (0 : ℝ) ≤ (a ! : ℝ) * c ! := by positivity
  nlinarith

/-- `C(n, k) ≤ n^k/k!` as reals. -/
lemma s091_choose_le (n k : ℕ) : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! :=
  Nat.choose_le_pow_div k n

/-- **Part 2, one term.** With `u_k = n 2^{-k}`, the term with `|P_y| = 1` is at most
`π(u_a/2, a) π(u_a/2, c) π(u_c, d) e^{-1}`. -/
lemma s091_part2_pt (n a c d : ℕ) :
    (n.choose a : ℝ) * n.choose c * n.choose d * n *
        (1 / 2 : ℝ) ^ (a * a + c * a + c * d + (a + c + d)) *
        (Real.exp (-(n * (1 / 2 : ℝ) ^ a)) * Real.exp (-(n * (1 / 2 : ℝ) ^ c)) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ d))) ≤
      s091pi (n * (1 / 2 : ℝ) ^ a / 2) a * s091pi (n * (1 / 2 : ℝ) ^ a / 2) c *
        s091pi (n * (1 / 2 : ℝ) ^ c) d * Real.exp (-1) := by
  set ua := (n : ℝ) * (1 / 2 : ℝ) ^ a
  set uc := (n : ℝ) * (1 / 2 : ℝ) ^ c
  set ud := (n : ℝ) * (1 / 2 : ℝ) ^ d
  have hE : Real.exp (-ua) = Real.exp (-(ua / 2)) * Real.exp (-(ua / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hud := s091_mul_exp_neg_le ud
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a * a + c * a + c * d + (a + c + d)) := by positivity
  calc (n.choose a : ℝ) * n.choose c * n.choose d * n *
        (1 / 2 : ℝ) ^ (a * a + c * a + c * d + (a + c + d)) *
        (Real.exp (-ua) * Real.exp (-uc) * Real.exp (-ud))
      ≤ ((n : ℝ) ^ a / a !) * ((n : ℝ) ^ c / c !) * ((n : ℝ) ^ d / d !) * n *
        (1 / 2 : ℝ) ^ (a * a + c * a + c * d + (a + c + d)) *
        (Real.exp (-ua) * Real.exp (-uc) * Real.exp (-ud)) := by
        gcongr
        · exact s091_choose_le n a
        · exact s091_choose_le n c
        · exact s091_choose_le n d
    _ = s091pi (ua / 2) a * s091pi (ua / 2) c * s091pi uc d * (ud * Real.exp (-ud)) := by
        unfold s091pi
        rw [hE]
        simp only [ua, uc, ud]
        field_simp
        ring
    _ ≤ _ := by
        have hua : 0 ≤ ua / 2 := by simp only [ua]; positivity
        have huc : 0 ≤ uc := by simp only [uc]; positivity
        have := s091pi_nonneg hua a
        have := s091pi_nonneg hua c
        have := s091pi_nonneg huc d
        gcongr

/-- **The chain**, pointwise: `C(n,a) C(n,c) C(n,d) 2^{-a² - ca - cd} e^{-u_a - u_c - u_d} ≤ n²`
for `a, c, d ≥ 1`. -/
lemma s091_chain_le (n a c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (n.choose a : ℝ) * n.choose c * n.choose d * (1 / 2 : ℝ) ^ (a * a + c * a + c * d) *
        (Real.exp (-(n * (1 / 2 : ℝ) ^ a)) * Real.exp (-(n * (1 / 2 : ℝ) ^ c)) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ d))) ≤ (n : ℝ) ^ 2 := by
  set ua := (n : ℝ) * (1 / 2 : ℝ) ^ a
  set uc := (n : ℝ) * (1 / 2 : ℝ) ^ c
  set ud := (n : ℝ) * (1 / 2 : ℝ) ^ d
  have hua : 0 ≤ ua := by positivity
  have huc : 0 ≤ uc := by positivity
  -- the first two clusters
  have h1 : ua ^ (a + c) * Real.exp (-ua) / ((a ! : ℝ) * c !) ≤ 2 ^ (a + c) * ua := by
    have := s091_pow_exp_div_le hua (m := a + c) (by omega)
    have h2 := s091_inv_fact_mul a c
    calc ua ^ (a + c) * Real.exp (-ua) / ((a ! : ℝ) * c !)
        = ua ^ (a + c) * Real.exp (-ua) * (1 / ((a ! : ℝ) * c !)) := by ring
      _ ≤ ua ^ (a + c) * Real.exp (-ua) * (2 ^ (a + c) / ((a + c)! : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ (a + c) * (ua ^ (a + c) * Real.exp (-ua) / ((a + c)! : ℝ)) := by ring
      _ ≤ 2 ^ (a + c) * ua := mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : uc ^ d * Real.exp (-uc) / (d ! : ℝ) ≤ uc := s091_pow_exp_div_le huc hd
  have hud0 : 0 ≤ ud := by simp only [ud]; positivity
  have hud : Real.exp (-ud) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a * a + c * a + c * d) := by positivity
  calc (n.choose a : ℝ) * n.choose c * n.choose d * (1 / 2 : ℝ) ^ (a * a + c * a + c * d) *
        (Real.exp (-ua) * Real.exp (-uc) * Real.exp (-ud))
      ≤ ((n : ℝ) ^ a / a !) * ((n : ℝ) ^ c / c !) * ((n : ℝ) ^ d / d !) *
        (1 / 2 : ℝ) ^ (a * a + c * a + c * d) *
        (Real.exp (-ua) * Real.exp (-uc) * Real.exp (-ud)) := by
        gcongr
        · exact s091_choose_le n a
        · exact s091_choose_le n c
        · exact s091_choose_le n d
    _ = (ua ^ (a + c) * Real.exp (-ua) / ((a ! : ℝ) * c !)) *
        (uc ^ d * Real.exp (-uc) / (d ! : ℝ)) * Real.exp (-ud) := by
        simp only [ua, uc, ud]
        field_simp
        ring
    _ ≤ (2 ^ (a + c) * ua) * uc * 1 := by
        have : 0 ≤ uc ^ d * Real.exp (-uc) / (d ! : ℝ) := by positivity
        gcongr
    _ = (n : ℝ) ^ 2 := by
        simp only [ua, uc]
        have h2 : ∀ m : ℕ, (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := fun m => by
          rw [← mul_pow]; norm_num
        calc 2 ^ (a + c) * (↑n * (1 / 2) ^ a) * (↑n * (1 / 2) ^ c) * 1
            = (n : ℝ) ^ 2 * (2 ^ a * (1 / 2 : ℝ) ^ a) * (2 ^ c * (1 / 2 : ℝ) ^ c) := by ring
          _ = (n : ℝ) ^ 2 := by rw [h2, h2]; ring


/-- A geometric tail over any set of exponents `≥ m`. -/
lemma s091_geom_le (S : Finset ℕ) (m : ℕ) (hS : ∀ a ∈ S, m ≤ a) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : ∑ a ∈ S, x ^ a ≤ x ^ m / (1 - x) := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Ico m N := ⟨S.sup id + 1, fun a ha => Finset.mem_Ico.2
    ⟨hS a ha, Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun a _ _ => pow_nonneg hx0 a).trans
    (geom_sum_Ico_le_of_lt_one hx0 hx1)

/-- **The window.** If `u_K = n 2^{-K} ≤ 2L` and `K₁ ≥ L/2`, then
`∑_{a ∈ [K₁, b]} π(u_a/2, a) ≤ (K + 6 - K₁)/√(2πK₁) + 2·2^{-K₁}`. -/
lemma s091_window (n K K1 b : ℕ) {L : ℝ} (hK1 : 1 ≤ K1) (hL : L / 2 ≤ K1)
    (huK : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ 2 * L) :
    ∑ a ∈ Icc K1 b, s091pi ((n : ℝ) * (1 / 2 : ℝ) ^ a / 2) a ≤
      ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) + 2 * (1 / 2 : ℝ) ^ K1 := by
  have hK1pos : (0 : ℝ) < K1 := by exact_mod_cast hK1
  rw [← Finset.sum_filter_add_sum_filter_not (Icc K1 b) (fun a => a ≤ K + 5)]
  refine add_le_add ?_ ?_
  · -- the window
    have hcard : ((Icc K1 b).filter (fun a => a ≤ K + 5)).card ≤ K + 6 - K1 := by
      calc _ ≤ (Icc K1 (K + 5)).card := Finset.card_le_card fun a ha => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
            exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 h1).1, h2⟩
        _ = K + 6 - K1 := by simp
    calc _ ≤ ∑ _a ∈ (Icc K1 b).filter (fun a => a ≤ K + 5), 1 / √(2 * Real.pi * K1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haK : K1 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
          refine (s091pi_le_stirling (by positivity) (by omega)).trans ?_
          have : (K1 : ℝ) ≤ a := by exact_mod_cast haK
          gcongr
      _ = ((Icc K1 b).filter (fun a => a ≤ K + 5)).card * (1 / √(2 * Real.pi * K1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K + 6 - K1 : ℕ) : ℝ) * (1 / √(2 * Real.pi * K1)) := by
          gcongr
      _ = _ := by ring
  · -- above the window
    calc _ ≤ ∑ a ∈ (Icc K1 b).filter (fun a => ¬ a ≤ K + 5), (1 / 2 : ℝ) ^ a := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
          have haK : K1 ≤ a := (Finset.mem_Icc.1 h1).1
          refine s091pi_le_half (by positivity) (by omega) ?_
          have h6 : (n : ℝ) * (1 / 2 : ℝ) ^ a ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K * (1 / 2) ^ 6 := by
            rw [mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by omega)) (by positivity)
          have ha : (K1 : ℝ) ≤ a := by exact_mod_cast haK
          nlinarith
      _ ≤ (1 / 2 : ℝ) ^ K1 / (1 - 1 / 2) :=
          s091_geom_le _ K1 (fun a ha => (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1)
            (by norm_num) (by norm_num)
      _ = 2 * (1 / 2 : ℝ) ^ K1 := by ring

/-- **The hosted point with at least two points.** With `r = n 2^{-2K₁} ≤ 1/2`:
`∑_{e ∈ [2, b]} C(n, e) 2^{-2eK₁} (1 - 2^{-e})^{K₁} ≤ r² (3/4)^{K₁} + 2 r³`. -/
lemma s091_host_sum (n K1 b : ℕ) (hr : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) ≤ 1 / 2) :
    ∑ e ∈ Icc 2 b, (n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) * (1 - (1 / 2 : ℝ) ^ e) ^ K1 ≤
      ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 * (3 / 4 : ℝ) ^ K1 +
        2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3 := by
  set r := (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ e, (n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) ≤ r ^ e := by
    intro e
    have h1 : (n.choose e : ℝ) ≤ (n : ℝ) ^ e := by exact_mod_cast Nat.choose_le_pow n e
    calc (n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) ≤ (n : ℝ) ^ e * (1 / 2 : ℝ) ^ (2 * e * K1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = r ^ e := by rw [hrdef, mul_pow, ← pow_mul]; ring_nf
  have hq : ∀ e, 0 ≤ 1 - (1 / 2 : ℝ) ^ e ∧ 1 - (1 / 2 : ℝ) ^ e ≤ 1 := fun e =>
    ⟨by have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith,
      by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) e; linarith⟩
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hsplit : Icc 2 b = insert 2 (Icc 3 b) := by
    ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  refine add_le_add ?_ ?_
  · calc (n.choose 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * 2 * K1) * (1 - (1 / 2 : ℝ) ^ 2) ^ K1
        ≤ r ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) ^ K1 :=
          mul_le_mul_of_nonneg_right (hterm 2) (pow_nonneg (hq 2).1 _)
      _ = r ^ 2 * (3 / 4 : ℝ) ^ K1 := by norm_num
  · calc _ ≤ ∑ e ∈ Icc 3 b, r ^ e := Finset.sum_le_sum fun e _ => by
          calc (n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) * (1 - (1 / 2 : ℝ) ^ e) ^ K1
              ≤ r ^ e * 1 := mul_le_mul (hterm e) (pow_le_one₀ (hq e).1 (hq e).2)
                (pow_nonneg (hq e).1 _) (pow_nonneg hr0 _)
            _ = r ^ e := mul_one _
      _ ≤ r ^ 3 / (1 - r) := s091_geom_le _ 3 (fun e he => (Finset.mem_Icc.1 he).1) hr0
          (by linarith)
      _ ≤ 2 * r ^ 3 := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ r ^ 3 := pow_nonneg hr0 3
          nlinarith

end analysis

/-! ## The set `S₀ = {s, c, b, y}` -/

section structure91

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **The hypotheses of Theorem 91** (`thm:chain-hosted-tie`), for `p = 1/2`:
(1) `S₀ = {s, c, b, y}` (four distinct points) is not excluded and its forced points are
`s, c, b`; (2) `s ↛ s`, an arrow between `c` and `s` is absent, an arrow between `c` and `b`
is absent; (3) at least two of `s, c, b` have no arrow to `y`; (4) every other `S ⊊ V` is
excluded, crudely bounded, or sharply bounded with leaves for `p = 1/2` (Theorem 90; the book
also allows Theorems 108 and 109, which are not formalised). -/
structure S091Hyp (RF : V → V → Prop) [DecidableRel RF] (s c b y : V) : Prop where
  hsc : s ≠ c
  hsb : s ≠ b
  hsy : s ≠ y
  hcb : c ≠ b
  hcy : c ≠ y
  hby : b ≠ y
  notExcl : ¬ s088Excluded RF {s, c, b, y}
  forced : s088Forced RF {s, c, b, y} = {s, c, b}
  loop : ¬ RF s s
  cs : ¬ RF c s ∨ ¬ RF s c
  cb : ¬ RF c b ∨ ¬ RF b c
  miss : (¬ RF s y ∧ ¬ RF c y) ∨ (¬ RF s y ∧ ¬ RF b y) ∨ (¬ RF c y ∧ ¬ RF b y)
  others : ∀ S : Finset V, S ≠ univ → S ≠ {s, c, b, y} →
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S

/-- An absent ordered pair between `u` and `v` (`(u, v)` if `u ↛ v`, else `(v, u)`). -/
def s091pair (RF : V → V → Prop) [DecidableRel RF] (u v : V) : V × V :=
  if ¬ RF u v then (u, v) else (v, u)

omit [Fintype V] [DecidableEq V] in
lemma s091pair_absent {u v : V} (h : ¬ RF u v ∨ ¬ RF v u) :
    ¬ RF (s091pair RF u v).1 (s091pair RF u v).2 := by
  by_cases h1 : RF u v
  · simp only [s091pair, h1, not_true_eq_false, ↓reduceIte]
    exact h.resolve_left (not_not.2 h1)
  · simp [s091pair, h1]

omit [Fintype V] [DecidableEq V] in
lemma s091pair_mem (u v : V) :
    s091pair RF u v = (u, v) ∨ s091pair RF u v = (v, u) := by
  unfold s091pair; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
lemma s091pair_mul (u v : V) (k : V → ℕ) :
    k (s091pair RF u v).1 * k (s091pair RF u v).2 = k u * k v := by
  rcases s091pair_mem (RF := RF) u v with h | h <;> rw [h] <;> simp [mul_comm]

/-- The points of `{s, c, b}` without an arrow to `y`. -/
def s091T (RF : V → V → Prop) [DecidableRel RF] (s c b y : V) : Finset V :=
  ({s, c, b} : Finset V).filter fun t => ¬ RF t y

/-- The absent pairs used: the loop at `s`, the pairs `c–s`, `c–b`, and `(t, y)` for `t ↛ y`. -/
def s091D (RF : V → V → Prop) [DecidableRel RF] (s c b y : V) : Finset (V × V) :=
  insert (s, s) (insert (s091pair RF c s) (insert (s091pair RF c b)
    ((s091T RF s c b y).image fun t => (t, y))))

/-- The pins: `(t, y)` for `t ∈ {s, c, b}` with `t → y`. -/
def s091Pins (RF : V → V → Prop) [DecidableRel RF] (s c b y : V) : Finset (V × V) :=
  (({s, c, b} : Finset V).filter fun t => RF t y).image fun t => (t, y)

variable {s c b y : V}

lemma s091D_spec (H : S091Hyp RF s c b y) :
    ∀ cu ∈ s091D RF s c b y, cu.1 ∈ ({s, c, b, y} : Finset V) ∧
      cu.2 ∈ ({s, c, b, y} : Finset V) ∧ ¬ RF cu.1 cu.2 := by
  intro cu hcu
  simp only [s091D, Finset.mem_insert, Finset.mem_image, s091T, Finset.mem_filter] at hcu
  rcases hcu with rfl | rfl | rfl | ⟨t, ⟨ht, hty⟩, rfl⟩
  · exact ⟨by simp, by simp, H.loop⟩
  · refine ⟨?_, ?_, s091pair_absent H.cs⟩ <;>
      rcases s091pair_mem (RF := RF) c s with h | h <;> rw [h] <;> simp
  · refine ⟨?_, ?_, s091pair_absent H.cb⟩ <;>
      rcases s091pair_mem (RF := RF) c b with h | h <;> rw [h] <;> simp
  · refine ⟨?_, by simp, hty⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    tauto

omit [Fintype V] in
lemma s091Pins_spec :
    ∀ tu ∈ s091Pins RF s c b y, tu.1 ∈ ({s, c, b, y} : Finset V) ∧
      tu.2 ∈ ({s, c, b, y} : Finset V) ∧ RF tu.1 tu.2 := by
  intro tu htu
  simp only [s091Pins, Finset.mem_image, Finset.mem_filter] at htu
  obtain ⟨t, ⟨ht, hty⟩, rfl⟩ := htu
  refine ⟨?_, by simp, hty⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  tauto

/-- The sum over the absent pairs. -/
lemma s091D_sum (H : S091Hyp RF s c b y) (k : V → ℕ) :
    ∑ cu ∈ s091D RF s c b y, k cu.1 * k cu.2 =
      k s * k s + k c * k s + k c * k b + ∑ t ∈ s091T RF s c b y, k t * k y := by
  have hTy : ∀ t ∈ s091T RF s c b y, t ≠ y := by
    intro t ht h
    simp only [s091T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht.1 with rfl | rfl | rfl
    · exact H.hsy h
    · exact H.hcy h
    · exact H.hby h
  have hnI : ∀ e : V × V, (e.1 = c ∨ e.1 = s ∨ e.1 = b) → (e.2 = c ∨ e.2 = s ∨ e.2 = b) →
      e ∉ (s091T RF s c b y).image fun t => (t, y) := by
    intro e _ h2 he
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 he
    rcases h2 with h | h | h
    · exact H.hcy h.symm
    · exact H.hsy h.symm
    · exact H.hby h.symm
  have hcs1 := s091pair_mem (RF := RF) c s
  have hcb1 := s091pair_mem (RF := RF) c b
  have h1 : s091pair RF c b ∉ (s091T RF s c b y).image fun t => (t, y) := by
    rcases hcb1 with h | h <;> rw [h] <;> refine hnI _ ?_ ?_ <;> simp
  have h2 : s091pair RF c s ∉ insert (s091pair RF c b)
      ((s091T RF s c b y).image fun t => (t, y)) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨?_, ?_⟩
    · have := H.hsc; have := H.hsb; have := H.hcb
      rcases hcs1 with h | h <;> rcases hcb1 with h' | h' <;> rw [h, h'] <;>
        simp only [Prod.mk.injEq, not_and] <;> intro h1 <;> intro h2 <;> simp_all
    · rcases hcs1 with h | h <;> rw [h] <;> refine hnI _ ?_ ?_ <;> simp
  have h3 : (s, s) ∉ insert (s091pair RF c s) (insert (s091pair RF c b)
      ((s091T RF s c b y).image fun t => (t, y))) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, ?_, hnI _ (by simp) (by simp)⟩
    · rcases hcs1 with h | h <;> rw [h] <;> simp [Ne.symm H.hsc, H.hsc]
    · rcases hcb1 with h | h <;> rw [h] <;> simp [Ne.symm H.hsc, H.hsb, Ne.symm H.hsb, H.hsc]
  rw [s091D, Finset.sum_insert h3, Finset.sum_insert h2, Finset.sum_insert h1,
    Finset.sum_image (fun t _ t' _ h => by simpa using h), s091pair_mul, s091pair_mul]
  ring

/-- The product over the pins. -/
lemma s091Pins_prod (f : V → V → ℝ) :
    ∏ tu ∈ s091Pins RF s c b y, f tu.1 tu.2 =
      ∏ t ∈ ({s, c, b} : Finset V).filter (fun t => RF t y), f t y := by
  rw [s091Pins, Finset.prod_image (fun t _ t' _ h => by simpa using h)]

/-- The factor of `t ∈ {s, c, b}` at the hosted point `y` with `|P_y| = e`. -/
noncomputable def s091Yf (RF : V → V → Prop) [DecidableRel RF] (y t : V) (e kt : ℕ) : ℝ :=
  if RF t y then (1 - (1 / 2 : ℝ) ^ e) ^ kt else (1 / 2 : ℝ) ^ (kt * e)

omit [Fintype V] [DecidableEq V] in
lemma s091Yf_one (t : V) (kt : ℕ) : s091Yf RF y t 1 kt = (1 / 2 : ℝ) ^ kt := by
  unfold s091Yf; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma s091Yf_nonneg (t : V) (e kt : ℕ) : 0 ≤ s091Yf RF y t e kt := by
  unfold s091Yf
  have : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs
  · exact pow_nonneg (by linarith) _
  · positivity

omit [Fintype V] [DecidableEq V] in
/-- For `e ≥ 1`, `kt ≥ K₁`: the factor is at most `(1 - 2^{-e})^{K₁}`. -/
lemma s091Yf_le (t : V) {e K1 kt : ℕ} (he : 1 ≤ e) (hk : K1 ≤ kt) :
    s091Yf RF y t e kt ≤ (1 - (1 / 2 : ℝ) ^ e) ^ K1 := by
  have h2 : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ e ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) he
      _ = 1 / 2 := by norm_num
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
  unfold s091Yf
  split_ifs
  · exact pow_le_pow_of_le_one (by linarith) (by linarith) hk
  · calc (1 / 2 : ℝ) ^ (kt * e) = ((1 / 2 : ℝ) ^ e) ^ kt := by rw [← pow_mul, mul_comm]
      _ ≤ (1 - (1 / 2 : ℝ) ^ e) ^ kt := pow_le_pow_left₀ h0 (by linarith) kt
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hk

omit [Fintype V] [DecidableEq V] in
/-- For `t ↛ y`: the factor is at most `2^{-eK₁}`. -/
lemma s091Yf_le_miss {t : V} (ht : ¬ RF t y) {e K1 kt : ℕ} (hk : K1 ≤ kt) :
    s091Yf RF y t e kt ≤ (1 / 2 : ℝ) ^ (e * K1) := by
  unfold s091Yf
  rw [if_neg ht]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
    rw [mul_comm e K1]; exact Nat.mul_le_mul_right e hk)

/-- **The bound `W`** for `S₀`, as an explicit function of the sizes. -/
lemma s091W_eq (H : S091Hyp RF s c b y) (n : ℕ) (k : V → ℕ) :
    s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k =
      (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
        (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ k b))) *
        (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) * s091Yf RF y b (k y) (k b)) := by
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  unfold s091W
  rw [hhalf, s091D_sum H, s091Pins_prod (fun t u => (1 - (1 / 2 : ℝ) ^ k u) ^ k t), pow_add,
    ← Finset.prod_pow_eq_pow_sum]
  have hR : ∀ f : V → ℝ, ∏ t ∈ ({s, c, b} : Finset V), f t = f s * f c * f b := by
    intro f
    rw [Finset.prod_insert (by simp [H.hsc, H.hsb]), Finset.prod_insert (by simp [H.hcb]),
      Finset.prod_singleton]; ring
  have hY : (∏ t ∈ s091T RF s c b y, (1 / 2 : ℝ) ^ (k t * k y)) *
      ∏ t ∈ ({s, c, b} : Finset V).filter (fun t => RF t y), (1 - (1 / 2 : ℝ) ^ k y) ^ k t =
      ∏ t ∈ ({s, c, b} : Finset V), s091Yf RF y t (k y) (k t) := by
    rw [mul_comm, s091T, ← Finset.prod_filter_mul_prod_filter_not ({s, c, b} : Finset V)
      (fun t => RF t y)]
    congr 1
    · exact Finset.prod_congr rfl fun t ht => by
        simp [s091Yf, (Finset.mem_filter.1 ht).2]
    · exact Finset.prod_congr rfl fun t ht => by
        simp [s091Yf, (Finset.mem_filter.1 ht).2]
  rw [hR (fun t => Real.exp (-(n * (1 / 2 : ℝ) ^ k t))), ← hR (fun t =>
    s091Yf RF y t (k y) (k t)), ← hY]
  ring

/-- The two-or-more case of the hosted point: `Y ≤ 2^{-2eK₁} (1 - 2^{-e})^{K₁}`. -/
lemma s091Y_le (H : S091Hyp RF s c b y) {K1 e : ℕ} (he : 1 ≤ e) (k : V → ℕ)
    (hs : K1 ≤ k s) (hc : K1 ≤ k c) (hb : K1 ≤ k b) :
    s091Yf RF y s e (k s) * s091Yf RF y c e (k c) * s091Yf RF y b e (k b) ≤
      (1 / 2 : ℝ) ^ (2 * e * K1) * (1 - (1 / 2 : ℝ) ^ e) ^ K1 := by
  have h2 : (1 / 2 : ℝ) ^ (2 * e * K1) = (1 / 2 : ℝ) ^ (e * K1) * (1 / 2 : ℝ) ^ (e * K1) := by
    rw [← pow_add]; ring_nf
  have hq0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ e) ^ K1 := pow_nonneg (by
    have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith) _
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ (e * K1) := by positivity
  have ns := s091Yf_nonneg (RF := RF) (y := y) s e (k s)
  have nc := s091Yf_nonneg (RF := RF) (y := y) c e (k c)
  have nb := s091Yf_nonneg (RF := RF) (y := y) b e (k b)
  rw [h2]
  rcases H.miss with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hs) (s091Yf_le_miss h2 hc) nc hp0)
      (s091Yf_le b he hb) nb (by positivity)
  · calc _ = s091Yf RF y s e (k s) * s091Yf RF y b e (k b) * s091Yf RF y c e (k c) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hs) (s091Yf_le_miss h2 hb) nb hp0)
        (s091Yf_le c he hc) nc (by positivity)
  · calc _ = s091Yf RF y c e (k c) * s091Yf RF y b e (k b) * s091Yf RF y s e (k s) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (s091Yf_le_miss h1 hc) (s091Yf_le_miss h2 hb) nb hp0)
        (s091Yf_le s he hs) ns (by positivity)

end structure91

/-! ## The bound as a function of `L` -/

section bound91

/-- `τ_m(L) = c_τ L^{M+3}`, an upper bound for every `τ_j`, `j ≤ M`, at `p = 1/2`. -/
noncomputable def s091τm (M : ℕ) (L : ℝ) : ℝ := s088cτ (1 / 2) M * L ^ (M + 3)

/-- **The bound of Theorem 91 for the set `S₀`**, as a function of `L = log₂ n`:
`1/n + (2/e)((6 + log₂ τ_m)/√(πL) + 2·2^{-L/2}) + 2 b_m³ (τ_m⁴ (3/4)^{L/2} + 2 τ_m⁶/n)`. -/
noncomputable def s091F91 (M : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-(Real.log 2 * L)) +
  2 * Real.exp (-1) * ((6 + Real.log (s091τm M L) / Real.log 2) / √(Real.pi * L) +
    2 * Real.exp (-(Real.log 2 / 2 * L))) +
  2 * s088bmax (1 / 2) M L ^ 3 * (s091τm M L ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)) +
    2 * s091τm M L ^ 6 * Real.exp (-(Real.log 2 * L)))

lemma s091cτ_pos {M : ℕ} (hM : 1 ≤ M) : 0 < s088cτ (1 / 2) M := by
  have hω : 0 < s088ω (1 / 2 : ℝ) := s088ω_pos (by norm_num) (by norm_num)
  have hc1 := s088c1_nonneg (M := M) (p := 1 / 2) (by norm_num) (by norm_num)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold s088cτ; positivity

lemma s091F91_tendsto {M : ℕ} (hM : 1 ≤ M) : Tendsto (s091F91 M) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hcτ := s091cτ_pos hM
  set cτ := s088cτ (1 / 2) M
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1)
  have t1 : Tendsto (fun L : ℝ => Real.exp (-(Real.log 2 * L))) atTop (𝓝 0) := by
    simpa using s091_poly_exp 1 0 hl2
  have t2 : Tendsto (fun L : ℝ => (6 + Real.log (s091τm M L) / Real.log 2) / √(Real.pi * L))
      atTop (𝓝 0) := by
    have h := (s091_log_div_sqrt ((6 + Real.log cτ / Real.log 2) / √Real.pi)
      (((M : ℝ) + 3) / Real.log 2 / √Real.pi))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hsp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    rw [s091τm, Real.log_mul hcτ.ne' (by positivity), Real.log_pow, Real.sqrt_mul
      Real.pi_pos.le]
    field_simp
    push_cast
    ring
  have t3 : Tendsto (fun L : ℝ => 2 * Real.exp (-(Real.log 2 / 2 * L))) atTop (𝓝 0) := by
    simpa using s091_poly_exp 2 0 (by positivity : 0 < Real.log 2 / 2)
  have t4 : Tendsto (fun L : ℝ => 2 * s088bmax (1 / 2) M L ^ 3 *
      (s091τm M L ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)))) atTop (𝓝 0) := by
    have h := s091_poly_exp (2 * cb ^ 3 * cτ ^ 4) (3 * (M + 2) + 4 * (M + 3))
      (by positivity : 0 < Real.log (4 / 3) / 2)
    refine h.congr fun L => ?_
    simp only [s088bmax, s091τm, cτ, cb]
    ring
  have t5 : Tendsto (fun L : ℝ => 2 * s088bmax (1 / 2) M L ^ 3 *
      (2 * s091τm M L ^ 6 * Real.exp (-(Real.log 2 * L)))) atTop (𝓝 0) := by
    have h := s091_poly_exp (4 * cb ^ 3 * cτ ^ 6) (3 * (M + 2) + 6 * (M + 3)) hl2
    refine h.congr fun L => ?_
    simp only [s088bmax, s091τm, cτ, cb]
    ring
  have := t1.add ((t2.add t3).const_mul (2 * Real.exp (-1)) |>.add (t4.add t5))
  simp only [add_zero, mul_zero] at this
  refine this.congr fun L => ?_
  simp only [s091F91]
  ring

end bound91

/-! ## The set `S₀`: from configurations to the sums -/

section main91

/-- `e^{-n 2^{-x}}`. -/
noncomputable def s091E (n x : ℕ) : ℝ := Real.exp (-(n * (1 / 2 : ℝ) ^ x))

/-- The bound of a configuration of `S₀` with sizes `a = |P_s|`, `c = |P_c|`, `d = |P_b|`,
`e = |P_y|`. -/
noncomputable def s091G (n K1 a c d e : ℕ) : ℝ :=
  if e = 1 then
    2 * ((n.choose a : ℝ) * n.choose c * n.choose d * n *
      (1 / 2 : ℝ) ^ (a * a + c * a + c * d + (a + c + d)) *
      (s091E n a * s091E n c * s091E n d))
  else
    2 * ((n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) * (1 - (1 / 2 : ℝ) ^ e) ^ K1) *
      ((n.choose a : ℝ) * n.choose c * n.choose d * (1 / 2 : ℝ) ^ (a * a + c * a + c * d) *
        (s091E n a * s091E n c * s091E n d))

lemma s091G_nonneg (n K1 a c d e : ℕ) : 0 ≤ s091G n K1 a c d e := by
  unfold s091G s091E
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ e := by
    have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); linarith
  split_ifs <;> positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {s c b y : V}

/-- One configuration: `∏_t C(n, k_t) · 2W(k) ≤ G(k_s, k_c, k_b, k_y)`. -/
lemma s091_pt (H : S091Hyp RF s c b y) (n K1 : ℕ) (k : V → ℕ)
    (hk0 : ∀ t, t ∉ ({s, c, b, y} : Finset V) → k t = 0)
    (hs : K1 ≤ k s) (hc : K1 ≤ k c) (hb : K1 ≤ k b) (hy : 1 ≤ k y) :
    (∏ t, (n.choose (k t) : ℝ)) *
        (2 * s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k) ≤
      s091G n K1 (k s) (k c) (k b) (k y) := by
  rw [s091_prod4 H.hsc H.hsb H.hsy H.hcb H.hcy H.hby (fun x => (n.choose x : ℝ)) (by simp) k hk0,
    s091W_eq H]
  unfold s091G
  split_ifs with he
  · rw [he, s091Yf_one, s091Yf_one, s091Yf_one]
    simp only [Nat.choose_one_right, s091E]
    rw [show k s * k s + k c * k s + k c * k b + (k s + k c + k b) =
      (k s * k s + k c * k s + k c * k b) + (k s + k c + k b) by ring, pow_add,
      pow_add, pow_add]
    ring_nf
    exact le_rfl
  · have hY := s091Y_le H (e := k y) hy k hs hc hb
    have h0 : 0 ≤ (n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
        (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
        (s091E n (k s) * s091E n (k c) * s091E n (k b)) := by unfold s091E; positivity
    have hcy : (0 : ℝ) ≤ n.choose (k y) := by positivity
    simp only [s091E] at h0 ⊢
    calc (n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) * n.choose (k y) *
          (2 * ((1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b))) *
            (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) *
              s091Yf RF y b (k y) (k b))))
        = 2 * (n.choose (k y) : ℝ) * ((n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
            (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b)))) *
            (s091Yf RF y s (k y) (k s) * s091Yf RF y c (k y) (k c) *
              s091Yf RF y b (k y) (k b)) := by ring
      _ ≤ 2 * (n.choose (k y) : ℝ) * ((n.choose (k s) : ℝ) * n.choose (k c) * n.choose (k b) *
            (1 / 2 : ℝ) ^ (k s * k s + k c * k s + k c * k b) *
            (Real.exp (-(n * (1 / 2 : ℝ) ^ k s)) * Real.exp (-(n * (1 / 2 : ℝ) ^ k c)) *
              Real.exp (-(n * (1 / 2 : ℝ) ^ k b)))) *
            ((1 / 2 : ℝ) ^ (2 * k y * K1) * (1 - (1 / 2 : ℝ) ^ k y) ^ K1) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = _ := by ring

/-- **The sum over the sizes** for `S₀`. -/
lemma s091_sum (n K K1 b : ℕ) {L : ℝ} (hK1 : 1 ≤ K1) (hL : L / 2 ≤ K1)
    (huK : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ 2 * L)
    (hr : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) ≤ 1 / 2) :
    ∑ a ∈ Icc K1 b, ∑ c ∈ Icc K1 b, ∑ d ∈ Icc K1 b, ∑ e ∈ Icc 1 b, s091G n K1 a c d e ≤
      2 * Real.exp (-1) * (((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) +
        2 * (1 / 2 : ℝ) ^ K1) +
      2 * (b : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 *
        (3 / 4 : ℝ) ^ K1 + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3)) := by
  set r := (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) with hrdef
  set Hs := r ^ 2 * (3 / 4 : ℝ) ^ K1 + 2 * r ^ 3 with hHs
  set u : ℕ → ℝ := fun x => (n : ℝ) * (1 / 2 : ℝ) ^ x with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => by simp only [hu]; positivity
  -- split off `e = 1`
  have hsplit : ∀ a c d, ∑ e ∈ Icc 1 b, s091G n K1 a c d e ≤
      (if 1 ≤ b then s091G n K1 a c d 1 else 0) + ∑ e ∈ Icc 2 b, s091G n K1 a c d e := by
    intro a c d
    rcases Nat.lt_or_ge b 1 with hb | hb
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
      simp [show ¬ 1 ≤ b by omega]
    · have : Icc 1 b = insert 1 (Icc 2 b) := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), if_pos hb]
  -- part 2: `e = 1`
  have hpart2 : ∀ a ∈ Icc K1 b, ∀ c ∈ Icc K1 b, ∀ d ∈ Icc K1 b,
      (if 1 ≤ b then s091G n K1 a c d 1 else 0) ≤
        2 * (s091pi (u a / 2) a * s091pi (u a / 2) c * s091pi (u c) d * Real.exp (-1)) := by
    intro a _ c _ d _
    have h0 : 0 ≤ s091pi (u a / 2) a * s091pi (u a / 2) c * s091pi (u c) d * Real.exp (-1) := by
      have := s091pi_nonneg (div_nonneg (hu0 a) (by norm_num : (0 : ℝ) ≤ 2)) a
      have := s091pi_nonneg (div_nonneg (hu0 a) (by norm_num : (0 : ℝ) ≤ 2)) c
      have := s091pi_nonneg (hu0 c) d
      positivity
    split_ifs
    · simp only [s091G, s091E]
      exact mul_le_mul_of_nonneg_left (s091_part2_pt n a c d) (by norm_num)
    · positivity
  -- part 1: `e ≥ 2`
  have hpart1 : ∀ a ∈ Icc K1 b, ∀ c ∈ Icc K1 b, ∀ d ∈ Icc K1 b,
      ∑ e ∈ Icc 2 b, s091G n K1 a c d e ≤ 2 * ((n : ℝ) ^ 2 * Hs) := by
    intro a _ c hc d hd
    have hc1 : 1 ≤ c := by have := (Finset.mem_Icc.1 hc).1; omega
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.1 hd).1; omega
    have hchain := s091_chain_le n a c d hc1 hd1
    have hch0 : 0 ≤ (n.choose a : ℝ) * n.choose c * n.choose d *
        (1 / 2 : ℝ) ^ (a * a + c * a + c * d) * (s091E n a * s091E n c * s091E n d) := by
      unfold s091E; positivity
    calc ∑ e ∈ Icc 2 b, s091G n K1 a c d e
        = ∑ e ∈ Icc 2 b, 2 * ((n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) *
            (1 - (1 / 2 : ℝ) ^ e) ^ K1) * ((n.choose a : ℝ) * n.choose c * n.choose d *
            (1 / 2 : ℝ) ^ (a * a + c * a + c * d) * (s091E n a * s091E n c * s091E n d)) :=
          Finset.sum_congr rfl fun e he => by
            have : e ≠ 1 := by have := (Finset.mem_Icc.1 he).1; omega
            simp only [s091G, if_neg this]
      _ = 2 * ((n.choose a : ℝ) * n.choose c * n.choose d *
            (1 / 2 : ℝ) ^ (a * a + c * a + c * d) * (s091E n a * s091E n c * s091E n d)) *
          ∑ e ∈ Icc 2 b, (n.choose e : ℝ) * (1 / 2 : ℝ) ^ (2 * e * K1) *
            (1 - (1 / 2 : ℝ) ^ e) ^ K1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
      _ ≤ 2 * (n : ℝ) ^ 2 * Hs := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by simpa [s091E] using hchain)
            (by norm_num)) (s091_host_sum n K1 b hr) (Finset.sum_nonneg fun e _ => ?_)
            (by positivity)
          have : 0 ≤ 1 - (1 / 2 : ℝ) ^ e := by
            have := pow_le_one₀ (n := e) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            linarith
          positivity
      _ = 2 * ((n : ℝ) ^ 2 * Hs) := by ring
  have hHs0 : 0 ≤ Hs := by positivity
  have hcard : ((Icc K1 b).card : ℝ) ≤ b := by
    have : (Icc K1 b).card ≤ b := by simp; omega
    exact_mod_cast this
  -- the sums
  have hwin := s091_window n K K1 b hK1 hL huK
  have hpi0 : ∀ x, 0 ≤ x → ∀ k, 0 ≤ s091pi x k := fun x hx k => s091pi_nonneg hx k
  calc ∑ a ∈ Icc K1 b, ∑ c ∈ Icc K1 b, ∑ d ∈ Icc K1 b, ∑ e ∈ Icc 1 b, s091G n K1 a c d e
      ≤ ∑ a ∈ Icc K1 b, ∑ c ∈ Icc K1 b, ∑ d ∈ Icc K1 b,
          (2 * (s091pi (u a / 2) a * s091pi (u a / 2) c * s091pi (u c) d * Real.exp (-1)) +
            2 * ((n : ℝ) ^ 2 * Hs)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc =>
          Finset.sum_le_sum fun d hd => (hsplit a c d).trans ?_
        exact add_le_add (hpart2 a ha c hc d hd) (hpart1 a ha c hc d hd)
    _ = 2 * Real.exp (-1) * ∑ a ∈ Icc K1 b, (s091pi (u a / 2) a *
          ∑ c ∈ Icc K1 b, (s091pi (u a / 2) c * ∑ d ∈ Icc K1 b, s091pi (u c) d)) +
        ((Icc K1 b).card : ℝ) ^ 3 * (2 * ((n : ℝ) ^ 2 * Hs)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun d _ => by ring
        · ring
    _ ≤ 2 * Real.exp (-1) * ∑ a ∈ Icc K1 b, s091pi (u a / 2) a + (b : ℝ) ^ 3 *
          (2 * ((n : ℝ) ^ 2 * Hs)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_)
          (by positivity)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            hcard 3) (by positivity))
        have hua : 0 ≤ u a / 2 := div_nonneg (hu0 a) (by norm_num)
        calc s091pi (u a / 2) a * ∑ c ∈ Icc K1 b, (s091pi (u a / 2) c *
              ∑ d ∈ Icc K1 b, s091pi (u c) d)
            ≤ s091pi (u a / 2) a * ∑ c ∈ Icc K1 b, (s091pi (u a / 2) c * 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_)
                (hpi0 _ hua a)
              exact mul_le_mul_of_nonneg_left (s091pi_sum_le (hu0 c) _) (hpi0 _ hua c)
          _ ≤ s091pi (u a / 2) a * 1 := by
              simp only [mul_one]
              have := mul_le_mul_of_nonneg_left (s091pi_sum_le hua (Icc K1 b)) (hpi0 _ hua a)
              rwa [mul_one] at this
          _ = s091pi (u a / 2) a := mul_one _
    _ ≤ _ := by
        have : ∑ a ∈ Icc K1 b, s091pi (u a / 2) a ≤
            ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) + 2 * (1 / 2 : ℝ) ^ K1 := hwin
        have he : 0 ≤ 2 * Real.exp (-1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this he]

lemma s091ω_half : s088ω (1 / 2 : ℝ) = Real.log 2 := by
  simp only [s088ω]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Theorem 91, the set `S₀`**: for large `n` and all `j ≤ M`, the event of `(S₀, B_j)` has
probability at most `F₉₁(L)`, `L = log₂ n`. -/
theorem s091_S0 (H : S091Hyp RF s c b y) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob (1 / 2) (s091Ev RF (1 / 2) {s, c, b, y} n j) ≤
        s091F91 (Fintype.card V) (s087L (1 - 1 / 2) n) := by
  set M := Fintype.card V with hMdef
  have hM4 : 4 ≤ M := by
    have := Finset.card_le_univ ({s, c, b, y} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [H.hsc, H.hsb, H.hsy]),
      Finset.card_insert_of_notMem (by simp [H.hcb, H.hcy]),
      Finset.card_insert_of_notMem (by simp [H.hby]), Finset.card_singleton] at this
    exact this
  have hM : 1 ≤ M := by omega
  have hR : ({s, c, b} : Finset V) ⊆ s088Forced RF {s, c, b, y} := by rw [H.forced]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [s091_reduce (p := 1 / 2) (by norm_num) (by norm_num) hM H.notExcl {s, c, b}
      (s091D RF s c b y) (s091Pins RF s c b y) hR (s091D_spec H) s091Pins_spec,
    hLt.eventually (s088_large_L (p := 1 / 2) (by norm_num) (by norm_num) hM)]
    with n hred hLn
  intro j hj
  obtain ⟨hn1, hL4, hτK1, hτ1, hτmax, hb3, hbmax, hK1half, hK1K, hK1ge, hMb, hprob⟩ := hred j hj
  obtain ⟨-, -, -, -, -, -, -, hτn', -, -, -⟩ := hLn
  have hh : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hh] at hL4 hτK1 hτmax hbmax hK1half hK1K hK1ge hτn' ⊢
  rw [hh] at hb3
  set L := s087L (1 / 2) n with hL
  set bb := s088B (1 / 2) M n j with hbb
  set τ := s088τ (1 / 2) M n j with hτ
  set K1 := s088K1 (1 / 2) M n j with hK1
  set K := s087K (1 / 2) n with hK
  set τm := s091τm M L with hτm
  have hτmdef : τm = s088cτ (1 / 2) M * L ^ (M + 3) := rfl
  rw [← hτmdef] at hτmax hτn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    rw [← s091ω_half]
    have := s088_n_eq (p := 1 / 2) (by norm_num) (by norm_num) hn1
    rw [hh] at this; exact this
  rw [s091ω_half, ← hn] at hτn'
  rw [s091ω_half] at hK1ge
  obtain ⟨hKL, -, huK⟩ := s091_K_facts hn1 (by linarith)
  have hK11 : 1 ≤ K1 := by
    have : (1 : ℝ) ≤ K1 := by linarith
    exact_mod_cast this
  have hτ0 : 0 ≤ τ := by linarith
  have hτm1 : 1 ≤ τm := hτ1.trans hτmax
  -- `r = n 2^{-2K₁} ≤ 1/2`
  have hq1 : (n : ℝ) * (1 / 2 : ℝ) ^ K1 ≤ τ := by simpa using hτK1
  have hr : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) ≤ 1 / 2 := by
    have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1) = ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 2 / n := by
      field_simp; ring
    have h2 : τm ^ 2 ≤ τm ^ (M ^ 2) := pow_le_pow_right₀ hτm1 (by nlinarith)
    rw [h1, div_le_iff₀ hnpos]
    have h3 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 2 ≤ τm ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hq1.trans hτmax) 2
    linarith
  -- the box
  have hbox := s091_box4 H.hsc H.hsb H.hsy H.hcb H.hcy H.hby
    (s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb)
    (fun t ht => by simp [s088gBx, ht])
    (fun k => (∏ t, (n.choose (k t) : ℝ)) *
      (2 * s091W (1 / 2) n {s, c, b} (s091D RF s c b y) (s091Pins RF s c b y) k))
    (s091G n K1) (s091G_nonneg n K1) (fun k hk => by
      have hk' := Fintype.mem_piFinset.1 hk
      have hks := hk' s
      have hkc := hk' c
      have hkb := hk' b
      have hky := hk' y
      simp only [s088gBx, H.forced, Finset.mem_insert, Finset.mem_singleton, true_or,
        or_true, ↓reduceIte, Finset.mem_Icc, H.hsy.symm, H.hcy.symm, H.hby.symm,
        or_self, false_or] at hks hkc hkb hky
      refine s091_pt H n K1 k (fun t ht => ?_) hks.1 hkc.1 hkb.1 hky.1
      have := hk' t
      simp only [s088gBx, ht, ↓reduceIte, Finset.mem_singleton] at this
      exact this)
  have hBs : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb s = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBc : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb c = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBb : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb b = Icc K1 bb := by
    simp [s088gBx, H.forced]
  have hBy : s088gBx {s, c, b, y} (s088Forced RF {s, c, b, y}) K1 bb y = Icc 1 bb := by
    simp [s088gBx, H.forced, H.hsy.symm, H.hcy.symm, H.hby.symm]
  rw [hBs, hBc, hBb, hBy] at hbox
  have hsum := s091_sum n K K1 bb hK11 hK1half huK hr
  -- the final comparison
  have hcnt : (((K + 6 - K1 : ℕ) : ℝ)) ≤ 6 + Real.log τm / Real.log 2 := by
    have h1 : ((K + 6 - K1 : ℕ) : ℝ) = K + 6 - K1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : Real.log τ ≤ Real.log τm := Real.log_le_log (by linarith) hτmax
    have h3 : Real.log τ / Real.log 2 ≤ Real.log τm / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hl2.le
    rw [h1]; linarith
  have hsq : 1 / √(2 * Real.pi * K1) ≤ 1 / √(Real.pi * L) := by
    have hL0 : 0 < Real.pi * L := by have := Real.pi_pos; nlinarith
    gcongr ?_ / ?_
    · exact le_refl _
    · exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hhalf : (1 / 2 : ℝ) ^ K1 ≤ Real.exp (-(Real.log 2 / 2 * L)) := by
    rw [show (1 / 2 : ℝ) ^ K1 = Real.exp (-(Real.log 2 * K1)) by
      rw [show -(Real.log 2 * (K1 : ℝ)) = (K1 : ℝ) * Real.log (1 / 2) by
        rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h34 : (3 / 4 : ℝ) ^ K1 ≤ Real.exp (-(Real.log (4 / 3) / 2 * L)) := by
    have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    rw [show (3 / 4 : ℝ) ^ K1 = Real.exp (-(Real.log (4 / 3) * K1)) by
      rw [show -(Real.log (4 / 3) * (K1 : ℝ)) = (K1 : ℝ) * Real.log (3 / 4) by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]; ring,
        Real.exp_natCast_mul, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hinv : 1 / (n : ℝ) = Real.exp (-(Real.log 2 * L)) := by
    rw [hn, one_div, ← Real.exp_neg]
  have hpow4 : (n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 =
      ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 4 := by ring
  have hpow6 : (n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3 =
      ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 6 * (1 / n) := by field_simp; ring
  have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ K1 := by positivity
  have hx4 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 4 ≤ τm ^ 4 :=
    pow_le_pow_left₀ hx0 (hq1.trans hτmax) 4
  have hx6 : ((n : ℝ) * (1 / 2 : ℝ) ^ K1) ^ 6 ≤ τm ^ 6 :=
    pow_le_pow_left₀ hx0 (hq1.trans hτmax) 6
  have hb0 : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have hb3' : (bb : ℝ) ^ 3 ≤ s088bmax (1 / 2) M L ^ 3 := pow_le_pow_left₀ hb0 hbmax 3
  have hwin : ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) + 2 * (1 / 2 : ℝ) ^ K1 ≤
      (6 + Real.log τm / Real.log 2) / √(Real.pi * L) +
        2 * Real.exp (-(Real.log 2 / 2 * L)) := by
    have h0 : 0 ≤ ((K + 6 - K1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) ≤
        (6 + Real.log τm / Real.log 2) / √(Real.pi * L) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (6 + _)]
      exact mul_le_mul hcnt hsq (by positivity) (by linarith)
    linarith
  have hhost : (n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 * (3 / 4 : ℝ) ^ K1 +
      2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) ≤
      τm ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)) +
        2 * τm ^ 6 * Real.exp (-(Real.log 2 * L)) := by
    rw [mul_add, ← mul_assoc, hpow4, show (n : ℝ) ^ 2 * (2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3)
      = 2 * ((n : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) by ring, hpow6, hinv]
    have := mul_le_mul hx4 h34 (by positivity) (by positivity)
    have := mul_le_mul hx6 (le_refl (Real.exp (-(Real.log 2 * L)))) (by positivity)
      (by positivity)
    nlinarith
  have hhost0 : 0 ≤ (n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 * (3 / 4 : ℝ) ^ K1 +
      2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3) := by positivity
  calc prob (1 / 2) (s091Ev RF (1 / 2) {s, c, b, y} n j)
      ≤ 1 / n + ∑ a ∈ Icc K1 bb, ∑ c ∈ Icc K1 bb, ∑ d ∈ Icc K1 bb, ∑ e ∈ Icc 1 bb,
          s091G n K1 a c d e := hprob.trans (add_le_add le_rfl hbox)
    _ ≤ 1 / n + (2 * Real.exp (-1) * (((K + 6 - K1 : ℕ) : ℝ) / √(2 * Real.pi * K1) +
          2 * (1 / 2 : ℝ) ^ K1) +
        2 * (bb : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 *
          (3 / 4 : ℝ) ^ K1 + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3))) :=
        add_le_add le_rfl hsum
    _ ≤ s091F91 M L := by
        rw [s091F91, ← hτm, hinv]
        have he : 0 ≤ 2 * Real.exp (-1) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hwin he
        have h2 : 2 * (bb : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 2 *
            (3 / 4 : ℝ) ^ K1 + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (2 * K1)) ^ 3)) ≤
            2 * s088bmax (1 / 2) M L ^ 3 * (τm ^ 4 * Real.exp (-(Real.log (4 / 3) / 2 * L)) +
              2 * τm ^ 6 * Real.exp (-(Real.log 2 * L))) := by
          have := mul_le_mul hb3' hhost hhost0 (pow_nonneg (le_trans hb0 hbmax) 3)
          nlinarith
        linarith

/-- **Theorem 91 with a bound**: for some `η > 0` and all large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ (M + 1) F₉₁(log₂ n) + n^{-η}`, where `F₉₁(L) = O(log L/√L)`. -/
theorem s091_rate (H : S091Hyp RF s c b y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s091F91 (Fintype.card V) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := by
  have h0 := s091_S0 H
  refine s091_bound_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {s, c, b, y} H.others _ ?_ h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

/-- **Theorem 91**: the frame is absent for `p = 1/2`. -/
theorem s091_absent (H : S091Hyp RF s c b y) : Absent (1 / 2) RF := by
  have h0 := s091_S0 H
  have hM : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨s⟩
  refine s091_absent_of_S0 (p := 1 / 2) (by norm_num) (by norm_num) {s, c, b, y} H.others
    (fun n => s091F91 (Fintype.card V) (s087L (1 - 1 / 2) n)) ?_
    ((s091F91_tendsto hM).comp (s087_L_tendsto (by norm_num) (by norm_num))) h0
  filter_upwards [h0] with n hn
  exact (prob_nonneg (by norm_num) (by norm_num) _).trans (hn 0 (Nat.zero_le _))

end main91

end Modal.Random
