import Maths.Random.S159Tail
import Maths.Random.S159Main

/-!
# S159, part 10: the near term tends to at most `λ*`

* `s159_Psi_le`: `Ψ_q ≤ P(Y_μ ≥ q+1) + e^{-2μ}` (the book: `Ψ_q ≤ P(Y ≥ q+1) + e^{-1.6q}`).
* `s159_near_lam`: for every `ε > 0`, for all large `n`, every near `q` in the box has
  `μ p_μ(q) p_μ(q+1) Ψ_q ≤ λ* + ε`.
-/

namespace Modal.Random

open Real Finset Filter Topology

/-- `Ψ_q ≤ P(Y_μ ≥ q + 1) + e^{-2μ}`. -/
lemma s159_Psi_le {n : ℝ} (hn : 0 ≤ n) (K B q : ℕ) :
    s159Psi n K B q ≤ (1 - ∑ k ∈ range (q + 1), s159p (n * (1 / 2 : ℝ) ^ (q + 1)) k) +
      exp (-(2 * (n * (1 / 2 : ℝ) ^ (q + 1)))) := by
  classical
  set μ := n * (1 / 2 : ℝ) ^ (q + 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  unfold s159Psi
  rw [← hμ, ← Finset.sum_filter_add_sum_filter_not (Icc K B) (fun t => t ≤ q)]
  have hS := s159_p_sum_le hμ0
  rw [add_comm]
  refine add_le_add ?_ ?_
  · -- `t > q`
    set S := (Icc K B).filter (fun t => ¬ t ≤ q)
    have hdisj : Disjoint (range (q + 1)) S := by
      rw [Finset.disjoint_left]
      intro t ht htS
      simp only [Finset.mem_range] at ht
      simp only [S, Finset.mem_filter] at htS
      exact htS.2 (by omega)
    have h1 := hS (range (q + 1) ∪ S)
    rw [Finset.sum_union hdisj] at h1
    have h2 : ∑ t ∈ S, s159p μ t * exp (-(n * (1 / 2 : ℝ) ^ t)) ≤ ∑ t ∈ S, s159p μ t :=
      Finset.sum_le_sum fun t _ => by
        have h0 := s159p_nonneg hμ0 t
        have : exp (-(n * (1 / 2 : ℝ) ^ t)) ≤ 1 := exp_le_one_iff.2 (by
          have : 0 ≤ n * (1 / 2 : ℝ) ^ t := by positivity
          linarith)
        nlinarith
    linarith
  · -- `t ≤ q`: `u_t ≥ 2μ`
    calc ∑ t ∈ (Icc K B).filter (fun t => t ≤ q), s159p μ t * exp (-(n * (1 / 2 : ℝ) ^ t))
        ≤ ∑ t ∈ (Icc K B).filter (fun t => t ≤ q), s159p μ t * exp (-(2 * μ)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htq := (Finset.mem_filter.1 ht).2
          have h0 := s159p_nonneg hμ0 t
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h0
          rw [neg_le_neg_iff, hμ]
          have : (1 / 2 : ℝ) ^ (q + 1) * 2 ≤ (1 / 2 : ℝ) ^ t := by
            rw [pow_succ, mul_assoc]; norm_num
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) htq
          nlinarith
      _ = (∑ t ∈ (Icc K B).filter (fun t => t ≤ q), s159p μ t) * exp (-(2 * μ)) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * exp (-(2 * μ)) := mul_le_mul_of_nonneg_right (hS _) (exp_pos _).le
      _ = _ := one_mul _

/-- **The near term is eventually at most `λ* + ε`.** -/
theorem s159_near_lam (M : ℕ) (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M),
      s159Near n (q + 1) q → s159Tn M n q ≤ s159lamStar + ε := by
  obtain ⟨Q, hQ⟩ := s159_G_le (ε := ε / 2) (by positivity)
  set Q' : ℕ := max Q (⌈2 / ε⌉₊ + 1) with hQ'
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    hLt.eventually (eventually_ge_atTop (2 * (Q' : ℝ))), eventually_ge_atTop 1]
    with n hLn hL2 hn q hq hnear
  have hL : S159Large M n := ⟨hLn.1, hLn.2.2.1, hLn.2.2.2.2.1, hLn.2.2.2.2.2.1⟩
  obtain ⟨hKL, -⟩ := s159_params hM hn hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqK := (Finset.mem_Icc.1 hq).1
  have hqQ' : Q' ≤ q := by
    have : (Q' : ℝ) ≤ s088K1 (1 / 2) M n M := by linarith
    have : Q' ≤ s088K1 (1 / 2) M n M := by exact_mod_cast this
    omega
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1) with hμ
  have hμ0 : 0 < μ := by positivity
  have hnear' : |(q : ℝ) - μ| < μ / 4 := hnear.1
  have hG := hQ q (le_trans (le_max_left _ _) hqQ') μ hμ0 hnear'
  have hΨ := s159_Psi_le hn0.le (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) q
  rw [← hμ] at hΨ
  have hA0 : 0 ≤ μ * s159p μ q * s159p μ (q + 1) := by
    have := s159p_nonneg hμ0.le q; have := s159p_nonneg hμ0.le (q + 1); positivity
  have h2π := s159_two_pi hμ0.le q
  -- `e^{-2μ} ≤ ε/2`
  have hqε : 2 / ε < q := by
    have h1 := Nat.le_ceil (2 / ε)
    have : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ q := by
      exact_mod_cast le_trans (le_max_right _ _) hqQ'
    push_cast at this; linarith
  have hμq : 4 / 5 * (q : ℝ) < μ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hnear'; linarith
  have hexp : exp (-(2 * μ)) ≤ ε / 2 := by
    have h1 := add_one_le_exp (2 * μ)
    have h2 : exp (-(2 * μ)) * exp (2 * μ) = 1 := by rw [← exp_add]; simp
    have h3 : exp (-(2 * μ)) ≤ 1 / (2 * μ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [exp_pos (-(2 * μ))]
    refine h3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 < ε * q := by rwa [div_lt_iff₀ hε, mul_comm] at hqε
    nlinarith
  have hπ := Real.pi_gt_three
  unfold s159Tn
  rw [← hμ]
  calc μ * s159p μ q * s159p μ (q + 1) * s159Psi n (s088K1 (1 / 2) M n M)
        (s088B (1 / 2) M n M) q
      ≤ μ * s159p μ q * s159p μ (q + 1) *
          ((1 - ∑ k ∈ range (q + 1), s159p μ k) + exp (-(2 * μ))) :=
        mul_le_mul_of_nonneg_left hΨ hA0
    _ = μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) +
          μ * s159p μ q * s159p μ (q + 1) * exp (-(2 * μ)) := by ring
    _ ≤ (s159lamStar + ε / 2) + 1 / (2 * π) * (ε / 2) := by
        gcongr
    _ ≤ s159lamStar + ε := by
        have : 1 / (2 * π) * (ε / 2) ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

end Modal.Random
