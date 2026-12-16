import Maths.Random.S088Cycle

/-!
# S92: one index of Lemma 87 at its exceptional position (the analogue of Lemma 89(b))

Pure analysis. With `q = e^{-ω}`, `K = s087K q n`, `μ = n q^K / K` and a weight `ρ`, the term of
one index of Lemma 87 is `ρ^{-K} g(a)` with `g(a) = e^{-K φ(ρ μ q^a) + (ln μ + 2ωA)|a|}`
(`s087g`). If `G ≤ φ(ρ μ q^a)` for every `a ≥ -A`, the sum over `a` carries the factor
`e^{-K G}` in addition to the constant of `s087_single_sum` (`s092_single_sum`).

For `ρ = 1/2`, `ρ μ q^a = n q^{K+a}/(2K)`, so `G` may be `g(n) = min(c₅, inf_{k ∈ ℤ}
φ(n q^k/(2K)))` (`s092g`, `s092g_le_phi`): this is the factor `e^{-K g(n)}` of the monograph's
`lem:capped-clusters`(b), here for the weighted index of weight `1/2` by which the formalisation
of Theorem 90 replaces a capped or a tied leaf (`Maths/Statements/S090.lean`). The book's
remark after Theorem 92 ("Lemma 89(b) has an analogue for weights, with the exceptional position
at `1/ρ`") is this lemma.
-/

namespace Modal.Random

open Real Finset Filter Topology
open scoped Nat

/-- `g(n) = min(c₅, inf_{k ∈ ℤ} φ(n q^k / (2K)))`, `K = ⌊L - log_{1/q} L⌋`. -/
noncomputable def s092g (q c5 : ℝ) (n : ℕ) : ℝ :=
  min c5 (⨅ k : ℤ, s087phi ((n : ℝ) * q ^ k / (2 * s087K q n)))

lemma s092g_le_c5 (q c5 : ℝ) (n : ℕ) : s092g q c5 n ≤ c5 := min_le_left _ _

/-- The infimum is bounded below by `0` when `n, K ≥ 1`. -/
lemma s092_bdd {q : ℝ} (hq0 : 0 < q) {n : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ s087K q n) :
    BddBelow (Set.range fun k : ℤ => s087phi ((n : ℝ) * q ^ k / (2 * s087K q n))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < s087K q n := by exact_mod_cast hK
  exact s087phi_nonneg (by positivity)

lemma s092g_nonneg {q c5 : ℝ} (hq0 : 0 < q) (hc5 : 0 ≤ c5) {n : ℕ} (hn : 1 ≤ n)
    (hK : 1 ≤ s087K q n) : 0 ≤ s092g q c5 n := by
  refine le_min hc5 (le_ciInf fun k => ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < s087K q n := by exact_mod_cast hK
  exact s087phi_nonneg (by positivity)

/-- `g(n) ≤ φ(n q^k/(2K))` for every integer `k`. -/
lemma s092g_le_phi {q c5 : ℝ} (hq0 : 0 < q) {n : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ s087K q n) (k : ℤ) :
    s092g q c5 n ≤ s087phi ((n : ℝ) * q ^ k / (2 * s087K q n)) :=
  (min_le_right _ _).trans (ciInf_le (s092_bdd hq0 hn hK) k)

/-- For `ρ = 1/2`: `ρ μ q^{k - K} = n q^k / (2K)` with `μ = n q^K / K`. -/
lemma s092_half_arg {ω : ℝ} {n K k : ℕ} (hK : 1 ≤ K) :
    1 / 2 * ((n : ℝ) * Real.exp (-ω * K) / K) * Real.exp (-ω * ((k : ℝ) - K)) =
      (n : ℝ) * Real.exp (-ω) ^ ((k : ℕ) : ℤ) / (2 * K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [zpow_natCast, ← Real.exp_natCast_mul]
  have : Real.exp (-ω * K) * Real.exp (-ω * ((k : ℝ) - K)) = Real.exp (k * -ω) := by
    rw [← Real.exp_add]; ring_nf
  calc 1 / 2 * ((n : ℝ) * Real.exp (-ω * K) / K) * Real.exp (-ω * ((k : ℝ) - K))
      = (n : ℝ) * (Real.exp (-ω * K) * Real.exp (-ω * ((k : ℝ) - K))) / (2 * K) := by
        field_simp
    _ = _ := by rw [this]

/-- The bound of one term with the factor `e^{-KG}` taken out. -/
lemma s092_g_split {K ω A μ ρ a E G : ℝ} (hμ0 : 0 < μ) (hμE : μ ≤ E) :
    s087g K ω A μ ρ a ≤ Real.exp (-(K * G)) *
      Real.exp (-K * (s087phi (ρ * μ * Real.exp (-ω * a)) - G) +
        (Real.log E + 2 * ω * A) * |a|) := by
  refine (s087_g_le hμ0 hμE).trans (le_of_eq ?_)
  rw [← Real.exp_add]; ring_nf

/-- **The sum over one index with the factor `e^{-KG}`**: as `s087_single_sum`, if moreover
`0 ≤ G ≤ c/2` (`c = min(ω²/(2(s+1)), ω/2)`), `G ≤ φ(ρ μ e^{-ω(k-K)})` for every `k ≥ K - A`, and
`ln(2e^ω) + 2ωA + 1 ≤ (c/2) K`, then the sum is at most the constant of `s087_single_sum`
times `e^{-KG}`. -/
lemma s092_single_sum {K A : ℕ} {ω μ ρ c0 L G : ℝ} (s : ℕ) (hω : 0 < ω) (hK : 1 ≤ K)
    (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2 * Real.exp ω) (hρ0 : Real.exp (-ω * s) ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : ω * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * (s + 1))) (ω / 2) / 2 * K)
    (hG0 : 0 ≤ G) (hGc : G ≤ min (ω ^ 2 / (2 * (s + 1))) (ω / 2) / 2)
    (hGφ : ∀ k : ℕ, K - A ≤ k → G ≤ s087phi (ρ * μ * Real.exp (-ω * ((k : ℝ) - K))))
    (N : ℕ) :
    ∑ k ∈ Icc (K - A) N, s087g K ω A μ ρ ((k : ℝ) - K) ≤
      (((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + s) + 2) *
        L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ)) * Real.exp (-(K * G)) := by
  have hE1 : 1 ≤ 2 * Real.exp ω := by have := Real.add_one_le_exp ω; linarith
  have ha0ge : 2 + 4 / ω ≤ ((⌈2 + 4 / ω⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hμ0 : 0 < μ := by linarith
  have hρpos : 0 < ρ := lt_of_lt_of_le (Real.exp_pos _) hρ0
  have hLpow : 1 ≤ L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ)) :=
    Real.one_le_rpow hL (by positivity)
  set c := min (ω ^ 2 / (2 * (s + 1))) (ω / 2) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  have hKr : (0 : ℝ) ≤ K := by positivity
  have hB0 : 0 ≤ Real.log (2 * Real.exp ω) + 2 * ω * A := by
    have := Real.log_nonneg hE1; positivity
  generalize ⌈2 + 4 / ω⌉₊ = a0 at ha0ge hLpow ⊢
  set eG := Real.exp (-(K * G)) with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  have hterm : ∀ k ∈ Icc (K - A) N, s087g K ω A μ ρ ((k : ℝ) - K) ≤
      eG * ((if (-(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0) then
        (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) else 0) +
        (if k = K then 0 else Real.exp (-|(k : ℝ) - K|))) := by
    intro k hk
    have hkA : K - A ≤ k := (Finset.mem_Icc.1 hk).1
    have hGk := hGφ k hkA
    set a : ℝ := (k : ℝ) - K with ha
    set φx := s087phi (ρ * μ * Real.exp (-ω * a)) with hφx
    have hsplit := s092_g_split (K := (K : ℝ)) (ω := ω) (A := (A : ℝ)) (ρ := ρ) (a := a) (G := G)
      hμ0 hμ2
    rw [← hφx] at hsplit
    refine hsplit.trans (mul_le_mul_of_nonneg_left ?_ heG0)
    set B := Real.log (2 * Real.exp ω) + 2 * ω * A with hB
    by_cases hmid : -(s : ℝ) ≤ a ∧ a < a0
    · rw [if_pos hmid]
      have hlast : 0 ≤ (if k = K then 0 else Real.exp (-|a|)) := by
        split_ifs <;> positivity
      have habs : |a| ≤ ((a0 + s : ℕ) : ℝ) := by
        rw [abs_le]; push_cast; constructor <;> linarith [hmid.1, hmid.2]
      have h1 : Real.exp (-K * (φx - G) + B * |a|) ≤ Real.exp (B * ((a0 + s : ℕ) : ℝ)) := by
        rw [Real.exp_le_exp]
        have : 0 ≤ (K : ℝ) * (φx - G) := mul_nonneg hKr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left habs hB0]
      have h2 : Real.exp (B * ((a0 + s : ℕ) : ℝ)) =
          (2 * Real.exp ω) ^ (a0 + s) * Real.exp (2 * ω * A * ((a0 + s : ℕ) : ℝ)) := by
        rw [hB, add_mul, Real.exp_add, mul_comm (Real.log _), Real.exp_natCast_mul,
          Real.exp_log (by positivity)]
      have h3 : Real.exp (2 * ω * A * ((a0 + s : ℕ) : ℝ)) ≤
          L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        refine Real.exp_le_exp.2 ?_
        have : (0 : ℝ) ≤ ((a0 + s : ℕ) : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hAL this]
      have h4 : Real.exp (-K * (φx - G) + B * |a|) ≤
          (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) := by
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      linarith
    · rw [if_neg hmid]
      have hne : k ≠ K := by
        intro h; apply hmid; rw [ha, h]; constructor
        · simp
        · have : (0 : ℝ) < a0 := by linarith [show (0 : ℝ) < 4 / ω by positivity]
          simpa using this
      rw [if_neg hne, zero_add]
      -- far: `c |a| ≤ φ`, `|a| ≥ 1`, so `(c/2)|a| ≤ φ - G`
      have hfar : c * |a| ≤ φx ∧ 1 ≤ |a| := by
        rcases not_and_or.1 hmid with hlow | hhigh
        · push Not at hlow
          have hlow' : a + s + 1 ≤ 0 := by
            have : (k + s : ℝ) < K := by linarith
            have : k + s < K := by exact_mod_cast this
            have : (k : ℝ) + s + 1 ≤ K := by exact_mod_cast (show k + s + 1 ≤ K by omega)
            linarith
          refine ⟨s087_phi_low s hω hρ0 hμ1 hlow' (min_le_left _ _), ?_⟩
          have : (0 : ℝ) ≤ s := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        · push Not at hhigh
          refine ⟨s087_phi_high hω hρpos hρ1 hμ0 hμ2 (ha0ge.trans hhigh) (min_le_right _ _), ?_⟩
          have : (2 : ℝ) ≤ a0 := by linarith [show (0 : ℝ) < 4 / ω by positivity]
          rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨hφa, ha1⟩ := hfar
      have hφG : c / 2 * |a| ≤ φx - G := by nlinarith
      rw [Real.exp_le_exp]
      have h1 : (B + 1) * |a| ≤ c / 2 * K * |a| :=
        mul_le_mul_of_nonneg_right hKbig (abs_nonneg a)
      have h2 : c / 2 * K * |a| ≤ K * (φx - G) := by
        rw [mul_comm (c / 2), mul_assoc]; exact mul_le_mul_of_nonneg_left hφG hKr
      nlinarith
  have hcard : ((Icc (K - A) N).filter
      (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0)).card ≤ a0 + s := by
    have hsub : (Icc (K - A) N).filter
        (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0) ⊆ Ico (K - s) (K + a0) := by
      intro k hk
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
      have h1' : K ≤ k + s := by
        have : (K : ℝ) ≤ k + s := by linarith
        exact_mod_cast this
      have h2' : k < K + a0 := by
        have : (k : ℝ) < K + a0 := by linarith
        exact_mod_cast this
      simp only [Finset.mem_Ico]; omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have h2 := s087_two_sided K (K - A) N
  have hc' : (((Icc (K - A) N).filter
      (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0)).card : ℝ) ≤ ((a0 + s : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hP0 : 0 ≤ (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ)) := by positivity
  have := mul_le_mul_of_nonneg_right hc' hP0
  set P := (2 * Real.exp ω) ^ (a0 + s) * L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ))
  set Lp := L ^ (2 * c0 * ((a0 + s : ℕ) : ℝ))
  have hfin : ((a0 + s : ℕ) : ℝ) * P + 2 ≤
      (((a0 + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (a0 + s) + 2) * Lp := by
    simp only [P, Lp]; nlinarith
  have hin : (((Icc (K - A) N).filter
      (fun k : ℕ => -(s : ℝ) ≤ (k : ℝ) - K ∧ (k : ℝ) - K < a0)).card : ℝ) * P +
      ∑ k ∈ Icc (K - A) N, (if k = K then 0 else Real.exp (-|(k : ℝ) - K|)) ≤
      (((a0 + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (a0 + s) + 2) * Lp := by linarith
  calc _ ≤ _ := hsum
    _ ≤ eG * ((((a0 + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (a0 + s) + 2) * Lp) :=
        mul_le_mul_of_nonneg_left hin heG0
    _ = _ := by ring

end Modal.Random
