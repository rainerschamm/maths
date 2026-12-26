import Maths.Random.S090Sums
import Maths.Random.S092Cycle

/-!
# Lemma 89(b) (book 5.12(b), `lem:capped-clusters`): the factor `e^{-K g(n)}`

Source: the monograph, chapter 5, section "Leaves", Lemma 5.12 (`st:89`). Part (a) is the Lean
`S089` (Maths/Random/S090Sums.lean). Part (b): with
`g(n) = min(c₅, min_{k ∈ ℤ} φ(n q^k/(2K)))`, `φ(x) = x - 1 - ln x`, `c₅ > 0` depending on `q`:
*if at least one index is capped or tied with multiplicity 1, and the numbers `θ_i` of the tied
indices are powers `q^j` with integers `j ≥ 1`, then the bound of (a) holds with the additional
factor `e^{-K g(n)}`.*

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s089b_S087`: Lemma 87 (`S087`) with one distinguished index `i₀` of weight `1/2`: the bound
  carries the extra factor `e^{-K g(n)}`, `g = s092g q (s089bc5 q)`.
* **`S089b`** (Lemma 89(b)): in the setting of `S089` (for a permutation `σ` of a finite index
  type, every finite box `[K - A, N]`, weighted / capped / tied indices, the hypotheses on `h`
  of (a), including `0 ≤ h`), if some index `i₀` is capped or tied with multiplicity `1`, then
  `∑ … ≤ (C₀ L^C)^{|ι|} ∏_i (ρ_i^{-K}, 4^K or ζ_{m_i}^K θ_i^{m_i(K-A)}) · e^{-K g(n)}`
  for all `n ≥ n₀`, with `C₀, C, n₀` depending only on `q, c₀, c₂, s, m_max`, and
  `c₅ = s089bc5 q = min(ω²/(2(s₀+1)), ω/2)/2`, `ω = ln(1/q)`, `s₀ = ⌈ln 2/ω⌉`, which depends
  only on `q`, as in the book.

## Deviations from the book

* **The hypothesis that the `θ_i` are powers of `q` is not needed** (finding: (b) holds for all
  `θ_i ∈ (0, 1/2]`). The proof is not the book's case analysis: as in the Lean `S089`, a capped
  factor is at most `2(k*+1) 2^{k*} e^{-u/2}` and a tied factor of multiplicity `1` at most
  `(2θ)^{K-A} e^{-u/2}`, so the index `i₀` is a weighted index of weight `1/2` times a constant,
  and the exceptional position of a weight-`1/2` index is exactly `n q^k = 2K`
  (`s092_single_sum`, `s092_half_arg`). The book needs `θ = q^j` only in its case 2 with
  `θ < 1/2`, which the pointwise bound avoids.
* As in `S089`, `0 ≤ h` is assumed (see `S089`'s docstring: without it (a) is false).
* The constants `C₀, C` differ from those of `S089` (the weight exponent `s + t` is replaced by
  `s + t + s₀`); the statement is otherwise `S089`'s times `e^{-K g(n)}`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-- `s₀ = ⌈ln 2 / ω⌉`, so that `q^{s₀} ≤ 1/2`. -/
noncomputable def s089bs0 (q : ℝ) : ℕ := ⌈Real.log 2 / Real.log (1 / q)⌉₊

/-- `c₅ = min(ω²/(2(s₀+1)), ω/2)/2`, `ω = ln(1/q)`: depends only on `q`. -/
noncomputable def s089bc5 (q : ℝ) : ℝ :=
  min (Real.log (1 / q) ^ 2 / (2 * ((s089bs0 q : ℝ) + 1))) (Real.log (1 / q) / 2) / 2

lemma s089b_c5_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < s089bc5 q := by
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  unfold s089bc5
  exact half_pos (lt_min (by positivity) (by positivity))

lemma s089b_s0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Real.exp (-Real.log (1 / q) * s089bs0 q) ≤ 1 / 2 := by
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have h1 : Real.log 2 / Real.log (1 / q) ≤ s089bs0 q := Nat.le_ceil _
  have h2 : Real.log 2 ≤ Real.log (1 / q) * s089bs0 q := by
    rw [div_le_iff₀ hω] at h1; linarith
  calc Real.exp (-Real.log (1 / q) * s089bs0 q) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- The constant of `s087_single_sum` for the parameter `s`. -/
noncomputable def s089bC (ω : ℝ) (s : ℕ) (c0 L : ℝ) : ℝ :=
  (((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ) * (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + s) + 2) *
    L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s : ℕ) : ℝ))

lemma s089bC_nonneg {ω : ℝ} (s : ℕ) {c0 L : ℝ} (hL : 0 ≤ L) : 0 ≤ s089bC ω s c0 L := by
  unfold s089bC; positivity

/-- The constant grows with `s`. -/
lemma s089bC_mono {ω : ℝ} (hω : 0 < ω) {s s' : ℕ} (hs : s ≤ s') {c0 L : ℝ} (hc0 : 0 ≤ c0)
    (hL : 1 ≤ L) : s089bC ω s c0 L ≤ s089bC ω s' c0 L := by
  unfold s089bC
  have hE1 : 1 ≤ 2 * Real.exp ω := by have := Real.add_one_le_exp ω; linarith
  set a := ⌈2 + 4 / ω⌉₊
  have h1 : (((a + s : ℕ) : ℝ)) ≤ ((a + s' : ℕ) : ℝ) := by
    exact_mod_cast (by omega : a + s ≤ a + s')
  have h2 : (2 * Real.exp ω) ^ (a + s) ≤ (2 * Real.exp ω) ^ (a + s') :=
    pow_le_pow_right₀ hE1 (by omega)
  have h3 : L ^ (2 * c0 * ((a + s : ℕ) : ℝ)) ≤ L ^ (2 * c0 * ((a + s' : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by nlinarith)
  have h4 : 0 ≤ L ^ (2 * c0 * ((a + s : ℕ) : ℝ)) := by positivity
  have h5 : 0 ≤ (2 * Real.exp ω) ^ (a + s) := by positivity
  have h6 : (((a + s : ℕ) : ℝ)) * (2 * Real.exp ω) ^ (a + s) + 2 ≤
      ((a + s' : ℕ) : ℝ) * (2 * Real.exp ω) ^ (a + s') + 2 := by
    have : (0 : ℝ) ≤ ((a + s : ℕ) : ℝ) := by positivity
    nlinarith
  exact mul_le_mul h6 h3 h4 (by positivity)

/-- **Lemma 87 with one index of weight `1/2` at its exceptional position**: the bound of
`S087` (with the parameter `s + s₀`) times `e^{-K g(n)}`, `g = s092g q (s089bc5 q)`. -/
theorem s089b_S087 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 < c0) (s : ℕ) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : ℕ, (A : ℝ) ≤ c0 * Real.logb (1 / q) (s087L q n) →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (ρ : ι → ℝ) (i0 : ι),
        (∀ i, q ^ s ≤ ρ i ∧ ρ i ≤ 1) → ρ i0 = 1 / 2 → ∀ N : ℕ,
          ∑ k ∈ Fintype.piFinset (fun _ : ι => Icc (s087K q n - A) N),
              (∏ i, ((n : ℝ) ^ (k i) / (k i) ! * Real.exp (-(ρ i * n * q ^ (k i))))) *
                q ^ (∑ i, k i * k (σ i)) ≤
            s089bC (Real.log (1 / q)) (s + s089bs0 q) c0 (s087L q n) ^ Fintype.card ι *
              (∏ i, (1 / ρ i) ^ s087K q n) *
              Real.exp (-(s087K q n * s092g q (s089bc5 q) n)) := by
  set ω := Real.log (1 / q) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hq : q = Real.exp (-ω) := by
    rw [hωdef, one_div, Real.log_inv, neg_neg, Real.exp_log hq0]
  have hqpow : ∀ m : ℕ, q ^ m = Real.exp (-ω * m) := by
    intro m; rw [hq, ← Real.exp_natCast_mul]; ring_nf
  set s0 := s089bs0 q with hs0
  set D := Real.log (2 * Real.exp ω) with hD
  have hD0 : 0 ≤ D := Real.log_nonneg (by have := Real.add_one_le_exp ω; linarith)
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (s087_eventually hq0 hq1 hc0.le (s + s0))
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.1
    (s087_eventually hq0 hq1 (c0 := 2 * c0 + D + 1) (by positivity) s0)
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.1
    ((s087_L_tendsto hq0 hq1).eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max (max n0 n1) (max n2 1), fun n hn A hA ι _ _ σ ρ i0 hρ hρ0 N => ?_⟩
  obtain ⟨hL1, hK1, hKhalf, hKL, hμ1, hμ2, hbig, hKA⟩ :=
    hn0 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
  obtain ⟨-, -, -, -, -, -, hbig1, -⟩ :=
    hn1 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  have hL2 : (2 : ℝ) ≤ s087L q n :=
    hn2 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn1' : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  set K := s087K q n with hK
  set L := s087L q n with hL
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set G := s092g q (s089bc5 q) n with hG
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hlogb : Real.logb (1 / q) L = Real.log L / ω := rfl
  have hAL : ω * A ≤ c0 * Real.log L := by
    rw [hlogb] at hA
    have h1 := mul_le_mul_of_nonneg_left hA hω.le
    have h2 : ω * (c0 * (Real.log L / ω)) = c0 * Real.log L := by field_simp
    linarith
  have hbig' : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * ((s + s0 : ℕ) + 1))) (ω / 2) * K := by push_cast at hbig ⊢; linarith
  have hlogL : (1 : ℝ) / 2 ≤ Real.log L := by
    have := Real.log_le_log (by norm_num) hL2
    have h2 := Real.log_two_gt_d9
    linarith
  have hbig0 : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * ((s0 : ℝ) + 1))) (ω / 2) / 2 * K := by
    have h3 : (D + 1) / 2 ≤ (D + 1) * Real.log L := by nlinarith
    have h4 : 2 * (D + 2 * c0 * Real.log L + 1) ≤
        D + 2 * (2 * c0 + D + 1) * Real.log L + 1 := by nlinarith
    rw [← hD]
    nlinarith
  have hρs : ∀ i, Real.exp (-ω * ((s + s0 : ℕ) : ℝ)) ≤ ρ i := fun i => by
    rw [← hqpow]
    exact (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans (hρ i).1
  have hρpos : ∀ i, 0 < ρ i := fun i => lt_of_lt_of_le (Real.exp_pos _) (hρs i)
  have hK1' : 1 ≤ K := by exact_mod_cast hK1
  -- pointwise, as in `S087`
  have hpt : ∀ k ∈ Fintype.piFinset (fun _ : ι => Icc (K - A) N),
      (∏ i, ((n : ℝ) ^ (k i) / (k i) ! * Real.exp (-(ρ i * n * q ^ (k i))))) *
        q ^ (∑ i, k i * k (σ i)) ≤
      ∏ i, (Real.exp (K * Real.log (1 / ρ i)) * s087g K ω A μ (ρ i) ((k i : ℝ) - K)) := by
    intro k hk
    have hk' : ∀ i ∈ (univ : Finset ι), (K : ℝ) - A ≤ k i := by
      intro i _
      have := (Fintype.mem_piFinset.1 hk i)
      have h1 : K - A ≤ k i := (Finset.mem_Icc.1 this).1
      have hAK : (A : ℝ) + 1 ≤ K := by
        have : (A : ℝ) ≤ c0 * Real.log L / ω := by
          rw [hlogb] at hA; rw [mul_div_assoc]; exact hA
        linarith
      have hAK' : A ≤ K := by
        have : (A : ℝ) ≤ K := by linarith
        exact_mod_cast this
      have h2 : ((K - A : ℕ) : ℝ) = (K : ℝ) - A := by rw [Nat.cast_sub hAK']
      rw [← h2]; exact_mod_cast h1
    have := s087_pointwise univ σ (fun x _ => Finset.mem_univ _) (n := n) (K := K)
      hK1' (ω := ω) (A := A) hω.le (by positivity) hnpos hμ hμ1 ρ
      (fun x _ => hρpos x) k hk'
    convert this using 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hqpow]
    · rw [hqpow]; push_cast; ring_nf
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.prod_univ_sum (fun _ : ι => Icc (K - A) N)
    (fun i k => Real.exp (K * Real.log (1 / ρ i)) * s087g K ω A μ (ρ i) ((k : ℝ) - K))]
  set C := s089bC ω (s + s0) c0 L with hC
  have hC0 : 0 ≤ C := s089bC_nonneg _ (by linarith)
  set eG := Real.exp (-(K * G)) with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  have hfac : ∀ i, ∑ k ∈ Icc (K - A) N,
      Real.exp (K * Real.log (1 / ρ i)) * s087g K ω A μ (ρ i) ((k : ℝ) - K) ≤
      C * (1 / ρ i) ^ K * (if i = i0 then eG else 1) := by
    intro i
    rw [← Finset.mul_sum, Real.exp_natCast_mul, Real.exp_log (by have := hρpos i; positivity)]
    have hpos : 0 ≤ (1 / ρ i) ^ K := by have := hρpos i; positivity
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl]
      have hG0 : 0 ≤ G := s092g_nonneg hq0 (s089b_c5_pos hq0 hq1).le hn1' hK1
      have hGc : G ≤ min (ω ^ 2 / (2 * ((s0 : ℝ) + 1))) (ω / 2) / 2 := s092g_le_c5 _ _ _
      have hGφ : ∀ k : ℕ, K - A ≤ k →
          G ≤ s087phi (ρ i * μ * Real.exp (-ω * ((k : ℝ) - K))) := by
        intro k _
        rw [hρ0, hμ, s092_half_arg hK1', ← hq]
        exact s092g_le_phi hq0 hn1' hK1 k
      have h1 := s092_single_sum s0 hω hK1' hμ1 hμ2 (by rw [hρ0]; exact s089b_s0 hq0 hq1)
        (hρ i).2 hL1 hc0.le hAL hbig0 hG0 hGc hGφ N
      have h2 : s089bC ω s0 c0 L ≤ C := s089bC_mono hω (by omega) hc0.le hL1
      have h3 : (((⌈2 + 4 / ω⌉₊ + s0 : ℕ) : ℝ) * (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + s0) + 2) *
          L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + s0 : ℕ) : ℝ)) = s089bC ω s0 c0 L := rfl
      rw [h3] at h1
      calc (1 / ρ i) ^ K * ∑ k ∈ Icc (K - A) N, s087g K ω A μ (ρ i) ((k : ℝ) - K)
          ≤ (1 / ρ i) ^ K * (s089bC ω s0 c0 L * eG) := mul_le_mul_of_nonneg_left h1 hpos
        _ ≤ (1 / ρ i) ^ K * (C * eG) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 heG0) hpos
        _ = C * (1 / ρ i) ^ K * eG := by ring
    · rw [if_neg hi, mul_one]
      have h1 := s087_single_sum (s + s0) hω hK1' hμ1 hμ2 (hρs i) (hρ i).2 hL1 hc0.le hAL
        hbig' N
      have h3 : (((⌈2 + 4 / ω⌉₊ + (s + s0) : ℕ) : ℝ) *
          (2 * Real.exp ω) ^ (⌈2 + 4 / ω⌉₊ + (s + s0)) + 2) *
          L ^ (2 * c0 * ((⌈2 + 4 / ω⌉₊ + (s + s0) : ℕ) : ℝ)) = C := rfl
      rw [h3] at h1
      calc (1 / ρ i) ^ K * ∑ k ∈ Icc (K - A) N, s087g K ω A μ (ρ i) ((k : ℝ) - K)
          ≤ (1 / ρ i) ^ K * C := mul_le_mul_of_nonneg_left h1 hpos
        _ = C * (1 / ρ i) ^ K := by ring
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => by
    unfold s087g; positivity) fun i _ => hfac i).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i0,
    if_pos (Finset.mem_univ _), Finset.prod_const, Finset.card_univ]

/-- **S89(b) (Lemma 89(b))**, in the setting of `S089`: if some index `i₀` is capped
(`typ i₀ = 1`) or tied with multiplicity `1` (`typ i₀ = 2`, `m i₀ = 1`), the bound of (a) holds
with the additional factor `e^{-K g(n)}`, `g = s092g q c₅`, `c₅ = s089bc5 q > 0` depending only
on `q`. The `θ_i` need not be powers of `q`. -/
theorem S089b {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c0 : ℝ} (hc0 : 0 < c0) (c2 s mmax : ℕ) :
    ∃ C0 C : ℝ, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ A : ℕ, (A : ℝ) ≤ c0 * Real.logb (1 / q) (s087L q n) →
      ∀ ks : ℕ, s087K q n < ks → ks ≤ s087K q n + c2 →
      ∀ h : ℝ → ℝ,
        (∀ u : ℝ, 0 < u → u ≤ n * q ^ (s087K q n - A) → 0 ≤ h u) →
        (∀ u : ℝ, 0 < u → u ≤ n * q ^ (s087K q n - A) → h u ≤ 2 * Real.exp u) →
        (∀ u : ℝ, (ks : ℝ) ≤ u → u ≤ n * q ^ (s087K q n - A) →
          h u ≤ 2 * (ks + 1) * (Real.exp 1 * u / ks) ^ ks) →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (typ : ι → Fin 3)
        (ρ θ : ι → ℝ) (m : ι → ℕ) (i0 : ι),
        (∀ i, typ i = 0 → q ^ s ≤ ρ i ∧ ρ i ≤ 1) →
        (∀ i, typ i = 2 → 0 < θ i ∧ θ i ≤ 1 / 2 ∧ 1 ≤ m i ∧ m i ≤ mmax) →
        (typ i0 = 1 ∨ (typ i0 = 2 ∧ m i0 = 1)) →
        ∀ N : ℕ,
          ∑ k ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (s087K q n - A) N),
              (∏ i, ((n : ℝ) ^ (k i) / ((k i) ! : ℝ) *
                s089phi h (typ i) (ρ i) (θ i) (m i) (s087K q n - A) (n * q ^ (k i)))) *
                q ^ (∑ i, k i * k (σ i)) ≤
            (C0 * s087L q n ^ C) ^ Fintype.card ι *
              (∏ i, (if typ i = 0 then (1 / ρ i) ^ s087K q n
                else if typ i = 1 then (4 : ℝ) ^ s087K q n
                else s089zeta (m i) ^ s087K q n * θ i ^ (m i * (s087K q n - A)))) *
              Real.exp (-(s087K q n * s092g q (s089bc5 q) n)) := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 + mmax)) hq1
  obtain ⟨n1, hn1⟩ := s089b_S087 hq0 hq1 hc0 (s + t)
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.1 (s087_eventually hq0 hq1 hc0.le (s + t))
  set ω := Real.log (1 / q) with hωdef
  set a1 := ⌈2 + 4 / ω⌉₊ + (s + t + s089bs0 q) with ha1
  set Cst0 : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hCst0
  set Dc : ℝ := 2 * ((c2 : ℝ) + 2) * 2 ^ c2 with hDc
  refine ⟨Cst0 * Dc, 2 * c0 * (a1 : ℝ) + 1, max (max n1 n2) 1, ?_⟩
  intro n hn A hA ks hks1 hks2 h hpos h1 h2 ι _ _ σ typ ρ θ m i0 hρ hθ hi0 N
  obtain ⟨hL1, hK1, -, hKL, -, -, -, hKA⟩ :=
    hn2 n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
  set K := s087K q n with hK
  set L := s087L q n with hL
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have hks1' : 1 ≤ ks := by omega
  -- the modified weights and constants
  set ρ' : ι → ℝ := fun i =>
    if typ i = 0 then ρ i else if typ i = 1 then 1 / 2 else 1 / (1 + (m i : ℝ)) with hρ'
  set c : ι → ℝ := fun i =>
    if typ i = 0 then 1 else if typ i = 1 then 2 * ((ks : ℝ) + 1) * 2 ^ ks
      else ((1 + (m i : ℝ)) * θ i / m i) ^ (m i * (K - A)) with hc
  have hqt : q ^ (s + t) ≤ q ^ t := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hρ'b : ∀ i, q ^ (s + t) ≤ ρ' i ∧ ρ' i ≤ 1 := by
    intro i
    simp only [hρ']
    by_cases h0 : typ i = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨le_trans (pow_le_pow_of_le_one hq0.le hq1.le (by omega)) (hρ i h0).1, (hρ i h0).2⟩
    by_cases h1' : typ i = 1
    · simp only [h1', show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      refine ⟨le_trans hqt (le_trans ht.le ?_), by norm_num⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ mmax := Nat.cast_nonneg _
      linarith
    · have h2' : typ i = 2 := by
        revert h0 h1'; generalize typ i = t; fin_cases t <;> simp
      simp only [h0, h1', ↓reduceIte]
      obtain ⟨-, -, -, hmm⟩ := hθ i h2'
      refine ⟨le_trans hqt (le_trans ht.le ?_), ?_⟩
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m i : ℝ) ≤ mmax := by exact_mod_cast hmm
        linarith
      · rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
        linarith
  have hρ'i0 : ρ' i0 = 1 / 2 := by
    simp only [hρ']
    rcases hi0 with h | ⟨h, hm⟩
    · simp [h]
    · simp [h, hm]; norm_num
  have hc0' : ∀ i, 0 ≤ c i := by
    intro i; simp only [hc]
    split_ifs with h0 h1'
    · norm_num
    · positivity
    · have h2' : typ i = 2 := by
        revert h0 h1'; generalize typ i = t; fin_cases t <;> simp
      have := (hθ i h2').1
      positivity
  have hS := hn1 n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)) A hA σ ρ' i0
    hρ'b hρ'i0 N
  -- pointwise
  have hφ : ∀ i, ∀ k : ℕ, K - A ≤ k →
      0 ≤ s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ k) ∧
      s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ k) ≤
        c i * Real.exp (-(ρ' i * (n * q ^ k))) := by
    intro i k hk
    have hu : 0 < (n : ℝ) * q ^ k := by positivity
    have huU : (n : ℝ) * q ^ k ≤ n * q ^ (K - A) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hk) hnpos.le
    exact s090_phi_point hu huU hks1' hpos h1 h2 fun h2' =>
      ⟨(hθ i h2').1, (hθ i h2').2.1, (hθ i h2').2.2.1⟩
  have hpt : ∀ k ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (K - A) N),
      (∏ i, ((n : ℝ) ^ (k i) / ((k i) ! : ℝ) *
        s089phi h (typ i) (ρ i) (θ i) (m i) (K - A) (n * q ^ (k i)))) *
        q ^ (∑ i, k i * k (σ i)) ≤
      (∏ i, c i) * ((∏ i, ((n : ℝ) ^ (k i) / (k i) ! *
        Real.exp (-(ρ' i * n * q ^ (k i))))) * q ^ (∑ i, k i * k (σ i))) := by
    intro k hk
    have hki : ∀ i, K - A ≤ k i := fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)).1
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
      (by positivity)
    · exact mul_nonneg (by positivity) (hφ i (k i) (hki i)).1
    · have := mul_le_mul_of_nonneg_left (hφ i (k i) (hki i)).2
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (k i) / ((k i) ! : ℝ))
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc (ρ' i)]; ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hcp : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => hc0' i
  refine (mul_le_mul_of_nonneg_left hS hcp).trans ?_
  set eG := Real.exp (-(K * s092g q (s089bc5 q) n)) with heG
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  set Cst : ℝ := Cst0 * L ^ (2 * c0 * (a1 : ℝ)) with hCst
  have hCeq : s089bC (Real.log (1 / q)) (s + t + s089bs0 q) c0 L = Cst := by
    rw [hCst, hCst0, s089bC]
  rw [hCeq]
  have hCst0' : 0 ≤ Cst := by positivity
  have hLpos : 0 < L := by linarith
  have hC : Cst0 * Dc * L ^ (2 * c0 * (a1 : ℝ) + 1) = Cst * (Dc * L) := by
    rw [Real.rpow_add_one hLpos.ne', hCst]; ring
  rw [hC]
  have key : ∀ (a : ℝ) (f : ι → ℝ), ∏ i, (a * f i) = a ^ Fintype.card ι * ∏ i, f i :=
    fun a f => by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hρ'0 : ∀ i, 0 ≤ ρ' i := fun i => le_trans (by positivity) (hρ'b i).1
  clear_value c ρ' Cst Dc
  have eL : (∏ i, c i) * (Cst ^ Fintype.card ι * (∏ i, (1 / ρ' i) ^ K) * eG) =
      (∏ i, (Cst * (c i * (1 / ρ' i) ^ K))) * eG := by
    rw [key, Finset.prod_mul_distrib]; ring
  have eR : (Cst * (Dc * L)) ^ Fintype.card ι *
      (∏ i, (if typ i = 0 then (1 / ρ i) ^ K else if typ i = 1 then (4 : ℝ) ^ K
        else s089zeta (m i) ^ K * θ i ^ (m i * (K - A)))) * eG =
      (∏ i, (Cst * (Dc * L * (if typ i = 0 then (1 / ρ i) ^ K else if typ i = 1 then (4 : ℝ) ^ K
        else s089zeta (m i) ^ K * θ i ^ (m i * (K - A)))))) * eG := by
    rw [key, key, mul_pow]; ring
  rw [eL, eR]
  refine mul_le_mul_of_nonneg_right ?_ heG0
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg hCst0' (mul_nonneg (hc0' i) ?_))
    fun i _ => mul_le_mul_of_nonneg_left ?_ hCst0'
  · have := hρ'0 i
    positivity
  · rw [hc, hρ', hDc]
    exact s090_index_bound (typ i) hL1 hKL hks2
      (fun h0 => lt_of_lt_of_le (by positivity) (hρ i h0).1)
      (fun h2' => ⟨(hθ i h2').1, (hθ i h2').2.2.1⟩)

end Modal.Random
