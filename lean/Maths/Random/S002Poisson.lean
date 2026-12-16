import Maths.Random.KernelSum
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# S2 (monograph Lemma 4.1, `lem:poisson-sum`): a sum of Poisson probabilities

Monograph, chapter 4, section on kernels. Write `π(k; u) = u^k e^{-u} / k!` (`poissonWeight`),
`U_k = n q^k`, `L = log_{1/q} n = log n / log (1/q)`, `φ(r) = r - 1 - ln r` (`s002phi`) and
`δ = min(φ(q), φ(1/q))` (`s002delta`).

**Lemma 2.** For `0 < q < 1` and `n > 1`, `δ > 0` and

  `∑_{k > L/2} π(k; U_k) ≤ 2 / √(π L) + e^{-δ L / 2} / (1 - e^{-δ})`.

## Statements

* `s002_delta_pos`: `δ > 0`.
* `s002_poisson_le` (the book's (1), `eq:poisson-stirling`): for `k ≥ 1` and `U > 0`,
  `π(k; U) ≤ e^{-k φ(U/k)} / √(2πk)` (Stirling's lower bound for `k!`).
* `s002_phi_nonneg`, `s002_phi_antitoneOn` (on `(0, 1]`), `s002_phi_monotoneOn` (on `[1, ∞)`).
* **S2** (`S002`): the bound for every finite set `s` of integers `k > L/2`; `S002_tsum`: the
  same for the infinite sum (it converges).

`n` may be any real number `> 1`, as in the book (for `n ≤ 1`, `L ≤ 0` and the bound is not
meant).

## Proof

The book's: `r_k = U_k / k` drops by more than the factor `q` from `k` to `k + 1`, so at most two
`k` have `r_k ∈ (q, 1/q)` (`s002_card_exceptional`); for them `π ≤ 1/√(2πk) ≤ 1/√(πL)`; for the
others `φ(r_k) ≥ δ`, so `π ≤ e^{-δk}`, and the geometric series gives the second term.

Everything in the statement is verified, with the book's constants.
-/

namespace Modal.Random

open Finset Real
open scoped Nat

/-- `φ(r) = r - 1 - ln r`. -/
noncomputable def s002phi (r : ℝ) : ℝ := r - 1 - Real.log r

/-- `δ = min(φ(q), φ(1/q))`. -/
noncomputable def s002delta (q : ℝ) : ℝ := min (s002phi q) (s002phi (1 / q))

/-- `L = log_{1/q} n`. -/
noncomputable def s002L (q n : ℝ) : ℝ := Real.log n / Real.log (1 / q)

lemma s002_phi_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ s002phi r := by
  unfold s002phi; linarith [Real.log_le_sub_one_of_pos hr]

lemma s002_phi_pos {r : ℝ} (hr : 0 < r) (h1 : r ≠ 1) : 0 < s002phi r := by
  unfold s002phi; linarith [Real.log_lt_sub_one_of_pos hr h1]

/-- `φ` is decreasing on `(0, 1]`. -/
lemma s002_phi_anti {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    s002phi s ≤ s002phi r := by
  have hs : 0 < s := hr.trans_le hrs
  have h := Real.log_le_sub_one_of_pos (div_pos hr hs)
  rw [Real.log_div hr.ne' hs.ne'] at h
  have h2 : r / s - 1 ≤ r - s := by
    rw [div_sub_one hs.ne', div_le_iff₀ hs]
    nlinarith [mul_nonneg (sub_nonneg.2 hrs) (sub_nonneg.2 hs1)]
  unfold s002phi; linarith

/-- `φ` is increasing on `[1, ∞)`. -/
lemma s002_phi_mono {r s : ℝ} (hs1 : 1 ≤ s) (hsr : s ≤ r) : s002phi s ≤ s002phi r := by
  have hs : 0 < s := by linarith
  have hr : 0 < r := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hr hs)
  rw [Real.log_div hr.ne' hs.ne'] at h
  have h2 : r / s - 1 ≤ r - s := by
    rw [div_sub_one hs.ne', div_le_iff₀ hs]
    nlinarith [mul_nonneg (sub_nonneg.2 hsr) (sub_nonneg.2 hs1)]
  unfold s002phi; linarith

lemma s002_phi_antitoneOn : AntitoneOn s002phi (Set.Ioc 0 1) :=
  fun _ ha _ hb hab => s002_phi_anti ha.1 hab hb.2

lemma s002_phi_monotoneOn : MonotoneOn s002phi (Set.Ici 1) :=
  fun _ ha _ _ hab => s002_phi_mono ha hab

/-- `δ > 0`. -/
lemma s002_delta_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < s002delta q := by
  unfold s002delta
  refine lt_min (s002_phi_pos hq0 hq1.ne) (s002_phi_pos (by positivity) ?_)
  rw [ne_eq, div_eq_one_iff_eq hq0.ne']
  exact fun h => hq1.ne' h

/-- `φ(r) ≥ δ` unless `q < r < 1/q`. -/
lemma s002_phi_ge_delta {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (h : r ≤ q ∨ 1 / q ≤ r) : s002delta q ≤ s002phi r := by
  unfold s002delta
  rcases h with h | h
  · exact (min_le_left _ _).trans (s002_phi_anti hr h hq1.le)
  · refine (min_le_right _ _).trans (s002_phi_mono ?_ h)
    rw [le_div_iff₀ hq0]; linarith

/-- The book's (1): `π(k; U) ≤ e^{-k φ(U/k)} / √(2πk)` for `k ≥ 1`, `U > 0` (Stirling). -/
lemma s002_poisson_le {k : ℕ} (hk : 1 ≤ k) {U : ℝ} (hU : 0 < U) :
    poissonWeight k U ≤ Real.exp (-(k * s002phi (U / k))) / √(2 * π * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  set X : ℝ := ((k : ℝ) / Real.exp 1) ^ k with hX
  have hX0 : 0 < X := by positivity
  -- `U^k e^{-U} = (k/e)^k e^{-k φ(U/k)}`
  have hid : U ^ k * Real.exp (-U) = X * Real.exp (-(k * s002phi (U / k))) := by
    have hUk : 0 < U / k := div_pos hU hk0
    have h1 : Real.exp (-(k * s002phi (U / k))) =
        Real.exp (-U) * Real.exp k * Real.exp (Real.log (U / k)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold s002phi
      field_simp
      ring
    rw [h1, Real.exp_log hUk, hX, div_pow, div_pow, ← Real.exp_natCast_mul]
    have : Real.exp ((k : ℝ) * 1) = Real.exp k := by rw [mul_one]
    rw [this]
    field_simp
  have hs := Stirling.sqrt_pi_le_stirlingSeq (show k ≠ 0 by omega)
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at hs
  have hsq : √(2 * π * k) = √π * √(2 * k : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hpos : 0 < √(2 * π * k) := Real.sqrt_pos.2 (by positivity)
  unfold poissonWeight
  rw [hid, div_le_div_iff₀ hf hpos]
  have he : 0 < Real.exp (-(k * s002phi (U / k))) := Real.exp_pos _
  calc X * Real.exp (-(k * s002phi (U / k))) * √(2 * π * k)
      = Real.exp (-(k * s002phi (U / k))) * (√π * (√(2 * k : ℝ) * X)) := by rw [hsq]; ring
    _ ≤ Real.exp (-(k * s002phi (U / k))) * k ! := by gcongr

/-- The ratios `r_k = n q^k / k`: `r_{k'} ≤ q^{k'-k} r_k` for `1 ≤ k ≤ k'`. -/
lemma s002_ratio_le {q n : ℝ} (hq0 : 0 < q) (hn : 0 < n) {k k' : ℕ} (hk : 1 ≤ k)
    (hkk : k ≤ k') : n * q ^ k' / k' ≤ q ^ (k' - k) * (n * q ^ k / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have : n * q ^ k' = q ^ (k' - k) * (n * q ^ k) := by
    rw [← mul_assoc, mul_comm _ n, mul_assoc, ← pow_add, Nat.sub_add_cancel hkk]
  rw [this, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hk0 hkk'

/-- At most two `k ≥ 1` have `q < r_k < 1/q`. -/
lemma s002_card_exceptional {q n : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 0 < n) (s : Finset ℕ)
    (hs1 : ∀ k ∈ s, 1 ≤ k) :
    (s.filter fun k : ℕ => q < n * q ^ k / (k : ℝ) ∧ n * q ^ k / k < 1 / q).card ≤ 2 := by
  set E := s.filter fun k : ℕ => q < n * q ^ k / (k : ℝ) ∧ n * q ^ k / k < 1 / q
  rcases E.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  set m := E.min' h
  have hsub : E ⊆ Icc m (m + 1) := by
    intro k hk
    have hmk : m ≤ k := E.min'_le k hk
    rw [mem_Icc]
    refine ⟨hmk, ?_⟩
    by_contra hlt
    push Not at hlt
    have hmE := E.min'_mem h
    rw [mem_filter] at hk hmE
    have hm1 := hs1 m hmE.1
    have h1 := s002_ratio_le hq0 hn hm1 hmk
    have h2 : q ^ (k - m) ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hr0 : 0 < n * q ^ m / m := by
      have : (0 : ℝ) < m := by exact_mod_cast hm1
      positivity
    have h3 : q ^ (k - m) * (n * q ^ m / m) ≤ q ^ 2 * (1 / q) :=
      mul_le_mul h2 hmE.2.2.le hr0.le (by positivity)
    have h4 : q ^ 2 * (1 / q) = q := by field_simp
    linarith [hk.2.1]
  calc E.card ≤ (Icc m (m + 1)).card := card_le_card hsub
    _ = 2 := by rw [Nat.card_Icc]; omega

/-- A geometric tail: `∑_{k ∈ s} e^{-δk} ≤ e^{-δ L/2} / (1 - e^{-δ})` if every `k ∈ s` is
`> L/2`. -/
lemma s002_geom_le {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (s : Finset ℕ) (hs : ∀ k ∈ s, L / 2 < k) :
    ∑ k ∈ s, Real.exp (-(δ * k)) ≤ Real.exp (-(δ * L / 2)) / (1 - Real.exp (-δ)) := by
  set x := Real.exp (-δ) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by
    simpa [hx] using Real.exp_lt_exp.2 (show -δ < 0 by linarith)
  set k0 := ⌊L / 2⌋₊ + 1
  have hk0 : L / 2 < k0 := by simpa [k0] using Nat.lt_floor_add_one (L / 2)
  set M := s.sup id + 1
  have hsub : s ⊆ Ico k0 M := by
    intro k hk
    rw [mem_Ico]
    constructor
    · have := hs k hk
      have : ⌊L / 2⌋₊ < k := Nat.floor_lt (by positivity) |>.2 this
      omega
    · have : k ≤ s.sup id := le_sup (f := id) hk
      omega
  have hterm : ∀ k : ℕ, Real.exp (-(δ * k)) = x ^ k := by
    intro k; rw [hx, ← Real.exp_natCast_mul]; ring_nf
  calc ∑ k ∈ s, Real.exp (-(δ * k)) = ∑ k ∈ s, x ^ k := sum_congr rfl fun k _ => hterm k
    _ ≤ ∑ k ∈ Ico k0 M, x ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx0 _
    _ ≤ x ^ k0 / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 hx1
    _ ≤ Real.exp (-(δ * L / 2)) / (1 - Real.exp (-δ)) := by
        rw [← hterm k0]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact Real.exp_le_exp.2 (by nlinarith)

/-- **S2** (monograph Lemma 4.1): for every finite set `s` of integers `k > L/2`,
`∑_{k ∈ s} π(k; n q^k) ≤ 2/√(πL) + e^{-δL/2}/(1 - e^{-δ})`. -/
theorem S002 {q n : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 < n) (s : Finset ℕ)
    (hs : ∀ k ∈ s, s002L q n / 2 < k) :
    ∑ k ∈ s, poissonWeight k (n * q ^ k) ≤
      2 / √(π * s002L q n) +
        Real.exp (-(s002delta q * s002L q n / 2)) / (1 - Real.exp (-s002delta q)) := by
  set L := s002L q n with hL
  set δ := s002delta q
  have hδ : 0 < δ := s002_delta_pos hq0 hq1
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by
    rw [hL, s002L]
    exact div_pos (Real.log_pos hn) (Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith))
  have hs1 : ∀ k ∈ s, 1 ≤ k := by
    intro k hk
    have := hs k hk
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  set E := s.filter fun k : ℕ => q < n * q ^ k / (k : ℝ) ∧ n * q ^ k / k < 1 / q
  rw [← sum_filter_add_sum_filter_not s
    fun k : ℕ => q < n * q ^ k / (k : ℝ) ∧ n * q ^ k / k < 1 / q]
  gcongr
  · -- the exceptional `k`
    have hcard := s002_card_exceptional hq0 hq1 hn0 s hs1
    have hb : ∀ k ∈ E, poissonWeight k (n * q ^ k) ≤ 1 / √(π * L) := by
      intro k hk
      have hks := (mem_filter.1 hk).1
      have hk1 := hs1 k hks
      have hkL := hs k hks
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      refine (s002_poisson_le hk1 (by positivity)).trans ?_
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
      have he : Real.exp (-(k * s002phi (n * q ^ k / k))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := s002_phi_nonneg (show 0 < n * q ^ k / k by positivity)
        nlinarith
      exact mul_le_mul he (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
        (Real.sqrt_nonneg _) zero_le_one
    calc ∑ k ∈ E, poissonWeight k (n * q ^ k) ≤ ∑ _k ∈ E, 1 / √(π * L) := sum_le_sum hb
      _ = E.card * (1 / √(π * L)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1 / √(π * L)) := by gcongr; exact_mod_cast hcard
      _ = 2 / √(π * L) := by ring
  · -- the others
    have hb : ∀ k ∈ s.filter (fun k : ℕ => ¬ (q < n * q ^ k / (k : ℝ) ∧ n * q ^ k / k < 1 / q)),
        poissonWeight k (n * q ^ k) ≤ Real.exp (-(δ * k)) := by
      intro k hk
      rw [mem_filter] at hk
      have hk1 := hs1 k hk.1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hr : 0 < n * q ^ k / k := by positivity
      have hφ : δ ≤ s002phi (n * q ^ k / k) := by
        refine s002_phi_ge_delta hq0 hq1 hr ?_
        by_contra hc
        push Not at hc
        exact hk.2 ⟨by linarith [hc.1], hc.2⟩
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hsq : 1 ≤ √(2 * π * k) := by
        rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi]
      refine (s002_poisson_le hk1 (by positivity)).trans ?_
      calc Real.exp (-(k * s002phi (n * q ^ k / k))) / √(2 * π * k)
          ≤ Real.exp (-(k * s002phi (n * q ^ k / k))) :=
            div_le_self (Real.exp_pos _).le hsq
        _ ≤ Real.exp (-(δ * k)) := Real.exp_le_exp.2 (by nlinarith)
    refine (sum_le_sum hb).trans ?_
    exact s002_geom_le hδ hL0.le _ fun k hk => hs k (mem_filter.1 hk).1

/-- **S2** for the infinite sum: `∑_{k > L/2} π(k; n q^k)` converges and has the same bound. -/
theorem S002_tsum {q n : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hn : 1 < n) :
    Summable (fun k : ℕ => if s002L q n / 2 < k then poissonWeight k (n * q ^ k) else 0) ∧
    ∑' k : ℕ, (if s002L q n / 2 < k then poissonWeight k (n * q ^ k) else 0) ≤
      2 / √(π * s002L q n) +
        Real.exp (-(s002delta q * s002L q n / 2)) / (1 - Real.exp (-s002delta q)) := by
  have hn0 : 0 < n := by linarith
  set g := fun k : ℕ => if s002L q n / 2 < k then poissonWeight k (n * q ^ k) else 0
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs
    · exact poissonWeight_nonneg k (by positivity)
    · exact le_rfl
  have hfin : ∀ t : Finset ℕ, ∑ k ∈ t, g k ≤ 2 / √(π * s002L q n) +
      Real.exp (-(s002delta q * s002L q n / 2)) / (1 - Real.exp (-s002delta q)) := by
    intro t
    rw [show ∑ k ∈ t, g k = ∑ k ∈ t.filter (fun k : ℕ => s002L q n / 2 < (k : ℝ)),
        poissonWeight k (n * q ^ k) by rw [sum_filter]]
    exact S002 hq0 hq1 hn _ fun k hk => (mem_filter.1 hk).2
  have hs : Summable g := summable_of_sum_le hg0 hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

end Modal.Random
