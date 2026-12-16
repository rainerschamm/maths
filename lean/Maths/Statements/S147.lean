import Maths.Random.S147Det
import Maths.Statements.S073

/-!
# S147 (monograph chapter 8, `thm:cut-off-reached-by-anchor`): a cut-off cluster reached by the
anchor; upper limit `1`, oscillating

Source: `thesis/statements/147-cut-off-cluster-reached-by-the-anchor.md` and the monograph,
chapter 8, section `sec:cutoff-oscillation`, Theorem `thm:cut-off-reached-by-anchor`. At
`p = 1/2`; `π_n = Pr(𝒢_n ↠ ℱ)` is `s071pi (1/2) RF n`.

## Statement (book)

`ℱ` has a central point `x` and exactly the non-central points `y, a, s, c, b`; the absent
arrows among them are `a → y`, `c → s`, `c → y`, `s → s`, `s → b`, `y → s` and any of `b → y`,
`s → y`, the loop at `y`; all other arrows are present (`S147Hyp`). Let `K ≥ 3` and `(n_j)`
increasing with `|n_j 2^{-k} - 2L - K√L| ≤ 1` for some integer `k` (`L = log₂ n_j`). Then
`liminf_j π_{n_j} ≥ (1 - 4/K²)²`; such sequences exist for every `K`; hence `liminf π_n = 0`,
`limsup π_n = 1`, and `ℱ` is oscillating.

## What is verified

* `S147` (**with a weaker constant**): for `K > 0`, `0 < δ ≤ 1/10` with
  `η = 2δ + e^{4 - K/2} < 1` and every such sequence, eventually
  `π_{n_j} ≥ 2 - (1 + 7δ/5)/(1 - η)²`. So `liminf_j π_{n_j} ≥ 2 - (1 - e^{4-K/2})^{-2}`, which
  tends to `1` as `K → ∞` (the book: `(1 - 4/K²)²`, from Chebyshev for the pool and
  Paley–Zygmund; here a Chernoff bound for the pool and the second-moment inequality in the
  form `Pr(Z = 0) ≤ E[Z²]/E[Z]² - 1` of S73's Lean proof).
* `S147_sizes`: for every `K ≥ 0` such sequences exist (`s147u K`, strictly increasing, with
  `|n 2^{-k} - 2L - K√L| < 1`).
* `S147_limsup`: `π_n > 1 - ε` for infinitely many `n`, every `ε > 0` (upper limit `1`);
  `S147_liminf`: `π_n → 0` along a set of sizes of density `1` (lower limit `0`, from S72);
  `S147_oscillating`: `π_n` has no limit.
* `S147_classes`: the eight six-point classes of the source (3398903, 3407095, 3661047, 3669239,
  7978223, 7994607, 8240507, 8369661; `s017codeFrame 5`, `(s, c, y, a, b)` read off the
  source's table) satisfy `S147Hyp` (`decide`) and are oscillating.

## Proof (`Maths/Random/S147*.lean`)

As in the book: the configurations `ω = (S, D, v)` and the events `Q_ω` of Theorem 73 (the
Lean version, `Maths/Random/S073Rows.lean`), and the pool
`B_ω = {a ∉ S ∪ D : S ↛ a, a → v iff b → y}`. The failure event of S73's Lean proof is replaced
by `s147Fail` (`Maths/Random/S147Pool.lean`): (h4); every point has an arrow to a point outside
`S ∪ D` that receives an arrow from `S` and misses (resp. sees) `v` (the clusters of `a` and
`x`; they avoid the pool); every point outside `S` sends an arrow into the pool (the book's
(g2), (g3)). It reads only arrows that `Q_ω` does not read (`s147_dep_Fail`), and its
probability is at most `n 2^{-(|D|-1)} + 2n(7/8)^{n-|S∪D|} + z^{-m}(1 - q + qz)^{n-|S∪D|} +
n 2^{-m}` (`s147_pr_Fail_le`; `q = 2^{-(k+1)}`, `z = 1 - L^{-1/2}`, `m = ⌈L⌉ + ⌊√L/2⌋ + 1`),
which along the sizes is eventually at most `3δ/2 + e^{4-K/2}` (`s147_tail_real`: the
exponent is `≤ 4 - K/2` because the mean pool size is at least `L + K√L/2 - 1`).
`s147_partition` checks Lemma 38 for the six clusters. The second moment of S73 is used
unchanged (`s147_det`, a copy of `s073_det` with a general failure event,
`Maths/Random/S147Det.lean`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## Real estimates for the pool -/

/-- The exponent of the pool tail. -/
lemma s147_tail_real {t m Nq K : ℝ} (ht : 8 ≤ t) (hm : m ≤ t ^ 2 + t / 2 + 2)
    (hN : t ^ 2 + K * t / 2 - 1 ≤ Nq) : m * (1 / t + 2 / t ^ 2) - Nq / t ≤ 4 - K / 2 := by
  have ht0 : 0 < t := by linarith
  have e : m * (1 / t + 2 / t ^ 2) - Nq / t = (m * (t + 2) - Nq * t) / t ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : m * (t + 2) ≤ (t ^ 2 + t / 2 + 2) * (t + 2) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have h2 : (t ^ 2 + K * t / 2 - 1) * t ≤ Nq * t := mul_le_mul_of_nonneg_right hN ht0.le
  nlinarith

/-- `((1 - 1/t)^m)^{-1} (1 - q/t)^N ≤ exp(m(1/t + 2/t²) - N q/t)`. -/
lemma s147_tail_exp {t q : ℝ} (ht : 8 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) :
    ((1 - 1 / t) ^ m)⁻¹ * (1 - q + q * (1 - 1 / t)) ^ N ≤
      Real.exp (m * (1 / t + 2 / t ^ 2) - N * q / t) := by
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < 1 - 1 / t := by
    have : 1 / t ≤ 1 / 8 := by rw [div_le_div_iff₀ ht0 (by norm_num)]; linarith
    linarith
  have hinv1 : (1 - 1 / t)⁻¹ ≤ 1 / t + 2 / t ^ 2 + 1 := by
    rw [inv_le_iff_one_le_mul₀ hz0]
    have e : (1 / t + 2 / t ^ 2 + 1) * (1 - 1 / t) = 1 + (t - 2) / t ^ 3 := by
      field_simp; ring
    rw [e]
    have : 0 ≤ (t - 2) / t ^ 3 := div_nonneg (by linarith) (by positivity)
    linarith
  have hinv : (1 - 1 / t)⁻¹ ≤ Real.exp (1 / t + 2 / t ^ 2) :=
    hinv1.trans (Real.add_one_le_exp _)
  have hbase : 1 - q + q * (1 - 1 / t) ≤ Real.exp (-(q / t)) := by
    have := Real.add_one_le_exp (-(q / t))
    have e : 1 - q + q * (1 - 1 / t) = -(q / t) + 1 := by ring
    linarith
  have hbase0 : 0 ≤ 1 - q + q * (1 - 1 / t) := by
    have : q / t ≤ 1 := by rw [div_le_one ht0]; linarith
    have e : 1 - q + q * (1 - 1 / t) = 1 - q / t := by ring
    linarith
  calc ((1 - 1 / t) ^ m)⁻¹ * (1 - q + q * (1 - 1 / t)) ^ N
      = ((1 - 1 / t)⁻¹) ^ m * (1 - q + q * (1 - 1 / t)) ^ N := by rw [inv_pow]
    _ ≤ Real.exp (1 / t + 2 / t ^ 2) ^ m * Real.exp (-(q / t)) ^ N := by
        gcongr
    _ = Real.exp (m * (1 / t + 2 / t ^ 2) - N * q / t) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; ring

/-! ## The estimate at one size -/

section AtN

variable {X : Type*} {RF : X → X → Prop} {x y a s c b : X}

lemma s147_fifteen {n N : ℕ} (hN : n ≤ 2 * N) :
    (n : ℝ) * (7 / 8 : ℝ) ^ N ≤ (n : ℝ) * (15 / 16 : ℝ) ^ n := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc (7 / 8 : ℝ) ^ N ≤ ((15 / 16 : ℝ) ^ 2) ^ N :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) N
    _ = (15 / 16 : ℝ) ^ (2 * N) := by rw [← pow_mul]
    _ ≤ (15 / 16 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN

-- a long proof with many abbreviations
set_option maxHeartbeats 1000000 in
/-- **The estimate at one size.** -/
theorem s147_at_n (H : S147Hyp RF x y a s c b) {n k : ℕ} {K δ : ℝ} (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hη : 2 * δ + Real.exp (4 - K / 2) < 1)
    (hn : 1 ≤ n) (hL64 : 64 ≤ s059L n) (hLK : (K + 1) ^ 2 ≤ s059L n)
    (hlog : Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2)
    (hσ : s059L n ^ 4 / Real.sqrt n ≤ δ / 1000)
    (hexp : s059L n * Real.exp (-(s059L n / 4)) ≤ δ / 4)
    (hg1 : (1 / 2 : ℝ) ^ s073g n ≤ δ / 2)
    (hg2 : 2 / δ ≤ (s073g n : ℝ) * Real.exp (-(2 * (K + 1 + 3) ^ 2 + 5)))
    (hn15 : (n : ℝ) * (15 / 16 : ℝ) ^ n ≤ δ / 4)
    (hk : |(n : ℝ) / 2 ^ k - 2 * s059L n - K * Real.sqrt (s059L n)| ≤ 1) :
    pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) ≤
      (1 + 7 * δ / 5) / (1 - (2 * δ + Real.exp (4 - K / 2))) ^ 2 - 1 := by
  classical
  set L := s059L n with hLdef
  set U := (n : ℝ) / 2 ^ k with hUdef
  have hL1 : 1 ≤ L := by linarith
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL : 8 ≤ Real.sqrt L := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hk' : |U - 2 * L| ≤ (K + 1) * Real.sqrt L := by
    have := abs_le.1 hk
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨hLU, hU3, hkL, hkL2, hk1, ht⟩ := s073_kfacts hn (by linarith) hL64 hLK hlog hk'
  rw [← hLdef] at hLU hU3 hkL hkL2
  rw [← hUdef] at hLU hU3 ht
  have hsL8 : Real.sqrt L ≤ L / 8 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hσa, -, -⟩ := s073_L2_le hn hL1 hσ
  have hLn : L ^ 2 / n ≤ 1 / 100 := by linarith
  have hL2n : L ^ 2 ≤ n / 100 := by have := (div_le_iff₀ hn0).1 hLn; linarith
  have h6Ln : 6 * L ≤ n := by nlinarith
  -- the window
  set g := s073g n with hgdef
  set a' := s073a n with hadef
  have hgL : (g : ℝ) ≤ Real.sqrt L / 2 := Nat.floor_le (by positivity)
  have ha1 : L + g + 1 ≤ (a' : ℝ) := by
    rw [hadef, s073a]; push_cast
    have := Nat.le_ceil L
    linarith
  have ha2 : (a' : ℝ) ≤ L + g + 2 := by
    rw [hadef, s073a]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have ha2' : 2 ≤ a' := by
    have : (2 : ℝ) ≤ a' := by linarith
    exact_mod_cast this
  -- the booleans of the frame
  set b' : Bool := decide (RF s y) with hb'def
  set ℓ : Bool := decide (RF y y) with hℓdef
  set β : Bool := decide (RF b y) with hβdef
  have hb' : RF s y ↔ b' = true := by rw [hb'def, decide_eq_true_iff]
  have hℓ : RF y y ↔ ℓ = true := by rw [hℓdef, decide_eq_true_iff]
  have hβ : RF b y ↔ β = true := by rw [hβdef, decide_eq_true_iff]
  set η := Real.exp (4 - K / 2) with hηdef
  have hη0 : 0 < η := Real.exp_pos _
  -- the failure event is rare
  have hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid (s073W n) k S D v →
      pr (1 / 2 : ℝ) (fun xs => s073Q b' ℓ S D v xs ∧ s147Fail β S D v xs) ≤
        (2 * δ + η) * pr (1 / 2 : ℝ) (s073Q b' ℓ S D v) := by
    intro S D v hv
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    rw [s147_pr_Q_fail hD hvD, mul_comm (2 * δ + η)]
    refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hDa : a' ≤ D.card := by rw [s073W, mem_Ico] at hDW; exact hDW.1
    have hDb : D.card < a' + g := by rw [s073W, mem_Ico] at hDW; exact hDW.2
    have hRc : (S ∪ D)ᶜ.card = n - (k + D.card) := by
      rw [card_compl, Fintype.card_fin, s073_card_R hS hD]
    set N := (S ∪ D)ᶜ.card with hNdef
    have hkD : ((k + D.card : ℕ) : ℝ) ≤ 3 * L := by
      push_cast
      have : (D.card : ℝ) + 1 ≤ a' + g := by exact_mod_cast hDb
      linarith
    have hkDn : k + D.card ≤ n := by
      have : ((k + D.card : ℕ) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hNr : (N : ℝ) = n - (k + D.card : ℕ) := by
      rw [hRc, Nat.cast_sub hkDn]
    have hz1 : 1 / Real.sqrt L ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hFail := s147_pr_Fail_le (β := β) hS hvD hSne (z := 1 - 1 / Real.sqrt L)
      (by linarith) (by have : 0 < 1 / Real.sqrt L := by positivity
                        linarith) a'
    refine hFail.trans ?_
    -- the four terms
    have t1 : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ δ / 2 := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (⌈L⌉₊ + g) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          hn0.le
        have ha_def : a' = ⌈L⌉₊ + g + 1 := rfl
        omega
      exact this.trans ((s073_eps1 hn g).trans hg1)
    have t2 : 2 * ((n : ℝ) * (7 / 8 : ℝ) ^ N) ≤ δ / 2 := by
      have hN2 : n ≤ 2 * N := by
        have : (n : ℝ) ≤ 2 * N := by
          rw [hNr]; push_cast at hkD ⊢
          linarith
        exact_mod_cast this
      have := s147_fifteen hN2
      linarith
    have t4 : (n : ℝ) * (1 / 2 : ℝ) ^ a' ≤ δ / 2 := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ a' ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (⌈L⌉₊ + g) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          hn0.le
        have ha_def : a' = ⌈L⌉₊ + g + 1 := rfl
        omega
      exact this.trans ((s073_eps1 hn g).trans hg1)
    have t3 : ((1 - 1 / Real.sqrt L) ^ a')⁻¹ * (1 - (1 / 2 : ℝ) ^ (k + 1) +
        (1 / 2 : ℝ) ^ (k + 1) * (1 - 1 / Real.sqrt L)) ^ N ≤ η := by
      have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hq1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine (s147_tail_exp hsL hq0 hq1 a' N).trans (Real.exp_le_exp.2 ?_)
      have hm : (a' : ℝ) ≤ Real.sqrt L ^ 2 + Real.sqrt L / 2 + 2 := by rw [hsq]; linarith
      -- the mean pool size
      have hNq : Real.sqrt L ^ 2 + K * Real.sqrt L / 2 - 1 ≤ N * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hsq, pow_succ, ht, hNr]
        have hU1 : 2 * L + K * Real.sqrt L - 1 ≤ U := by
          have := (abs_le.1 hk).1; linarith
        have hU0 : 0 ≤ U := by linarith
        have h9 : 3 * L * U ≤ n := by
          have : 9 * L ^ 2 ≤ n := by
            have := (div_le_iff₀ hn0).1 hLn; linarith
          nlinarith
        have e : ((n : ℝ) - ((k + D.card : ℕ) : ℝ)) * (U / n * (1 / 2)) =
            U / 2 - ((k + D.card : ℕ) : ℝ) * U / (2 * n) := by field_simp
        rw [e]
        have : ((k + D.card : ℕ) : ℝ) * U / (2 * n) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      exact s147_tail_real (m := (a' : ℝ)) (K := K) hsL hm hNq
    linarith
  -- the second moment
  have hM : ∀ xs S D v, s073Valid (s073W n) k S D v → s073Q b' ℓ S D v xs →
      ¬ s147Fail β S D v xs → MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
    intro xs S D v hv hQ hF
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hD2 : 2 ≤ D.card := by
      rw [s073W, mem_Ico] at hDW; omega
    exact s147_partition H hb' hℓ hβ hSne hD hvD hD2 hQ hF
  exact s147_det (K := K + 1) (by linarith) hδ0 hδ1 hn hL64 hLK hlog hσ hexp hg2 hk' b' ℓ
    (s147Fail β) _ hM hη hbad

end AtN

/-! ## Theorem 147 along the sizes -/

/-- The sizes of Theorem 147 for the constant `K`: strictly increasing, and for each some
integer `k` with `|n 2^{-k} - 2L - K√L| ≤ 1`. -/
def s147Sizes (K : ℝ) (u : ℕ → ℕ) : Prop :=
  StrictMono u ∧ ∀ i, ∃ k : ℕ, |(u i : ℝ) / 2 ^ k - 2 * Real.logb 2 (u i) -
    K * Real.sqrt (Real.logb 2 (u i))| ≤ 1

/-- `π_n = 1 - Pr(no partition)`. -/
lemma s147_pi_eq {X : Type*} (RF : X → X → Prop) (n : ℕ) :
    s071pi (1 / 2) RF n = 1 - pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) := by
  unfold s071pi
  rw [prob_eq_pr]
  have := pr_add_not (p := (1 / 2 : ℝ)) (fun xs : Fin n × Fin n → Bool =>
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF)
  have e : pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
      MapsOnto (rel (fun u w => xs (u, w))) RF) = pr (1 / 2 : ℝ)
        (fun xs : Fin n × Fin n → Bool => MapsOnto (fun u w : Fin n => xs (u, w) = true) RF) :=
    rfl
  linarith

/-- **Theorem 147** (`thm:cut-off-reached-by-anchor`), with the constant of this proof: along
every sequence of sizes for `K`, eventually `π_n ≥ 2 - (1 + 7δ/5)/(1 - 2δ - e^{4-K/2})²`. -/
theorem S147 {X : Type*} {RF : X → X → Prop} {x y a s c b : X} (H : S147Hyp RF x y a s c b)
    {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hη : 2 * δ + Real.exp (4 - K / 2) < 1) {u : ℕ → ℕ} (hu : s147Sizes K u) :
    ∀ᶠ i in atTop, 2 - (1 + 7 * δ / 5) / (1 - (2 * δ + Real.exp (4 - K / 2))) ^ 2 ≤
      s071pi (1 / 2) RF (u i) := by
  have h15 : Tendsto (fun n : ℕ => (n : ℝ) * (15 / 16 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_pos (by norm_num)]; norm_num : |(15 / 16 : ℝ)| < 1)
  have hev := (s073_eventually (K := K + 1) hδ0).and
    (h15.eventually (ge_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))
  filter_upwards [hu.1.tendsto_atTop.eventually hev] with i hi
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩, h9⟩ := hi
  obtain ⟨k, hk⟩ := hu.2 i
  have := s147_at_n H hK hδ0 hδ1 hη h1 h2 h3 h4 h5 h6 h7 h8 h9 hk
  rw [s147_pi_eq]
  linarith

/-! ## The hypotheses of Theorem 71, and the lower limit -/

lemma s147_hyp71 {X : Type*} {RF : X → X → Prop} {x y a s c b : X}
    (H : S147Hyp RF x y a s c b) : S071Hyp RF s c y := by
  obtain ⟨hya, hys, hyc, hyb, has, hac, hab, hsc, hsb, hcb, hxy, hxa, hxs, hxc, hxb⟩ :=
    H.distinct
  refine ⟨hsc, hys.symm, hyc.symm, fun t => ⟨fun h => ?_, ?_⟩, fun t => ?_, H.cy⟩
  · rcases H.others t s h with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ |
      ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd h2 hys.symm
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hys.symm
    · exact Or.inl h1
    · exact absurd h2 hsb
    · exact Or.inr (Or.inr h1)
    · exact absurd h2 hys.symm
    · exact absurd h2 hys.symm
    · exact absurd h2 hys.symm
  · rintro (rfl | rfl | rfl)
    · exact H.ss
    · exact H.cs
    · exact H.ys
  · by_contra h
    rcases H.others t c h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ |
      ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hyc h2.symm
    · exact hsc h2.symm
    · exact hyc h2.symm
    · exact hsc h2.symm
    · exact hcb h2
    · exact hsc h2.symm
    · exact hyc h2.symm
    · exact hyc h2.symm
    · exact hyc h2.symm

/-- **The lower limit**: `π_n → 0` along a set of sizes of density `1` (from S72). -/
theorem S147_liminf {X : Type*} {RF : X → X → Prop} {x y a s c b : X}
    (H : S147Hyp RF x y a s c b) : s071AlmostAbsent (1 / 2) RF :=
  (S072 (s147_hyp71 H)).2.2

/-! ## The sizes exist -/

/-- `φ_k(n) = n 2^{-k} - 2 log₂ n - K √(log₂ n)`. -/
noncomputable def s147phi (K : ℝ) (k n : ℕ) : ℝ :=
  (n : ℝ) / 2 ^ k - 2 * logb 2 n - K * Real.sqrt (logb 2 n)

lemma s147_logb_le {k : ℝ} (hk : 1 ≤ k) : logb 2 k ≤ 3 * Real.sqrt k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log k ≤ 2 * Real.sqrt k := by
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have h2 : 2 / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

lemma s147_phi_low (K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 1 ≤ k) :
    s147phi K k (k * 2 ^ (k + 1)) < 0 := by
  unfold s147phi
  rw [s074_logb_kpow k (k + 1) hk, s074_div k 1]
  have h0 : 0 ≤ logb 2 (k : ℝ) := logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have : 0 ≤ K * Real.sqrt (logb 2 (k : ℝ) + ((k + 1 : ℕ) : ℝ)) := by positivity
  push_cast at this ⊢
  linarith

lemma s147_phi_high (K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : ((10 + 3 * K) / 2) ^ 2 ≤ k) :
    0 ≤ s147phi K k (k * 2 ^ (k + 2)) := by
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have hk1' : 1 ≤ k := by exact_mod_cast hk1
  unfold s147phi
  rw [s074_logb_kpow k (k + 2) hk1', s074_div k 2]
  set t := Real.sqrt (k : ℝ) with htdef
  have ht2 : t ^ 2 = k := Real.sq_sqrt (by linarith)
  have ht1 : 1 ≤ t := by rw [htdef, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hk1
  have htK : (10 + 3 * K) / 2 ≤ t := by
    rw [htdef]; exact Real.le_sqrt_of_sq_le hk
  have hl := s147_logb_le hk1
  have hl0 : 0 ≤ logb 2 (k : ℝ) := logb_nonneg (by norm_num) hk1
  push_cast
  have hroot : Real.sqrt (logb 2 (k : ℝ) + ((k : ℝ) + 2)) ≤ 3 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hKr : K * Real.sqrt (logb 2 (k : ℝ) + ((k : ℝ) + 2)) ≤ K * (3 * t) :=
    mul_le_mul_of_nonneg_left hroot hK
  nlinarith

/-- **The sizes `n_k`** for the constant `K`. -/
theorem s147_nk (K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : ((10 + 3 * K) / 2) ^ 2 ≤ k) :
    ∃ n : ℕ, k * 2 ^ (k + 1) ≤ n ∧ n ≤ k * 2 ^ (k + 2) ∧ |s147phi K k n| < 1 := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by nlinarith
  have hk1' : 1 ≤ k := by exact_mod_cast hk1
  have hex : ∃ n, k * 2 ^ (k + 1) ≤ n ∧ 0 ≤ s147phi K k n :=
    ⟨k * 2 ^ (k + 2), Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
      s147_phi_high K hK k hk⟩
  set n := Nat.find hex with hndef
  obtain ⟨hn1, hn2⟩ := Nat.find_spec hex
  have hle : n ≤ k * 2 ^ (k + 2) := Nat.find_min' hex
    ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
      s147_phi_high K hK k hk⟩
  have hne : n ≠ k * 2 ^ (k + 1) := by
    intro h
    have := s147_phi_low K hK k hk1'
    rw [← h] at this
    linarith
  have hlt : k * 2 ^ (k + 1) < n := lt_of_le_of_ne hn1 (Ne.symm hne)
  have hprev : s147phi K k (n - 1) < 0 := by
    have hmin := Nat.find_min hex (show n - 1 < n by omega)
    push Not at hmin
    exact hmin (by omega)
  refine ⟨n, hn1, hle, abs_lt.2 ⟨by linarith, ?_⟩⟩
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by
      have : 1 ≤ k * 2 ^ (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    exact_mod_cast this
  have hlog : logb 2 ((n - 1 : ℕ) : ℝ) ≤ logb 2 (n : ℝ) :=
    logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast Nat.sub_le n 1)
  have hsqrt : Real.sqrt (logb 2 ((n - 1 : ℕ) : ℝ)) ≤ Real.sqrt (logb 2 (n : ℝ)) :=
    Real.sqrt_le_sqrt hlog
  have hKs := mul_le_mul_of_nonneg_left hsqrt hK
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold s147phi at hprev ⊢
  rw [hcast] at hprev hlog hKs
  have h2k : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1'
    linarith
  have e : (n : ℝ) / 2 ^ k = ((n : ℝ) - 1) / 2 ^ k + 1 / 2 ^ k := by ring
  linarith

/-- The first index used. -/
noncomputable def s147k0 (K : ℝ) : ℕ := ⌈((10 + 3 * K) / 2) ^ 2⌉₊ + 1

lemma s147_k0_le (K : ℝ) (k : ℕ) (hk : s147k0 K ≤ k) : ((10 + 3 * K) / 2) ^ 2 ≤ k := by
  have h1 := Nat.le_ceil (((10 + 3 * K) / 2) ^ 2)
  have : (⌈((10 + 3 * K) / 2) ^ 2⌉₊ : ℝ) ≤ k := by
    have : ⌈((10 + 3 * K) / 2) ^ 2⌉₊ ≤ k := by unfold s147k0 at hk; omega
    exact_mod_cast this
  linarith

/-- The chosen `n_k`. -/
noncomputable def s147n (K : ℝ) (k : ℕ) : ℕ :=
  if h : 0 ≤ K ∧ s147k0 K ≤ k then Classical.choose (s147_nk K h.1 k (s147_k0_le K k h.2))
  else 0

lemma s147n_spec (K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : s147k0 K ≤ k) :
    k * 2 ^ (k + 1) ≤ s147n K k ∧ s147n K k ≤ k * 2 ^ (k + 2) ∧ |s147phi K k (s147n K k)| < 1 := by
  unfold s147n
  simp only [hK, hk, and_self, ↓reduceDIte]
  exact Classical.choose_spec (s147_nk K hK k (s147_k0_le K k hk))

/-- The sequence `u_i = n_{i + k₀}`. -/
noncomputable def s147u (K : ℝ) (i : ℕ) : ℕ := s147n K (i + s147k0 K)

/-- **Such sequences exist** for every `K ≥ 0`. -/
theorem S147_sizes (K : ℝ) (hK : 0 ≤ K) : s147Sizes K (s147u K) := by
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_, fun i => ⟨i + s147k0 K, ?_⟩⟩
  · obtain ⟨_, h1, _⟩ := s147n_spec K hK (i + s147k0 K) (by omega)
    obtain ⟨h2, _, _⟩ := s147n_spec K hK (i + 1 + s147k0 K) (by omega)
    unfold s147u
    have hk1 : 1 ≤ i + s147k0 K := by unfold s147k0; omega
    calc s147n K (i + s147k0 K) ≤ (i + s147k0 K) * 2 ^ (i + s147k0 K + 2) := h1
      _ < (i + 1 + s147k0 K) * 2 ^ (i + 1 + s147k0 K + 1) := by
          rw [show i + 1 + s147k0 K + 1 = i + s147k0 K + 2 by ring]
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ s147n K (i + 1 + s147k0 K) := h2
  · obtain ⟨_, _, h3⟩ := s147n_spec K hK (i + s147k0 K) le_add_self
    unfold s147u
    exact le_of_lt h3

/-! ## The upper limit, and oscillation -/

/-- **The upper limit is `1`**: for every `ε > 0`, `π_n > 1 - ε` for infinitely many `n`. -/
theorem S147_limsup {X : Type*} {RF : X → X → Prop} {x y a s c b : X}
    (H : S147Hyp RF x y a s c b) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, 1 - ε < s071pi (1 / 2) RF n := by
  set e := min ε 1 with hedef
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set K := 8 + 2 * Real.log (100 / e) with hKdef
  have hlog : 0 ≤ Real.log (100 / e) := Real.log_nonneg (by rw [le_div_iff₀ he0]; linarith)
  have hK : 0 < K := by linarith
  have hη : Real.exp (4 - K / 2) = e / 100 := by
    rw [show 4 - K / 2 = -Real.log (100 / e) by rw [hKdef]; ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
  set δ := e / 100 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 10 := by rw [hδdef]; linarith
  have hη1 : 2 * δ + Real.exp (4 - K / 2) < 1 := by rw [hη, hδdef]; linarith
  have hbound : 1 - ε < 2 - (1 + 7 * δ / 5) / (1 - (2 * δ + Real.exp (4 - K / 2))) ^ 2 := by
    rw [hη, hδdef]
    have hden : 0 < (1 - (2 * (e / 100) + e / 100)) ^ 2 := by
      have : 0 < 1 - (2 * (e / 100) + e / 100) := by linarith
      positivity
    have key : (1 + 7 * (e / 100) / 5) / (1 - (2 * (e / 100) + e / 100)) ^ 2 < 1 + e := by
      rw [div_lt_iff₀ hden]
      nlinarith [mul_pos he0 he0, mul_le_mul_of_nonneg_left he1 he0.le, pow_pos he0 3]
    linarith
  have hev := S147 H hK hδ0 hδ1 hη1 (S147_sizes K hK.le)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨i, hi⟩ := (hev.and ((S147_sizes K hK.le).1.tendsto_atTop.eventually
    (eventually_ge_atTop N))).exists
  exact ⟨s147u K i, hi.2, lt_of_lt_of_le hbound hi.1⟩

/-- **Theorem 147, conclusion**: `π_n` has no limit (`ℱ` is oscillating). -/
theorem S147_oscillating {X : Type*} {RF : X → X → Prop} {x y a s c b : X}
    (H : S147Hyp RF x y a s c b) : s071Oscillating (1 / 2) RF := by
  rintro ⟨l, hl⟩
  obtain ⟨hD, hT, -⟩ := S072 (s147_hyp71 H)
  have := s071_neBot_of_density hD
  have hl0 : l = 0 := tendsto_nhds_unique (hl.mono_left inf_le_left) hT
  rw [hl0] at hl
  have h1 := S147_limsup H (1 / 2) (by norm_num)
  have h2 : ∀ᶠ n in atTop, s071pi (1 / 2) RF n < 1 / 2 := hl.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (h1.and_eventually h2).exists
  linarith

/-! ## The eight six-point classes -/

/-- The hypotheses for the eight classes of the source, with `x` the central point and
`(s, c, y, a, b)` read off its table (`some i` is `y_{i+1}`). -/
theorem S147_classes_hyp :
    S147Hyp (s017codeFrame 5 3398903) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 3407095) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 3661047) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 3669239) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 7978223) none (some 4) (some 0) (some 3) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 7994607) none (some 4) (some 0) (some 3) (some 1) (some 2) ∧
    S147Hyp (s017codeFrame 5 8240507) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S147Hyp (s017codeFrame 5 8369661) none (some 1) (some 0) (some 4) (some 2) (some 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, s017codeFrame_central 5 _, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

/-- **Corollary**: the eight classes are oscillating at `p = 1/2` (lower limit `0`, upper limit
`1`). -/
theorem S147_classes :
    s071Oscillating (1 / 2) (s017codeFrame 5 3398903) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 3407095) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 3661047) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 3669239) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 7978223) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 7994607) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 8240507) ∧
    s071Oscillating (1 / 2) (s017codeFrame 5 8369661) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := S147_classes_hyp
  exact ⟨S147_oscillating h1, S147_oscillating h2, S147_oscillating h3, S147_oscillating h4,
    S147_oscillating h5, S147_oscillating h6, S147_oscillating h7, S147_oscillating h8⟩

end Modal.Random
