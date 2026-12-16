import Maths.Random.S081Tail
import Maths.Random.S062Asym

/-!
# S187, part 1: the uniform property, first half (the sizes of `Z(P)` for small sets `P`)

Theorem 187 (`thesis/statements/187-tiny-hosted-points.md`, section "A uniform property"): with
`j = ⌈2 log₂ L⌉`, with probability tending to `1`, for every set `P` of `j` points
`½ n 2^{-j} ≤ |Z(P)| ≤ 2 n 2^{-j}`, where `Z(P)` is the set of points that send no arrow into `P`.

* `s187_tail_one`: for one set `P` of `j ≥ 1` points, at `p = 1/2`, with `q = 2^{-j}`,
  `Pr(|Z(P)| < nq/2 ∨ |Z(P)| > 2nq) ≤ 2^{⌈nq/2⌉} (1 - q/2)^{n-j} + 2^{⌈n-2nq⌉} ((1+q)/2)^{n-j}`
  (the exponential-moment bound `s081_tail` with `z = 1/2`, for the pool of the points outside
  `P` that miss `P`, and for its complement; the book uses Chernoff's bound).
* `s187_tail_le`: that bound is at most `2^{j+3} e^{-nq/8}`.
* `s187_uniform`: the union over the `C(n, j)` sets tends to `0` whenever `1 ≤ j ≤ L` and
  `2^j ≤ 2L²` (eventually); `s187_uniform_book`: for the book's `j = ⌈2 log₂ L⌉`.
-/

namespace Modal.Random

open Finset Filter Topology Real

variable {n : ℕ}

/-- `Z(P)`: the points that send no arrow into `P`. -/
def s187Z (x : Fin n × Fin n → Bool) (P : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ P, x (u, v) = false

/-- The event of a unit `u`: it sends no arrow into `P`. -/
def s187E (P : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ P, x (u, v) = false

/-- The arrows of the unit `u`. -/
def s187K (P : Finset (Fin n)) (u : Fin n) : Finset (Fin n × Fin n) := {u} ×ˢ P

lemma s187_E_iff (P : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) :
    s187E P u x ↔ ∀ i ∈ s187K P u, x i = false := by
  simp only [s187E, s187K, mem_product, mem_singleton]
  constructor
  · rintro h ⟨a, b⟩ ⟨ha, hb⟩; simp only at ha hb; subst ha; exact h b hb
  · intro h v hv; exact h (u, v) ⟨rfl, hv⟩

lemma s187_dep (P : Finset (Fin n)) (u : Fin n) :
    DependsOn (s187E P u) (↑(s187K P u)) := fun x y hxy => by
  rw [s187_E_iff, s187_E_iff]
  exact ⟨fun h i hi => (hxy i hi) ▸ h i hi, fun h i hi => (hxy i hi).symm ▸ h i hi⟩

lemma s187_disj (P : Finset (Fin n)) {u u' : Fin n} (h : u ≠ u') :
    Disjoint (↑(s187K P u) : Set (Fin n × Fin n)) ↑(s187K P u') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro i hi hi'
  simp only [s187K, mem_product, mem_singleton] at hi hi'
  exact h (hi.1.symm.trans hi'.1)

lemma s187_pr_E (P : Finset (Fin n)) (u : Fin n) :
    pr (1 / 2) (s187E P u) = (1 / 2 : ℝ) ^ P.card := by
  rw [pr_congr (s187_E_iff P u), pr_allFalse, s187K, card_product, card_singleton, one_mul]
  norm_num

lemma s187_pr_notE (P : Finset (Fin n)) (u : Fin n) :
    pr (1 / 2) (fun x => ¬ s187E P u x) = 1 - (1 / 2 : ℝ) ^ P.card := by
  have := pr_add_not (p := (1 / 2 : ℝ)) (s187E P u)
  rw [s187_pr_E] at this; linarith

open Classical in
/-- `|pool| ≤ |Z(P)| ≤ |pool| + |P|`, and the two pools add up to `n - |P|`. -/
lemma s187_card_facts (P : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s147pool (univ \ P) (s187E P) x).card ≤ (s187Z x P).card ∧
    (s187Z x P).card ≤ (s147pool (univ \ P) (s187E P) x).card + P.card ∧
    (s147pool (univ \ P) (s187E P) x).card +
      (s147pool (univ \ P) (fun u x => ¬ s187E P u x) x).card = n - P.card := by
  refine ⟨card_le_card fun u hu => ?_, ?_, ?_⟩
  · simp only [s147pool, mem_filter] at hu
    simp only [s187Z, mem_filter, mem_univ, true_and]; exact hu.2
  · refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
    by_cases hP : u ∈ P
    · exact mem_union_right _ hP
    · refine mem_union_left _ ?_
      simp only [s187Z, mem_filter, mem_univ, true_and] at hu
      simp only [s147pool, mem_filter]
      exact ⟨mem_sdiff.2 ⟨mem_univ _, hP⟩, hu⟩
  · unfold s147pool
    rw [card_filter_add_card_filter_not, card_sdiff, inter_univ, card_univ, Fintype.card_fin]

/-- **One set `P`**: the two tails of `|Z(P)|`. -/
theorem s187_tail_one (P : Finset (Fin n)) :
    pr (1 / 2) (fun x => ((s187Z x P).card : ℝ) < n * (1 / 2) ^ P.card / 2 ∨
        2 * n * (1 / 2 : ℝ) ^ P.card < ((s187Z x P).card : ℝ)) ≤
      2 ^ ⌈n * (1 / 2 : ℝ) ^ P.card / 2⌉₊ * (1 - (1 / 2 : ℝ) ^ P.card / 2) ^ (n - P.card) +
      2 ^ ⌈(n : ℝ) - 2 * n * (1 / 2) ^ P.card⌉₊ *
        ((1 + (1 / 2 : ℝ) ^ P.card) / 2) ^ (n - P.card) := by
  classical
  set q : ℝ := (1 / 2 : ℝ) ^ P.card with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hO : (univ \ P).card = n - P.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  -- the two tails as events on the pools
  have hsub : ∀ x : Fin n × Fin n → Bool, (((s187Z x P).card : ℝ) < n * q / 2 ∨
      2 * n * q < (s187Z x P).card) →
      (s147pool (univ \ P) (s187E P) x).card < ⌈n * q / 2⌉₊ ∨
      (s147pool (univ \ P) (fun u x => ¬ s187E P u x) x).card <
        ⌈(n : ℝ) - 2 * n * q⌉₊ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := s187_card_facts P x
    rcases hx with hx | hx
    · left
      refine Nat.lt_ceil.2 (lt_of_le_of_lt ?_ hx)
      exact_mod_cast h1
    · right
      refine Nat.lt_ceil.2 ?_
      have hPn : P.card ≤ n := by
        have := card_le_univ P; simpa using this
      have e : ((s147pool (univ \ P) (fun u x => ¬ s187E P u x) x).card : ℝ) =
          n - P.card - (s147pool (univ \ P) (s187E P) x).card := by
        have : ((s147pool (univ \ P) (s187E P) x).card : ℝ) +
            (s147pool (univ \ P) (fun u x => ¬ s187E P u x) x).card = ((n - P.card : ℕ) : ℝ) :=
          by exact_mod_cast h3
        rw [Nat.cast_sub hPn] at this; linarith
      have h2' : ((s187Z x P).card : ℝ) ≤ (s147pool (univ \ P) (s187E P) x).card + P.card := by
        exact_mod_cast h2
      rw [e]; linarith
  refine (pr_mono (p := 1 / 2) (by norm_num) (by norm_num) hsub).trans
    ((pr_or_le (p := 1 / 2) (by norm_num) (by norm_num) _ _).trans (add_le_add ?_ ?_))
  · have := s081_tail (p := 1 / 2) (by norm_num) (by norm_num) (O := univ \ P) (E := s187E P)
      (K := fun u => ↑(s187K P u)) (fun u _ => s187_dep P u)
      (fun u _ u' _ h => s187_disj P h) hq0 hq1 (fun u _ => s187_pr_E P u)
      (z := 1 / 2) (by norm_num) (by norm_num) ⌈n * q / 2⌉₊
    rw [hO] at this
    refine this.trans (le_of_eq ?_)
    rw [one_div, inv_pow, inv_inv]; congr 2; ring
  · have := s081_tail (p := 1 / 2) (by norm_num) (by norm_num) (O := univ \ P)
      (E := fun u x => ¬ s187E P u x)
      (K := fun u => ↑(s187K P u)) (fun u _ => (s187_dep P u).not)
      (fun u _ u' _ h => s187_disj P h) (show (0 : ℝ) ≤ 1 - q by linarith)
      (show 1 - q ≤ (1 : ℝ) by linarith)
      (fun u _ => s187_pr_notE P u) (z := 1 / 2) (by norm_num) (by norm_num)
      ⌈(n : ℝ) - 2 * n * q⌉₊
    rw [hO] at this
    refine this.trans (le_of_eq ?_)
    rw [one_div, inv_pow, inv_inv]; congr 2; ring

/-! ## The bound in exponential form -/

lemma s187_two_pow_ceil_le {a : ℝ} (ha : 0 ≤ a) :
    (2 : ℝ) ^ ⌈a⌉₊ ≤ Real.exp ((a + 1) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ha).le
    (Real.log_nonneg (by norm_num)))

lemma s187_pow_le_exp {t : ℝ} (N : ℕ) (ht : 0 ≤ 1 + t) :
    (1 + t) ^ N ≤ Real.exp (t * N) := by
  calc (1 + t) ^ N ≤ Real.exp t ^ N :=
        pow_le_pow_left₀ ht (by linarith [Real.add_one_le_exp t]) N
    _ = Real.exp (t * N) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **The tail bound**: for `1 ≤ j ≤ n` and `q = 2^{-j}`, the bound of `s187_tail_one` is at
most `2^{j+3} e^{-nq/8}`. -/
theorem s187_tail_le {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    2 ^ ⌈n * (1 / 2 : ℝ) ^ j / 2⌉₊ * (1 - (1 / 2 : ℝ) ^ j / 2) ^ (n - j) +
      2 ^ ⌈(n : ℝ) - 2 * n * (1 / 2) ^ j⌉₊ * ((1 + (1 / 2 : ℝ) ^ j) / 2) ^ (n - j) ≤
      2 ^ (j + 3) * Real.exp (-(n * (1 / 2 : ℝ) ^ j) / 8) := by
  set q : ℝ := (1 / 2 : ℝ) ^ j with hq
  have hq0 : 0 < q := by positivity
  have hqh : q ≤ 1 / 2 := by
    calc q ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 2 := by norm_num
  have hqj : q * j ≤ 1 := by
    have h2 : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    have : q * 2 ^ j = 1 := by rw [hq, ← mul_pow]; norm_num
    nlinarith
  have hN : ((n - j : ℕ) : ℝ) = n - j := Nat.cast_sub hjn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set x : ℝ := n * q with hx
  have hx0 : 0 ≤ x := by positivity
  -- the first term
  have T1 : 2 ^ ⌈x / 2⌉₊ * (1 - q / 2) ^ (n - j) ≤ 4 * Real.exp (-x / 8) := by
    have a1 := s187_two_pow_ceil_le (a := x / 2) (by positivity)
    have a2 : (1 - q / 2) ^ (n - j) ≤ Real.exp ((-(q / 2)) * ((n - j : ℕ) : ℝ)) := by
      have := s187_pow_le_exp (t := -(q / 2)) (n - j) (by linarith)
      simpa [sub_eq_add_neg] using this
    rw [hN] at a2
    have hmul := mul_le_mul a1 a2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    refine hmul.trans ?_
    rw [← Real.exp_add, show (4 : ℝ) = Real.exp (Real.log 4) by
      rw [Real.exp_log (by norm_num)], ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    have : -(q / 2) * (n - j) = -(x / 2) + q * j / 2 := by rw [hx]; ring
    rw [this]
    nlinarith
  -- the second term
  have T2 : 2 ^ ⌈(n : ℝ) - 2 * x⌉₊ * ((1 + q) / 2) ^ (n - j) ≤
      2 ^ (j + 1) * Real.exp (-x / 8) := by
    have hnx : 0 ≤ (n : ℝ) - 2 * x := by rw [hx]; nlinarith
    have a1 := s187_two_pow_ceil_le hnx
    have a2 : ((1 + q) / 2) ^ (n - j) ≤
        Real.exp (q * ((n - j : ℕ) : ℝ)) * Real.exp (-(((n - j : ℕ) : ℝ) * Real.log 2)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (n - j)),
        ← Real.exp_neg, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (s187_pow_le_exp _ (by linarith)) (Real.exp_pos _).le
    rw [hN] at a2
    have hmul := mul_le_mul a1 a2 (by positivity) (Real.exp_pos _).le
    refine hmul.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, show (2 : ℝ) ^ (j + 1) =
      Real.exp ((j + 1 : ℕ) * Real.log 2) by
        rw [← Real.log_pow, Real.exp_log (by positivity)], ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have hqn : q * (n - j) ≤ x := by rw [hx]; nlinarith
    nlinarith
  have hj2 : (4 : ℝ) + 2 ^ (j + 1) ≤ 2 ^ (j + 3) := by
    have : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    have e1 : (2 : ℝ) ^ (j + 3) = 8 * 2 ^ j := by ring
    have e2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [e1, e2]; linarith
  have e : (n : ℝ) - 2 * n * q = n - 2 * x := by rw [hx]; ring
  have e' : (n : ℝ) * q / 2 = x / 2 := by rw [hx]
  rw [e, e']
  calc _ ≤ 4 * Real.exp (-x / 8) + 2 ^ (j + 1) * Real.exp (-x / 8) := add_le_add T1 T2
    _ ≤ 2 ^ (j + 3) * Real.exp (-x / 8) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hj2 (Real.exp_pos _).le
    _ = _ := by rw [hx, neg_div]

/-! ## The union over all sets of `j` points -/

/-- The bad event of the first half of the uniform property. -/
def s187Bad (j : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ P ∈ powersetCard j (univ : Finset (Fin n)),
    ((s187Z x P).card : ℝ) < n * (1 / 2 : ℝ) ^ j / 2 ∨
      2 * n * (1 / 2 : ℝ) ^ j < ((s187Z x P).card : ℝ)

/-- The union bound at a fixed `n`. -/
theorem s187_pr_bad_le {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    pr (1 / 2) (s187Bad (n := n) j) ≤
      (n : ℝ) ^ j * (2 ^ (j + 3) * Real.exp (-(n * (1 / 2 : ℝ) ^ j) / 8)) := by
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  have hterm : ∀ P ∈ powersetCard j (univ : Finset (Fin n)),
      pr (1 / 2) (fun x : Fin n × Fin n → Bool => ((s187Z x P).card : ℝ) <
        n * (1 / 2 : ℝ) ^ j / 2 ∨ 2 * n * (1 / 2 : ℝ) ^ j < ((s187Z x P).card : ℝ)) ≤
      2 ^ (j + 3) * Real.exp (-(n * (1 / 2 : ℝ) ^ j) / 8) := by
    intro P hP
    have hc : P.card = j := (mem_powersetCard.1 hP).2
    have := s187_tail_one P
    rw [hc] at this
    exact this.trans (s187_tail_le hj hjn)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n j) (by positivity)

/-- **The first half of the uniform property**: if eventually `1 ≤ j ≤ L` and `2^j ≤ 2L²`, then
with probability tending to `1` every set `P` of `j` points has
`½ n 2^{-j} ≤ |Z(P)| ≤ 2 n 2^{-j}`. -/
theorem s187_uniform (j : ℕ → ℕ)
    (hj : ∀ᶠ n in atTop, 1 ≤ j n ∧ (j n : ℝ) ≤ s059L n ∧ (2 : ℝ) ^ j n ≤ 2 * s059L n ^ 2) :
    Tendsto (fun n => pr (1 / 2) (s187Bad (n := n) (j n))) atTop (𝓝 0) := by
  have hL := s059_tendsto_L
  have hexp : Tendsto (fun n : ℕ => Real.exp (-s059L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have hsmall := s062_ev_small 4 (b := 1) one_pos 96 (c := 1) one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [hj, hsmall, hL.eventually_ge_atTop 1, eventually_ge_atTop 1] with
    n ⟨hj1, hjL, hj2⟩ h96 hL1 hn
  set L := s059L n with hLdef
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hjn : j n ≤ n := by
    have h1 : (j n : ℝ) < 2 ^ (j n) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (j n) ≤ n := by
      rw [← hnL, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hjL
    exact_mod_cast (h1.trans_le h2).le
  refine (s187_pr_bad_le hj1 hjn).trans ?_
  -- `96 L⁴ ≤ n`
  have h96' : 96 * L ^ 4 ≤ n := by
    have e : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by
      rw [one_mul, Real.rpow_neg (by norm_num), hnL]
    rw [e] at h96
    have := mul_le_mul_of_nonneg_right h96 hn0.le
    have e2 : 96 * (L ^ 4 * (n : ℝ)⁻¹) * n = 96 * L ^ 4 := by field_simp
    linarith
  -- `n 2^{-j} ≥ n / (2L²)`
  have hq : (n : ℝ) / (2 * L ^ 2) ≤ n * (1 / 2 : ℝ) ^ j n := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hn0.le (by positivity) hj2
  -- `n^j 2^{j+3} ≤ exp(ln 2 (L² + L + 3))`
  have hpow : (n : ℝ) ^ j n * 2 ^ (j n + 3) ≤ Real.exp (Real.log 2 * (L ^ 2 + L + 3)) := by
    have e1 : (n : ℝ) ^ j n = Real.exp (Real.log 2 * (L * j n)) := by
      rw [← hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos
        (by norm_num)]
    have e2 : (2 : ℝ) ^ (j n + 3) = Real.exp (Real.log 2 * ((j n : ℝ) + 3)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
    rw [e1, e2, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLj : L * j n ≤ L ^ 2 := by nlinarith
    nlinarith
  have hl2 := Real.log_two_lt_d9
  calc (n : ℝ) ^ j n * (2 ^ (j n + 3) * Real.exp (-(n * (1 / 2 : ℝ) ^ j n) / 8))
      = (n : ℝ) ^ j n * 2 ^ (j n + 3) * Real.exp (-(n * (1 / 2 : ℝ) ^ j n) / 8) := by ring
    _ ≤ Real.exp (Real.log 2 * (L ^ 2 + L + 3)) * Real.exp (-((n : ℝ) / (2 * L ^ 2)) / 8) :=
        mul_le_mul hpow (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (Real.log 2 * (L ^ 2 + L + 3) - (n : ℝ) / (16 * L ^ 2)) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
    _ ≤ Real.exp (-L) := by
        refine Real.exp_le_exp.2 ?_
        have hL2 : 0 < 16 * L ^ 2 := by positivity
        have : 6 * L ^ 2 ≤ (n : ℝ) / (16 * L ^ 2) := by
          rw [le_div_iff₀ hL2]; nlinarith
        nlinarith

/-- The book's `j = ⌈2 log₂ L⌉` satisfies the hypotheses of `s187_uniform`. -/
theorem s187_uniform_book :
    Tendsto (fun n => pr (1 / 2) (s187Bad (n := n) ⌈2 * Real.logb 2 (s059L n)⌉₊)) atTop
      (𝓝 0) := by
  refine s187_uniform _ ?_
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 16,
    s062_ev_small 1 (b := 1 / 4) (by norm_num) 1 (c := 1) one_pos] with n hL hsm
  set L := s059L n
  have hL0 : 0 < L := by linarith
  have hlog : 1 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hL0]; norm_num; linarith
  have hc1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.logb 2 L by linarith)
  -- `log₂ L ≤ L/4` from `L 2^{-L/4} ≤ 1`
  have hlogL : Real.logb 2 L ≤ L / 4 := by
    have h1 : L ≤ (2 : ℝ) ^ (L / 4) := by
      have e : (2 : ℝ) ^ (-(1 / 4 * L)) = ((2 : ℝ) ^ (L / 4))⁻¹ := by
        rw [Real.rpow_neg (by norm_num)]; ring_nf
      rw [e, pow_one, one_mul] at hsm
      have hp : 0 < (2 : ℝ) ^ (L / 4) := by positivity
      rwa [mul_inv_le_iff₀ hp, one_mul] at hsm
    rw [Real.logb_le_iff_le_rpow (by norm_num) hL0]; exact h1
  refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, ?_, ?_⟩
  · have := Nat.le_ceil (2 * Real.logb 2 L); rw [h] at this; push_cast at this; linarith
  · linarith
  · rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((⌈2 * Real.logb 2 L⌉₊ : ℕ) : ℝ) ≤ 2 ^ (2 * Real.logb 2 L + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
      _ = 2 * L ^ 2 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (2 : ℝ) (Real.logb 2 L),
            Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
            Real.rpow_two]
          ring

end Modal.Random
