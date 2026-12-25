import Mathlib

/-!
# S201, the middle terms (monograph Lemma 10.45(a), `lem:near-kernels-explicit`)

The middle terms of `E*(κ)` are bounded with `φ(u) = u e^{1-u}` (`s201φ`): `e^{-b h(u)}` in the
book, `h(u) = u - 1 - ln u`, is `φ(u)^b`. This file proves the sum bound that replaces the book's
`S(β)`:

* `s201_sum_phi`: for `u : ℕ → ℝ` positive with `u (b+1) ≤ u b / 2` for `b ≥ 1` and any finite
  set `S` of indices `≥ 1`,
  `∑_{b ∈ S} φ(u b)^{22} ≤ 1 + (8/9)^{22} + r₁/(1 - r₁) + r₂/(1 - r₂)` with `r₁ = (33/40)^{22}`,
  `r₂ = (3/4)^{22}`; `s201_sum_phi_num`: this is at most `1.0915`.

**Proof, and how it differs from the book's.** The book bounds `S(β)` (`β = 21`) by a grid of
20,000 cells, a computation, and gets `S(21) ≤ 1.0196`. Here the bound is analytic and weaker,
with `β = 22`: with `b*` the least index with `u ≤ 1`, the indices after `b*` have
`u ≤ 2^{-j}` and `φ ≤ (33/40)^j` (`s201_phi_small`), those before `b* - 1` have `u ≥ 2^i` and
`φ ≤ (3/4)^i` (`s201_phi_large`), and the pair `b* - 1, b*` has `φ(v) φ(v') ≤ 8/9` whenever
`v' ≥ 2v` (`s201_phi_pair`; at `v = 2/3`, `v' = 4/3` this is attained), so its two terms sum to at
most `1 + (8/9)^{22}`. The resulting constant `1.0915` (against `1.0196`) is enough for the lemma
with `β = 22` (`S201.lean`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Real Finset

/-- `φ(u) = u e^{1-u}`. -/
noncomputable def s201φ (u : ℝ) : ℝ := u * exp (1 - u)

lemma s201_phi_pos {u : ℝ} (hu : 0 < u) : 0 < s201φ u := by unfold s201φ; positivity

lemma s201_phi_le_one (u : ℝ) : s201φ u ≤ 1 := by
  unfold s201φ
  have h := add_one_le_exp (u - 1)
  have h2 : exp (1 - u) * exp (u - 1) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (1 - u) := exp_pos _
  nlinarith

/-- `φ` increases on `(0, 1]`. -/
lemma s201_phi_mono {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hw : w ≤ 1) :
    s201φ v ≤ s201φ w := by
  unfold s201φ
  have h := add_one_le_exp (v - w)
  have he : exp (1 - v) = exp (1 - w) * exp (w - v) := by rw [← exp_add]; ring_nf
  have he2 : exp (w - v) * exp (v - w) = 1 := by rw [← exp_add]; simp
  have hp : 0 < exp (1 - w) := exp_pos _
  have hp2 : 0 < exp (w - v) := exp_pos _
  -- `v e^{w-v} ≤ w`, from `e^{v-w} ≥ 1 + v - w ≥ v / w`
  have key : v * exp (w - v) ≤ w := by
    have h4 : v ≤ w * (v - w + 1) := by nlinarith
    have h5 : w * (v - w + 1) ≤ w * exp (v - w) := by
      have : 0 ≤ w := by linarith
      exact mul_le_mul_of_nonneg_left h (by linarith)
    have h6 : v ≤ w * exp (v - w) := h4.trans h5
    calc v * exp (w - v) ≤ w * exp (v - w) * exp (w - v) := by
          exact mul_le_mul_of_nonneg_right h6 hp2.le
      _ = w := by rw [mul_assoc, mul_comm (exp (v - w)), he2, mul_one]
  rw [he]
  nlinarith

/-- `φ` decreases on `[1, ∞)`. -/
lemma s201_phi_anti {v w : ℝ} (hw : 1 ≤ w) (hwv : w ≤ v) : s201φ v ≤ s201φ w := by
  unfold s201φ
  have h := add_one_le_exp (v - w)
  have he : exp (1 - w) = exp (1 - v) * exp (v - w) := by rw [← exp_add]; ring_nf
  have hp : 0 < exp (1 - v) := exp_pos _
  -- `v ≤ w e^{v-w}`, from `e^{v-w} ≥ 1 + v - w` and `(v - w)(w - 1) ≥ 0`
  have key : v ≤ w * exp (v - w) := by
    have h4 : v ≤ w * (v - w + 1) := by nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_left h (by linarith))
  rw [he]
  nlinarith

lemma s201_exp_half_le : exp (1 / 2) ≤ 33 / 20 := by
  have h := exp_one_lt_d9
  have h2 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_pos (1 / 2)]

/-- For `0 < v ≤ 2^{-j}`, `j ≥ 1`: `φ(v) ≤ (33/40)^j`. -/
lemma s201_phi_small {v : ℝ} (hv : 0 < v) {j : ℕ} (hj : 1 ≤ j) (hvj : v ≤ (1 / 2) ^ j) :
    s201φ v ≤ (33 / 40) ^ j := by
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine (s201_phi_mono hv hvj h1).trans ?_
  unfold s201φ
  have hexp : exp (1 - (1 / 2) ^ j) ≤ exp (1 / 2) ^ j := by
    rw [← exp_natCast_mul]
    apply exp_le_exp.2
    have h0 : (1 / 2 : ℝ) ^ j ≥ 0 := by positivity
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      norm_num
    · have : (2 : ℝ) ≤ j := by exact_mod_cast h
      linarith
  calc (1 / 2 : ℝ) ^ j * exp (1 - (1 / 2) ^ j) ≤ (1 / 2) ^ j * exp (1 / 2) ^ j := by gcongr
    _ = (exp (1 / 2) / 2) ^ j := by rw [← mul_pow]; congr 1; ring
    _ ≤ (33 / 40) ^ j :=
        pow_le_pow_left₀ (by positivity) (by have := s201_exp_half_le; linarith) j

/-- For `v ≥ 2^i`, `i ≥ 1`: `φ(v) ≤ (3/4)^i`. -/
lemma s201_phi_large {v : ℝ} {i : ℕ} (hvi : (2 : ℝ) ^ i ≤ v) : s201φ v ≤ (3 / 4) ^ i := by
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  refine (s201_phi_anti h1 hvi).trans ?_
  unfold s201φ
  have hi : (i : ℝ) + 1 ≤ 2 ^ i := by
    have : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
    exact_mod_cast this
  have hexp : exp (1 - 2 ^ i) ≤ exp (-1) ^ i := by
    rw [← exp_natCast_mul]
    apply exp_le_exp.2
    linarith
  have he : exp (-1) ≤ 3 / 8 := by
    rw [exp_neg]
    have := exp_one_gt_d9
    rw [inv_le_comm₀ (exp_pos 1) (by norm_num)]
    linarith
  calc (2 : ℝ) ^ i * exp (1 - 2 ^ i) ≤ 2 ^ i * exp (-1) ^ i := by gcongr
    _ = (2 * exp (-1)) ^ i := by rw [mul_pow]
    _ ≤ (3 / 4) ^ i := by gcongr; linarith

/-- The pair: `φ(v) φ(v') ≤ 8/9` whenever `v' ≥ 2v > 0`. -/
lemma s201_phi_pair {v v' : ℝ} (hv : 0 < v) (hvv : 2 * v ≤ v') :
    s201φ v * s201φ v' ≤ 8 / 9 := by
  have hv' : 0 < v' := by linarith
  have h0 := (s201_phi_pos hv).le
  have h0' := (s201_phi_pos hv').le
  rcases le_or_gt 1 (2 * v) with h | h
  · have h1 : s201φ v' ≤ s201φ (2 * v) := s201_phi_anti h hvv
    have h2 : s201φ v * s201φ (2 * v) ≤ 8 / 9 := by
      -- `y = 3v/2`: `φ(v) φ(2v) = (8/9) φ(y)^2`
      have hy := s201_phi_le_one (3 * v / 2)
      have hy0 := (s201_phi_pos (by positivity : (0 : ℝ) < 3 * v / 2)).le
      have heq : s201φ v * s201φ (2 * v) = 8 / 9 * (s201φ (3 * v / 2)) ^ 2 := by
        unfold s201φ
        rw [mul_pow, ← exp_natCast_mul]
        have : exp (1 - v) * exp (1 - 2 * v) = exp (((2 : ℕ) : ℝ) * (1 - 3 * v / 2)) := by
          rw [← exp_add]; congr 1; push_cast; ring
        calc v * exp (1 - v) * (2 * v * exp (1 - 2 * v)) =
            2 * v ^ 2 * (exp (1 - v) * exp (1 - 2 * v)) := by ring
          _ = _ := by rw [this]; ring
      rw [heq]
      nlinarith
    calc s201φ v * s201φ v' ≤ s201φ v * s201φ (2 * v) := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ 8 / 9 := h2
  · have h1 : s201φ v ≤ 33 / 40 := by
      have := s201_phi_small hv (j := 1) le_rfl (by norm_num; linarith)
      simpa using this
    have h2 := s201_phi_le_one v'
    calc s201φ v * s201φ v' ≤ 33 / 40 * 1 := mul_le_mul h1 h2 h0' (by norm_num)
      _ ≤ 8 / 9 := by norm_num

/-- Two terms of the pair. -/
lemma s201_pair_pow {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a * b ≤ c) (n : ℕ) : a ^ n + b ^ n ≤ 1 + c ^ n := by
  have h1 : a ^ n ≤ 1 := pow_le_one₀ ha ha1
  have h2 : b ^ n ≤ 1 := pow_le_one₀ hb hb1
  have h3 : (a * b) ^ n ≤ c ^ n := pow_le_pow_left₀ (mul_nonneg ha hb) hab n
  rw [mul_pow] at h3
  nlinarith [pow_nonneg ha n, pow_nonneg hb n]

/-- A finite sum of `r^{f b}` over indices on which `f` is injective with values `≥ 1`. -/
lemma s201_geom_inj {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) (hf1 : ∀ b ∈ S, 1 ≤ f b) :
    ∑ b ∈ S, r ^ f b ≤ r / (1 - r) := by
  classical
  rw [← sum_image (g := f) (f := fun j => r ^ j) hf]
  obtain ⟨N, hN⟩ : ∃ N, ∀ b ∈ S, f b < N :=
    ⟨(S.image f).sup id + 1, fun b hb => Nat.lt_succ_of_le
      (le_sup (f := id) (mem_image_of_mem f hb))⟩
  have hsub : S.image f ⊆ Ico 1 N := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
    exact mem_Ico.2 ⟨hf1 b hb, hN b hb⟩
  calc ∑ j ∈ S.image f, r ^ j ≤ ∑ j ∈ Ico 1 N, r ^ j :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _
    _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = r / (1 - r) := by rw [pow_one]

/-- **The sum of the middle terms**, the analytic replacement of the book's `S(β)`. -/
theorem s201_sum_phi (u : ℕ → ℝ) (hpos : ∀ b, 0 < u b)
    (hdec : ∀ b, 1 ≤ b → u (b + 1) ≤ u b / 2) (S : Finset ℕ) (hS : ∀ b ∈ S, 1 ≤ b) :
    ∑ b ∈ S, s201φ (u b) ^ 22 ≤
      1 + (8 / 9) ^ 22 + (33 / 40) ^ 22 / (1 - (33 / 40) ^ 22) +
        (3 / 4) ^ 22 / (1 - (3 / 4) ^ 22) := by
  classical
  -- the geometric decay
  have hdecay : ∀ b, 1 ≤ b → ∀ j, u (b + j) ≤ u b * (1 / 2) ^ j := by
    intro b hb j
    induction j with
    | zero => simp
    | succ j ih =>
      calc u (b + (j + 1)) = u (b + j + 1) := by rw [add_assoc]
        _ ≤ u (b + j) / 2 := hdec _ (by omega)
        _ ≤ u b * (1 / 2) ^ j / 2 := by linarith
        _ = u b * (1 / 2) ^ (j + 1) := by rw [pow_succ]; ring
  -- `b*`: the least index `≥ 1` with `u ≤ 1`
  have hex : ∃ b, 1 ≤ b ∧ u b ≤ 1 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (u 1) (by norm_num : (1 : ℝ) < 2)
    refine ⟨1 + j, by omega, ?_⟩
    have := hdecay 1 le_rfl j
    have h2 : u 1 * (1 / 2) ^ j ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hj.le
    linarith
  let bs := Nat.find hex
  have hbs : 1 ≤ bs ∧ u bs ≤ 1 := Nat.find_spec hex
  have hbs_min : ∀ b, 1 ≤ b → b < bs → 1 < u b := fun b hb hlt => by
    have := Nat.find_min hex hlt
    push Not at this
    exact this hb
  set g : ℕ → ℝ := fun b => s201φ (u b) ^ 22 with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => pow_nonneg (s201_phi_pos (hpos b)).le _
  have hg1 : ∀ b, g b ≤ 1 := fun b =>
    pow_le_one₀ (s201_phi_pos (hpos b)).le (s201_phi_le_one _)
  -- after `b*`
  have hafter : ∀ b, bs < b → g b ≤ ((33 / 40) ^ 22) ^ (b - bs) := by
    intro b hb
    have h1 : u b ≤ (1 / 2) ^ (b - bs) := by
      have := hdecay bs hbs.1 (b - bs)
      rw [show bs + (b - bs) = b by omega] at this
      have h2 : u bs * (1 / 2) ^ (b - bs) ≤ 1 * (1 / 2) ^ (b - bs) :=
        mul_le_mul_of_nonneg_right hbs.2 (by positivity)
      linarith
    have := s201_phi_small (hpos b) (by omega : 1 ≤ b - bs) h1
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (s201_phi_pos (hpos b)).le this 22
  -- before `b* - 1`
  have hbefore : ∀ b, 1 ≤ b → b + 2 ≤ bs → g b ≤ ((3 / 4) ^ 22) ^ (bs - 1 - b) := by
    intro b hb hb2
    have h1 := hdecay b hb (bs - 1 - b)
    rw [show b + (bs - 1 - b) = bs - 1 by omega] at h1
    have h2 : 1 < u (bs - 1) := hbs_min _ (by omega) (by omega)
    have h3 : (2 : ℝ) ^ (bs - 1 - b) ≤ u b := by
      have hp : (1 / 2 : ℝ) ^ (bs - 1 - b) * 2 ^ (bs - 1 - b) = 1 := by
        rw [← mul_pow]; norm_num
      have h4 : 1 < u b * (1 / 2) ^ (bs - 1 - b) := lt_of_lt_of_le h2 h1
      have h5 := mul_lt_mul_of_pos_right h4 (pow_pos (two_pos : (0 : ℝ) < 2) (bs - 1 - b))
      rw [mul_assoc, hp, mul_one, one_mul] at h5
      exact h5.le
    have := s201_phi_large h3
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (s201_phi_pos (hpos b)).le this 22
  -- the pair
  have hpairS : ∑ b ∈ S.filter (fun b => bs ≤ b + 1 ∧ b ≤ bs), g b ≤ 1 + (8 / 9) ^ 22 := by
    rcases Nat.lt_or_ge bs 2 with h1 | h2
    · have hsub : S.filter (fun b => bs ≤ b + 1 ∧ b ≤ bs) ⊆ {1} := by
        intro b hb
        obtain ⟨hbS, hb1, hb2⟩ := mem_filter.1 hb
        have := hS b hbS
        simp only [mem_singleton]
        omega
      calc _ ≤ ∑ b ∈ ({1} : Finset ℕ), g b :=
            sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hg0 b
        _ ≤ 1 + (8 / 9) ^ 22 := by
            rw [sum_singleton]; linarith [hg1 1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) 22]
    · have hsub : S.filter (fun b => bs ≤ b + 1 ∧ b ≤ bs) ⊆ {bs - 1, bs} := by
        intro b hb
        obtain ⟨-, hb1, hb2⟩ := mem_filter.1 hb
        simp only [mem_insert, mem_singleton]
        omega
      have hne : bs - 1 ∉ ({bs} : Finset ℕ) := by simp; omega
      calc _ ≤ ∑ b ∈ ({bs - 1, bs} : Finset ℕ), g b :=
            sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hg0 b
        _ = g (bs - 1) + g bs := by rw [sum_insert hne, sum_singleton]
        _ ≤ 1 + (8 / 9) ^ 22 := by
            have hd : u (bs - 1 + 1) ≤ u (bs - 1) / 2 := hdec _ (by omega)
            rw [show bs - 1 + 1 = bs by omega] at hd
            have hp := s201_phi_pair (hpos bs) (v' := u (bs - 1)) (by linarith)
            have := s201_pair_pow (s201_phi_pos (hpos bs)).le (s201_phi_le_one _)
              (s201_phi_pos (hpos (bs - 1))).le (s201_phi_le_one _) hp 22
            simp only [hg]
            linarith
  -- the three parts
  have hA : ∑ b ∈ S.filter (fun b => bs < b), ((33 / 40 : ℝ) ^ 22) ^ (b - bs) ≤
      (33 / 40) ^ 22 / (1 - (33 / 40) ^ 22) :=
    s201_geom_inj (by positivity) (by norm_num) _ (fun b => b - bs)
      (fun b hb b' hb' h => by
        have := (mem_filter.1 hb).2; have := (mem_filter.1 hb').2
        simp only at h; omega)
      (fun b hb => by have := (mem_filter.1 hb).2; omega)
  have hB : ∑ b ∈ S.filter (fun b => b + 2 ≤ bs), ((3 / 4 : ℝ) ^ 22) ^ (bs - 1 - b) ≤
      (3 / 4) ^ 22 / (1 - (3 / 4) ^ 22) :=
    s201_geom_inj (by positivity) (by norm_num) _ (fun b => bs - 1 - b)
      (fun b hb b' hb' h => by
        have := (mem_filter.1 hb).2; have := (mem_filter.1 hb').2
        simp only at h; omega)
      (fun b hb => by have := (mem_filter.1 hb).2; omega)
  have hsplit : ∑ b ∈ S, g b ≤
      ∑ b ∈ S, ((if bs < b then ((33 / 40 : ℝ) ^ 22) ^ (b - bs) else 0) +
        (if b + 2 ≤ bs then ((3 / 4 : ℝ) ^ 22) ^ (bs - 1 - b) else 0) +
        (if bs ≤ b + 1 ∧ b ≤ bs then g b else 0)) := by
    refine sum_le_sum fun b hb => ?_
    have hb1 := hS b hb
    have p1 : (0 : ℝ) ≤ ((33 / 40 : ℝ) ^ 22) ^ (b - bs) := by positivity
    have p2 : (0 : ℝ) ≤ ((3 / 4 : ℝ) ^ 22) ^ (bs - 1 - b) := by positivity
    by_cases h1 : bs < b
    · have h2 : ¬ (b + 2 ≤ bs) := by omega
      have h3 : ¬ (bs ≤ b + 1 ∧ b ≤ bs) := by omega
      simp only [h1, h2, h3, ite_true, ite_false]
      linarith [hafter b h1]
    · by_cases h2 : b + 2 ≤ bs
      · have h3 : ¬ (bs ≤ b + 1 ∧ b ≤ bs) := by omega
        simp only [h1, h2, h3, ite_true, ite_false]
        linarith [hbefore b hb1 h2]
      · have h3 : bs ≤ b + 1 ∧ b ≤ bs := by omega
        simp only [h1, h2, h3, ite_true, ite_false, and_self]
        linarith
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at hsplit
  linarith

/-- The constant of `s201_sum_phi` is at most `1.0915`. -/
lemma s201_sum_phi_num :
    1 + (8 / 9 : ℝ) ^ 22 + (33 / 40) ^ 22 / (1 - (33 / 40) ^ 22) +
      (3 / 4) ^ 22 / (1 - (3 / 4) ^ 22) ≤ 10915 / 10000 := by
  norm_num

end Modal
