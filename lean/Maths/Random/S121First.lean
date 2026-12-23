import Maths.Random.S121Part

/-!
# S121, part 7: the sizes and the first moment of Theorem 121

The sizes: `|R| = |Q| = r`, `|S| = r - 1`, `|T| = t` with `r = s062c30639 n` (so that
`n 2^{-r} ∈ [L/√2, √2 L]`), `t = ⌊0.9 L⌋`, and `M = ⌈L⌉`.

* `s121_card_A`: `|A| = r² + 2r(r-1) + t(r-1)`.
* `s121_pi`: `Pr(G_ω) ≥ 2^{-|A|} ι e₀^{n-u}` with `ι = (1 - 3L/n)^{3u} (1 - 2^{-t})^u`, and
  `s121_ι_tendsto`: `ι → 1`.
* `s121_Elow_ev`: the first moment is at least `e^{0.91 L - 20(1 + ln L) - 30}`: the exponent is
  `L (3.9 + 1.9 ln 2 + 3.9 ln ρ - 4ρ)` up to `O(ln L)`, `ρ = n 2^{-r}/L ∈ [1/√2, √2]`, which is
  at least `0.91 L` by concavity (the book's exponent, with `|T| = 0.9L`).
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## The sizes -/

/-- `r`. -/
noncomputable def s121r (n : ℕ) : ℕ := s062c30639 n
/-- `t = ⌊0.9 L⌋`. -/
noncomputable def s121t (n : ℕ) : ℕ := ⌊9 / 10 * s059L n⌋₊
/-- `M = ⌈L⌉`. -/
noncomputable def s121M (n : ℕ) : ℕ := s062j30639 n

/-- The data at size `n`. -/
noncomputable def s121Dn (n : ℕ) : S062Data n 4 3 := s121D s120P n (s121s (s121r n) (s121t n))

/-- `|A|`. -/
def s121α (r t : ℕ) : ℕ := r * r + (r - 1) * r + r * (r - 1) + t * (r - 1)

lemma s121_sum_s (r t : ℕ) : ∑ a, s121s r t a = r + r + (r - 1) + t := by
  simp [s121s, Fin.sum_univ_four]

/-- `ι`. -/
noncomputable def s121ι (n : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (3 * ∑ a, s121s (s121r n) (s121t n) a) *
    (1 - (1 - 1 / 2 : ℝ) ^ s121t n) ^ (∑ a, s121s (s121r n) (s121t n) a)

lemma s121_sizes : ∀ᶠ n : ℕ in atTop,
    128 ≤ s059L n ∧ 1 ≤ n ∧ 64 * s059L n ^ 3 ≤ n ∧
    2 ≤ s121r n ∧ (s121r n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (1 + Real.log (s059L n)) ≤ s121r n ∧
    √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s121r n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s121r n ≤ √2 * s059L n ∧
    1 ≤ s121t n ∧ 9 / 10 * s059L n - 1 ≤ s121t n ∧ (s121t n : ℝ) ≤ 9 / 10 * s059L n ∧
    s059L n ≤ s121M n ∧ (s121M n : ℝ) < s059L n + 1 ∧
    s121r n ≤ s121M n ∧ 3 * s121M n ≤ 4 * s121r n ∧
    s121r n + s121r n + (s121r n - 1) + s121t n ≤ 4 * s121M n := by
  have hlog : ∀ᶠ n : ℕ in atTop, 8 * Real.log (s059L n) + 12 ≤ s059L n := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / 16) (by norm_num)
    have h2 := s059_tendsto_L.eventually h
    filter_upwards [h2, s059_tendsto_L.eventually_ge_atTop 200] with n h hL
    have h0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ s059L n)]
      at h
    linarith
  filter_upwards [s062_sizes30639, s059_eventually_L3, hlog] with n hs hL3 hlog
  obtain ⟨-, ⟨-, c2, c3, c4, c5⟩, -, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, hnL, -, -⟩ := hL3
  have hl0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
  set L := s059L n
  have ht1 : 9 / 10 * L - 1 < (s121t n : ℝ) := Nat.sub_one_lt_floor _
  have ht2 : (s121t n : ℝ) ≤ 9 / 10 * L := Nat.floor_le (by linarith)
  have hr2 : (2 : ℝ) ≤ s121r n := by unfold s121r; linarith
  have hM : 3 * s121M n ≤ 4 * s121r n := by
    have : (3 * s121M n : ℝ) ≤ 4 * s121r n := by
      unfold s121M s121r; linarith
    exact_mod_cast this
  have hrM : s121r n ≤ s121M n := by
    have : (s121r n : ℝ) ≤ s121M n := by unfold s121M s121r; linarith
    exact_mod_cast this
  have hr1 : 1 ≤ s121r n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ s121r n)
  have hsum : s121r n + s121r n + (s121r n - 1) + s121t n ≤ 4 * s121M n := by
    have : ((s121r n + s121r n + (s121r n - 1) + s121t n : ℕ) : ℝ) ≤ 4 * s121M n := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hr1]
      unfold s121M s121r at *; simp only [Nat.cast_one]; linarith
    exact_mod_cast this
  refine ⟨hL, hn, hnL, by exact_mod_cast hr2, c2, by unfold s121r; linarith, c4, c5, ?_, ht1.le,
    ht2, j1, j2,
    hrM, hM, hsum⟩
  have : (1 : ℝ) ≤ s121t n := by
    have : (0 : ℝ) < s121t n := by linarith
    have h : 0 < s121t n := by exact_mod_cast this
    exact_mod_cast h
  exact_mod_cast this

/-! ## `|A|` and `Pr(G_ω)` -/

lemma s121_cell_self {n : ℕ} {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (i j : Fin 4) :
    s120Cell ω ω i j = if i = j then s i else 0 := by
  have hc := (s062_mem_cfg.1 hω).1
  have hd := (s062_mem_cfg.1 hω).2
  unfold s120Cell
  split_ifs with h
  · subst h; rw [inter_self, hc]
  · rw [Finset.disjoint_iff_inter_eq_empty.1 (hd i j h), card_empty]

theorem s121_card_A {n r t : ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s121s r t)) :
    (s120Forb s120P ω).card = s121α r t := by
  have hd := (s062_mem_cfg.1 hω).2
  have h := s120_card_forb_inter s120P_inj (ω := ω) (ω' := ω) hd hd
  rw [inter_self] at h
  rw [h]
  simp only [s120Lam, Fin.sum_univ_four, s121_cell_self hω]
  simp [s120P, s121s, s121α]

/-- `2^{-s} ≤ 3L/n` for the requirement sets. -/
lemma s121_eps : ∀ᶠ n : ℕ in atTop, ∀ r' : Fin 3,
    (1 - 1 / 2 : ℝ) ^ s121s (s121r n) (s121t n) r'.castSucc ≤ 3 * s059L n / n := by
  filter_upwards [s121_sizes] with n hs
  obtain ⟨hL, hn, -, hr2, -, -, -, c5, -⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have e : (1 / 2 : ℝ) ^ s121r n = (1 / 2 : ℝ) ^ (s121r n - 1) / 2 := by
    rw [show s121r n = s121r n - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]; ring
  intro r'
  rw [hq, le_div_iff₀ hn0]
  fin_cases r'
  · change (1 / 2 : ℝ) ^ s121r n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s121r n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ (s121r n - 1) * n ≤ 3 * s059L n
    rw [e] at c5
    nlinarith

/-- **The probability of one configuration.** -/
lemma s121_pi : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s121Dn n).s,
    (1 - 1 / 2 : ℝ) ^ s121α (s121r n) (s121t n) * s121ι n *
      s062e0 (1 - 1 / 2) (s121Dn n).s (s121Dn n).rq ^ (n - ∑ a, (s121Dn n).s a) ≤
        pr (1 / 2) ((s121Dn n).Good ω) := by
  filter_upwards [s121_eps, s121_sizes] with n hε hs
  obtain ⟨hL, hn, hnL, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro ω hω
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h := s121_pr_ge (P := s120P) (by decide) hω hε (by positivity)
    (by rw [div_le_one hn0]; nlinarith)
  rw [s121_card_A hω] at h
  exact h

/-- **`ι → 1`.** -/
lemma s121_ι_tendsto : Tendsto s121ι atTop (𝓝 1) := by
  have h1 := s062_tendsto_L_pow 2 (b := 1) one_pos 45
  have h2 := s062_tendsto_L_pow 1 (b := 9 / 10) (by norm_num) 10
  have hlim : Tendsto (fun n : ℕ => (1 - 45 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
      (1 - 10 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 10 * s059L n))))) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s121_sizes, s062_ev_small 2 (b := 1) one_pos 45 (c := 1 / 2) (by norm_num),
      s062_ev_small 1 (b := 9 / 10) (by norm_num) 10 (c := 1 / 2) (by norm_num)] with n hs e1 e2
    obtain ⟨hL, hn, hnL, -, -, -, -, -, -, ht1, -, -, j2, -, -, hsum⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    set u := ∑ a, s121s (s121r n) (s121t n) a
    have hu : (u : ℝ) ≤ 4 * s059L n + 4 := by
      have : u ≤ 4 * s121M n := by simp only [u, s121_sum_s]; exact hsum
      have : (u : ℝ) ≤ 4 * s121M n := by exact_mod_cast this
      linarith
    have hu0 : (0 : ℝ) ≤ u := by positivity
    -- the first factor
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hA := Modal.S045.one_sub_pow_ge hx (3 * u)
    have hA' : 1 - 45 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤
        1 - ((3 * u : ℕ) : ℝ) * (3 * s059L n / n) := by
      rw [one_mul, ← hinv]
      push_cast
      have : (3 * (u : ℝ)) * (3 * s059L n / n) ≤ 3 * (5 * s059L n) * (3 * s059L n / n) := by
        gcongr; linarith
      have e : 3 * (5 * s059L n) * (3 * s059L n / n) = 45 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by
        ring
      linarith
    -- the second factor
    have ht : (1 - 1 / 2 : ℝ) ^ s121t n ≤ 2 * (2 : ℝ) ^ (-(9 / 10 * s059L n)) := by
      have := s062_half_pow_le (i := s121t n) (x := 9 / 10 * s059L n - 1) (by linarith)
      refine this.trans (le_of_eq ?_)
      rw [show -(9 / 10 * s059L n - 1) = -(9 / 10 * s059L n) + 1 by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have ht1' : (1 - 1 / 2 : ℝ) ^ s121t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hB := Modal.S045.one_sub_pow_ge ht1' u
    have hB' : 1 - 10 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 10 * s059L n))) ≤
        1 - (u : ℝ) * (1 - 1 / 2 : ℝ) ^ s121t n := by
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 10 * s059L n)) := by positivity
      have : (u : ℝ) * (1 - 1 / 2 : ℝ) ^ s121t n ≤ (5 * s059L n) * (2 * (2 : ℝ) ^ (-(9 / 10 *
          s059L n))) := mul_le_mul (by linarith) ht (by positivity) (by linarith)
      rw [pow_one]; linarith
    have hP1 : 0 ≤ 1 - 45 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by linarith
    unfold s121ι
    exact mul_le_mul (hA'.trans hA) (hB'.trans hB) (by linarith) (by
      have : 0 ≤ 1 - 3 * s059L n / n := by linarith
      positivity)
  · filter_upwards [s121_sizes] with n hs
    obtain ⟨hL, hn, hnL, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have hx : 3 * s059L n / n ≤ 1 := by rw [div_le_one hn0]; nlinarith
    have hx0 : 0 ≤ 3 * s059L n / n := by positivity
    unfold s121ι
    have h1 : (1 - 3 * s059L n / n) ^ (3 * ∑ a, s121s (s121r n) (s121t n) a) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - (1 - 1 / 2 : ℝ) ^ s121t n) ^ (∑ a, s121s (s121r n) (s121t n) a) ≤ 1 :=
      pow_le_one₀ (by
        have : (1 - 1 / 2 : ℝ) ^ s121t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (by
        have : 0 ≤ (1 - 1 / 2 : ℝ) ^ s121t n := by positivity
        linarith)
    have h0 : 0 ≤ (1 - (1 - 1 / 2 : ℝ) ^ s121t n) ^ (∑ a, s121s (s121r n) (s121t n) a) := by
      have : (1 - 1 / 2 : ℝ) ^ s121t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) _
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h0 (by norm_num)
      _ = 1 := by norm_num

end Modal.Random
