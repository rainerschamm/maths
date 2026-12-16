import Maths.Random.S064Asym

/-!
# S64 = Theorem 64 (an anchor with a seed without a loop), monograph Theorem 6.28

Source: `thesis/statements/064-anchor-with-seed.md`, monograph chapter 6 (`\stno{64}`).

**Statement** (`S064`): at `p = 1/2`, a frame whose points are a central point `x` and the
non-central points `y, h, s, c` with
(I1) `h` a host for `y`, (I2) among `h, s, c` the only absent arrows `c → s` and the loop at `s`,
(I3) `y → s` and `y → c` (`S064Hyp`), is present. The loop at `y` and the arrows `s → y`,
`c → y` are free. `S064_codes`: the five-point frames 15163, 15227, 16187, 30167, 30205 of the
statement file satisfy the hypotheses (`decide`) and are present.

## Proof (`Maths/Random/S064*.lean`), and how it differs from the book's

The configurations are the book's: `ω = (S, C, {v})` with `|S| = k`, `|C| = c`; `G_ω` is
(h1)–(h6) (`s064Good`); the partition is the book's (`s064_partition`, Lemma 38 via
`s059_mapsOnto`), on an event `s064Ev` that plays the role of `E_*` (at least `k + c + 1` points
`z ≠ v` with `w → z → v`, and as many with `w → z ↛ v`, for all `v, w`; failure probability
`≤ 2 n^{k+c+3} (3/4)^{n-k-c-3} → 0`). Differences:

* **The second moment is the generic one of S79** (`s079_present_half`), in a copy that allows
  prescribed arrows to be *present* (`S064Valid`, `s064_present_half`, `Maths/Random/S064Gen.lean`;
  at `p = 1/2` prescribing the state of a set of arrows has probability `2^{-|K|}` whatever the
  states). The far pairs are those with `|S ∩ S'| + 2 ≤ (31/32)(L + 1)`, with the bound
  `|A ∩ A'| ≤ (|S ∩ S'| + 2) |U ∩ U'|` (`s064_Λ`; the book's (3) in a cruder form). So the book's
  range I and most of range II are covered by the generic far-pair bound.
* **The close pairs** (`|S ∩ S'| ≥ i₀ = ⌊(31/32)(L + 1)⌋ - 1`, `s064_close`): at most one
  class for each `(S', v')` (`C' = Z(S') \ S'`); the diagonal; the same seed with another anchor
  (`2^{-k}` for the arrows `S → v'`); another seed by the book's cost arrows (`s062_card_close`)
  and the elementary-symmetric bound, `∑ ≤ n κ · 2ρ` with `ρ = O(L² n^{-15/16})`. Hence
  `Cl = O(L² n^{1/16})`.
* **The sizes**: `U = n 2^{-k} ∈ (L, 2L]` (the book: `(√2 L, 2√2 L]`) and `c = ⌈L⌉ + 1` (as in the
  book). The first moment is bounded by `s200_log_EW_ge'` and `log a ≥ 1 - 1/a`:
  `E_low ≥ e^{L/5}` (the book: `≥ n^{0.8}`; here the exponent `1 - ln 2 ≈ 0.31` per `L`, in place
  of the book's `Φ₁(γ) - ln 2 ≥ 0.557`). `Cl / E_low → 0` (`s064_ClE`).

Not formalised: the book's exact constants (`n^{0.8}`) and its three-range split; the rate.
Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- `4 L ≤ n` from `L² 2^{-L/4} ≤ 10^{-4}`. -/
lemma s064_four_L {n : ℕ} (hn : 1 ≤ n) (hL : 10000 ≤ s059L n)
    (hsmall : s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) ≤ 1 / 10000) : 4 * s059L n ≤ n := by
  have hnL : (2 : ℝ) ^ s059L n = n := s059_two_pow_L hn
  have h1 : (2 : ℝ) ^ (s059L n / 4) ≤ n := by
    rw [← hnL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp : (2 : ℝ) ^ (-(s059L n / 4)) * (2 : ℝ) ^ (s059L n / 4) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have : s059L n ^ 2 ≤ (2 : ℝ) ^ (s059L n / 4) := by
    calc s059L n ^ 2 = s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) *
          (2 : ℝ) ^ (s059L n / 4) := by rw [mul_assoc, hp, mul_one]
      _ ≤ 1 * (2 : ℝ) ^ (s059L n / 4) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  nlinarith

/-- The sizes: `1 ≤ k`, `1 ≤ c` and `k + c + 1 ≤ 4 L`, eventually. -/
lemma s064_kc : ∀ᶠ n : ℕ in atTop, 1 ≤ s064k n ∧ 1 ≤ s064c n ∧
    ((s064k n + s064c n + 1 : ℕ) : ℝ) ≤ 4 * s059L n := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨-, hL, hk1, hkL, -, -, -, hc1, hc2, -, -, -⟩ := hs
  refine ⟨hk1, ?_, by push_cast; linarith⟩
  have : (1 : ℝ) ≤ s064c n := by linarith
  exact_mod_cast this

/-- **The count of Theorem 64, for any partition step**: if on the event `Ev n` every good
configuration gives an `ℱ`-partition, and `Pr(¬ Ev n) → 0`, then `ℱ` is present at `p = 1/2`.
(Used for Theorem 64 and for Theorem 83 (a).) -/
theorem s064_present_gen {F : Type*} (RF : F → F → Prop) (b₁ b₂ ℓ : Bool)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ xs, ∀ ω ∈ s062Cfg n (s064s (s064k n) (s064c n)),
      s064Good b₁ b₂ ℓ ω xs → Ev n xs → Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ Ev n xs)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  refine s064_present_half (m := 3) (R := 2) RF
    (fun n => s064D n b₁ b₂ ℓ (s064k n) (s064c n))
    Ev
    (fun n => (s064k n + s064c n) * (s064k n + 1) + 1)
    (fun n => s064ι (s064k n) (s064c n))
    (fun n => s064Cl n (s064k n) (s064c n) (s064i₀ n))
    (fun n ω ω' => ((ω 0 ∩ ω' 0).card + 2 : ℝ) ≤ 31 / 32 * (s059L n + 1))
    (K := 3) (by norm_num)
    (Eventually.of_forall fun n => s064_valid b₁ b₂ ℓ)
    (Eventually.of_forall fun n ω hω => s064_card_A hω) ?_ s064_ι_tendsto ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (s064_ClE b₁ b₂ ℓ) hmap hEv
  · -- `ι > 0`
    filter_upwards [s064_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n h1
    exact h1
  · -- the probability of one configuration
    filter_upwards [s064_sizes] with n hs ω hω
    obtain ⟨hn, hL, hk1, hkL, -, -, -, hc1, hc2, -, -, hsmall⟩ := hs
    have : ((s064k n + s064c n + 1 : ℕ) : ℝ) ≤ n := by
      have := s064_four_L hn hL hsmall
      push_cast; linarith
    exact s064_hπ b₁ b₂ ℓ (by exact_mod_cast this) hω
  · -- `t ≤ 3 L`
    filter_upwards [s064_sizes] with n hs
    obtain ⟨-, hL, -, hkL, -, -, -, -, hc2, -, -, -⟩ := hs
    show ((∑ a, s064s (s064k n) (s064c n) a : ℕ) : ℝ) ≤ 3 * s059L n
    rw [s064_sum_s]; push_cast; linarith
  · -- the outside requirements
    filter_upwards [s064_sizes] with n hs r
    obtain ⟨hn, hL, -, -, -, -, hU2, -, -, -, hc3, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    fin_cases r
    · show (1 - 1 / 2 : ℝ) ^ s064k n ≤ 3 * s059L n / n
      rw [le_div_iff₀ hn0]; norm_num; nlinarith
    · show (1 - 1 / 2 : ℝ) ^ s064c n ≤ 3 * s059L n / n
      rw [le_div_iff₀ hn0]; norm_num; nlinarith
  · -- the far pairs
    filter_upwards [s064_sizes] with n hs ω hω ω' hω' hfar
    obtain ⟨-, hL, -⟩ := hs
    have hΛ := s064_Λ hω hω'
    set i := (ω 0 ∩ ω' 0).card
    set u := (s062U ω ∩ s062U ω').card
    have h1 : (2 : ℝ) ^ (s064A ω ∩ s064A ω').card ≤ ((2 : ℝ) ^ (i + 2)) ^ u := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hΛ
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ u)
    unfold s079θ
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hfar)
  · -- `Cl ≥ 0`
    refine Eventually.of_forall fun n => ?_
    unfold s064Cl
    have := s064_κ_nonneg (s064k n) (s064c n)
    have := s064_ρ_nonneg n (s064k n) (s064c n) (s064i₀ n)
    positivity
  · -- the close pairs
    filter_upwards [s064_sizes, s064_Cl_le] with n hs hCl ω hω
    obtain ⟨hn, hL, hk1, hkL, -, -, -, hc1, hc2, -, -, hsmall⟩ := hs
    have hc1' : 1 ≤ s064c n := by
      have : (1 : ℝ) ≤ s064c n := by linarith
      exact_mod_cast this
    have hnk : 2 * s064k n + s064c n ≤ n := by
      have := s064_four_L hn hL hsmall
      have : ((2 * s064k n + s064c n : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    refine le_trans ?_ (s064_close (b₁ := b₁) (b₂ := b₂) (ℓ := ℓ) hω hk1 hc1' hnk (s064i₀ n)
      hCl.1)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      pr_nonneg (by norm_num) (by norm_num) _
    intro ω' hω'
    obtain ⟨hω'c, hnf⟩ := mem_filter.1 hω'
    refine mem_filter.2 ⟨hω'c, ?_⟩
    push Not at hnf
    have hx0 : 0 ≤ 31 / 32 * (s059L n + 1) := by positivity
    have h1 : (⌊31 / 32 * (s059L n + 1)⌋₊ : ℝ) < (ω 0 ∩ ω' 0).card + 2 :=
      lt_of_le_of_lt (Nat.floor_le hx0) hnf
    have h2 : ⌊31 / 32 * (s059L n + 1)⌋₊ < (ω 0 ∩ ω' 0).card + 2 := by exact_mod_cast h1
    unfold s064i₀; omega
  · -- `E_low > 0`
    filter_upwards [s064_Elow_ge b₁ b₂ ℓ] with n hE
    exact lt_of_lt_of_le (Real.exp_pos _) hE

/-- **Theorem 64**: under (I1)–(I3), the frame is present at `p = 1/2`. -/
theorem S064 {X : Type*} {RF : X → X → Prop} {x y h s c : X} (H : S064Hyp RF x y h s c) :
    Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF c y ↔ b = true) := ⟨decide (RF c y), by simp⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  refine s064_present_gen RF b₁ b₂ ℓ (fun n xs => s064Ev (s064k n + s064c n + 1) xs) ?_ ?_
  · -- the partition
    filter_upwards [s064_kc] with n hs xs ω hω hG hE
    exact s064_partition H hb₁ hb₂ hℓ hs.1 hs.2.1 hω hG hE
  · -- the event `Ev`
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s064_notEv_tendsto (fun n => s064k n + s064c n + 1) (by
        filter_upwards [s064_kc] with n hs; exact hs.2.2))
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _

/-! ## The five frames of the statement file -/

/-- The hypotheses (I1)–(I3) for the five-point frames 15163, 15227, 16187, 30167, 30205
(central point `none`, `y, h, s, c` as listed). -/
theorem S064_hyp_codes :
    S064Hyp (s017codeFrame 4 15163) none (some 2) (some 0) (some 3) (some 1) ∧
    S064Hyp (s017codeFrame 4 15227) none (some 2) (some 0) (some 3) (some 1) ∧
    S064Hyp (s017codeFrame 4 16187) none (some 2) (some 0) (some 3) (some 1) ∧
    S064Hyp (s017codeFrame 4 30167) none (some 3) (some 0) (some 1) (some 2) ∧
    S064Hyp (s017codeFrame 4 30205) none (some 1) (some 0) (some 3) (some 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> (try unfold s017IsHost) <;>
    (try unfold IsCentral) <;> decide

/-- **The five frames are present at `p = 1/2`.** -/
theorem S064_codes :
    Modal.Present (1 / 2) (s017codeFrame 4 15163) ∧ Modal.Present (1 / 2) (s017codeFrame 4 15227) ∧
    Modal.Present (1 / 2) (s017codeFrame 4 16187) ∧ Modal.Present (1 / 2) (s017codeFrame 4 30167) ∧
    Modal.Present (1 / 2) (s017codeFrame 4 30205) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S064_hyp_codes
  exact ⟨S064 h1, S064 h2, S064 h3, S064 h4, S064 h5⟩

end Modal.Random
