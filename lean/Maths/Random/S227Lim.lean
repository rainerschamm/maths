import Maths.Random.S227Bad

/-!
# S227: the failure probability of Lemma 2 as a function of `k` alone

For `n` in the window (`θ₁ k ≤ n 2^{-k} ≤ θ₂ k`, Theorem 223's `Win`) and `k` large (`CondE`),
with `γ = θ₁ wsh - 1 > 0` (the book's `θ > 2^e`, as `wsh = 2^{-e}`) and `m = k + ⌊k/q⌋`,
`q γ ≥ 4`: `eps7 ≤ g7 k` (`eps7_le`) and `g7 → 0` (`g7_tendsto`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset Real Filter Topology
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι}

/-- The majorant. -/
noncomputable def g7 (s : ℕ) (θ₁ θ₂ γ : ℝ) (q k : ℕ) : ℝ :=
  512 * (1 / 2) ^ k / (θ₁ * k) + 128 * 64 ^ s * ((1 / 2) ^ k) ^ 2 / (θ₁ * k) ^ 2 +
    64 * 64 ^ s / (θ₁ * k) ^ 2 + 2 * θ₂ * (k * (1 / 2) ^ k) + 8 * θ₂ / (γ ^ 2 * k) +
    θ₂ * (k * (1 / 2) ^ (k / q)) + s * (1 / 2) ^ k + 2 ^ (s + 1) * 4 ^ (s + 1) / (k : ℝ) ^ 2

lemma wsh_le : wsh e ≤ 1 := shareP_le_one _
lemma wsh_nonneg : 0 ≤ wsh e := shareP_nonneg _
lemma wsh'_le : wsh' e ≤ 1 := shareP_le_one _
lemma wsh'_nonneg : 0 ≤ wsh' e := shareP_nonneg _

variable {n k : ℕ} {θ₁ θ₂ : ℝ}

lemma q64 (s : ℕ) : (64 : ℝ) ^ s = (4 ^ s) ^ 3 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma muW_bounds (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k) :
    k * (θ₁ * wsh e) - (2 + θ₁) * (1 / 2) ^ k * k ≤ muW e n k ∧
      muW e n k ≤ 2 * θ₂ * k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set N := n - (k + s)
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := hc.t1
  have htθ : t ≤ θ₁ / 4 := hc.t2
  have hw0 := wsh_nonneg (e := e); have hw1 := wsh_le (e := e)
  have hw0' := wsh'_nonneg (e := e); have hw1' := wsh'_le (e := e)
  have hpok := pok_ge (d := e.d) hw.k1
  have hpok1 : pok e.d k ≤ 1 := pok_le_one
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hks : ((k + s : ℕ) : ℝ) ≤ 2 * k := hw.ks_le
  have hNle : (N : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (k + s)
  have hNge : (n : ℝ) - 2 * k ≤ N := by
    have : k + s ≤ n := by have := hw.big; omega
    simp only [N]; rw [Nat.cast_sub this]; push_cast at hks ⊢; linarith
  have hlow : θ₁ * k ≤ n * t := hw.low
  have hup : n * t ≤ θ₂ * k := hw.up
  have hqW1 : qW e k ≤ t := by
    unfold qW
    have : (1 - t) * wsh e + t * wsh' e ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left this ht0.le
    simpa [t] using this
  have hqW0 : t * ((1 - t) * wsh e) ≤ qW e k := by
    unfold qW
    have : 0 ≤ t * wsh' e := by positivity
    have := mul_le_mul_of_nonneg_left (show (1 - t) * wsh e ≤ (1 - t) * wsh e + t * wsh' e by
      linarith) ht0.le
    simpa [t] using this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  unfold muW
  constructor
  · have h1 : N * qW e k ≤ N * (qW e k / pok e.d k) := by
      refine mul_le_mul_of_nonneg_left ?_ hN0
      rw [le_div_iff₀ (by linarith)]
      exact mul_le_of_le_one_right qW_nonneg hpok1
    have hNt : θ₁ * k - 2 * k * t ≤ N * t := by nlinarith
    have hA : 0 ≤ θ₁ * k - 2 * k * t := by nlinarith
    have h2 : (θ₁ * k - 2 * k * t) * ((1 - t) * wsh e) ≤ N * qW e k := by
      calc (θ₁ * k - 2 * k * t) * ((1 - t) * wsh e) ≤ N * t * ((1 - t) * wsh e) :=
            mul_le_mul_of_nonneg_right hNt (by nlinarith)
        _ = N * (t * ((1 - t) * wsh e)) := by ring
        _ ≤ N * qW e k := mul_le_mul_of_nonneg_left hqW0 hN0
    have h3 : k * (θ₁ * wsh e) - (2 + θ₁) * t * k ≤
        (θ₁ * k - 2 * k * t) * ((1 - t) * wsh e) := by
      have e1 : (θ₁ * k - 2 * k * t) * ((1 - t) * wsh e) = k * (θ₁ * wsh e) -
          (θ₁ * (k * t) * wsh e + 2 * (k * t) * (wsh e * (1 - t))) := by ring
      have hkt : 0 ≤ k * t := by positivity
      have e2 : θ₁ * (k * t) * wsh e ≤ θ₁ * (k * t) :=
        mul_le_of_le_one_right (by positivity) hw1
      have e3 : wsh e * (1 - t) ≤ 1 := by nlinarith
      have e4 : 2 * (k * t) * (wsh e * (1 - t)) ≤ 2 * (k * t) :=
        mul_le_of_le_one_right (by positivity) e3
      rw [e1]; nlinarith
    linarith
  · have h1 : qW e k / pok e.d k ≤ 2 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h0 : 0 ≤ qW e k / pok e.d k := div_nonneg qW_nonneg (by linarith)
    calc (N : ℝ) * (qW e k / pok e.d k) ≤ n * (2 * t) := mul_le_mul hNle h1 h0 (by positivity)
      _ = 2 * (n * t) := by ring
      _ ≤ 2 * θ₂ * k := by linarith

/-- The tail for the points of `S` seen by `r`. -/
lemma T8_le {k : ℕ} (s : ℕ) (hk : (0 : ℝ) < k) :
    (2 : ℝ) ^ s * (1 - (1 / 2) ^ (1 + s)) ^ k ≤ 2 ^ (s + 1) * 4 ^ (s + 1) / (k : ℝ) ^ 2 := by
  have ha : (0 : ℝ) < (1 / 2) ^ (1 + s) := by positivity
  have ha1 : (1 / 2 : ℝ) ^ (1 + s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h := tail_le (a := (1 / 2) ^ (1 + s)) ha.le ha1 k (X := k * (1 / 2) ^ (1 + s))
    (by positivity) (le_refl _)
  calc (2 : ℝ) ^ s * (1 - (1 / 2) ^ (1 + s)) ^ k ≤
        2 ^ s * (2 / (k * (1 / 2) ^ (1 + s)) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 ^ (s + 1) * 4 ^ (s + 1) / (k : ℝ) ^ 2 := by
        rw [one_div_pow, show (4 : ℝ) ^ (s + 1) = (2 ^ (s + 1)) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num, add_comm 1 s,
          show (2 : ℝ) ^ (s + 1) = 2 ^ s * 2 from pow_succ _ _]
        have : (0 : ℝ) < 2 ^ s := by positivity
        generalize (2 : ℝ) ^ s = a at *
        field_simp

/-- **The failure probability in the window.** -/
lemma eps7_le (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondE (Fintype.card ι) θ₁ k)
    {q : ℕ} (hq : 1 ≤ q) (hγ : 0 < θ₁ * wsh e - 1) (hqγ : 4 ≤ q * (θ₁ * wsh e - 1))
    (htγ : (2 + θ₁) * (1 / 2) ^ k ≤ (θ₁ * wsh e - 1) / 4) :
    ((k + k / q : ℕ) : ℝ) < muW e n k ∧
    eps7 e n k (k + k / q) ≤ g7 (Fintype.card ι) θ₁ θ₂ (θ₁ * wsh e - 1) q k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k with htdef
  set γ := θ₁ * wsh e - 1
  set N := n - (k + s)
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hw.n_pos
  have hlow : θ₁ * k ≤ n * t := hw.low
  have hup : n * t ≤ θ₂ * k := hw.up
  have hNn : (n : ℝ) / 2 ≤ N := hw.N_ge
  have hNle : (N : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (k + s)
  obtain ⟨hμ1, hμ2⟩ := muW_bounds (e := e) hw hc
  have hqr : ((k / q : ℕ) : ℝ) ≤ k / q := Nat.cast_div_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkq : (k : ℝ) / q ≤ k * γ / 4 := by
    rw [div_le_iff₀ hq0]; nlinarith
  have hm : (((k + k / q : ℕ) : ℝ)) ≤ k + k * γ / 4 := by push_cast; linarith
  have hμm : k * γ / 2 ≤ muW e n k - (k + k / q : ℕ) := by
    have : k * (θ₁ * wsh e) = k * (γ + 1) := by simp only [γ]; ring
    nlinarith
  have hγ2 : 0 < k * γ / 2 := by positivity
  refine ⟨by linarith, ?_⟩
  have hq4 : (0 : ℝ) < (1 / 4) ^ s := by positivity
  have hq41 : (1 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hX16 : ((1 / 4 : ℝ) ^ s) ^ 2 * 16 ^ s = 1 := by
    rw [← pow_mul, mul_comm s 2, pow_mul, ← mul_pow]; norm_num
  have h64 : (4 : ℝ) ^ s * 16 ^ s = 64 ^ s := by rw [← mul_pow]; norm_num
  -- 1
  have T1 : (n : ℝ) * (7 / 8) ^ N ≤ 512 * t / (θ₁ * k) := by
    have h := tail_le (a := 1 / 8) (by norm_num) (by norm_num) N (X := n / 16) (by positivity)
      (by linarith)
    rw [show (1 - 1 / 8 : ℝ) = 7 / 8 by norm_num] at h
    calc (n : ℝ) * (7 / 8) ^ N ≤ n * (2 / (n / 16) ^ 2) := mul_le_mul_of_nonneg_left h hn0.le
      _ = 512 / n := by field_simp; ring
      _ ≤ 512 * t / (θ₁ * k) := by
          rw [div_le_div_iff₀ hn0 (by positivity)]; nlinarith
  -- 2
  have T2 : (4 : ℝ) ^ s * (1 - (1 / 4) ^ s / 4) ^ N ≤ 128 * 64 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
    have hX : (n : ℝ) * (1 / 4) ^ s / 8 ≤ N * ((1 / 4) ^ s / 4) := by nlinarith
    have h := tail_le (a := (1 / 4) ^ s / 4) (by positivity) (by linarith) N (by positivity) hX
    calc (4 : ℝ) ^ s * (1 - (1 / 4) ^ s / 4) ^ N ≤
          4 ^ s * (2 / ((n : ℝ) * (1 / 4) ^ s / 8) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 128 * 64 ^ s / (n : ℝ) ^ 2 := by
          rw [one_div_pow, q64]
          have : (0 : ℝ) < 4 ^ s := by positivity
          generalize (4 : ℝ) ^ s = a at *
          field_simp
          ring
      _ ≤ 128 * 64 ^ s * t ^ 2 / (θ₁ * k) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (θ₁ * k) ^ 2 ≤ (n * t) ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
          have h0 : (0 : ℝ) ≤ 128 * 64 ^ s := by positivity
          nlinarith
  -- 3
  have T3 : 2 * (4 : ℝ) ^ s * (1 - t * (1 / 4) ^ s / 2) ^ N ≤ 64 * 64 ^ s / (θ₁ * k) ^ 2 := by
    have hNt : θ₁ * k / 2 ≤ N * t := by nlinarith
    have hX : θ₁ * k * (1 / 4) ^ s / 4 ≤ N * (t * (1 / 4) ^ s / 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hNt hq4.le]
    have ht1 : t ≤ 1 / 4 := hc.t1
    have h := tail_le (a := t * (1 / 4) ^ s / 2) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hq41 ht0.le]) N
      (by positivity) hX
    calc 2 * (4 : ℝ) ^ s * (1 - t * (1 / 4) ^ s / 2) ^ N ≤
          2 * 4 ^ s * (2 / (θ₁ * k * (1 / 4) ^ s / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 64 * 64 ^ s / (θ₁ * k) ^ 2 := by
          rw [one_div_pow, q64]
          have : (0 : ℝ) < 4 ^ s := by positivity
          generalize (4 : ℝ) ^ s = a at *
          field_simp
          ring
  -- 4
  have T4 : (N : ℝ) * (2 * (t * t)) ≤ 2 * θ₂ * (k * t) := by
    calc (N : ℝ) * (2 * (t * t)) ≤ n * (2 * (t * t)) := by gcongr
      _ = 2 * (n * t) * t := by ring
      _ ≤ 2 * (θ₂ * k) * t := by gcongr
      _ = _ := by ring
  -- 5
  have T5 : muW e n k / (muW e n k - (k + k / q : ℕ)) ^ 2 ≤ 8 * θ₂ / (γ ^ 2 * k) := by
    have hsq : (k * γ / 2) ^ 2 ≤ (muW e n k - (k + k / q : ℕ)) ^ 2 :=
      pow_le_pow_left₀ hγ2.le hμm 2
    have hμ0 : 0 ≤ muW e n k := by
      have : (0 : ℝ) ≤ ((k + k / q : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    calc muW e n k / (muW e n k - (k + k / q : ℕ)) ^ 2 ≤ muW e n k / (k * γ / 2) ^ 2 :=
          div_le_div_of_nonneg_left hμ0 (by positivity) hsq
      _ ≤ 2 * θ₂ * k / (k * γ / 2) ^ 2 := by gcongr
      _ = 8 * θ₂ / (γ ^ 2 * k) := by field_simp; ring
  -- 6
  have T6 : (N : ℝ) * (1 / 2) ^ (k + k / q) ≤ θ₂ * (k * (1 / 2) ^ (k / q)) := by
    rw [pow_add]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k / q) := by positivity
    calc (N : ℝ) * (t * (1 / 2) ^ (k / q)) ≤ n * (t * (1 / 2) ^ (k / q)) := by gcongr
      _ = (n * t) * (1 / 2) ^ (k / q) := by ring
      _ ≤ (θ₂ * k) * (1 / 2) ^ (k / q) := by gcongr
      _ = _ := by ring
  -- 8
  have T8 := T8_le (k := k) s hk
  have key : eps7 e n k (k + k / q) = n * (7 / 8) ^ N + 4 ^ s * (1 - (1 / 4) ^ s / 4) ^ N +
      2 * 4 ^ s * (1 - t * (1 / 4) ^ s / 2) ^ N + N * (2 * (t * t)) +
      muW e n k / (muW e n k - (k + k / q : ℕ)) ^ 2 + N * (1 / 2) ^ (k + k / q) + s * t +
      2 ^ s * (1 - (1 / 2) ^ (1 + s)) ^ k := rfl
  have key2 : g7 s θ₁ θ₂ γ q k = 512 * t / (θ₁ * k) + 128 * 64 ^ s * t ^ 2 / (θ₁ * k) ^ 2 +
      64 * 64 ^ s / (θ₁ * k) ^ 2 + 2 * θ₂ * (k * t) + 8 * θ₂ / (γ ^ 2 * k) +
      θ₂ * (k * (1 / 2) ^ (k / q)) + s * t + 2 ^ (s + 1) * 4 ^ (s + 1) / (k : ℝ) ^ 2 := rfl
  rw [key, key2]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add T1 T2) T3) T4) T5) T6) le_rfl) T8

lemma g7_tendsto (s : ℕ) (θ₁ θ₂ γ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (g7 s θ₁ θ₂ γ q) atTop (𝓝 0) := by
  have ht := tendsto_t
  have h1 := (ht.mul (tendsto_inv_k 1)).const_mul (512 / θ₁)
  have h2 := ((ht.pow 2).mul (tendsto_inv_sq_k 1)).const_mul (128 * 64 ^ s / θ₁ ^ 2)
  have h3 := tendsto_inv_sq_k (64 * 64 ^ s / θ₁ ^ 2)
  have h4 := (tendsto_kt 1).const_mul (2 * θ₂)
  have h5 := tendsto_inv_k (8 * θ₂ / γ ^ 2)
  have h6 := (tendsto_k_half_div hq).const_mul θ₂
  have h7 := ht.const_mul (s : ℝ)
  have h8 := tendsto_inv_sq_k (2 ^ (s + 1) * 4 ^ (s + 1))
  simp only [pow_one, zero_pow two_ne_zero, mul_zero] at h1 h2 h4 h6 h7
  have := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  unfold g7
  by_cases hk : (k : ℝ) = 0
  · simp [hk]
  · field_simp

end Modal.S227
