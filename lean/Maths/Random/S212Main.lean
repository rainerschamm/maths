import Maths.Random.S212LimE2

/-!
# S212: the bound along `n_k`

`S212_prob_ge`: for all large `k`, `Pr(𝒢_{n_k} ↠ ℱ_x) ≥ 1/16640`
(`= (1/16)²/65`: `ε ≤ 1/16`, so `E[W] ≥ E[Z]/16`, and `E[Z²] ≤ 65 E[Z]²`).
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

lemma two_pow_le_nk {k : ℕ} (hk : 1 ≤ k) : 2 ^ k + k + 2 ≤ nk k := by
  have h := nk_ge_nat k
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h3 : 2 ^ k + k + 2 ≤ 5 * (k * 2 ^ k) := by nlinarith
  rw [mul_assoc] at h
  omega

/-- **The probability of an `ℱ_x`-partition along `n_k`.** -/
theorem S212_prob_ge : ∀ᶠ k : ℕ in atTop,
    (1 / 16640 : ℝ) ≤ prob (1 / 2) (fun E : Config (nk k) => MapsOnto (rel E) Fx) := by
  have hB := Bnd_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [eventually_ge_atTop 40, parOk_eventually, ratio_eventually, hB]
    with k hk hP hR hBk
  have hε : epsTot (nk k) k (Nk k) (parK k) ≤ 1 / 16 := (eps_le_Bnd hk).trans hBk
  have hn := two_pow_le_nk (k := k) (by omega)
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hn1 : k + 2 ≤ nk k := by omega
  have hn2 : 2 ^ k ≤ nk k := by omega
  have hfix := fixed_bound (n := nk k) (k := k) (q := 2 ^ k) hn1 hn2
    Nat.one_le_two_pow (parK k) hP (le_trans hε (by norm_num))
  rw [card_Cfg hn2] at hfix
  set X : ℝ := (((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) : ℝ) * P0 (nk k) k
  have hP0 : 0 < P0 (nk k) k := by unfold P0; have := beta_pos' k; positivity
  have hC : 0 < (((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) : ℝ) := by
    have h1 : 0 < (nk k - 2 ^ k).choose k := Nat.choose_pos (by omega)
    have h2 : 0 < 2 ^ k * (2 ^ k - 1) := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 2 ^ k - 1 := by omega
      positivity
    exact_mod_cast Nat.mul_pos h1 h2
  have hX : 0 < X := mul_pos hC hP0
  have hpr := pr_nonneg (p := (1 / 2 : ℝ)) (ι := Fin (nk k) × Fin (nk k)) (by norm_num)
    (by norm_num) (fun _ => True)
  have hprob0 : 0 ≤ prob (1 / 2) (fun E : Config (nk k) => MapsOnto (rel E) Fx) := by
    rw [prob_eq_pr]; exact pr_nonneg (by norm_num) (by norm_num) _
  -- `((1/8 - ε) X)² ≤ Pr · 65 X²`
  have hR' : (((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) : ℝ) *
      ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((nk k - k).choose (k - i) : ℝ) *
        Bsum (nk k) k (2 ^ k) i ≤ 65 * X ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR hC.le
    calc _ ≤ (((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) : ℝ) *
          (65 * ((((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) : ℝ) *
            P0 (nk k) k ^ 2)) := this
      _ = 65 * X ^ 2 := by simp only [X]; ring
  have h1 : ((1 / 8 - epsTot (nk k) k (Nk k) (parK k)) * X) ^ 2 ≤
      prob (1 / 2) (fun E : Config (nk k) => MapsOnto (rel E) Fx) * (65 * X ^ 2) :=
    hfix.trans (mul_le_mul_of_nonneg_left hR' hprob0)
  have h2 : (X / 16) ^ 2 ≤ ((1 / 8 - epsTot (nk k) k (Nk k) (parK k)) * X) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have h3 : (X / 16) ^ 2 ≤ prob (1 / 2) (fun E : Config (nk k) => MapsOnto (rel E) Fx) *
      (65 * X ^ 2) := h2.trans h1
  have hX2 : 0 < X ^ 2 := by positivity
  nlinarith

lemma nk_tendsto : Tendsto nk atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  have := two_pow_le_nk hk
  have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [id]; omega

/-- **`ℱ_x` is not absent.** -/
theorem S212_not_absent : ¬ Absent (1 / 2) Fx := by
  intro h
  have h' := h.comp nk_tendsto
  have hev := h'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16640))
  obtain ⟨k, h1, h2⟩ := (S212_prob_ge.and hev).exists
  simp only [Function.comp] at h2
  linarith

end Modal.S212
