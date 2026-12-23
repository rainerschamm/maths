import Maths.Random.S112Prob

/-!
# S112, part 4: the bound for the failure event at the chosen sizes

`s112_eps_le`: with `L = log₂ n`, `k ≤ L`, `c ≈ 2L/5`, `n 2^{-k} ≥ 6L/5`, block lower bounds
`ℓ = n/(200(m+1))` and `ℓ0 = 49n/50`, and `2^{L/5} ≥ 1600 (m+1) L`, the bound `s112eps` of
`Maths/Random/S112Prob.lean` is at most `s112B m n = (5L + 2400 m (m+1) + m + 8) 2^{-L/20} +
144/L`. `s112_card_W`, `s112_card_Big`: the sizes of the blocks.
-/

namespace Modal.Random

open Finset Real

variable {m n : ℕ}

lemma s112_card_W {w : ℕ} (t : Fin m) (_h : (t.val + 1) * w ≤ n) :
    (s112W (n := n) w t).card = w := by
  have e : (s112W (n := n) w t).map Fin.valEmbedding =
      Finset.Ico (t.val * w) ((t.val + 1) * w) := by
    ext j
    simp only [mem_map, Fin.valEmbedding_apply, mem_Ico, s112_mem_W]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← card_map, e, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]

lemma s112_card_Big {w : ℕ} : (s112Big (n := n) m w).card = n - m * w := by
  have e : (s112Big (n := n) m w).map Fin.valEmbedding = Finset.Ico (m * w) n := by
    ext j
    simp only [mem_map, Fin.valEmbedding_apply, mem_Ico, s112_mem_Big]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.isLt⟩
    · intro hj; exact ⟨⟨j, hj.2⟩, hj.1, rfl⟩
  rw [← card_map, e, Nat.card_Ico]

lemma s112_card_sdiff_ge (W X : Finset (Fin n)) : (W.card : ℝ) - X.card ≤ (W \ X).card := by
  have h := card_sdiff_add_card_inter W X
  have h2 := card_le_card (inter_subset_right : W ∩ X ⊆ X)
  have : ((W \ X).card : ℝ) + (W ∩ X).card = W.card := by exact_mod_cast h
  have : ((W ∩ X).card : ℝ) ≤ X.card := by exact_mod_cast h2
  linarith

/-- The bound at the chosen sizes. -/
noncomputable def s112B (m n : ℕ) : ℝ :=
  (5 * s059L n + 12 * m * (200 * (m + 1)) + m + 8) * (2 : ℝ) ^ (-(1 / 20 * s059L n)) +
    144 / s059L n

set_option maxHeartbeats 2000000 in
-- long chains of real inequalities (linarith, nlinarith)
lemma s112_eps_le {k c : ℕ} (hn : 1 ≤ n) (hL1 : 1 ≤ s059L n)
    (hW : 8 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 5))
    (hk1 : 1 ≤ k) (hkL : (k : ℝ) ≤ s059L n) (hcL : (c : ℝ) ≤ 2 / 5 * s059L n)
    (hcL' : 2 / 5 * s059L n - 1 ≤ c) (hU : 6 / 5 * s059L n ≤ n * (1 / 2 : ℝ) ^ k) :
    s112eps n m k c ((n : ℝ) / (200 * ((m : ℝ) + 1))) (49 / 50 * n) ≤ s112B m n := by
  unfold s112eps s112eps1 s112B
  have hNL := s059_two_pow_L hn
  set L := s059L n with hLdef
  set N : ℝ := (n : ℝ) with hNdef
  set A : ℝ := 200 * ((m : ℝ) + 1) with hAdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 200 ≤ A := by rw [hAdef]; linarith
  have hL0 : 0 < L := by linarith
  set W5 : ℝ := (2 : ℝ) ^ (L / 5) with hW5def
  set v : ℝ := (2 : ℝ) ^ (-(2 / 5 * L)) with hvdef
  set u : ℝ := (2 : ℝ) ^ (-(1 / 20 * L)) with hudef
  have hv0 : 0 < v := by positivity
  have hu0 : 0 < u := by positivity
  have hW50 : 0 < W5 := by positivity
  have hNvv : N * v * v = W5 := by
    rw [← hNL, hvdef, hW5def, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]; ring_nf
  have hW5u : 1 ≤ W5 * u := by
    rw [hW5def, hudef, ← rpow_add (by norm_num)]
    exact one_le_rpow (by norm_num) (by linarith)
  have hvu : v ≤ u := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hvW : v * W5 ≤ 1 := by
    rw [hvdef, hW5def, ← rpow_add (by norm_num)]
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hNW : W5 ≤ N := by
    rw [← hNL, hW5def]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hW1600 : 1600 * L ≤ W5 := by nlinarith
  have hv1600 : v ≤ 1 / 1600 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  set t : ℝ := (1 / 2 : ℝ) ^ c with htdef
  have ht : t = (2 : ℝ) ^ (-(c : ℝ)) := s059_half_pow c
  have hvt : v ≤ t := by
    rw [ht, hvdef]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have htv : t ≤ 2 * v := by
    rw [ht, hvdef]
    have : (2 : ℝ) ^ (-(c : ℝ)) ≤ (2 : ℝ) ^ (1 + -(2 / 5 * L)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [rpow_add (by norm_num), rpow_one] at this
  have ht0 : 0 < t := by positivity
  set s : ℝ := (1 / 2 : ℝ) ^ k with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef]; calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hNt : W5 ≤ N * t := le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hvt (by linarith))
  have hNtt : W5 ≤ N * t ^ 2 := by
    have : N * v * v ≤ N * t * t := by
      have h1 : N * v ≤ N * t := mul_le_mul_of_nonneg_left hvt (by linarith)
      exact mul_le_mul h1 hvt hv0.le (by positivity)
    nlinarith
  have hinvW : 1 / W5 ≤ u := by rw [div_le_iff₀ hW50]; linarith
  have hinv1 : 1 / (N * t) ≤ u := (one_div_le_one_div_of_le hW50 hNt).trans hinvW
  have hinv2 : 1 / (N * t ^ 2) ≤ u := (one_div_le_one_div_of_le hW50 hNtt).trans hinvW
  have hN0 : 0 < N := lt_of_lt_of_le hW50 hNW
  have h3t : 1 - 3 / 2 * t ≥ 99 / 100 := by linarith
  set Y : ℝ := 49 / 50 * N * (1 - 3 / 2 * t) with hYdef
  have hY : 97 / 100 * N ≤ Y := by rw [hYdef]; nlinarith
  have hYs : 116 / 100 * L ≤ Y * s := by
    have := mul_le_mul_of_nonneg_right hY hs0.le
    nlinarith
  -- the terms
  have T1 : ((k : ℝ) + c) * t ≤ 4 * L * u := by
    have h1 : (k : ℝ) + c ≤ 2 * L := by linarith
    have := mul_le_mul h1 (htv.trans (by linarith : 2 * v ≤ 2 * u)) ht0.le (by linarith)
    linarith
  have T2 : (m : ℝ) * (4 / (N / A * t)) ≤ 4 * m * A * u := by
    have e : (m : ℝ) * (4 / (N / A * t)) = 4 * m * A * (1 / (N * t)) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
  have T3 : 4 / (49 / 50 * N * t) ≤ 5 * u := by
    have e : 4 / (49 / 50 * N * t) = 200 / 49 * (1 / (N * t)) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv1 (by norm_num : (0 : ℝ) ≤ 200 / 49)
    linarith
  have T6 : (m : ℝ) * (8 / (N / A * t ^ 2)) ≤ 8 * m * A * u := by
    have e : (m : ℝ) * (8 / (N / A * t ^ 2)) = 8 * m * A * (1 / (N * t ^ 2)) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  have T4 : N * (1 / 2 : ℝ) ^ (49 / 50 * N * t / 2) ≤ u :=
    s059_n_half_le' (a := 1 / 20) hn (by nlinarith)
  have T5 : (k : ℝ) * (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t)) ≤ L * u := by
    have h1 : (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t)) ≤ u := by
      rw [s059_half_rpow, hudef]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact mul_le_mul hkL h1 (by positivity) hL0.le
  have T7 : 144 / (49 / 50 * N * (1 - 3 / 2 * t) * s) ≤ 144 / L := by
    rw [← hYdef]
    exact div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith)
  have T8 : (m : ℝ) * (N * (1 / 2 : ℝ) ^ (N / A * t ^ 2 / 4)) ≤ m * u := by
    refine mul_le_mul_of_nonneg_left (s059_n_half_le' (a := 1 / 20) hn ?_) hm0
    have h1 : W5 / A ≤ N / A * t ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNtt (by linarith)
    have h2 : 8 * L ≤ W5 / A := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have T9 : N * (1 / 2 : ℝ) ^ (11 / 12 * (49 / 50 * N * (1 - 3 / 2 * t)) * s) ≤ u := by
    refine s059_n_half_le' (a := 1 / 20) hn ?_
    rw [← hYdef]; nlinarith
  have T10 : N * (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t) * (1 - 13 / 12 * s)) ≤ u := by
    refine s059_n_half_le' (a := 1 / 20) hn ?_
    rw [← hYdef]
    have : Y * (11 / 24) ≤ Y * (1 - 13 / 12 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  rw [← hYdef] at T5
  rw [← hYdef] at T7
  rw [← hYdef] at T10
  rw [← hYdef] at T9
  linarith

end Modal.Random
