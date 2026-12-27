import Maths.Random.S229SERatioProb

/-!
# S229SE: the likelihood ratio of the generic pairs (Theorem 14.29, Lemma 3, case (iii))

Proves `s229se_Piece3Ratio` of `S229SEPlan.lean` (`s229se_piece3Ratio`): along `n = n*_k`,
`m₀ = ⌊log₂ n⌋`, for every generic pair of admissible triples with `|D ∩ D'| = i ≤ i₀`,
`E[wX] ≤ (1 + δ_k) 2^{i²} q_k²` with `δ_k = e^{440/k} / (1 - (k+2) 2^{-k})² - 1 → 0`
(for `k ≥ 4`), uniformly in the pair. With `s229se_stageE_of_two` (`S229SECoinc.lean`) this gives
`s229se_stageE_of_piece2 : s229se_Piece2 → s229s_StageE`: Lemma 3 now rests on case (ii) only.

## Proof (the book's route, made exact)

By `s229sr_ex_wX` (`S229SERatioProb.lean`), `E[wX] = 2^{-|KP|} ∑ Φ ∏ (row probabilities)`, a
sum over the parts `U₁, U₂` of `E`, `E'` among the special points (`T₁ = (D' \ D) ∪ {r', y'}`,
`T₂ = (D \ D') ∪ {r, y}`, each in the other triple's set with probability `β = 2^{-(k-i)}`) and
the parts `S, S'` among the `N` ordinary points. For fixed `U₁, U₂` the sum over `S, S'` is at most
`e^N (1 + (16·2^i - 1)(3k/N)²)^N bin(N, a, g₀(· + |U₁|)) bin(N, a, g₀(· + |U₂|))`
(`s229sr_J_le`: the joint law of an ordinary point is at most `(1 + 4b) 2^{i[both]}` times the
product law, `a = 2^{-k}`, `b = 2^{-(2k-i)}`), and each shifted `bin` is at most
`ρ^{|U|} bin(N, a, g₀)` with `ρ = 3k/((N - 3k) a)` (`s229sr_bin_shift`: the size shifts in the
window (W)). The sums over `U₁`, `U₂` then give `(1 - β + 16ρβ)^{|T₁|}`, `(1 - β + 16ρβ)^{|T₂|}`
(`s229sr_spec_sum`), and `bin(N, a, g₀) ≤ (1 - a)^{-(N₀ - N)} bin(N₀, a, g₀)` with `N₀ = n - k - 2`
(`s229sr_bin_mono`), while `q = 2^{-(k²+2k)} bin(N₀, a, g₀)` (`s229sr_q_eq`) and
`2^{-|KP|} = 2^{i²} 2^{-2(k²+2k)}`. This is `s229sr_fixed` (every size).

Along `n*_k = 2k 2^k`, with `k² 2^i ≤ 2^k` (from `i ≤ i₀`): `4bN ≤ 8/k`;
`16·2^i·9k²/N ≤ 144/k` (`N ≥ k 2^k`); `ρ ≤ 3` (`N - 3k ≥ k 2^k`), `β ≤ 1/k²`, `|T₁|, |T₂| ≤ k + 2`,
so each special factor is at most `e^{144/k}`; and `N₀ - N ≤ k + 2`, so
`(1 - a)^{N₀ - N} ≥ 1 - (k+2) 2^{-k}`.

## The Prop is true as stated

The numerical check (exact sums over the per-point law, scratch script, not kept) gives the ratio
`E[wX]/(2^{i²} q²)` at `i = i₀` as about `1.50, 1.54, 1.66, 1.16, 1.18` for
`k = 20, 24, 32, 40, 48` and `1 + O(10^{-3})` at `i = 0`: it tends to 1, but slowly (like
`1 + O(1/k)`, the term `16·2^{i₀} m₀²/N ≈ 8/k`, largest when `k` is a power of 2).

## Not formalised

Nothing of `s229se_Piece3Ratio` is left out. Stage E still needs `s229se_Piece2` (case (ii)).
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

/-! ## `g₀` and `q` -/

lemma s229sr_g0_nonneg (k m0 j : ℕ) : 0 ≤ s229sr_g0 k m0 j := by
  unfold s229sr_g0
  split_ifs
  · exact s229se_f_nonneg _
  · exact le_rfl

lemma s229sr_g0_supp {k m0 j : ℕ} (u : ℕ) (hj : 3 * k < j) : s229sr_g0 k m0 (j + u) = 0 := by
  unfold s229sr_g0
  rw [ite_eq_right]
  intro h
  omega

/-- `q = 2^{-(k²+2k)} bin(n - k - 2, 2^{-k}, g₀)`. -/
lemma s229sr_q_eq {n k m0 : ℕ} (hm0 : 2 ≤ m0) (hN : 3 * k ≤ n - k - 2 + 2) :
    s229se_q n k m0 = (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) *
      s229sr_bin (n - k - 2) ((1 / 2 : ℝ) ^ k) (s229sr_g0 k m0) := by
  unfold s229se_q
  rw [← s229sa_sum_card k m0 (n - k - 2) (fun j => s229sa_fY n k j) hm0 hN]
  unfold s229sr_bin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold s229sr_g0 s229sa_Wj
  split_ifs with hW
  · unfold s229sa_fY s229se_f CC
    rw [show j + 2 - 2 = j by omega, show n - k - 2 - j = n - k - 2 - j from rfl, pow_add]
    ring
  · simp

/-! ## The fixed-size bound -/

section fixed

variable {n : ℕ} {D D' : Finset (Fin n)} {r y r' y' : Fin n}

/-- The sum over the ordinary points, for fixed parts `U₁`, `U₂` of the special points. -/
lemma s229sr_inner {k m0 : ℕ} (hk : 1 ≤ k) (hD : D.card = k) (hD' : D'.card = k)
    (hN : 3 * k < (s229sc_Gs D D' r y r' y').card) (U1 U2 : Finset (Fin n)) (c1 c2 : ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    ∑ S ∈ (s229sc_Gs D D' r y r' y').powerset, ∑ S' ∈ (s229sc_Gs D D' r y r' y').powerset,
      s229sr_Phi k m0 S S' U1 U2 * (c1 * c2 *
        ∏ v ∈ s229sc_Gs D D' r y r' y', s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S'))) ≤
    c1 * c2 * (16 * ((3 * k : ℕ) / (((s229sc_Gs D D' r y r' y').card - 3 * k : ℕ) *
        (1 / 2 : ℝ) ^ k))) ^ U1.card *
      (16 * ((3 * k : ℕ) / (((s229sc_Gs D D' r y r' y').card - 3 * k : ℕ) *
        (1 / 2 : ℝ) ^ k))) ^ U2.card *
      ((1 + 4 * (1 / 2 : ℝ) ^ (2 * k - (D ∩ D').card)) ^ (s229sc_Gs D D' r y r' y').card *
        (1 + (16 * (2 : ℝ) ^ (D ∩ D').card - 1) *
          (((3 * k : ℕ) : ℝ) / (s229sc_Gs D D' r y r' y').card) ^ 2) ^
            (s229sc_Gs D D' r y r' y').card *
        s229sr_bin (s229sc_Gs D D' r y r' y').card ((1 / 2 : ℝ) ^ k) (s229sr_g0 k m0) ^ 2) := by
  set G := s229sc_Gs D D' r y r' y'
  set N := G.card
  set a : ℝ := (1 / 2 : ℝ) ^ k
  set ρ : ℝ := ((3 * k : ℕ) : ℝ) / (((N - 3 * k : ℕ) : ℝ) * a)
  set K : ℝ := (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - (D ∩ D').card)) ^ N *
    (1 + (16 * (2 : ℝ) ^ (D ∩ D').card - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2) ^ N
  set B := s229sr_bin N a (s229sr_g0 k m0)
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ : 0 ≤ ρ := by positivity
  have hK : 0 ≤ K := by
    have h1 : (1 : ℝ) ≤ 2 ^ (D ∩ D').card := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ (16 * (2 : ℝ) ^ (D ∩ D').card - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2 :=
      mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => by
    have := s229sr_g0_nonneg k m0 j
    have : 0 ≤ 1 - a := by linarith
    positivity
  -- the sum over the ordinary points
  have hJ := s229sr_J_le G (s229sr_w D D') (a := a)
    (e := 1 + 4 * (1 / 2 : ℝ) ^ (2 * k - (D ∩ D').card)) (L := (2 : ℝ) ^ (D ∩ D').card)
    ha0.le ha1 (by positivity) (one_le_pow₀ (by norm_num))
    (fun v _ σ σ' => s229sr_w_nonneg v σ σ') (fun v _ σ σ' => s229sr_w_le hk hD hD' v σ σ')
    (fun j => s229sr_g0 k m0 (j + U1.card)) (fun j => s229sr_g0 k m0 (j + U2.card))
    (fun j => s229sr_g0_nonneg _ _ _) (fun j => s229sr_g0_nonneg _ _ _) (M := 3 * k)
    hN.le (by omega) (fun j hj => s229sr_g0_supp _ hj) (fun j hj => s229sr_g0_supp _ hj)
  have hs1 := s229sr_bin_shift hN ha0 ha1 (s229sr_g0 k m0) (s229sr_g0_nonneg k m0)
    (fun j hj => by simpa using s229sr_g0_supp (m0 := m0) 0 hj) U1.card
  have hs2 := s229sr_bin_shift hN ha0 ha1 (s229sr_g0 k m0) (s229sr_g0_nonneg k m0)
    (fun j hj => by simpa using s229sr_g0_supp (m0 := m0) 0 hj) U2.card
  have hb1 : 0 ≤ s229sr_bin N a (fun j => s229sr_g0 k m0 (j + U1.card)) :=
    Finset.sum_nonneg fun j _ => by
      have := s229sr_g0_nonneg k m0 (j + U1.card)
      have : 0 ≤ 1 - a := by linarith
      positivity
  -- rewrite the left side
  have e : ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset, s229sr_Phi k m0 S S' U1 U2 *
      (c1 * c2 * ∏ v ∈ G, s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S'))) =
      c1 * c2 * 16 ^ U1.card * 16 ^ U2.card * ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
        (∏ v ∈ G, s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S'))) *
          s229sr_g0 k m0 (S.card + U1.card) * s229sr_g0 k m0 (S'.card + U2.card) *
            (16 : ℝ) ^ (S ∩ S').card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    unfold s229sr_Phi
    rw [pow_add, pow_add]
    ring
  rw [e]
  have h16 : (0 : ℝ) ≤ c1 * c2 * 16 ^ U1.card * 16 ^ U2.card := by positivity
  calc c1 * c2 * 16 ^ U1.card * 16 ^ U2.card * ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
        (∏ v ∈ G, s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S'))) *
          s229sr_g0 k m0 (S.card + U1.card) * s229sr_g0 k m0 (S'.card + U2.card) *
            (16 : ℝ) ^ (S ∩ S').card
      ≤ c1 * c2 * 16 ^ U1.card * 16 ^ U2.card *
          (K * s229sr_bin N a (fun j => s229sr_g0 k m0 (j + U1.card)) *
            s229sr_bin N a (fun j => s229sr_g0 k m0 (j + U2.card))) := by
        refine mul_le_mul_of_nonneg_left (le_of_le_of_eq hJ ?_) h16
        ring
    _ ≤ c1 * c2 * 16 ^ U1.card * 16 ^ U2.card *
          (K * (ρ ^ U1.card * B) * (ρ ^ U2.card * B)) := by
        refine mul_le_mul_of_nonneg_left ?_ h16
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 hK) hs2 (Finset.sum_nonneg fun j _ => by
          have := s229sr_g0_nonneg k m0 (j + U2.card)
          have : 0 ≤ 1 - a := by linarith
          positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The factor `Γ` of the fixed-size bound: `t₁ = |T₁|`, `t₂ = |T₂|`, `N` ordinary points. -/
noncomputable def s229sr_Gam (n k i N t1 t2 : ℕ) : ℝ :=
  (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ N *
    (1 + (16 * (2 : ℝ) ^ i - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2) ^ N *
    (1 - (1 / 2 : ℝ) ^ (k - i) + (1 / 2 : ℝ) ^ (k - i) *
      (16 * ((3 * k : ℕ) / (((N - 3 * k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k)))) ^ t1 *
    (1 - (1 / 2 : ℝ) ^ (k - i) + (1 / 2 : ℝ) ^ (k - i) *
      (16 * ((3 * k : ℕ) / (((N - 3 * k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k)))) ^ t2 /
    ((1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - N)) ^ 2

lemma s229sr_card_G_le (h : s229sr_Hyp D D' r y r' y') {k : ℕ} (hD : D.card = k) :
    (s229sc_Gs D D' r y r' y').card ≤ n - k - 2 := by
  obtain ⟨⟨hr, hy, hry⟩, -, -⟩ := h
  have hd : Disjoint (s229sc_Gs D D' r y r' y') (D ∪ {r, y}) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [s229sr_mem_Gs] at hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv'
    tauto
  have hc : (D ∪ {r, y}).card = k + 2 := by
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_right]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hr
      · exact hy), hD, Finset.card_pair hry]
  have := Finset.card_le_univ (s229sc_Gs D D' r y r' y' ∪ (D ∪ {r, y}))
  rw [Finset.card_union_of_disjoint hd, hc, Fintype.card_fin] at this
  omega

lemma s229sr_card_T1_le {k : ℕ} (hD' : D'.card = k) : (s229sr_T1 D D' r' y').card ≤ k + 2 := by
  unfold s229sr_T1
  have h1 := Finset.card_union_le (D' \ D) {r', y'}
  have h2 : (D' \ D).card ≤ k := hD' ▸ Finset.card_le_card Finset.sdiff_subset
  have h3 : ({r', y'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  omega

/-- **The fixed-size bound**: `E[wX] ≤ 2^{i²} q² Γ`. -/
theorem s229sr_fixed {k m0 : ℕ} (h : s229sr_Hyp D D' r y r' y') (hk : 1 ≤ k) (hD : D.card = k)
    (hD' : D'.card = k) (hm0 : 2 ≤ m0) (hN : 3 * k < (s229sc_Gs D D' r y r' y').card)
    (hn : 3 * k ≤ n - k - 2 + 2) :
    ex (1 / 2) (s229se_wX k m0 (D, r, y) (D', r', y')) ≤
      2 ^ ((D ∩ D').card ^ 2) * s229se_q n k m0 ^ 2 *
        s229sr_Gam n k (D ∩ D').card (s229sc_Gs D D' r y r' y').card
          (s229sr_T1 D D' r' y').card (s229sr_T1 D' D r y).card := by
  set G := s229sc_Gs D D' r y r' y'
  set N := G.card
  set i := (D ∩ D').card with hi
  set T1 := s229sr_T1 D D' r' y'
  set T2 := s229sr_T1 D' D r y
  set a : ℝ := (1 / 2 : ℝ) ^ k
  set β : ℝ := (1 / 2 : ℝ) ^ (k - i)
  set ρ : ℝ := ((3 * k : ℕ) : ℝ) / (((N - 3 * k : ℕ) : ℝ) * a)
  set K : ℝ := (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ N *
    (1 + (16 * (2 : ℝ) ^ i - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2) ^ N
  set B := s229sr_bin N a (s229sr_g0 k m0)
  set B0 := s229sr_bin (n - k - 2) a (s229sr_g0 k m0)
  have hik : i ≤ k := hD ▸ Finset.card_le_card Finset.inter_subset_left
  have hs1 : (D \ D').card = k - i := by
    rw [Finset.card_sdiff, hD, Finset.inter_comm]
  have hs2 : (D' \ D).card = k - i := by rw [Finset.card_sdiff, hD']
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hρ : 0 ≤ ρ := by positivity
  have hK : 0 ≤ K := by
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ (16 * (2 : ℝ) ^ i - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2 :=
      mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => by
    have := s229sr_g0_nonneg k m0 j
    have : 0 ≤ 1 - a := by linarith
    positivity
  -- the expectation as a sum, and the sum over the ordinary points
  rw [s229sr_ex_wX k m0 h, hs1, hs2]
  have hP : ∀ (T U : Finset (Fin n)), 0 ≤ ∏ v ∈ T, (if v ∈ U then β else 1 - β) :=
    fun T U => Finset.prod_nonneg fun v _ => by split_ifs <;> linarith
  have hsum : ∑ U1 ∈ T1.powerset, ∑ U2 ∈ T2.powerset, ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
      s229sr_Phi k m0 S S' U1 U2 * ((∏ v ∈ T1, if v ∈ U1 then β else 1 - β) *
        (∏ v ∈ T2, if v ∈ U2 then β else 1 - β) *
          ∏ v ∈ G, s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S'))) ≤
      ∑ U1 ∈ T1.powerset, ∑ U2 ∈ T2.powerset,
        (∏ v ∈ T1, if v ∈ U1 then β else 1 - β) * (∏ v ∈ T2, if v ∈ U2 then β else 1 - β) *
          (16 * ρ) ^ U1.card * (16 * ρ) ^ U2.card * (K * B ^ 2) :=
    Finset.sum_le_sum fun U1 _ => Finset.sum_le_sum fun U2 _ =>
      s229sr_inner hk hD hD' hN U1 U2 _ _ (hP T1 U1) (hP T2 U2)
  have hspec : ∑ U1 ∈ T1.powerset, ∑ U2 ∈ T2.powerset,
      (∏ v ∈ T1, if v ∈ U1 then β else 1 - β) * (∏ v ∈ T2, if v ∈ U2 then β else 1 - β) *
        (16 * ρ) ^ U1.card * (16 * ρ) ^ U2.card * (K * B ^ 2) =
      (1 - β + β * (16 * ρ)) ^ T1.card * (1 - β + β * (16 * ρ)) ^ T2.card * (K * B ^ 2) := by
    rw [← s229sr_spec_sum T1 β (16 * ρ), ← s229sr_spec_sum T2 β (16 * ρ), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun U1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U2 _ => ?_
    ring
  -- fewer trials, and `q`
  have hNle : N ≤ n - k - 2 := s229sr_card_G_le h hD
  have hmono := s229sr_bin_mono hNle ha0.le ha1.le (s229sr_g0 k m0) (s229sr_g0_nonneg k m0)
  have hpos : 0 < (1 - a) ^ (n - k - 2 - N) := pow_pos (by linarith) _
  have hBB : B ≤ B0 / (1 - a) ^ (n - k - 2 - N) := by
    rw [le_div_iff₀ hpos]; linarith
  have hq := s229sr_q_eq (n := n) hm0 hn
  have hKP := s229sr_card_KP h
  rw [hD, hD', ← hi] at hKP
  have hKPe : (1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card =
      2 ^ (i ^ 2) * ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k)) ^ 2 := by
    have e1 : (s229sr_KP D D' r y r' y').card + i ^ 2 = 2 * (k ^ 2 + 2 * k) := by
      rw [sq, sq]; omega
    have e2 : (1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card * (1 / 2 : ℝ) ^ (i ^ 2) =
        ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k)) ^ 2 := by
      rw [← pow_add, e1, pow_mul']
    have e3 : (2 : ℝ) ^ (i ^ 2) * (1 / 2 : ℝ) ^ (i ^ 2) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card
        = (1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card * ((2 : ℝ) ^ (i ^ 2) *
            (1 / 2 : ℝ) ^ (i ^ 2)) := by rw [e3, mul_one]
      _ = 2 ^ (i ^ 2) * ((1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card *
            (1 / 2 : ℝ) ^ (i ^ 2)) := by ring
      _ = _ := by rw [e2]
  rw [hKPe, hq]
  have hfac : 0 ≤ 1 - β + β * (16 * ρ) := by nlinarith
  calc 2 ^ (i ^ 2) * ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k)) ^ 2 *
        ∑ U1 ∈ T1.powerset, ∑ U2 ∈ T2.powerset, ∑ S ∈ G.powerset, ∑ S' ∈ G.powerset,
          s229sr_Phi k m0 S S' U1 U2 * ((∏ v ∈ T1, if v ∈ U1 then β else 1 - β) *
            (∏ v ∈ T2, if v ∈ U2 then β else 1 - β) *
              ∏ v ∈ G, s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S')))
      ≤ 2 ^ (i ^ 2) * ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k)) ^ 2 *
          ((1 - β + β * (16 * ρ)) ^ T1.card * (1 - β + β * (16 * ρ)) ^ T2.card *
            (K * B ^ 2)) := by
        rw [← hspec]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 ^ (i ^ 2) * ((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k)) ^ 2 *
          ((1 - β + β * (16 * ρ)) ^ T1.card * (1 - β + β * (16 * ρ)) ^ T2.card *
            (K * (B0 / (1 - a) ^ (n - k - 2 - N)) ^ 2)) := by
        gcongr
    _ = _ := by
        unfold s229sr_Gam
        ring

end fixed

/-! ## Along `n*_k` -/

lemma s229sr_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ Real.exp (N * x) := by
  calc (1 + x) ^ N ≤ (Real.exp x) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) N
    _ = Real.exp (N * x) := by rw [← Real.exp_natCast_mul]

lemma s229sr_half_pow_sub {k i : ℕ} (hik : i ≤ k) :
    (1 / 2 : ℝ) ^ (k - i) = 2 ^ i / 2 ^ k := by
  rw [one_div_pow, eq_div_iff (by positivity), show (2 : ℝ) ^ k = 2 ^ (k - i) * 2 ^ i by
    rw [← pow_add, Nat.sub_add_cancel hik]]
  field_simp

lemma s229sr_half_pow_sub2 {k i : ℕ} (hik : i ≤ k) :
    (1 / 2 : ℝ) ^ (2 * k - i) = 2 ^ i / (2 ^ k) ^ 2 := by
  rw [one_div_pow, eq_div_iff (by positivity), ← pow_mul, show (2 : ℝ) ^ (k * 2) =
    2 ^ (2 * k - i) * 2 ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The first factor: `(1 + 4p/A²)^N ≤ e^{8/k}` when `N ≤ 2kA`, `k² p ≤ A`. -/
lemma s229sr_P1 {k A p : ℝ} (N : ℕ) (hk : 0 < k) (hA : 0 < A) (hp : 0 ≤ p)
    (hpk : k ^ 2 * p ≤ A) (hN : (N : ℝ) ≤ 2 * k * A) :
    (1 + 4 * (p / A ^ 2)) ^ N ≤ Real.exp (8 / k) := by
  refine (s229sr_pow_le_exp (by positivity) N).trans (Real.exp_le_exp.2 ?_)
  have h1 : (N : ℝ) * (4 * (p / A ^ 2)) ≤ 2 * k * A * (4 * (p / A ^ 2)) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 2 * k * A * (4 * (p / A ^ 2)) = 8 * (k * p) / A := by
    field_simp
    ring
  have h3 : 8 * (k * p) / A ≤ 8 / k := by
    rw [div_le_div_iff₀ hA hk]
    nlinarith
  linarith

/-- The second factor: `(1 + (16p - 1)(3k/N)²)^N ≤ e^{144/k}` when `kA ≤ N`, `k² p ≤ A`. -/
lemma s229sr_P2 {k A p : ℝ} (N : ℕ) (hk : 0 < k) (hp : 1 ≤ p) (hpk : k ^ 2 * p ≤ A)
    (hN : k * A ≤ (N : ℝ)) :
    (1 + (16 * p - 1) * (3 * k / N) ^ 2) ^ N ≤ Real.exp (144 / k) := by
  have hA : 0 < A := lt_of_lt_of_le (mul_pos (pow_pos hk 2) (by linarith)) hpk
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hk hA) hN
  refine (s229sr_pow_le_exp (mul_nonneg (by linarith) (by positivity)) N).trans
    (Real.exp_le_exp.2 ?_)
  have e : (N : ℝ) * ((16 * p - 1) * (3 * k / N) ^ 2) = (16 * p - 1) * 9 * k ^ 2 / N := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ hNpos hk]
  have h4 : (16 * p - 1) * 9 * k ^ 2 ≤ 144 * A := by nlinarith
  nlinarith

/-- The special factors: `0 ≤ fac ≤ 1 + 48/k²` gives `fac^t ≤ e^{144/k}` for `t ≤ k + 2`. -/
lemma s229sr_P3 {fac : ℝ} {k t : ℕ} (hk : 1 ≤ k) (h0 : 0 ≤ fac) (h1 : fac ≤ 1 + 48 / k ^ 2)
    (ht : t ≤ k + 2) : fac ^ t ≤ Real.exp (144 / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h48 : (0 : ℝ) ≤ 48 / k ^ 2 := by positivity
  calc fac ^ t ≤ (1 + 48 / k ^ 2) ^ t := pow_le_pow_left₀ h0 h1 t
    _ ≤ (1 + 48 / k ^ 2) ^ (k + 2) := pow_le_pow_right₀ (by linarith) ht
    _ ≤ Real.exp (((k + 2 : ℕ) : ℝ) * (48 / k ^ 2)) := s229sr_pow_le_exp h48 _
    _ ≤ Real.exp (144 / k) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        rw [show ((k : ℝ) + 2) * (48 / k ^ 2) = 48 * (k + 2) / k ^ 2 by ring,
          div_le_div_iff₀ (by positivity) hk0]
        nlinarith

/-- The special factor itself: `1 - β + 16ρβ ≤ 1 + 48/k²` for `β ≤ 1/k²`, `ρ ≤ 3`. -/
lemma s229sr_fac_le {β ρ k : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ : β ≤ 1 / k ^ 2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3) :
    0 ≤ 1 - β + β * (16 * ρ) ∧ 1 - β + β * (16 * ρ) ≤ 1 + 48 / k ^ 2 := by
  have hk2 : (0 : ℝ) ≤ 1 / k ^ 2 := le_trans hβ0 hβ
  constructor
  · nlinarith [mul_nonneg hβ0 hρ0]
  · have : β * (16 * ρ) ≤ 1 / k ^ 2 * (16 * 3) :=
      mul_le_mul hβ (by linarith) (by positivity) hk2
    have e : 1 / k ^ 2 * (16 * 3) = 48 / k ^ 2 := by ring
    linarith

/-- `ρ = 3k/((N - 3k) A^{-1}) ≤ 3` when `kA ≤ N - 3k`. -/
lemma s229sr_rho_le {k A N : ℝ} (hk : 0 < k) (hA : 0 < A) (h : k * A ≤ N - 3 * k) :
    3 * k / ((N - 3 * k) * (1 / A)) ≤ 3 := by
  have hN : 0 < N - 3 * k := lt_of_lt_of_le (by positivity) h
  rw [div_le_iff₀ (by positivity)]
  rw [show 3 * ((N - 3 * k) * (1 / A)) = 3 * (N - 3 * k) / A by ring, le_div_iff₀ hA]
  nlinarith

/-- The denominator: `(1 - (k+2)a)² ≤ ((1 - a)^m)²` for `m ≤ k + 2`, `(k+2) a ≤ 1`. -/
lemma s229sr_den_le {a : ℝ} {k m : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hka : (k + 2) * a ≤ 1)
    (hm : m ≤ k + 2) : (1 - (k + 2) * a) ^ 2 ≤ ((1 - a) ^ m) ^ 2 := by
  have h1 : 1 - (k + 2) * a ≤ (1 - a) ^ (k + 2) := by
    have := one_add_mul_le_pow (a := -a) (by linarith) (k + 2)
    simp only [mul_neg, ← sub_eq_add_neg] at this
    push_cast at this
    linarith
  have h2 : (1 - a) ^ (k + 2) ≤ (1 - a) ^ m := pow_le_pow_of_le_one (by linarith) (by linarith) hm
  exact pow_le_pow_left₀ (by linarith) (h1.trans h2) 2

/-- **`Γ` along `n*_k`**: at most `e^{440/k} / (1 - (k+2) 2^{-k})²`. -/
theorem s229sr_Gam_le {n k i N t1 t2 : ℕ} (hk : 4 ≤ k) (hn : n = k * 2 ^ (k + 1))
    (hi : (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k) (hik : i ≤ k) (hN1 : n - (2 * k + 4) ≤ N)
    (hN2 : N ≤ n - k - 2) (ht1 : t1 ≤ k + 2) (ht2 : t2 ≤ k + 2) :
    s229sr_Gam n k i N t1 t2 ≤
      Real.exp (440 / k) / (1 - (k + 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hA16 : (16 : ℝ) ≤ 2 ^ k := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hA0 : (0 : ℝ) < 2 ^ k := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hkk : (k : ℝ) ^ 2 ≤ 2 ^ k := by nlinarith
  -- sizes
  have hn2 : 2 * k + 4 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [hn, pow_succ]
    nlinarith
  have hnR : (n : ℝ) = 2 * k * 2 ^ k := by
    rw [hn]; push_cast; rw [pow_succ]; ring
  have hNR1 : (n : ℝ) - (2 * k + 4) ≤ N := by
    have e : ((n - (2 * k + 4) : ℕ) : ℝ) = n - (2 * k + 4) := by
      rw [Nat.cast_sub hn2]; push_cast; ring
    rw [← e]; exact_mod_cast hN1
  have hNR2 : (N : ℝ) ≤ 2 * k * 2 ^ k := by
    have : N ≤ n := by omega
    rw [← hnR]; exact_mod_cast this
  have hkA : (k : ℝ) * 2 ^ k ≥ 5 * k + 4 := by nlinarith
  have hNkA : (k : ℝ) * 2 ^ k ≤ N - 3 * k := by rw [hnR] at hNR1; linarith
  have hN3 : 3 * k ≤ N := by
    have : (3 * k : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  -- the factors
  have hP1 := s229sr_P1 N hk0 hA0 (by positivity) hi hNR2
  have hP2 := s229sr_P2 N hk0 hp1 hi (by linarith)
  have hβ : (1 / 2 : ℝ) ^ (k - i) ≤ 1 / k ^ 2 := by
    rw [s229sr_half_pow_sub hik, div_le_div_iff₀ hA0 (by positivity)]
    linarith
  have hρ : ((3 * k : ℕ) : ℝ) / (((N - 3 * k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 3 := by
    rw [Nat.cast_sub hN3, one_div_pow]
    push_cast
    exact s229sr_rho_le hk0 hA0 hNkA
  obtain ⟨hf0, hf1⟩ := s229sr_fac_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    hβ (by positivity) hρ
  have hF1 := s229sr_P3 (by omega) hf0 hf1 ht1
  have hF2 := s229sr_P3 (by omega) hf0 hf1 ht2
  have hka : ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [one_div_pow, ← mul_div_assoc, mul_one, div_le_iff₀ hA0]
    nlinarith
  have hden := s229sr_den_le (k := k) (m := n - k - 2 - N) (a := (1 / 2 : ℝ) ^ k)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by linarith) (by omega)
  have hden0 : 0 < (1 - (k + 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
    have : 0 < 1 - (k + 2) * (1 / 2 : ℝ) ^ k := by linarith
    positivity
  -- together
  have hP2' : (1 + (16 * (2 : ℝ) ^ i - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2) ^ N ≤
      Real.exp (144 / k) := by push_cast; exact hP2
  unfold s229sr_Gam
  refine div_le_div₀ (Real.exp_pos _).le ?_ hden0 hden
  have e : Real.exp (440 / k) = Real.exp (8 / k) * Real.exp (144 / k) * Real.exp (144 / k) *
      Real.exp (144 / k) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e, s229sr_half_pow_sub2 hik]
  have hP20 : 0 ≤ (1 + (16 * (2 : ℝ) ^ i - 1) * (((3 * k : ℕ) : ℝ) / N) ^ 2) ^ N :=
    pow_nonneg (by nlinarith [sq_nonneg (((3 * k : ℕ) : ℝ) / N)]) _
  have hF10 := pow_nonneg hf0 t1
  have hF20 := pow_nonneg hf0 t2
  gcongr

/-- `δ_k = e^{440/k} / (1 - (k+2) 2^{-k})² - 1`. -/
noncomputable def s229sr_delta (k : ℕ) : ℝ :=
  Real.exp (440 / k) / (1 - (k + 2) * (1 / 2 : ℝ) ^ k) ^ 2 - 1

lemma s229sr_delta_tendsto : Tendsto s229sr_delta atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => Real.exp (440 / (k : ℝ))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat
      (440 : ℝ))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have a1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (r := (1 / 2 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
    have a2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := a1.add (a2.const_mul 2)
    simp only [pow_one, mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    ring
  have h3 : Tendsto (fun k : ℕ => (1 - ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) ^ 2) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).pow 2
    rwa [sub_zero, one_pow] at this
  have h4 := (h1.div h3 (by norm_num)).sub_const 1
  rw [div_one, sub_self] at h4
  exact h4

/-! ## The theorem -/

/-- **`s229se_Piece3Ratio`**: the likelihood ratio of the generic pairs of case (iii). -/
theorem s229se_piece3Ratio : s229se_Piece3Ratio := by
  refine ⟨s229sr_delta, s229sr_delta_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with k hk
  rintro ⟨D, r, y⟩ ht ⟨D', r', y'⟩ ht' ha ha' hg hc
  have h := s229sr_hyp_of ha ha' hg
  have hD : D.card = k := (Finset.mem_filter.1 ht).2
  have hD' : D'.card = k := (Finset.mem_filter.1 ht').2
  dsimp only at hc ⊢
  set i := (D ∩ D').card with hi
  have hik : i ≤ k := hD ▸ Finset.card_le_card Finset.inter_subset_left
  have hi0 : (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, pow_zero, mul_one]
      exact_mod_cast s229sc_sq_le_pow hk
    · exact s229se_i0_bound h0 hc.2
  have hn : s229s_n k = k * 2 ^ (k + 1) := rfl
  have hn5 : 5 * k + 5 ≤ s229s_n k := by
    have : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hN1 := s229sc_card_Gs (r := r) (y := y) (r' := r') (y' := y') hD hD'
  have hN2 := s229sr_card_G_le h hD
  have hfix := s229sr_fixed (k := k) (m0 := s229s_m0 k) h (by omega) hD hD'
    (s229se_m0_ge (by omega)) (by omega) (by omega)
  have hG := s229sr_Gam_le hk hn hi0 hik hN1 hN2
    (s229sr_card_T1_le (D := D) (r' := r') (y' := y') hD')
    (s229sr_card_T1_le (D := D') (r' := r) (y' := y) hD)
  have hq : 0 ≤ (2 : ℝ) ^ (i ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2 := by positivity
  refine hfix.trans ?_
  calc (2 : ℝ) ^ (i ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2 *
        s229sr_Gam (s229s_n k) k i (s229sc_Gs D D' r y r' y').card
          (s229sr_T1 D D' r' y').card (s229sr_T1 D' D r y).card
      ≤ (2 : ℝ) ^ (i ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2 *
          (Real.exp (440 / k) / (1 - (k + 2) * (1 / 2 : ℝ) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_left hG hq
    _ = (1 + s229sr_delta k) * 2 ^ (i ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2 := by
        unfold s229sr_delta; ring

/-- **Stage E from case (ii) alone.** -/
theorem s229se_stageE_of_piece2 (h2 : s229se_Piece2) : s229s_StageE :=
  s229se_stageE_of_two h2 s229se_piece3Ratio

end Modal.S229S
