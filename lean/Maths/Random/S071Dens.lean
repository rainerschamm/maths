import Maths.Random.S071Part1
import Maths.Statements.S096

/-!
# S071, part 7: the exceptional sizes have density `0`

`s071Exc` is the set of sizes `n` that are not good (`s071Good`): for some `k ≥ 1`,
`(x_k - 1)² < 27 ln k / k` with `x_k = n/(k 2^{k+1})`. For such `n` and `k`, `n` lies within
`δ_k k 2^{k+1}` of `k 2^{k+1}`, with `δ_k = √(27 ln k/k) → 0`; these intervals cover a vanishing
proportion of the sizes (`s071_Exc_density`).

The counting: for `k ≥ m` (where `δ_k ≤ η ≤ 1/2` and `η k 2^{k+1} ≥ 1`) the interval has at most
`3 η k 2^{k+1}` integers and lies above `k 2^k`; the `k` with `k 2^k < N` have
`∑ k 2^k ≤ 2N`; the `k < m` give only sizes below `7 m 2^{m+1}`.
-/

namespace Modal.Random

open Finset Real Filter Topology

/-- The exceptional sizes. -/
def s071Exc : Set ℕ := {n | ¬ s071Good n}

lemma s071_mem_Exc {n : ℕ} :
    n ∈ s071Exc ↔ ∃ k, 1 ≤ k ∧ (s071x n k - 1) ^ 2 < 27 * log k / k := by
  simp only [s071Exc, s071Good, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]

/-- At most `2r + 1` integers below `N` lie within `r` of `c`. -/
lemma s071_interval_card (N : ℕ) (c r : ℝ) (hr : 0 ≤ r) :
    (((range N).filter (fun n : ℕ => |(n : ℝ) - c| < r)).card : ℝ) ≤ 2 * r + 1 := by
  by_cases hcr : c + r < 0
  · have : (range N).filter (fun n : ℕ => |(n : ℝ) - c| < r) = ∅ := by
      ext n
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      have := (abs_lt.1 h).2
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [this]; simp; linarith
  push Not at hcr
  have hsub : (range N).filter (fun n : ℕ => |(n : ℝ) - c| < r) ⊆
      Icc ⌈c - r⌉₊ ⌊c + r⌋₊ := by
    intro n hn
    simp only [mem_filter] at hn
    have h := abs_lt.1 hn.2
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hfl : (⌊c + r⌋₊ : ℝ) ≤ c + r := Nat.floor_le hcr
  have hce : c - r ≤ (⌈c - r⌉₊ : ℝ) := Nat.le_ceil _
  calc (((range N).filter (fun n : ℕ => |(n : ℝ) - c| < r)).card : ℝ)
      ≤ ((⌊c + r⌋₊ + 1 - ⌈c - r⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * r + 1 := by
        by_cases hle : ⌈c - r⌉₊ ≤ ⌊c + r⌋₊ + 1
        · rw [Nat.cast_sub hle]; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; linarith

/-- `∑_{k ∈ K} k 2^k ≤ 2N` if every `k ∈ K` has `k 2^k < N`. -/
lemma s071_sum_k2k (K : Finset ℕ) (N : ℕ) (hK : ∀ k ∈ K, k * 2 ^ k < N) :
    ∑ k ∈ K, ((k : ℝ) * 2 ^ k) ≤ 2 * N := by
  by_cases hne : K.Nonempty
  · set M := K.max' hne
    have hM : M ∈ K := K.max'_mem hne
    have hle : ∀ k ∈ K, k ≤ M := fun k hk => K.le_max' k hk
    have h1 : ∑ k ∈ K, ((k : ℝ) * 2 ^ k) ≤ ∑ k ∈ range (M + 1), ((k : ℝ) * 2 ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (by have := hle k hk; omega))
        fun k _ _ => by positivity
    have h2 : ∑ k ∈ range (M + 1), ((k : ℝ) * 2 ^ k) ≤ (M : ℝ) * ∑ k ∈ range (M + 1), (2 : ℝ) ^ k :=
      by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have : (k : ℝ) ≤ M := by exact_mod_cast (by have := mem_range.1 hk; omega : k ≤ M)
        gcongr
    have h3 : ∑ k ∈ range (M + 1), (2 : ℝ) ^ k ≤ 2 * 2 ^ M := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      rw [pow_succ]; norm_num; linarith [(by positivity : (0 : ℝ) ≤ 2 ^ M)]
    have h4 : ((M * 2 ^ M : ℕ) : ℝ) < N := by exact_mod_cast hK M hM
    push_cast at h4
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

lemma s071_ncard_eq (S : Set ℕ) (N : ℕ) [DecidablePred (· ∈ S)] :
    (S ∩ Set.Iio N).ncard = ((range N).filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n; simp [and_comm]

/-- The bound for one `η`. -/
lemma s071_dens_bound {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {m : ℕ} (_hm1 : 1 ≤ m)
    (hlog : ∀ k, m ≤ k → 27 * log k / k ≤ η ^ 2) (hmη : 1 ≤ η * m) (N : ℕ) :
    ((s071Exc ∩ Set.Iio N).ncard : ℝ) ≤ 7 * 2 ^ (m + 1) * m + 12 * η * N := by
  classical
  rw [s071_ncard_eq]
  set B : ℕ := 7 * 2 ^ (m + 1) * m
  set c : ℕ → ℝ := fun k => (2 : ℝ) ^ (k + 1) * k with hcdef
  set K := (range N).filter (fun k => m ≤ k ∧ k * 2 ^ k < N)
  have hsub : (range N).filter (· ∈ s071Exc) ⊆ range B ∪
      K.biUnion (fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnN, hE⟩ := hn
    obtain ⟨k, hk1, hk⟩ := s071_mem_Exc.1 hE
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hc0 : 0 < c k := by simp only [hcdef]; positivity
    have hx : s071x n k = (n : ℝ) / c k := by simp only [s071x, hcdef]
    rw [hx] at hk
    by_cases hkm : k < m
    · refine mem_union_left _ (mem_range.2 ?_)
      -- `(x - 1)² < 27`, so `x < 7`
      have hlk : log k ≤ k := (log_le_sub_one_of_pos hk0).trans (by linarith)
      have h27 : 27 * log k / k ≤ 27 := by
        rw [div_le_iff₀ hk0]; linarith
      have hx7 : (n : ℝ) / c k < 7 := by
        by_contra h
        push Not at h
        nlinarith
      rw [div_lt_iff₀ hc0] at hx7
      have hck : c k ≤ (2 : ℝ) ^ (m + 1) * m := by
        simp only [hcdef]
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
        have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        gcongr
      have : (n : ℝ) < B := by
        simp only [B]; push_cast; nlinarith
      exact_mod_cast this
    · push Not at hkm
      have hlt : (n / c k - 1) ^ 2 < η ^ 2 := hk.trans_le (hlog k hkm)
      have habs : |(n : ℝ) / c k - 1| < η := abs_lt_of_sq_lt_sq hlt hη0.le
      have habs' : |(n : ℝ) - c k| < η * c k := by
        have e : (n : ℝ) - c k = c k * ((n : ℝ) / c k - 1) := by field_simp
        rw [e, abs_mul, abs_of_pos hc0]
        nlinarith [abs_nonneg ((n : ℝ) / c k - 1)]
      refine mem_union_right _ (mem_biUnion.2 ⟨k, ?_, ?_⟩)
      · -- `k 2^k < n < N`
        have hgt : c k / 2 < n := by
          have := (abs_lt.1 habs').1
          nlinarith
        have hk2 : ((k * 2 ^ k : ℕ) : ℝ) < n := by
          push_cast; simp only [hcdef, pow_succ] at hgt; linarith
        have hk2' : k * 2 ^ k < n := by exact_mod_cast hk2
        have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
        simp only [K, mem_filter, mem_range]
        exact ⟨by omega, hkm, by omega⟩
      · simp only [mem_filter, mem_range]; exact ⟨hnN, habs'⟩
  have hcard := card_le_card hsub
  have hcu := card_union_le (range B)
    (K.biUnion (fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)))
  have hcb := card_biUnion_le (s := K)
    (t := fun k => (range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k))
  -- each interval has at most `3 η c_k` integers
  have hint : ∀ k ∈ K, ((((range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)).card : ℕ)
      : ℝ) ≤ 6 * η * ((k : ℝ) * 2 ^ k) := by
    intro k hk
    simp only [K, mem_filter] at hk
    have hc0 : 0 ≤ c k := by simp only [hcdef]; positivity
    refine (s071_interval_card N (c k) (η * c k) (by positivity)).trans ?_
    have h1 : 1 ≤ η * c k := by
      refine hmη.trans ?_
      simp only [hcdef]
      have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk.2.1
      have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      have : (m : ℝ) ≤ 2 ^ (k + 1) * k := by nlinarith
      gcongr
    have e : c k = 2 * ((k : ℝ) * 2 ^ k) := by simp only [hcdef, pow_succ]; ring
    rw [e] at h1 ⊢
    linarith
  have hsumK := s071_sum_k2k K N (fun k hk => by simp only [K, mem_filter] at hk; exact hk.2.2)
  calc (((range N).filter (· ∈ s071Exc)).card : ℝ)
      ≤ ((range B).card : ℝ) + ∑ k ∈ K,
          (((range N).filter (fun n : ℕ => |(n : ℝ) - c k| < η * c k)).card : ℝ) := by
        have := hcard.trans (hcu.trans (Nat.add_le_add_left hcb _))
        exact_mod_cast this
    _ ≤ B + ∑ k ∈ K, 6 * η * ((k : ℝ) * 2 ^ k) := by
        rw [card_range]; exact add_le_add le_rfl (Finset.sum_le_sum hint)
    _ = B + 6 * η * ∑ k ∈ K, ((k : ℝ) * 2 ^ k) := by rw [Finset.mul_sum]
    _ ≤ B + 6 * η * (2 * N) := by gcongr
    _ = 7 * 2 ^ (m + 1) * m + 12 * η * N := by simp only [B]; push_cast; ring

/-- **The exceptional sizes have density `0`.** -/
theorem s071_Exc_density : DensityZero s071Exc := by
  unfold DensityZero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 26) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη : η ≤ 1 / 2 := min_le_right _ _
  have hηε : η ≤ ε / 26 := min_le_left _ _
  -- `27 ln k / k ≤ η²` for large `k`
  have hlim : Tendsto (fun k : ℕ => 27 * (log k / k)) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have h2 := h.const_mul 27
    rw [mul_zero] at h2
    exact h2.congr fun k => by simp
  obtain ⟨m1, hm1⟩ := (eventually_atTop.1 (hlim.eventually (ge_mem_nhds (pow_pos hη0 2))))
  set m : ℕ := max (max m1 1) ⌈1 / η⌉₊ with hmdef
  have hm1' : 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hlog : ∀ k, m ≤ k → 27 * log k / k ≤ η ^ 2 := fun k hk => by
    have := hm1 k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
    rw [mul_div_assoc]; exact this
  have hmη : 1 ≤ η * m := by
    have h1 : 1 / η ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hη0] at h1; linarith
  -- the bound
  have hB : Tendsto (fun N : ℕ => (7 * 2 ^ (m + 1) * m : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hB (ε / 2) (by linarith)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hb := hN0 N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densityFrac_nonneg _ _)]
  have hd := s071_dens_bound hη0 hη hm1' hlog hmη N
  unfold densityFrac
  calc ((s071Exc ∩ Set.Iio N).ncard : ℝ) / N ≤ (7 * 2 ^ (m + 1) * m + 12 * η * N) / N :=
        div_le_div_of_nonneg_right hd hNr.le
    _ = (7 * 2 ^ (m + 1) * m : ℝ) / N + 12 * η := by field_simp
    _ < ε := by nlinarith

end Modal.Random
