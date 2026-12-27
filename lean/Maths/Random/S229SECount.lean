import Maths.Random.S229SEAssem
import Maths.Statements.S045
import Maths.Random.S207Ratio

/-!
# S229SE: the count of case (iii) (the book's `∑_{i ≤ i₀} ω_i 2^{i²} → 1`)

Proves `s229se_Piece3Count` of `S229SEPlan.lean` (`s229se_piece3Count`), with `δ_k = 2/k`:
the number of ordered pairs of admissible triples `t = (D, r, y)`, `t' = (D', r', y')` with
`D' ≠ D` and `i = |D ∩ D'| ≤ i₀ = k - 2⌈log₂ k⌉`, each weighted by `2^{i²}`, is at most
`(1 + 2/k) N²` along `n*_k`, `N = C(n,k)(n-k)(n-k-1)`. The fixed-size form
`s229se_count_fixed` holds for all `n, k` with `2 ≤ k`, `k ≤ n` and `k 2^k ≤ n - k`.

## Proof (the book's)

For fixed `D`, `D'`, the admissible `(r, y)` and `(r', y')` number `(n-k)(n-k-1)` each. The sets
`D'` meeting `D` in `i` points number at most `C(k,i) C(n-k,k-i)` (`Modal.S045.card_meet_le`).
The term `i = 0` is at most `C(n,k)`; for `1 ≤ i ≤ i₀`, `C(k,i) C(n-k,k-i) 2^{i²} ≤
C(n,k) (k² 2^i/(n-k))^i ≤ C(n,k) k^{-i}` (`Modal.S207.choose_shift`), since
`k² 2^i ≤ 2^{2⌈log₂ k⌉ + i} ≤ 2^k` when `1 ≤ i ≤ i₀` and `n - k ≥ k 2^k`. The geometric sum
is at most `2/k` for `k ≥ 2`.

## Not formalised

Nothing is left out. (The book's `ω_i 2^{i²} ≤ u^{-i}` is replaced by the bound `k^{-i}`.)
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random

variable {n : ℕ}

/-- A sum over the triples as a sum over `D` and the pairs `(r, y)`. -/
lemma s229se_trip_sum_eq (n k : ℕ) (F : s229se_T n → ℝ) :
    ∑ t ∈ s229s_Trip n k, F t =
      ∑ D ∈ powersetCard k (univ : Finset (Fin n)), ∑ p : Fin n × Fin n, F (D, p) := by
  classical
  unfold s229s_Trip
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have : (powersetCard k (univ : Finset (Fin n))) = univ.filter fun D => D.card = k := by
    ext D; simp [Finset.mem_powersetCard]
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hD : D.card = k <;> simp [hD]

open Classical in
/-- The number of admissible pairs `(r, y)` for one `D`. -/
lemma s229se_adm_count {k : ℕ} (D : Finset (Fin n)) (hD : D.card = k) :
    (∑ p : Fin n × Fin n, if s229se_Adm (D, p) then (1 : ℝ) else 0) =
      ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun p : Fin n × Fin n => s229se_Adm (D, p)) = Dᶜ.offDiag := by
    ext p
    rw [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_compl, Finset.mem_compl]
    simp only [Finset.mem_univ, true_and, s229se_Adm]
  rw [this, Finset.offDiag_card, Finset.card_compl, Fintype.card_fin, hD,
    show (n - k) * (n - k) - (n - k) = (n - k) * (n - k - 1) by
      rw [Nat.mul_sub (n - k) (n - k) 1, mul_one], Nat.cast_mul]

open Classical in
/-- The pairs of admissible triples, as pairs of sets `D, D'` times the admissible pairs. -/
lemma s229se_count_eq (n k : ℕ) (G : Finset (Fin n) → Finset (Fin n) → ℝ) :
    (∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
      if s229se_Adm t ∧ s229se_Adm t' then G t.1 t'.1 else 0) =
    ∑ D ∈ powersetCard k (univ : Finset (Fin n)), ∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
      (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ)) ^ 2 * G D D' := by
  classical
  rw [s229se_trip_sum_eq]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hDc : D.card = k := (Finset.mem_powersetCard.1 hD).2
  simp_rw [s229se_trip_sum_eq n k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' hD' => ?_
  have hDc' : D'.card = k := (Finset.mem_powersetCard.1 hD').2
  have e : ∀ p : Fin n × Fin n, (∑ p' : Fin n × Fin n,
      if s229se_Adm (D, p) ∧ s229se_Adm (D', p') then G (D, p).1 (D', p').1 else 0) =
      (if s229se_Adm (D, p) then (1 : ℝ) else 0) *
        ((∑ p' : Fin n × Fin n, if s229se_Adm (D', p') then (1 : ℝ) else 0) * G D D') := by
    intro p
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    by_cases h1 : s229se_Adm (D, p) <;> by_cases h2 : s229se_Adm (D', p') <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul, s229se_adm_count D hDc,
    s229se_adm_count D' hDc']
  ring

/-- The weight of a pair of sets in case (iii). -/
noncomputable def s229se_G3 (i0 : ℕ) (D D' : Finset (Fin n)) : ℝ :=
  if D' ≠ D ∧ (D ∩ D').card ≤ i0 then (2 : ℝ) ^ ((D ∩ D').card ^ 2) else 0

/-- The term `i ≥ 1`. -/
lemma s229se_term_le {n k i : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hi : i ≤ k)
    (hL : (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k) (hnk : (k : ℝ) * 2 ^ k ≤ ((n - k : ℕ) : ℝ)) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) ≤
      n.choose k * (1 / (k : ℝ)) ^ i := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hnk
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  have h2 : ((n - k).choose (k - i) : ℝ) ≤ (n.choose (k - i) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - i) (Nat.sub_le _ _)
  have h3 : (n.choose (k - i) : ℝ) * ((n - k : ℕ) : ℝ) ^ i ≤ n.choose k * (k : ℝ) ^ i := by
    exact_mod_cast Modal.S207.choose_shift hkn i hi
  have hbase : (k : ℝ) ^ 2 * 2 ^ i / ((n - k : ℕ) : ℝ) ≤ 1 / k := by
    rw [div_le_div_iff₀ hnk0 hkr]
    calc (k : ℝ) ^ 2 * 2 ^ i * k ≤ 2 ^ k * k := by gcongr
      _ = 1 * (k * 2 ^ k) := by ring
      _ ≤ 1 * ((n - k : ℕ) : ℝ) := by gcongr
  have hc : (0 : ℝ) ≤ n.choose k := by positivity
  have hk2 : (k : ℝ) ^ 2 * 2 ^ i ≤ ((n - k : ℕ) : ℝ) / k := by
    rw [le_div_iff₀ hkr]
    calc (k : ℝ) ^ 2 * 2 ^ i * k ≤ 2 ^ k * k := by gcongr
      _ = k * 2 ^ k := by ring
      _ ≤ ((n - k : ℕ) : ℝ) := hnk
  have key : ((k : ℝ) ^ i * (n.choose (k - i) : ℝ) * ((2 : ℝ) ^ i) ^ i) *
      ((n - k : ℕ) : ℝ) ^ i ≤ (n.choose k * (1 / (k : ℝ)) ^ i) * ((n - k : ℕ) : ℝ) ^ i := by
    calc ((k : ℝ) ^ i * (n.choose (k - i) : ℝ) * ((2 : ℝ) ^ i) ^ i) * ((n - k : ℕ) : ℝ) ^ i
        = ((n.choose (k - i) : ℝ) * ((n - k : ℕ) : ℝ) ^ i) * ((k : ℝ) * 2 ^ i) ^ i := by
          ring
      _ ≤ (n.choose k * (k : ℝ) ^ i) * ((k : ℝ) * 2 ^ i) ^ i := by gcongr
      _ = n.choose k * ((k : ℝ) ^ 2 * 2 ^ i) ^ i := by ring
      _ ≤ n.choose k * (((n - k : ℕ) : ℝ) / k) ^ i := by gcongr
      _ = (n.choose k * (1 / (k : ℝ)) ^ i) * ((n - k : ℕ) : ℝ) ^ i := by
          rw [div_eq_mul_one_div, mul_pow]; ring
  calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2)
      ≤ (k : ℝ) ^ i * (n.choose (k - i) : ℝ) * ((2 : ℝ) ^ i) ^ i := by
        rw [← pow_mul, ← sq]; gcongr
    _ ≤ n.choose k * (1 / (k : ℝ)) ^ i := le_of_mul_le_mul_right key (pow_pos hnk0 i)

/-- The sum over `D'` for one `D`. -/
lemma s229se_inner_le {n k i0 : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hi0 : ∀ i, 1 ≤ i → i ≤ i0 → (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k) (hi0k : i0 ≤ k)
    (hnk : (k : ℝ) * 2 ^ k ≤ ((n - k : ℕ) : ℝ)) (D : Finset (Fin n)) (hD : D.card = k) :
    ∑ D' ∈ powersetCard k (univ : Finset (Fin n)), s229se_G3 i0 D D' ≤
      (1 + 2 / k) * n.choose k := by
  classical
  set P := powersetCard k (univ : Finset (Fin n))
  set P0 := P.filter fun D' => (D ∩ D').card ≤ i0
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have step1 : ∑ D' ∈ P, s229se_G3 i0 D D' ≤ ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun D' _ => ?_
    unfold s229se_G3
    split_ifs with h1 h2 h2 <;> first | exact le_refl _ | positivity | exact absurd h1.2 h2
  have step2 : ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) =
      ∑ i ∈ range (i0 + 1), ∑ D' ∈ P0.filter (fun D' => (D ∩ D').card = i),
        (2 : ℝ) ^ ((D ∩ D').card ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun D' => (D ∩ D').card) (fun D' hD' => by
      rw [Finset.mem_range]; have := (Finset.mem_filter.1 hD').2; omega) _).symm
  have step3 : ∀ i ∈ range (i0 + 1), ∑ D' ∈ P0.filter (fun D' => (D ∩ D').card = i),
      (2 : ℝ) ^ ((D ∩ D').card ^ 2) ≤
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * 2 ^ (i ^ 2) := by
    intro i _
    rw [Finset.sum_congr rfl fun D' hD' => by rw [(Finset.mem_filter.1 hD').2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : P0.filter (fun D' => (D ∩ D').card = i) ⊆
        P.filter (fun D' => (D ∩ D').card = i) := by
      intro D' hD'
      simp only [P0, Finset.mem_filter] at hD' ⊢
      exact ⟨hD'.1.1, hD'.2⟩
    have := (Finset.card_le_card hsub).trans (Modal.S045.card_meet_le (i := i) D hD)
    exact_mod_cast this
  have hc : (0 : ℝ) ≤ n.choose k := by positivity
  have step4 : ∑ i ∈ range (i0 + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
      2 ^ (i ^ 2) ≤ n.choose k + ∑ i ∈ Ico 1 (i0 + 1), n.choose k * (1 / (k : ℝ)) ^ i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    refine add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_zero, mul_one]
      exact_mod_cast Nat.choose_le_choose k (Nat.sub_le n k)
    · have hi' := Finset.mem_Ico.1 hi
      exact s229se_term_le (by omega) hkn (by omega) (hi0 i hi'.1 (by omega)) hnk
  have hgeom : ∑ i ∈ Ico 1 (i0 + 1), (1 / (k : ℝ)) ^ i ≤ 2 / k := by
    have hx : 1 / (k : ℝ) < 1 := by
      rw [div_lt_one hkr]; exact_mod_cast (by omega : 1 < k)
    refine (geom_sum_Ico_le_of_lt_one (by positivity) hx).trans ?_
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_one, div_le_div_iff₀ (by linarith [hx]) hkr]
    field_simp
    nlinarith
  calc ∑ D' ∈ P, s229se_G3 i0 D D' ≤ ∑ D' ∈ P0, (2 : ℝ) ^ ((D ∩ D').card ^ 2) := step1
    _ ≤ ∑ i ∈ range (i0 + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          2 ^ (i ^ 2) := by rw [step2]; exact Finset.sum_le_sum step3
    _ ≤ n.choose k + ∑ i ∈ Ico 1 (i0 + 1), n.choose k * (1 / (k : ℝ)) ^ i := step4
    _ = n.choose k * (1 + ∑ i ∈ Ico 1 (i0 + 1), (1 / (k : ℝ)) ^ i) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ n.choose k * (1 + 2 / k) := by gcongr
    _ = (1 + 2 / k) * n.choose k := by ring

/-- `k² 2^i ≤ 2^k` for `1 ≤ i ≤ i₀`. -/
lemma s229se_i0_bound {k i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s229se_i0 k) :
    (k : ℝ) ^ 2 * 2 ^ i ≤ 2 ^ k := by
  unfold s229se_i0 at h2
  have hc : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hck : 2 * Nat.clog 2 k + i ≤ k := by omega
  have : k ^ 2 * 2 ^ i ≤ 2 ^ k := by
    calc k ^ 2 * 2 ^ i ≤ (2 ^ Nat.clog 2 k) ^ 2 * 2 ^ i := by gcongr
      _ = 2 ^ (2 * Nat.clog 2 k + i) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hck
  exact_mod_cast this

open Classical in
/-- **The count at a fixed size.** -/
theorem s229se_count_fixed {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnk : (k : ℝ) * 2 ^ k ≤ ((n - k : ℕ) : ℝ)) :
    (∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k,
      if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 (s229se_i0 k) t t' then
        (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) ≤ (1 + 2 / k) * s229se_N n k ^ 2 := by
  have e : ∀ t t' : s229se_T n,
      (if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 (s229se_i0 k) t t' then
        (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) =
      if s229se_Adm t ∧ s229se_Adm t' then s229se_G3 (s229se_i0 k) t.1 t'.1 else 0 := by
    intro t t'
    unfold s229se_G3 s229se_Case3
    by_cases h : s229se_Adm t ∧ s229se_Adm t'
    · simp only [h, true_and, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
  simp_rw [e]
  rw [s229se_count_eq]
  have hin : ∀ D ∈ powersetCard k (univ : Finset (Fin n)),
      ∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
        (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ)) ^ 2 * s229se_G3 (s229se_i0 k) D D' ≤
      (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ)) ^ 2 * ((1 + 2 / k) * n.choose k) := by
    intro D hD
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (s229se_inner_le hk hkn (fun i h1 h2 => s229se_i0_bound h1 h2)
      (by unfold s229se_i0; omega) hnk D (Finset.mem_powersetCard.1 hD).2) (by positivity)
  refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold s229se_N
  ring

/-- **`s229se_Piece3Count`**, with `δ_k = 2/k`. -/
theorem s229se_piece3Count : s229se_Piece3Count := by
  refine ⟨fun k => 2 / (k : ℝ), ?_, ?_⟩
  · simpa using tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hn : s229s_n k = k * 2 ^ (k + 1) := rfl
    have hkn : k ≤ s229s_n k := by have := s229se_four_k (k := k) (by omega); omega
    refine s229se_count_fixed hk hkn ?_
    have h1 : k * 2 ^ k ≤ s229s_n k - k := by
      rw [hn, pow_succ]
      have : k ≤ k * 2 ^ k := Nat.le_mul_of_pos_right k (by positivity)
      have e : k * (2 ^ k * 2) = k * 2 ^ k + k * 2 ^ k := by ring
      omega
    exact_mod_cast h1

end Modal.S229S
