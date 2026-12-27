import Maths.Random.S229SEBigPair
import Maths.Random.S229SERatio

/-!
# S229SE: case (ii) of the book's Lemma 3 (Theorem 14.29), and Stage E

Proves `s229se_Piece2` of `S229SEPlan.lean` (`s229se_piece2`): along `n = n*_k = k 2^{k+1}`,
`m₀ = ⌊log₂ n⌋`, the ordered pairs of triples `t = (D, r, y)`, `t' = (D', r', y')` with
`D' ≠ D` and `|D ∩ D'| > i₀ = k - 2⌈log₂ k⌉` contribute at most
`δ_k = 2^{15} k^{12} e^{-k/2}` to `E[Y₀²]` for `k ≥ 32`. With `s229se_stageE_of_piece2`
(`S229SERatio.lean`) this gives **Stage E** (`s229se_stageE : s229s_StageE`), the book's
Lemma 3: `E[Y₀²] ≤ E[Y₀] + (1 + δ_k) E[Y₀]² + δ_k` along `n*_k`.

## Proof

* **One pair** (`s229sb_pp_num`, `S229SEBigPair.lean`):
  `P(ℰ_t ∧ ℰ_{t'}) ≤ M ∏_{v ∈ D' \ D} φ(v) · g(r') g(y')` with
  `M = 4 · 2^{-(k²+2k)} (1 - (3/4)2^{-k})^{n-2k-4}`, `φ(v) = 2^{-(k+2)}` for `v ∈ {r, y}` and
  `2^{-(k+2)-(i₀+1)}` otherwise, `g(v) = 1` on `D ∪ {r, y}` and `2^{-(i₀+1)}` otherwise.
* **The sum over `D'`** (`s229sb_sumD`): writing `D' = (D ∩ D') ∪ (D' \ D)` and charging a
  factor `ε` to each point of `D \ D'` (as many as of `D' \ D`),
  `∑_{D' ≠ D} ∏_{D' \ D} φ ≤ (1 + ε)^k (∏_{v ∉ D}(1 + φ(v)/ε) - 1) ≤ (1+ε)^k X e^X` with
  `X ≥ ∑_v φ(v)/ε`; `ε = 1/k`. The sums over `r'`, `y'` are at most `k + 2 + n 2^{-(i₀+1)}` each.
* **The sum over `t`**: `C(n,k)(n-k)(n-k-1)` admissible triples (`s229sb_fixed`).
* **Along `n*_k`** (`s229sb_B_le`): `C(n,k) 2^{-k²} ≤ (2e)^k`, `n² 2^{-2k} = 4k²`,
  `(1 - (3/4)2^{-k})^{n-2k-4} ≤ e^{1 - 3k/2}`, `n 2^{-(i₀+1)} ≤ 4k³`, `X ≤ (3/2)k⁴ 2^{-k} ≤ 1`,
  so the total is at most `1176 e³ k^{12} e^{-k/2} ≤ 2^{15} k^{12} e^{-k/2}`.

## Deviation from the book

The book's case (ii) keeps the window (W) through the events `ℰ^B_t` on `V \ (B \ D)` and needs
`∑_t P(ℰ^B_t) ≤ C 2^{|B|}`, a first-moment computation on fewer points with a lowered window.
Here the window is dropped and the full patterns of both triples are kept instead (the crude
bound of `S229SECoinc.lean`, without its reduction of the patterns): the sum over the triples
`t` is then `(2/√e)^k poly(k)` instead of `O(1)`, but the second triple costs `2^{-k} poly(k)`
(the book's `4u²(ku2^{-k+l})^l`), so the total is still `O(k^{12} e^{-k/2})`. The coincidences
(`r` or `y` in `D' \ D`, `r'` or `y'` in `D ∪ {r, y}`) need no separate treatment: they only
change the weights `φ`, `g`. (An absolute bound without (W) fails for the generic pairs of
case (iii), whose count is not small; in case (ii) the count of `t'` pays for it.)

## Not formalised

Nothing of `s229se_Piece2` is left out, and `s229s_StageE` is now proved in full.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

variable {n : ℕ}

/-! ## The sum over `D'` -/

/-- `∑_{A ⊆ s, A ≠ ∅} ∏_A ψ = ∏_s (1 + ψ) - 1`. -/
lemma s229sb_sum_nonempty (s : Finset (Fin n)) (ψ : Fin n → ℝ) :
    ∑ A ∈ s.powerset, (if A ≠ ∅ then ∏ v ∈ A, ψ v else 0) = ∏ v ∈ s, (1 + ψ v) - 1 := by
  have hpt : ∀ A ∈ s.powerset, (if A ≠ ∅ then ∏ v ∈ A, ψ v else 0) =
      ∏ v ∈ A, ψ v - (if ∅ = A then 1 else 0) := by
    intro A _
    by_cases h : A = ∅
    · subst h; simp
    · rw [ite_eq_left h, ite_eq_right (Ne.symm h), sub_zero]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    ite_eq_left (Finset.empty_mem_powerset s), Finset.prod_one_add]

/-- **The sum over `D'`**:
`∑_{|D'| = k, D' ≠ D} ∏_{D' \ D} φ ≤ (1+ε)^k (∏_{v ∉ D}(1 + φ/ε) - 1)`. -/
lemma s229sb_sumD {k : ℕ} (D : Finset (Fin n)) (hD : D.card = k) (φ : Fin n → ℝ)
    (hφ : ∀ v, 0 ≤ φ v) {ε : ℝ} (hε : 0 < ε) :
    ∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
        (if D' ≠ D then ∏ v ∈ D' \ D, φ v else 0) ≤
      (1 + ε) ^ k * (∏ v ∈ Dᶜ, (1 + φ v / ε) - 1) := by
  classical
  set P := powersetCard k (univ : Finset (Fin n))
  let f : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun D' => (D ∩ D', D' \ D)
  let G : Finset (Fin n) × Finset (Fin n) → ℝ := fun q =>
    ε ^ (D \ q.1).card * (if q.2 ≠ ∅ then ∏ v ∈ q.2, φ v / ε else 0)
  have hG0 : ∀ q, 0 ≤ G q := fun q => by
    simp only [G]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact Finset.prod_nonneg fun v _ => div_nonneg (hφ v) hε.le
    · exact le_refl 0
  have hinj : Set.InjOn f P := by
    intro a _ b _ h
    simp only [f, Prod.mk.injEq] at h
    ext v
    have h1 := congrArg (v ∈ ·) h.1
    have h2 := congrArg (v ∈ ·) h.2
    simp only [Finset.mem_inter, Finset.mem_sdiff, eq_iff_iff] at h1 h2
    by_cases hv : v ∈ D <;> simp_all
  have hFG : ∀ D' ∈ P, (if D' ≠ D then ∏ v ∈ D' \ D, φ v else 0) = G (f D') := by
    intro D' hD'
    have hc : D'.card = k := (Finset.mem_powersetCard.1 hD').2
    simp only [G, f]
    by_cases h : D' = D
    · subst h; simp
    · have hne : D' \ D ≠ ∅ := by
        intro h0
        rw [Finset.sdiff_eq_empty_iff_subset] at h0
        exact h (Finset.eq_of_subset_of_card_le h0 (by rw [hc, hD]))
      have hcard : (D \ (D ∩ D')).card = (D' \ D).card := by
        rw [Finset.sdiff_inter_self_left, Finset.card_sdiff, Finset.card_sdiff, hc, hD,
          Finset.inter_comm]
      rw [ite_eq_left h, ite_eq_left hne, hcard, Finset.prod_div_distrib, Finset.prod_const,
        mul_div_cancel₀ _ (pow_ne_zero _ hε.ne')]
  have hsub : P.image f ⊆ D.powerset ×ˢ Dᶜ.powerset := by
    intro q hq
    obtain ⟨D', -, rfl⟩ := Finset.mem_image.1 hq
    simp only [f, Finset.mem_product, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_left, fun v hv => ?_⟩
    rw [Finset.mem_compl]
    exact (Finset.mem_sdiff.1 hv).2
  calc ∑ D' ∈ P, (if D' ≠ D then ∏ v ∈ D' \ D, φ v else 0)
      = ∑ D' ∈ P, G (f D') := Finset.sum_congr rfl hFG
    _ = ∑ q ∈ P.image f, G q := (Finset.sum_image hinj).symm
    _ ≤ ∑ q ∈ D.powerset ×ˢ Dᶜ.powerset, G q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hG0 q
    _ = (∑ B ∈ D.powerset, ε ^ (D \ B).card) *
          ∑ A ∈ Dᶜ.powerset, (if A ≠ ∅ then ∏ v ∈ A, φ v / ε else 0) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = (1 + ε) ^ k * (∏ v ∈ Dᶜ, (1 + φ v / ε) - 1) := by
        rw [s229sb_sum_nonempty]
        congr 1
        rw [← hD, ← Finset.sum_pow_mul_eq_add_pow 1 ε D]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [one_pow, one_mul, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hB)]

/-- `∏(1 + ψ) - 1 ≤ X e^X` when `∑ ψ ≤ X`. -/
lemma s229sb_prod_sub_one (s : Finset (Fin n)) (ψ : Fin n → ℝ) (hψ : ∀ v, 0 ≤ ψ v) {X : ℝ}
    (hX : ∑ v ∈ s, ψ v ≤ X) : ∏ v ∈ s, (1 + ψ v) - 1 ≤ X * Real.exp X := by
  have h1 := Real.prod_one_add_le_exp_sum s hψ
  have h2 : Real.exp (∑ v ∈ s, ψ v) ≤ Real.exp X := Real.exp_le_exp.2 hX
  have h3 : Real.exp X - 1 ≤ X * Real.exp X := by
    have h := Real.add_one_le_exp (-X)
    have he : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos X
    nlinarith
  linarith

/-- `∑_v (if v ∈ S then 1 else b) ≤ |S| + n b`. -/
lemma s229sb_sum_ite (S : Finset (Fin n)) {b : ℝ} (hb : 0 ≤ b) :
    ∑ v : Fin n, (if v ∈ S then (1 : ℝ) else b) ≤ S.card + n * b := by
  have hpt : ∀ v : Fin n, (if v ∈ S then (1 : ℝ) else b) ≤ (if v ∈ S then 1 else 0) + b := by
    intro v; split_ifs <;> linarith
  refine (Finset.sum_le_sum fun v _ => hpt v).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ## The sum at a fixed size -/

/-- `X = k 2^{-(k+2)} (2 + n 2^{-(i₀+1)})`. -/
noncomputable def s229sb_Xr (n k i0 : ℕ) : ℝ :=
  k * (1 / 2 : ℝ) ^ (k + 2) * (2 + n * (1 / 2 : ℝ) ^ (i0 + 1))

lemma s229sb_Xr_nonneg (n k i0 : ℕ) : 0 ≤ s229sb_Xr n k i0 := by
  unfold s229sb_Xr; positivity

/-- The bound of the fixed-size theorem. -/
noncomputable def s229sb_B (n k i0 : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
    (4 * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * s229sb_c1 k ^ (n - (2 * k + 4))) *
      ((1 + 1 / (k : ℝ)) ^ k * (s229sb_Xr n k i0 * Real.exp (s229sb_Xr n k i0)) *
        (k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1)) ^ 2)

lemma s229sb_sum_g (i0 : ℕ) {k : ℕ} (D : Finset (Fin n)) (hD : D.card = k) (r y : Fin n) :
    ∑ v : Fin n, s229sb_g i0 D r y v ≤ k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1) := by
  refine (s229sb_sum_ite (insert r (insert y D)) (by positivity)).trans ?_
  have : (insert r (insert y D)).card ≤ k + 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le y D
    omega
  have h : ((insert r (insert y D)).card : ℝ) ≤ k + 2 := by exact_mod_cast this
  linarith

lemma s229sb_sum_phi (k i0 : ℕ) (r y : Fin n) (hk : 1 ≤ k) :
    ∑ v ∈ (univ : Finset (Fin n)), s229sb_phi k i0 r y v / (1 / (k : ℝ)) ≤ s229sb_Xr n k i0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ∀ v, s229sb_phi k i0 r y v / (1 / (k : ℝ)) = k * (1 / 2 : ℝ) ^ (k + 2) *
      (if v ∈ ({r, y} : Finset (Fin n)) then 1 else (1 / 2 : ℝ) ^ (i0 + 1)) := fun v => by
    unfold s229sb_phi; field_simp
  rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.mul_sum]
  unfold s229sb_Xr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (s229sb_sum_ite _ (by positivity)).trans ?_
  have : (({r, y} : Finset (Fin n)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  linarith

open Classical in
/-- The bound for one triple `t`, summed over `t'`. -/
lemma s229sb_inner {k m0 i0 : ℕ} (hk : 1 ≤ k) (t : s229se_T n) (ht : t.1.card = k) :
    ∑ t' ∈ s229s_Trip n k, (if s229se_Case2 i0 t t' then s229se_pp k m0 t t' else 0) ≤
      (if s229se_Adm t then (1 : ℝ) else 0) *
        ((4 * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * s229sb_c1 k ^ (n - (2 * k + 4))) *
          ((1 + 1 / (k : ℝ)) ^ k * (s229sb_Xr n k i0 * Real.exp (s229sb_Xr n k i0)) *
            (k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1)) ^ 2)) := by
  obtain ⟨D, r, y⟩ := t
  dsimp only at ht ⊢
  set M := 4 * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * s229sb_c1 k ^ (n - (2 * k + 4)) with hM_def
  have hM : 0 ≤ M := mul_nonneg (by positivity) (pow_nonneg (s229sb_c1_nonneg k) _)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  by_cases ha : s229se_Adm (D, r, y)
  swap
  · rw [ite_eq_right ha, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun t' _ => ?_)
    split_ifs
    · exact s229se_pp_zero fun h => ha h.1
    · rfl
  rw [ite_eq_left ha, one_mul]
  -- pointwise
  have hpt : ∀ t' ∈ s229s_Trip n k, (if s229se_Case2 i0 (D, r, y) t' then
      s229se_pp k m0 (D, r, y) t' else 0) ≤
      M * ((if t'.1 ≠ D then ∏ v ∈ t'.1 \ D, s229sb_phi k i0 r y v else 0) *
        (s229sb_g i0 D r y t'.2.1 * s229sb_g i0 D r y t'.2.2)) := by
    intro t' ht'
    have hc' : t'.1.card = k := (Finset.mem_filter.1 ht').2
    have hR : 0 ≤ M * ((if t'.1 ≠ D then ∏ v ∈ t'.1 \ D, s229sb_phi k i0 r y v else 0) *
        (s229sb_g i0 D r y t'.2.1 * s229sb_g i0 D r y t'.2.2)) := by
      refine mul_nonneg hM (mul_nonneg ?_ (mul_nonneg (s229sb_g_nonneg _ _ _ _ _)
        (s229sb_g_nonneg _ _ _ _ _)))
      split_ifs
      · exact Finset.prod_nonneg fun v _ => s229sb_phi_nonneg _ _ _ _ _
      · exact le_refl 0
    by_cases h2 : s229se_Case2 i0 (D, r, y) t'
    · rw [ite_eq_left h2]
      by_cases ha' : s229se_Adm t'
      · rw [ite_eq_left h2.1]; exact s229sb_pp_num (m0 := m0) ha ha' ht hc' hk h2.2
      · rw [s229se_pp_zero fun h => ha' h.2]; exact hR
    · rw [ite_eq_right h2]; exact hR
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, s229se_trip_sum_eq]
  have hgg : ∀ D' : Finset (Fin n), ∑ p : Fin n × Fin n,
      (if (D', p).1 ≠ D then ∏ v ∈ (D', p).1 \ D, s229sb_phi k i0 r y v else 0) *
        (s229sb_g i0 D r y (D', p).2.1 * s229sb_g i0 D r y (D', p).2.2) =
      (if D' ≠ D then ∏ v ∈ D' \ D, s229sb_phi k i0 r y v else 0) *
        ((∑ v : Fin n, s229sb_g i0 D r y v) * ∑ v : Fin n, s229sb_g i0 D r y v) := by
    intro D'
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hgg]
  rw [← Finset.sum_mul]
  have hsD := s229sb_sumD D ht (s229sb_phi k i0 r y) (s229sb_phi_nonneg k i0 r y) hε
  have hprod := s229sb_prod_sub_one Dᶜ (fun v => s229sb_phi k i0 r y v / (1 / (k : ℝ)))
    (fun v => div_nonneg (s229sb_phi_nonneg k i0 r y v) hε.le)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
      div_nonneg (s229sb_phi_nonneg k i0 r y v) hε.le).trans (s229sb_sum_phi k i0 r y hk))
  have hg := s229sb_sum_g i0 D ht r y
  have hg0 : 0 ≤ ∑ v : Fin n, s229sb_g i0 D r y v :=
    Finset.sum_nonneg fun v _ => s229sb_g_nonneg _ _ _ _ _
  have hS0 : 0 ≤ ∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
      (if D' ≠ D then ∏ v ∈ D' \ D, s229sb_phi k i0 r y v else 0) :=
    Finset.sum_nonneg fun D' _ => by
      split_ifs
      · exact Finset.prod_nonneg fun v _ => s229sb_phi_nonneg _ _ _ _ _
      · exact le_refl 0
  refine mul_le_mul_of_nonneg_left ?_ hM
  calc (∑ D' ∈ powersetCard k (univ : Finset (Fin n)),
        (if D' ≠ D then ∏ v ∈ D' \ D, s229sb_phi k i0 r y v else 0)) *
        ((∑ v : Fin n, s229sb_g i0 D r y v) * ∑ v : Fin n, s229sb_g i0 D r y v)
      ≤ ((1 + 1 / (k : ℝ)) ^ k * (s229sb_Xr n k i0 * Real.exp (s229sb_Xr n k i0))) *
          ((k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1)) * (k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1))) := by
        refine mul_le_mul (hsD.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))
          (mul_le_mul hg hg hg0 (hg0.trans hg)) (mul_nonneg hg0 hg0) ?_
        exact mul_nonneg (by positivity)
          (mul_nonneg (s229sb_Xr_nonneg n k i0) (Real.exp_pos _).le)
    _ = _ := by ring

open Classical in
/-- **Case (ii) at a fixed size.** -/
theorem s229sb_fixed {n k : ℕ} (m0 i0 : ℕ) (hk : 1 ≤ k) :
    s229se_S n k m0 (s229se_Case2 i0) ≤ s229sb_B n k i0 := by
  rw [s229se_S_eq]
  set K := (4 * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * s229sb_c1 k ^ (n - (2 * k + 4))) *
    ((1 + 1 / (k : ℝ)) ^ k * (s229sb_Xr n k i0 * Real.exp (s229sb_Xr n k i0)) *
      (k + 2 + n * (1 / 2 : ℝ) ^ (i0 + 1)) ^ 2) with hK
  have hin : ∀ t ∈ s229s_Trip n k,
      (∑ t' ∈ s229s_Trip n k, if s229se_Case2 i0 t t' then s229se_pp k m0 t t' else 0) ≤
        (if s229se_Adm t then (1 : ℝ) else 0) * K := fun t ht =>
    s229sb_inner (m0 := m0) (i0 := i0) hk t (Finset.mem_filter.1 ht).2
  refine (Finset.sum_le_sum hin).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, s229se_trip_sum_eq]
  rw [Finset.sum_congr rfl fun D hD => s229se_adm_count D (Finset.mem_powersetCard.1 hD).2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold s229sb_B
  rw [hK]
  ring

/-! ## Along `n*_k` -/

lemma s229sb_four_k4 {k : ℕ} (hk : 32 ≤ k) : 4 * k ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : (j + 1) ^ 4 ≤ 2 * j ^ 4 := by
      have : 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 ≤ j ^ 4 := by
        have h3 : 32 * j ^ 3 ≤ j ^ 4 := by
          rw [show j ^ 4 = j * j ^ 3 by ring]; exact Nat.mul_le_mul_right _ hj
        have h4 : j ^ 2 ≤ j ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h5 : j ≤ j ^ 3 := by
          calc j = j ^ 1 := (pow_one j).symm
            _ ≤ j ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have h6 : 1 ≤ j ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
      nlinarith
    calc 4 * (j + 1) ^ 4 ≤ 2 * (4 * j ^ 4) := by omega
      _ ≤ 2 * 2 ^ j := by omega
      _ = 2 ^ (j + 1) := by ring

/-- `n 2^{-(i₀+1)} ≤ 4k³` along `n*_k`. -/
lemma s229sb_nb {k : ℕ} (hk : 2 ≤ k) :
    ((s229s_n k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s229se_i0 k + 1) ≤ 4 * (k : ℝ) ^ 3 := by
  set c := Nat.clog 2 k
  have hi0 : s229se_i0 k ≤ k := by unfold s229se_i0; omega
  have hki : k - s229se_i0 k ≤ 2 * c := by unfold s229se_i0; omega
  have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) (by omega)
  have hc2 : 2 ^ c ≤ 2 * k := by
    have hlt : 2 ^ (c - 1) < k := by
      have := Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)
      rwa [Nat.pred_eq_sub_one] at this
    have e : 2 ^ c = 2 * 2 ^ (c - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc1]
    omega
  have hpow : 2 ^ (k - s229se_i0 k) ≤ 4 * k ^ 2 := by
    calc 2 ^ (k - s229se_i0 k) ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by norm_num) hki
      _ = (2 ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hc2 2
      _ = 4 * k ^ 2 := by ring
  have hpowR : (2 : ℝ) ^ (k - s229se_i0 k) ≤ 4 * (k : ℝ) ^ 2 := by exact_mod_cast hpow
  have e : ((s229s_n k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s229se_i0 k + 1) =
      k * 2 ^ (k - s229se_i0 k) := by
    rw [s229sc_n_eq]
    have e2 : (2 : ℝ) ^ k = 2 ^ (k - s229se_i0 k) * 2 ^ s229se_i0 k := by
      rw [← pow_add, Nat.sub_add_cancel hi0]
    rw [e2, pow_succ]
    have e3 : (2 : ℝ) ^ s229se_i0 k * (1 / 2) ^ s229se_i0 k = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (k * 2 ^ (k - s229se_i0 k) : ℝ) * e3
  rw [e]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-- `(1 - (3/4) 2^{-k})^{n - 2k - 4} ≤ e^{1 - 3k/2}` along `n*_k`, `k ≥ 4`. -/
lemma s229sb_c1_pow {k : ℕ} (hk : 4 ≤ k) :
    s229sb_c1 k ^ (s229s_n k - (2 * k + 4)) ≤ Real.exp (1 - 3 / 2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set h := (1 / 2 : ℝ) ^ k with hh
  have hh2 : h * 2 ^ k = 1 := s229sc_half_mul k
  have hpos : 0 < h := by positivity
  have hsq : (k : ℝ) ^ 2 ≤ 2 ^ k := by exact_mod_cast s229sc_sq_le_pow hk
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h24 : (2 * k + 4 : ℝ) ≤ 2 ^ k := by nlinarith
  have h24' : (2 * k + 4 : ℝ) * h ≤ 1 := by
    calc (2 * k + 4 : ℝ) * h ≤ 2 ^ k * h := mul_le_mul_of_nonneg_right h24 hpos.le
      _ = 1 := by rw [mul_comm]; exact hh2
  have hn : 2 * k + 4 ≤ s229s_n k := by
    have : s229s_n k = k * 2 ^ (k + 1) := rfl
    have h2 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this]; nlinarith
  have hM : ((s229s_n k - (2 * k + 4) : ℕ) : ℝ) = 2 * k * 2 ^ k - 2 * k - 4 := by
    rw [Nat.cast_sub hn, s229sc_n_eq]; push_cast; ring
  set x := 3 / 4 * h with hx
  have hc : s229sb_c1 k = 1 - x := rfl
  have hxM : 3 / 2 * k - 1 ≤ x * ((s229s_n k - (2 * k + 4) : ℕ) : ℝ) := by
    rw [hM, hx]
    have e : 3 / 4 * h * (2 * k * 2 ^ k - 2 * k - 4) =
        3 / 4 * (2 * k * (h * 2 ^ k) - (2 * k + 4) * h) := by ring
    rw [e, hh2]
    nlinarith
  calc s229sb_c1 k ^ (s229s_n k - (2 * k + 4))
      ≤ Real.exp (-x) ^ (s229s_n k - (2 * k + 4)) := by
        rw [hc]
        exact pow_le_pow_left₀ (hc ▸ s229sb_c1_nonneg k) (Real.one_sub_le_exp_neg x) _
    _ = Real.exp (-(x * ((s229s_n k - (2 * k + 4) : ℕ) : ℝ))) := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (1 - 3 / 2 * k) := Real.exp_le_exp.2 (by linarith)

lemma s229sb_one_add_inv_pow (k : ℕ) : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast h
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := by
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; field_simp

lemma s229sb_e3 : Real.exp 1 ^ 3 ≤ 21 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h1 : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ h0.le (by linarith) 3
  norm_num at h1 ⊢
  linarith

/-- `B(n*_k, k, i₀) ≤ 2^{15} k^{12} e^{-k/2}` for `k ≥ 32`. -/
lemma s229sb_B_le {k : ℕ} (hk : 32 ≤ k) :
    s229sb_B (s229s_n k) k (s229se_i0 k) ≤ 2 ^ 15 * (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k := by
  have hk1 : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set n := s229s_n k
  set E := Real.exp 1
  set H := (1 / 2 : ℝ) ^ k
  have hH : H * 2 ^ k = 1 := s229sc_half_mul k
  have hH0 : 0 < H := by positivity
  set nb := (n : ℝ) * (1 / 2 : ℝ) ^ (s229se_i0 k + 1)
  have hnb : nb ≤ 4 * (k : ℝ) ^ 3 := s229sb_nb (by omega)
  have hnb0 : 0 ≤ nb := by positivity
  set X := s229sb_Xr n k (s229se_i0 k)
  have hX : X ≤ 3 / 2 * (k : ℝ) ^ 4 * H := by
    have e : X = k * (H / 4) * (2 + nb) := by
      simp only [X, s229sb_Xr, H, nb]; rw [pow_add]; ring
    rw [e]
    have hk3 : (2 : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have : k * (H / 4) * (2 + nb) ≤ k * (H / 4) * (6 * (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  have hX0 : 0 ≤ X := by simp only [X, s229sb_Xr]; positivity
  have hX1 : X ≤ 1 := by
    have h4 : (4 * (k : ℝ) ^ 4) ≤ 2 ^ k := by exact_mod_cast s229sb_four_k4 hk
    have : (k : ℝ) ^ 4 * H ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right h4 hH0.le
      rw [mul_comm ((2 : ℝ) ^ k), hH] at this
      linarith
    nlinarith
  have hXe : X * Real.exp X ≤ 3 / 2 * (k : ℝ) ^ 4 * H * E :=
    mul_le_mul hX (Real.exp_le_exp.2 hX1) (Real.exp_pos X).le (by positivity)
  have hC := s229sc_choose_bound k
  have hc := s229sb_c1_pow (k := k) (by omega)
  have hc0 : 0 ≤ s229sb_c1 k ^ (n - (2 * k + 4)) := pow_nonneg (s229sb_c1_nonneg k) _
  have hnk : ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * k) ≤
      4 * (k : ℝ) ^ 2 := by
    have h1 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    have h2 : ((n - k - 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le n k)
    have e : (n : ℝ) * n * (1 / 2 : ℝ) ^ (2 * k) = 4 * (k : ℝ) ^ 2 := by
      rw [s229sc_n_eq, pow_mul']
      have : (2 * (k : ℝ) * 2 ^ k) * (2 * k * 2 ^ k) * ((1 / 2) ^ k) ^ 2 =
          4 * (k : ℝ) ^ 2 * (H * 2 ^ k) ^ 2 := by simp only [H]; ring
      rw [this, hH]; ring
    calc ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * k)
        ≤ (n : ℝ) * n * (1 / 2 : ℝ) ^ (2 * k) := by gcongr
      _ = _ := e
  have hK6 : ((k : ℝ) + 2 + nb) ^ 2 ≤ 49 * (k : ℝ) ^ 6 := by
    have h1 : (k : ℝ) + 2 ≤ 3 * (k : ℝ) ^ 3 := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : (k : ℝ) + 2 + nb ≤ 7 * (k : ℝ) ^ 3 := by linarith
    have h3 : (0 : ℝ) ≤ (k : ℝ) + 2 + nb := by positivity
    calc ((k : ℝ) + 2 + nb) ^ 2 ≤ (7 * (k : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = 49 * (k : ℝ) ^ 6 := by ring
  have hE1 := s229sb_one_add_inv_pow k
  have e1 : s229sb_B n k (s229se_i0 k) =
      ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) *
        (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) *
          (4 * s229sb_c1 k ^ (n - (2 * k + 4))) * (1 + 1 / (k : ℝ)) ^ k *
            (X * Real.exp X) * ((k : ℝ) + 2 + nb) ^ 2 := by
    unfold s229sb_B
    rw [pow_add]
    ring
  rw [e1]
  have hexp : Real.exp (1 - 3 / 2 * k) = E * Real.exp (-3 / 2) ^ k := by
    rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]; ring_nf; exact mul_comm _ _
  have hhalf : Real.exp (-1 / 2) ^ k = E ^ k * Real.exp (-3 / 2) ^ k := by
    rw [← mul_pow, ← Real.exp_add]; norm_num
  clear_value H
  have hE0 : 0 < E := Real.exp_pos 1
  calc ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) *
        (((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) *
          (4 * s229sb_c1 k ^ (n - (2 * k + 4))) * (1 + 1 / (k : ℝ)) ^ k *
            (X * Real.exp X) * ((k : ℝ) + 2 + nb) ^ 2
      ≤ (2 * E) ^ k * (4 * (k : ℝ) ^ 2) * (4 * Real.exp (1 - 3 / 2 * k)) * E *
          (3 / 2 * (k : ℝ) ^ 4 * H * E) * (49 * (k : ℝ) ^ 6) := by
        gcongr
    _ = 1176 * E ^ 3 * (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k := by
        rw [hexp, hhalf, mul_pow]
        have hE : E ^ k ≠ 0 := pow_ne_zero _ hE0.ne'
        generalize Real.exp (-3 / 2) ^ k = Q
        generalize E ^ k = Ek at hE ⊢
        generalize (2 : ℝ) ^ k = T at hH ⊢
        linear_combination (1176 * E ^ 3 * (k : ℝ) ^ 12 * Ek * Q) * hH
    _ ≤ 2 ^ 15 * (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k := by
        have h21 : E ^ 3 ≤ 21 := s229sb_e3
        have : (0 : ℝ) ≤ (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k := by positivity
        nlinarith

/-! ## `s229se_Piece2` and Stage E -/

lemma s229sb_delta_tendsto :
    Tendsto (fun k : ℕ => 2 ^ 15 * (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k) atTop (𝓝 0) := by
  have hr : |Real.exp (-1 / 2)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num
  have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 12 hr).const_mul (2 ^ 15 : ℝ)
  rw [mul_zero] at this
  refine this.congr fun k => ?_
  ring

/-- **`s229se_Piece2`**: case (ii) gives at most `δ_k = 2^{15} k^{12} e^{-k/2} → 0` along `n*_k`
(for `k ≥ 32`). -/
theorem s229se_piece2 : s229se_Piece2 := by
  refine ⟨fun k => 2 ^ 15 * (k : ℝ) ^ 12 * Real.exp (-1 / 2) ^ k, s229sb_delta_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 32] with k hk
  exact (s229sb_fixed (n := s229s_n k) (s229s_m0 k) (s229se_i0 k) (by omega)).trans
    (s229sb_B_le hk)

/-- **Stage E** (the book's Lemma 3 of Theorem 14.29):
`E[Y₀²] ≤ E[Y₀] + (1 + δ_k) E[Y₀]² + δ_k` along `n*_k`, with `δ_k → 0`. -/
theorem s229se_stageE : s229s_StageE := s229se_stageE_of_piece2 s229se_piece2

end Modal.S229S
