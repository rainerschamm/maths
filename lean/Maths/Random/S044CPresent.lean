import Maths.Random.S044CEv
import Maths.Random.S041Thm42

/-!
# S44 (monograph Theorem 7.10) in general: finding the seeds, and presence

The seeds of the seed points `y ≠ c` of `ℱ⁻` are found as in Theorem 42 (`S041Thm42.lean`), with
the blocks `W_y` cut down to the part `W` outside the candidates of the front end
(`s044c_Wb`): the seed points with loops get fixed seeds, the seed points without loops range
over the `k`-subsets of their blocks, and Markov's inequality over the tuples of independent
seeds, with `s044c_eventually` for each tuple, gives `s044c_present`.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Modal.S044B Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} {r t c x0 : F}
  [Nonempty (s044c_Fm r t)] {p : ℝ}

section Tuples

variable (D : ForestData (s044c_RFm RF r t)) (cm : s044c_Fm r t) (p : ℝ) (n : ℕ)

/-- The block of `y`: its part `W_y`, without the candidates. -/
noncomputable def s044c_Wb (y : s044c_Fm r t) : Finset (Fin n) :=
  W n y ∩ s044b_W (s044b_kr p n) (s044b_M p n)

/-- The seed points without loops. -/
noncomputable def s044c_Uf : Finset (s044c_Fm r t) :=
  univ.filter fun y => D.IsSeed y ∧ ¬ s044c_RFm RF r t y y

/-- The fixed seeds of the seed points with loops other than `c`. -/
noncomputable def s044c_S0 (y : s044c_Fm r t) : Finset (Fin n) :=
  if D.IsSeed y ∧ y ≠ cm then
    pick (fun Q => Q ⊆ s044c_Wb p n y ∧ Q.card = kS p (s044c_Fm r t) n) else ∅

/-- The candidate seeds of `y`. -/
noncomputable def s044c_cand (y : s044c_Fm r t) : Finset (Finset (Fin n)) :=
  if y ∈ s044c_Uf D then (s044c_Wb p n y).powersetCard (kS p (s044c_Fm r t) n)
  else {s044c_S0 D cm p n y}

/-- The tuples of seeds. -/
noncomputable def s044c_tuples : Finset (s044c_Fm r t → Finset (Fin n)) :=
  Fintype.piFinset (s044c_cand D cm p n)

variable {D cm p n}
variable (hW : ∀ y : s044c_Fm r t, kS p (s044c_Fm r t) n ≤ (s044c_Wb p n y).card)
include hW

lemma s044c_tuples_spec {T : s044c_Fm r t → Finset (Fin n)} (hT : T ∈ s044c_tuples D cm p n)
    (y : s044c_Fm r t) :
    T y ⊆ s044c_Wb p n y ∧ (D.IsSeed y → y ≠ cm → (T y).card = kS p (s044c_Fm r t) n) := by
  have h := Fintype.mem_piFinset.1 hT y
  unfold s044c_cand at h
  split_ifs at h with hy
  · exact ⟨(Finset.mem_powersetCard.1 h).1, fun _ _ => (Finset.mem_powersetCard.1 h).2⟩
  · rw [Finset.mem_singleton.1 h]
    unfold s044c_S0
    split_ifs with hs
    · have := pick_spec (Finset.exists_subset_card_eq (hW y))
      exact ⟨this.1, fun _ _ => this.2⟩
    · exact ⟨Finset.empty_subset _, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩

lemma s044c_tuples_W {T : s044c_Fm r t → Finset (Fin n)} (hT : T ∈ s044c_tuples D cm p n)
    (y : s044c_Fm r t) : T y ⊆ s044b_W (s044b_kr p n) (s044b_M p n) :=
  fun _ hv => (Finset.mem_inter.1 ((s044c_tuples_spec hW hT y).1 hv)).2

lemma s044c_tuples_disj {T : s044c_Fm r t → Finset (Fin n)} (hT : T ∈ s044c_tuples D cm p n)
    (y y' : s044c_Fm r t) (hne : y ≠ y') : Disjoint (T y) (T y') :=
  Finset.disjoint_left.2 fun _ h1 h2 => hne (W_disj
    (Finset.mem_inter.1 ((s044c_tuples_spec hW hT y).1 h1)).1
    (Finset.mem_inter.1 ((s044c_tuples_spec hW hT y').1 h2)).1)

omit hW in
lemma s044c_ind_iff (T : s044c_Fm r t → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s044c_Ind D T x ↔ ∀ y ∈ s044c_Uf D, s055Ind (T y) x := by
  simp only [s044c_Ind, s044c_Uf, Finset.mem_filter, Finset.mem_univ, true_and, s055Ind]
  exact ⟨fun h y hy => h y hy.1 hy.2, fun h y hs hl => h y ⟨hs, hl⟩⟩

lemma s044c_card_tuples :
    ((s044c_tuples D cm p n).card : ℝ) =
      ∏ y ∈ s044c_Uf D, ((s044c_Wb p n y).card.choose (kS p (s044c_Fm r t) n) : ℝ) := by
  have key : ∀ y, (((s044c_cand D cm p n y).card : ℕ) : ℝ) =
      if y ∈ s044c_Uf D then ((s044c_Wb p n y).card.choose (kS p (s044c_Fm r t) n) : ℝ)
      else 1 := by
    intro y
    unfold s044c_cand
    split_ifs with h1
    · rw [Finset.card_powersetCard]
    · simp
  rw [s044c_tuples, Fintype.card_piFinset]
  push_cast
  rw [Finset.prod_congr rfl fun y _ => key y, Finset.prod_ite_mem, Finset.univ_inter]

lemma s044c_pr_indep_tuple (_hp : 0 ≤ p) (_hp1 : p ≤ 1) {T : s044c_Fm r t → Finset (Fin n)}
    (hT : T ∈ s044c_tuples D cm p n) :
    pr p (s044c_Ind D T) =
      ((1 - p) ^ (kS p (s044c_Fm r t) n ^ 2)) ^ (s044c_Uf D).card := by
  have hK : ∀ x, s044c_Ind D T x ↔
      ∀ e ∈ (s044c_Uf D).biUnion (fun y => T y ×ˢ T y), x e = false := by
    intro x
    rw [s044c_ind_iff]
    simp only [Finset.mem_biUnion, Finset.mem_product, s055Ind]
    constructor
    · rintro h ⟨u, v⟩ ⟨y, hy, hu, hv⟩
      exact h y hy u hu v hv
    · intro h y hy u hu v hv
      exact h (u, v) ⟨y, hy, hu, hv⟩
  have hcm : ∀ y ∈ s044c_Uf D, (T y).card = kS p (s044c_Fm r t) n := by
    intro y hy
    have h := Fintype.mem_piFinset.1 hT y
    unfold s044c_cand at h
    rw [s041_if_pos hy] at h
    exact (Finset.mem_powersetCard.1 h).2
  rw [pr_congr hK, pr_allFalse, Finset.card_biUnion]
  · rw [← pow_mul, Finset.sum_congr rfl fun y hy => by rw [Finset.card_product, hcm y hy]]
    rw [Finset.sum_const, smul_eq_mul, sq, mul_comm]
  · intro y _ y' _ hne
    refine Finset.disjoint_left.2 fun e he he' => ?_
    rw [Finset.mem_product] at he he'
    exact Finset.disjoint_left.1 (s044c_tuples_disj hW hT y y' hne) he.1 he'.1

lemma s044c_sum_pr_indep (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ T ∈ s044c_tuples D cm p n, pr p (s044c_Ind D T) =
      ∏ y ∈ s044c_Uf D, ((s044c_Wb p n y).card.choose (kS p (s044c_Fm r t) n) : ℝ) *
        (1 - p) ^ (kS p (s044c_Fm r t) n ^ 2) := by
  rw [Finset.sum_congr rfl fun T hT => s044c_pr_indep_tuple hW hp hp1 hT, Finset.sum_const,
    nsmul_eq_mul, s044c_card_tuples hW, Finset.prod_mul_distrib, Finset.prod_const]

omit hW in
lemma s044c_card_filter_tuples (x : Fin n × Fin n → Bool) :
    ((s044c_tuples D cm p n).filter (fun T => s044c_Ind D T x)).card =
      ∏ y ∈ s044c_Uf D, (((s044c_Wb p n y).powersetCard (kS p (s044c_Fm r t) n)).filter
        (fun S => s055Ind S x)).card := by
  have e : (s044c_tuples D cm p n).filter (fun T => s044c_Ind D T x) =
      Fintype.piFinset (fun y =>
        if y ∈ s044c_Uf D then ((s044c_Wb p n y).powersetCard (kS p (s044c_Fm r t) n)).filter
          (fun S => s055Ind S x)
        else {s044c_S0 D cm p n y}) := by
    ext T
    simp only [Finset.mem_filter, s044c_tuples, Fintype.mem_piFinset, s044c_cand, s044c_ind_iff]
    constructor
    · rintro ⟨h1, h2⟩ y
      have := h1 y
      split_ifs at this ⊢ with hy
      · exact Finset.mem_filter.2 ⟨this, h2 y hy⟩
      · exact this
    · intro h
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · have := h y
        split_ifs at this ⊢ with hy
        · exact (Finset.mem_filter.1 this).1
        · exact this
      · have := h y
        rw [s041_if_pos hy] at this
        exact (Finset.mem_filter.1 this).2
  rw [e, Fintype.card_piFinset]
  have key : ∀ y, (if y ∈ s044c_Uf D then
      ((s044c_Wb p n y).powersetCard (kS p (s044c_Fm r t) n)).filter
      (fun S => s055Ind S x) else {s044c_S0 D cm p n y}).card =
      if y ∈ s044c_Uf D then (((s044c_Wb p n y).powersetCard (kS p (s044c_Fm r t) n)).filter
        (fun S => s055Ind S x)).card
      else 1 := by
    intro y; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun y _ => key y, Finset.prod_ite_mem, Finset.univ_inter]

end Tuples

/-- Eventually the blocks have at least `n/(2|ℱ⁻|)` points, and at least `k`. -/
lemma s044c_ev_Wb (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ y : s044c_Fm r t,
      (n : ℝ) / (2 * Fintype.card (s044c_Fm r t)) ≤ (s044c_Wb p n y).card ∧
        kS p (s044c_Fm r t) n ≤ (s044c_Wb p n y).card := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set G := Fintype.card (s044c_Fm r t) with hGdef
  have hG1 : 1 ≤ G := Fintype.card_pos
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hG0 : (0 : ℝ) < G := by linarith
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [s044b_ev_sizes hp0 hp1 (δ := min (1 / 40) (1 / (8 * G))) (by positivity)
      (min_le_left _ _),
    s044b_ev_log hp0 hp1 (a := 1) one_pos 1 (δ := (1 - p) / (64 * G)) (by positivity),
    hLt.eventually_ge_atTop (32 * G),
    eventually_ge_atTop (16 * G)] with n hsz hlog hL32 hn16 y
  obtain ⟨hL1, -, -, -, htot, hB⟩ := hsz
  rw [pow_one, Real.rpow_one] at hlog
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < coverL p n := (mul_pos_iff_of_pos_left hq0).1 (by linarith only [hL1])
  -- `|W_y| ≥ n/G - 1` and `|V| = M kr ≤ n/(8G)`
  have h1 := card_W_ge (n := n) y
  rw [kF_succ] at h1
  have h2 := s044c_div_ge n G (by omega)
  have h1' : (n : ℝ) / G - 1 < (W n y).card := by
    have : ((n / G : ℕ) : ℝ) ≤ (W n y).card := by exact_mod_cast h1
    linarith only [this, h2]
  have hV : (s044b_V (n := n) (s044b_kr p n) (s044b_M p n)).card =
      s044b_M p n * s044b_kr p n := s044b_card_V (by omega)
  have hsub : (W n y).card ≤ (s044c_Wb p n y).card +
      (s044b_V (n := n) (s044b_kr p n) (s044b_M p n)).card := by
    refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_union_le _ _)
    rcases s044b_V_union_W (s044b_kr p n) (s044b_M p n) v with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hv, h⟩)
  have hMk : ((s044b_M p n * s044b_kr p n : ℕ) : ℝ) ≤ n / (8 * G) := by
    have h3 : ((s044b_M p n * s044b_kr p n : ℕ) : ℝ) ≤
        ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have h4 : ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) ≤
        ((s044b_M p n * s044b_kr p n + s044b_ks p n : ℕ) : ℝ) * (coverL p n + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hL0])
    have h5 : min (1 / 40) (1 / (8 * (G : ℝ))) * n ≤ n / (8 * G) := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 40 : ℝ) (1 / (8 * G))) hn0.le
      rw [one_div_mul_eq_div] at this; exact this
    linarith only [h3, h4, hB, h5]
  have hsubR : ((W n y).card : ℝ) ≤ (s044c_Wb p n y).card + (s044b_M p n * s044b_kr p n : ℕ) := by
    rw [← hV]; exact_mod_cast hsub
  have hn16R : 16 * (G : ℝ) ≤ n := by exact_mod_cast hn16
  have hWb : (n : ℝ) / (2 * G) ≤ (s044c_Wb p n y).card := by
    have e1 : (n : ℝ) / (2 * G) = n / G / 2 := by field_simp
    have e2 : (n : ℝ) / (8 * G) = n / G / 8 := by field_simp
    have e3 : (16 : ℝ) ≤ n / G := by rw [le_div_iff₀ hG0]; linarith only [hn16R]
    rw [e1]
    rw [e2] at hMk
    linarith only [h1', hsubR, hMk, e3]
  refine ⟨hWb, ?_⟩
  -- `k ≤ L ≤ n/(2G)`
  have hlog' : 64 * G / (1 - p) * (coverL p n + 1) ≤ 1 * n := s044c_scale (by positivity)
    (by rw [one_div_div]; exact hlog)
  have hk := rhoN_spec (γ := gS (s044c_Fm r t)) (n := n) hp0 hp1
    (by unfold gS; positivity) (by
      unfold gS
      have h6 : 32 * (G : ℝ) * coverL p n / (1 - p) < 64 * G / (1 - p) * (coverL p n + 1) := by
        rw [show 64 * (G : ℝ) / (1 - p) * (coverL p n + 1) = 64 * G * (coverL p n + 1) / (1 - p)
          by ring, div_lt_div_iff_of_pos_right hq0]
        nlinarith only [hG0, hL0]
      linarith only [h6, hlog'])
  have hk1 : 32 * (G : ℝ) * coverL p n < n * (1 - p) ^ kS p (s044c_Fm r t) n := hk.1
  have hkL : (kS p (s044c_Fm r t) n : ℝ) ≤ coverL p n := by
    by_contra hlt
    push Not at hlt
    have h8 : (1 - p) ^ (kS p (s044c_Fm r t) n : ℝ) ≤ (1 - p) ^ coverL p n :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hlt.le
    rw [Real.rpow_natCast, qpow_coverL hp0 hp1 hn] at h8
    have h9 : (n : ℝ) * (1 - p) ^ kS p (s044c_Fm r t) n ≤ 1 := by
      calc (n : ℝ) * (1 - p) ^ kS p (s044c_Fm r t) n ≤ n * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left h8 hn0.le
        _ = 1 := by field_simp
    have h10 : (32 : ℝ) ≤ 32 * G * coverL p n := by
      have : (1 : ℝ) ≤ coverL p n := by linarith only [hL32, hGr]
      nlinarith only [this, hGr]
    linarith only [h9, h10, hk1]
  have hLn : coverL p n ≤ n / (2 * G) := by
    rw [le_div_iff₀ (by positivity)]
    have h11 : 2 * (G : ℝ) ≤ 64 * G / (1 - p) := by
      rw [le_div_iff₀ hq0]; nlinarith only [hG0, hq0, hq1]
    have h12 := mul_le_mul_of_nonneg_right h11 (by linarith only [hL0] : (0 : ℝ) ≤ coverL p n + 1)
    linarith only [h12, hlog', hL0, hG0]
  have : (kS p (s044c_Fm r t) n : ℝ) ≤ (s044c_Wb p n y).card := by linarith only [hkL, hLn, hWb]
  exact_mod_cast this

end Modal.S044C
