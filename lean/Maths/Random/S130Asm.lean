import Maths.Random.S130Lim

/-!
# S130, part 6: the assembly

`s130_present`: a frame with (S1)–(S4) (`S130Hyp`, without a point `r`) is present at `p = 1/2`.
The gaps: `δ ≤ θ_c` (`c ∈ K`), `θ(P_u) + θ(R_u) ≤ 1 − ζ` (further points) and `θ(X) ≤ 1 − ζ`
(`θ(X) < 1`), `θ(X) ≥ 1 + g` (`θ(X) > 1`). The means are at least `M = 2^{ζL}/(200(m+1))`.
`s130_pat_ge` (deterministic): outside the deviation events at least `μ/4` points of a region
have the pattern `X` exactly. The failure event is bounded by `s130_pr_fail`, the partition is
`s130_mapsOnto`, the moments are `s130_EW`, `s130_ratio`; all is put together by
`s059_present_of_W''`.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {m : ℕ}

/-! ## Exact patterns -/

lemma s130_pat_ge {P : S130D m} {cc : Fin m → ℕ} {n : ℕ} {C R : Finset (Fin n)}
    {X : Finset (Fin m)} {x : Fin n × Fin n → Bool}
    (hC : C.card = ∑ d ∈ P.K, cc d) (hX : X ⊆ P.K)
    (hsmall : ∀ c ∈ P.K \ X, (1 / 2 : ℝ) ^ (cc c) ≤ 1 / (8 * m))
    (hnd : ¬ s130DevR P cc C R X x) :
    s130mu R (s130CX P cc C X) / 4 ≤ (R.filter fun v => s130pat P cc C x v = X).card := by
  unfold s130DevR at hnd
  simp only [not_or, not_exists, not_and] at hnd
  obtain ⟨h1, h2⟩ := hnd
  set μ := s130mu R (s130CX P cc C X) with hμdef
  have hlo := (s059_dev_le h1).1
  have hμ0 : 0 ≤ μ := s130_mu_nonneg _ _
  -- the points that also miss a further part
  have hc : ∀ c ∈ P.K \ X, s130cnt R (s130CX P cc C (insert c X)) x ≤ μ / (4 * m) := by
    intro c hcK
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast c.pos
    have h := h2 c hcK
    rw [not_le, abs_lt] at h
    have e : s130mu R (s130CX P cc C (insert c X)) = μ * (1 / 2 : ℝ) ^ (cc c) := by
      unfold s130mu
      rw [hμdef]
      unfold s130mu
      rw [s130_CX_insert_card hC hX hcK, pow_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      ring
    have hs := hsmall c hcK
    have : μ * (1 / 2 : ℝ) ^ (cc c) ≤ μ * (1 / (8 * m)) := mul_le_mul_of_nonneg_left hs hμ0
    have e2 : μ / (4 * m) = μ * (1 / (8 * m)) + μ / (8 * m) := by field_simp; ring
    rw [e2]
    linarith [h.2]
  -- the inclusion
  have hsub : R.filter (fun v => ∀ y ∈ s130CX P cc C X, x (v, y) = false) ⊆
      R.filter (fun v => s130pat P cc C x v = X) ∪ (P.K \ X).biUnion
        (fun c => R.filter fun v => ∀ y ∈ s130CX P cc C (insert c X), x (v, y) = false) := by
    intro v hv
    obtain ⟨hvR, hvm⟩ := mem_filter.1 hv
    by_cases hp : s130pat P cc C x v = X
    · exact mem_union_left _ (mem_filter.2 ⟨hvR, hp⟩)
    · refine mem_union_right _ ?_
      have hXp : X ⊆ s130pat P cc C x v := fun c hcX =>
        s130_mem_pat.2 ⟨hX hcX, s130_miss_CX.1 hvm c hcX⟩
      obtain ⟨c, hcp, hcX⟩ : ∃ c ∈ s130pat P cc C x v, c ∉ X := by
        by_contra hne
        push Not at hne
        exact hp (Subset.antisymm hne hXp)
      obtain ⟨hcK, hcm⟩ := s130_mem_pat.1 hcp
      refine mem_biUnion.2 ⟨c, mem_sdiff.2 ⟨hcK, hcX⟩, mem_filter.2 ⟨hvR, ?_⟩⟩
      refine s130_miss_CX.2 fun c' hc' => ?_
      rcases mem_insert.1 hc' with rfl | hc'
      · exact hcm
      · exact s130_miss_CX.1 hvm c' hc'
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hcard' : s130cnt R (s130CX P cc C X) x ≤
      ((R.filter fun v => s130pat P cc C x v = X).card : ℝ) +
        ∑ c ∈ P.K \ X, s130cnt R (s130CX P cc C (insert c X)) x := by
    unfold s130cnt
    exact_mod_cast hcard
  have hsum : ∑ c ∈ P.K \ X, s130cnt R (s130CX P cc C (insert c X)) x ≤ μ / 4 := by
    refine (sum_le_sum hc).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcK : ((P.K \ X).card : ℝ) ≤ m := s130_card_fin _
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have : (m : ℝ) = 0 := by exact_mod_cast hm
      rw [this, mul_zero, div_zero, mul_zero]; positivity
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      calc ((P.K \ X).card : ℝ) * (μ / (4 * m)) ≤ m * (μ / (4 * m)) :=
            mul_le_mul_of_nonneg_right hcK (by positivity)
        _ = μ / 4 := by field_simp
  linarith

/-! ## Sizes of the blocks -/

lemma s130_hW (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400) := by
  set C : ℝ := 24000 * (200 * ((m : ℝ) + 1)) with hC
  have hC0 : 0 < C := by positivity
  have h1 := s059_tendsto_pow_two 1 (by norm_num : (0 : ℝ) < 1 / 400)
  filter_upwards [s059_tendsto_L.eventually (h1.eventually (ge_mem_nhds
    (by positivity : (0 : ℝ) < 1 / C)))] with n h
  rw [pow_one, Real.rpow_neg (by norm_num)] at h
  have e : (2 : ℝ) ^ (s059L n / 400) = 2 ^ (1 / 400 * s059L n) := by ring_nf
  rw [e]
  have hX : 0 < (2 : ℝ) ^ (1 / 400 * s059L n) := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hX hC0] at h
  linarith

set_option maxHeartbeats 1000000 in
-- chains of real inequalities
lemma s130_blocks {n k c : ℕ} (hn : 1 ≤ n) (hL : 4 ≤ s059L n)
    (hW : 24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400))
    (hkc : (k : ℝ) + c ≤ 4 * s059L n)
    {S C : Finset (Fin n)} (hSk : S.card = k) (hac : C.card = c) :
    (∀ τ : Fin m, (n : ℝ) / (200 * ((m : ℝ) + 1)) ≤ (s112R (s112w m n) S C τ).card) ∧
      49 / 50 * (n : ℝ) ≤ (s112R0 m (s112w m n) S C).card := by
  obtain ⟨hw1, hw2, hw3⟩ := s112_w_facts m n
  set A : ℝ := 200 * ((m : ℝ) + 1) with hA
  set w := s112w m n with hwdef
  have hNL := s059_two_pow_L hn
  have hNW : (2 : ℝ) ^ (s059L n / 400) ≤ n := by
    rw [← hNL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hA0 : 200 ≤ A := by rw [hA]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hn8 : 8 * A * s059L n ≤ n := by nlinarith
  have hSa : ((S ∪ C).card : ℝ) ≤ k + c := by
    have := card_union_le S C
    rw [hSk, hac] at this
    exact_mod_cast this
  have hnA : (n : ℝ) / A ≥ 8 * s059L n := by
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  refine ⟨fun τ => ?_, ?_⟩
  · have hτw : (τ.val + 1) * w ≤ n :=
      (Nat.mul_le_mul_right _ (by omega : τ.val + 1 ≤ m)).trans hw3
    have h1 := s112_card_sdiff_ge (s112W (n := n) w τ) (S ∪ C)
    rw [s112_card_W τ hτw] at h1
    have e : (n : ℝ) / (100 * ((m : ℝ) + 1)) = 2 * ((n : ℝ) / A) := by
      rw [hA]; field_simp; ring
    rw [e] at hw1
    unfold s112R
    linarith
  · have h1 := s112_card_sdiff_ge (s112Big (n := n) m w) (S ∪ C)
    rw [s112_card_Big, Nat.cast_sub hw3] at h1
    push_cast at h1
    unfold s112R0
    have h16 : 1600 * s059L n ≤ n := by nlinarith
    have : (n : ℝ) / 100 ≥ 16 * s059L n := by linarith
    linarith

/-! ## Means -/

lemma s130_half_ge {N : ℕ} {r : ℝ} (h : (N : ℝ) ≤ r) : (2 : ℝ) ^ (-r) ≤ (1 / 2 : ℝ) ^ N := by
  rw [s059_half_pow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma s130_mean {n : ℕ} (hn : 1 ≤ n) {A Rc s ζ : ℝ} (hA : 0 < A) (hR : (n : ℝ) / A ≤ Rc)
    (hs : s ≤ (1 - ζ) * s059L n) :
    (2 : ℝ) ^ (ζ * s059L n) / A ≤ Rc * (2 : ℝ) ^ (-s) := by
  have h1 : (2 : ℝ) ^ (-((1 - ζ) * s059L n)) ≤ (2 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e : (2 : ℝ) ^ (ζ * s059L n) = n * (2 : ℝ) ^ (-((1 - ζ) * s059L n)) := by
    rw [← s059_two_pow_L hn, ← Real.rpow_add (by norm_num)]
    ring_nf
  rw [e, mul_div_right_comm]
  exact mul_le_mul hR h1 (by positivity) ((div_nonneg (Nat.cast_nonneg _) hA.le).trans hR)

lemma s130_half_le {N : ℕ} {r : ℝ} (h : r ≤ N) : (1 / 2 : ℝ) ^ N ≤ (2 : ℝ) ^ (-r) := by
  rw [s059_half_pow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma s130_e0 {N : ℕ} {r : ℝ} (h : r - 1 ≤ N) : (1 / 2 : ℝ) ^ N ≤ 2 * (2 : ℝ) ^ (-r) := by
  refine (s130_half_le h).trans (le_of_eq ?_)
  rw [show -(r - 1) = 1 + -r by ring, Real.rpow_add (by norm_num), Real.rpow_one]

/-! ## The assembly -/

/-- The means of the regions are at least `2^{ζL}/A`. -/
lemma s130_means {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) {ζ : ℝ}
    (hY : ∀ u ∈ P.Y, ζ ≤ 1 - (P.th (P.pat u) + P.th (P.rpat u)))
    (hG : ∀ X ∈ s130good P, ζ ≤ 1 - P.th X)
    {n : ℕ} (hn : 1 ≤ n) (hL : 0 ≤ s059L n) {S C : Finset (Fin n)}
    (hC : C.card = ∑ d ∈ P.K, s130cc P n d)
    (hRt : ∀ τ : Fin m, (n : ℝ) / (200 * ((m : ℝ) + 1)) ≤ (s112R (s112w m n) S C τ).card)
    (hR0 : 49 / 50 * (n : ℝ) ≤ (s112R0 m (s112w m n) S C).card) :
    (∀ u ∈ P.first, (2 : ℝ) ^ (ζ * s059L n) / (200 * ((m : ℝ) + 1)) ≤
      s130mu (s112R (s112w m n) S C u) (s130CX P (s130cc P n) C (P.pat u)) *
        (1 - 1 / 2 : ℝ) ^ (s130CX P (s130cc P n) C (P.rpat u)).card) ∧
    ∀ X ∈ s130good P, (2 : ℝ) ^ (ζ * s059L n) / (200 * ((m : ℝ) + 1)) ≤
      s130mu (s112R0 m (s112w m n) S C) (s130CX P (s130cc P n) C X) := by
  have hA0 : (0 : ℝ) < 200 * ((m : ℝ) + 1) := by positivity
  have hθ0 : ∀ c ∈ P.K, 0 ≤ P.θ c := fun c hc => (H.θpos c hc).le
  have hCX : ∀ X ⊆ P.K, ((s130CX P (s130cc P n) C X).card : ℝ) ≤ P.th X * s059L n := by
    intro X hX
    rw [s130_CX_card hC hX]
    exact s130_th_le_sum hL fun c hc => hθ0 c (hX hc)
  refine ⟨fun u hu => ?_, fun X hX => ?_⟩
  · have hu' := (s130_mem_first.1 hu).1
    set N1 := (s130CX P (s130cc P n) C (P.pat u)).card
    set N2 := (s130CX P (s130cc P n) C (P.rpat u)).card
    have h1 := hCX _ (s130_pat_sub_K u)
    have h2 := hCX _ (s130_rpat_sub_K u)
    have hs : (N1 : ℝ) + N2 ≤ (1 - ζ) * s059L n := by
      have := mul_le_mul_of_nonneg_right (hY u hu') hL
      nlinarith
    refine (s130_mean hn hA0 (hRt u) hs).trans (le_of_eq ?_)
    unfold s130mu
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s059_half_pow, s059_half_pow, neg_add,
      Real.rpow_add (by norm_num)]
    ring
  · have hXK : X ⊆ P.K := mem_powerset.1 (mem_filter.1 hX).1
    have h1 := hCX X hXK
    have hs : ((s130CX P (s130cc P n) C X).card : ℝ) ≤ (1 - ζ) * s059L n := by
      have := mul_le_mul_of_nonneg_right (hG X hX) hL
      nlinarith
    have hR : (n : ℝ) / (200 * ((m : ℝ) + 1)) ≤ (s112R0 m (s112w m n) S C).card := by
      have : (n : ℝ) / (200 * ((m : ℝ) + 1)) ≤ 49 / 50 * n := by
        rw [div_le_iff₀ hA0]
        have := Nat.cast_nonneg (α := ℝ) m
        have := Nat.cast_nonneg (α := ℝ) n
        nlinarith
      linarith
    refine (s130_mean hn hA0 hR hs).trans (le_of_eq ?_)
    unfold s130mu
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s059_half_pow]

set_option maxHeartbeats 4000000 in
-- the assembly with all the estimates
/-- **Theorem 130 at `p = 1/2`** (without a point `r`): a frame with (S1)–(S4) is present. -/
theorem s130_present {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) : Modal.Present (1 / 2) RF := by
  classical
  -- the gaps
  obtain ⟨δ, hδ, hθ⟩ := s130_gap P.K P.θ H.θpos
  obtain ⟨ζ1, hζ1, hY⟩ := s130_gap P.Y (fun u => 1 - (P.th (P.pat u) + P.th (P.rpat u)))
    (fun u hu => by have := H.s4c u hu; linarith)
  obtain ⟨ζ2, hζ2, hG⟩ := s130_gap (s130good P) (fun X => 1 - P.th X)
    (fun X hX => by have := (mem_filter.1 hX).2; linarith)
  obtain ⟨g, hg, hB⟩ := s130_gap (s130bad P) (fun X => P.th X - 1)
    (fun X hX => by have := (mem_filter.1 hX).2; linarith)
  set ζ := min ζ1 ζ2 with hζdef
  have hζ : 0 < ζ := lt_min hζ1 hζ2
  have hY' : ∀ u ∈ P.Y, ζ ≤ 1 - (P.th (P.pat u) + P.th (P.rpat u)) := fun u hu =>
    (min_le_left _ _).trans (hY u hu)
  have hG' : ∀ X ∈ s130good P, ζ ≤ 1 - P.th X := fun X hX => (min_le_right _ _).trans (hG X hX)
  set A : ℝ := 200 * ((m : ℝ) + 1) with hA
  have hA0 : 0 < A := by positivity
  set M : ℕ → ℝ := fun n => (2 : ℝ) ^ (ζ * s059L n) / A with hMdef
  set e0 : ℕ → ℝ := fun n => 2 * (2 : ℝ) ^ (-(δ * s059L n)) with he0def
  set D : ℝ := ((m : ℝ) + 2 ^ m) * (4 + 64 * m ^ 3) + 16 * m with hD
  set ε : ℕ → ℝ := fun n => 8 * m * (s059L n ^ 1 * (2 : ℝ) ^ (-(δ * s059L n))) +
    2 ^ m * (s059L n ^ 0 * (2 : ℝ) ^ (-(g / 2 * s059L n))) +
    D * A * (s059L n ^ 0 * (2 : ℝ) ^ (-(ζ * s059L n))) +
    ((m : ℝ) + 2 ^ m) * (s059L n ^ 0 * (2 : ℝ) ^ (-(1 * s059L n))) with hεdef
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 := ((s059_tendsto_pow_two 1 hδ).const_mul (8 * (m : ℝ))).comp s059_tendsto_L
    have h2 := ((s059_tendsto_pow_two 0 (by positivity : 0 < g / 2)).const_mul
      ((2 : ℝ) ^ m)).comp s059_tendsto_L
    have h3 := ((s059_tendsto_pow_two 0 hζ).const_mul (D * A)).comp s059_tendsto_L
    have h4 := ((s059_tendsto_pow_two 0 (by norm_num : (0 : ℝ) < 1)).const_mul
      ((m : ℝ) + 2 ^ m)).comp s059_tendsto_L
    have := ((h1.add h2).add h3).add h4
    simp only [mul_zero, add_zero] at this
    exact this
  -- eventual facts
  have hsm : ∀ᶠ n : ℕ in atTop, e0 n * (8 * m) ≤ 1 := by
    have := ((s059_tendsto_pow_two 0 hδ).const_mul (2 * (8 * (m : ℝ)))).comp s059_tendsto_L
    simp only [mul_zero] at this
    filter_upwards [this.eventually (ge_mem_nhds one_pos)] with n h
    simp only [Function.comp, pow_zero, one_mul] at h
    simp only [he0def]
    linarith
  have hgL : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ g / 2 * s059L n := by
    filter_upwards [s059_tendsto_L.eventually_ge_atTop (2 * m / g)] with n h
    rw [div_le_iff₀ hg] at h
    linarith
  have hML : ∀ᶠ n : ℕ in atTop, (1 + 1) * s059L n ≤ M n / 8 := by
    have := ((s059_tendsto_pow_two 1 hζ).const_mul (16 * A)).comp s059_tendsto_L
    simp only [mul_zero] at this
    filter_upwards [this.eventually (ge_mem_nhds one_pos), s200_L_ge] with n h hL
    simp only [Function.comp, pow_one] at h
    simp only [hMdef]
    rw [Real.rpow_neg (by norm_num)] at h
    have hX : 0 < (2 : ℝ) ^ (ζ * s059L n) := by positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hA0]
    have e : 16 * A * (s059L n * ((2 : ℝ) ^ (ζ * s059L n))⁻¹) =
        16 * A * s059L n / (2 : ℝ) ^ (ζ * s059L n) := by field_simp
    rw [e, div_le_one hX] at h
    nlinarith
  have hcc_ge : ∀ n, ∀ c ∈ P.K, δ * s059L n - 1 ≤ (s130cc P n c : ℝ) ∨ s059L n < 0 := by
    intro n c hc
    rcases lt_or_ge (s059L n) 0 with h | h
    · exact Or.inr h
    · left
      have := Nat.lt_floor_add_one (P.θ c * s059L n)
      have := mul_le_mul_of_nonneg_right (hθ c hc) h
      unfold s130cc
      linarith
  have hχ1 := H.χlo
  have hχ2 := H.χhi
  refine s059_present_of_W'' (by norm_num) (by norm_num) RF
    (fun n x S => S.Nonempty ∧ s055Ind S x ∧
      (s055cls x S).card = ∑ d ∈ P.K, s130cc P n d ∧ (∀ c ∈ P.K, 1 ≤ s130cc P n c) ∧
      (∀ c ∈ P.K, ∀ u ∈ S ∪ s055cls x S,
        s055Sees x u (s130part P (s130cc P n) (s055cls x S) c)) ∧
      (∀ X ∈ s130bad P, ∀ u ∈ (S ∪ s055cls x S)ᶜ,
        s055Sees x u (s130CX P (s130cc P n) (s055cls x S) X)) ∧
      (∀ u ∈ P.first, (s130pool P (s130cc P n) (s112w m n) S (s055cls x S) x u).Nonempty ∧
        ∀ y ∉ s130CX P (s130cc P n) (s055cls x S) (P.rpat u),
          s055Sees x y (s130pool P (s130cc P n) (s112w m n) S (s055cls x S) x u)) ∧
      (∀ X ∈ s130good P, ∀ y, s055Sees x y
        ((s112R0 m (s112w m n) S (s055cls x S)).filter
          fun v => s130pat P (s130cc P n) (s055cls x S) x v = X)))
    (fun n x S h => s130_mapsOnto H h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
    (fun n S a x => s130Fail P (s130cc P n) (s112w m n) S a x) (s130k P) (s130c P) ε
    (fun n S a had => s130_dep_Fail _ S a had) ?_ ?_ hεt
    (by filter_upwards [(s130_EW H).eventually_gt_atTop 0] with n h; exact h) (s130_ratio H)
  · -- outside the failure event the partition exists
    filter_upwards [s130_kf H, s130_cf H, s130_ccf H, s200_L_ge, s130_hW m,
      eventually_ge_atTop 1, hsm, hML] with n hk hc hcc hL hW hn hsmn hMLn x S hSk hF hnf
    obtain ⟨hk1, hkL, -, -, -⟩ := hk
    obtain ⟨hc1, hcL, -⟩ := hc
    set C := s055cls x S with hCdef
    set w := s112w m n with hwdef
    set cc := s130cc P n with hccdef
    have hCc : C.card = s130c P n := hF.2
    have hC' : C.card = ∑ d ∈ P.K, cc d := hCc
    have hkc : (s130k P n : ℝ) + s130c P n ≤ 4 * s059L n := by
      have := mul_le_mul_of_nonneg_right hχ2 (by linarith : (0 : ℝ) ≤ s059L n)
      linarith
    obtain ⟨hRt, hR0⟩ := s130_blocks hn hL hW hkc hSk hCc
    obtain ⟨hμu, hμ0⟩ := s130_means H hY' hG' hn (by linarith) hC' hRt hR0
    have hM0 : 0 < M n := by positivity
    have hsmall : ∀ X : Finset (Fin m), ∀ c ∈ P.K \ X, (1 / 2 : ℝ) ^ (cc c) ≤ 1 / (8 * m) := by
      intro X c hcX
      have hcK := (mem_sdiff.1 hcX).1
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast c.pos
      have h1 : (1 / 2 : ℝ) ^ (cc c) ≤ e0 n := by
        rcases hcc_ge n c hcK with h | h
        · exact s130_e0 h
        · linarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    unfold s130Fail at hnf
    simp only [not_or] at hnf
    obtain ⟨n0, nbig, ndu, ndX, nF1, nF2⟩ := hnf
    have hG1 : s130G1 P cc w S C (s130pat P cc C x) := fun u hu =>
      s130_pat_ge hC' (s130_pat_sub_K u) (hsmall _) fun h => ndu ⟨u, hu, h⟩
    have nF1' : ¬ s130F1 P cc w S C (s130pat P cc C x) x := fun h => nF1 ⟨hG1, h⟩
    unfold s130F1 at nF1'
    simp only [not_exists, not_and] at nF1'
    -- the pools are large
    have hpool : ∀ u ∈ P.first, s130mu (s112R w S C u) (s130CX P cc C (P.pat u)) *
        (1 - 1 / 2 : ℝ) ^ (s130CX P cc C (P.rpat u)).card / 8 ≤
        (s130pool P cc w S C x u).card := by
      intro u hu
      have h := (s059_dev_le (nF1' u hu)).1
      have hB := hG1 u hu
      have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (s130CX P cc C (P.rpat u)).card := by positivity
      have := mul_le_mul_of_nonneg_right hB hq
      change _ ≤ (((s130baseF P w S C (s130pat P cc C x) u).filter
        fun v => ∀ y ∈ s130CX P cc C (P.rpat u), x (y, v) = false).card : ℝ)
      unfold s130mu at h
      linarith
    have hG2 : s130G2 P cc w S C (s130g2 P cc w S C x) :=
      ⟨fun u hu => ⟨s130_pool_sub u, hpool u hu⟩, fun X hX =>
        s130_pat_ge hC' (mem_powerset.1 (mem_filter.1 hX).1) (hsmall _)
          fun h => ndX ⟨X, hX, h⟩⟩
    have nF2' : ¬ s130F2 P cc w S C (s130g2 P cc w S C x) x := fun h => nF2 ⟨hG2, h⟩
    unfold s130F2 at nF2'
    simp only [not_or] at nF2'
    obtain ⟨hp1, hp2⟩ := nF2'
    refine ⟨?_, hF.1, hC', fun c hc' => hcc c hc', ?_, ?_, fun u hu => ⟨?_, ?_⟩, ?_⟩
    · rw [← card_pos, hSk]; exact hk1
    · intro c hc' u hu
      by_contra h
      exact n0 ⟨c, hc', u, hu, h⟩
    · intro X hX u hu
      by_contra h
      exact nbig ⟨X, hX, u, hu, h⟩
    · rw [← card_pos]
      have h1 := hpool u hu
      have h2 := hμu u hu
      have : (0 : ℝ) < (s130pool P cc w S C x u).card := by
        simp only [hMdef] at hM0
        linarith
      exact_mod_cast this
    · intro y hy
      by_contra h
      exact hp1 ⟨u, hu, y, mem_compl.2 hy, h⟩
    · intro X hX y
      by_contra h
      exact hp2 ⟨X, hX, y, mem_univ _, h⟩
  · -- the failure event is unlikely
    filter_upwards [s130_kf H, s130_cf H, s200_L_ge, s130_hW m, eventually_ge_atTop 1,
      hgL, hML] with n hk hc hL hW hn hgLn hMLn S a hSk had hac
    obtain ⟨hk1, hkL, -, -, -⟩ := hk
    obtain ⟨hc1, hcL, -⟩ := hc
    have hC' : a.card = ∑ d ∈ P.K, s130cc P n d := hac
    have hkc : (s130k P n : ℝ) + s130c P n ≤ 4 * s059L n := by
      have := mul_le_mul_of_nonneg_right hχ2 (by linarith : (0 : ℝ) ≤ s059L n)
      linarith
    obtain ⟨hRt, hR0⟩ := s130_blocks hn hL hW hkc hSk hac
    obtain ⟨hμu, hμ0⟩ := s130_means H hY' hG' hn (by linarith) hC' hRt hR0
    have hM0 : 0 < M n := by positivity
    have he0 : ∀ c ∈ P.K, (1 / 2 : ℝ) ^ (s130part P (s130cc P n) a c).card ≤ e0 n := by
      intro c hc'
      rw [s130_part_card hC' hc']
      rcases hcc_ge n c hc' with h | h
      · exact s130_e0 h
      · linarith
    have hb : ∀ X ∈ s130bad P, (1 + g / 2) * s059L n ≤
        (s130CX P (s130cc P n) a X).card := by
      intro X hX
      have hXK : X ⊆ P.K := mem_powerset.1 (mem_filter.1 hX).1
      rw [s130_CX_card hC' hXK]
      have h1 := s130_sum_ge (P := P) (X := X) (n := n)
      have h2 := mul_le_mul_of_nonneg_right (hB X hX) (by linarith : (0 : ℝ) ≤ s059L n)
      nlinarith
    refine (s130_pr_fail (P := P) (cc := s130cc P n) (w := s112w m n) S a hM0 (by positivity)
      he0 hb hμu hμ0).trans ?_
    have t1 : (m : ℝ) * (S ∪ a).card * e0 n ≤ m * (4 * s059L n) * e0 n := by
      have : ((S ∪ a).card : ℝ) ≤ 4 * s059L n := by
        have := card_union_le S a
        rw [hSk, hac] at this
        have : ((S ∪ a).card : ℝ) ≤ s130k P n + s130c P n := by exact_mod_cast this
        linarith
      have : (0 : ℝ) ≤ e0 n := by positivity
      have := Nat.cast_nonneg (α := ℝ) m
      gcongr
    have t2 : (n : ℝ) * (1 / 2 : ℝ) ^ ((1 + g / 2) * s059L n) ≤
        (2 : ℝ) ^ (-(g / 2 * s059L n)) := s059_n_half_le' hn le_rfl
    have t4 : (n : ℝ) * (1 / 2 : ℝ) ^ (M n / 8) ≤ (2 : ℝ) ^ (-(1 * s059L n)) :=
      s059_n_half_le' hn hMLn
    have t3 : ((m : ℝ) + 2 ^ m) * ((4 + 64 * m ^ 3) / M n) + m * (16 / M n) =
        D * A * (2 : ℝ) ^ (-(ζ * s059L n)) := by
      simp only [hMdef, hD]
      rw [Real.rpow_neg (by norm_num)]
      have : (0 : ℝ) < (2 : ℝ) ^ (ζ * s059L n) := by positivity
      field_simp
    have hm2 : (0 : ℝ) ≤ (m : ℝ) + 2 ^ m := by positivity
    have t4' := mul_le_mul_of_nonneg_left t4 hm2
    have t2' := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 2 ^ m)
    simp only [hεdef, he0def, pow_one, pow_zero, one_mul] at t1 t2' t4' ⊢
    linarith

end Modal.Random
