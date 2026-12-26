import Maths.Statements.S165Gen
import Maths.Statements.S158

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 158 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 16121695 (Theorem 158) with `r`
further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s158_map`) has the
clusters `S, C` of the core and `T ⊆ R`, `B`, `V` of its completion; every other point is
central. So the non-central points lie in `S ∪ C ∪ T ∪ B ∪ V`, of fewer than `M ≤ 6L` points.
The second moment of the Lean proof (`s158_present_of`, with the second stage `s158_stage2`)
is rerun with the target `ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`)
gives the `ℱ^{+r}`-partition.

* `s165_158_map`: `s158_map` with the map exposed (a copy of its proof).
* `s165_158_present_of`: a copy of `s158_present_of` for `ℱ^{+r}`.
* `S165_158`.

**Not formalised.** Nothing of this row beyond class 16121695 of the Lean Theorem 158.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.GenSM

variable {n : ℕ}

theorem s165_158_map {k c s y a m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y) (ha : 1 ≤ a)
    (hm : 1 ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n ![k, c, s]) (hG : s158G ω x)
    {T B V : Finset (Fin n)} (hτ : (T, B, V) ∈ s158Comp (ω 2) (s158O (ω 0) (ω 1) (ω 2)) y a m)
    (hH : (s158σ (ω 1) (s158O (ω 0) (ω 1) (ω 2)) T B V).Holds x)
    (hK : s158K (ω 1) B V x)
    (hEv : ∀ u, ∃ w, x (u, w) = true ∧ w ∉ ω 0 ∪ ω 1 ∪ T ∪ B ∪ V) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 16121695) f ∧
      ∀ z, f z ≠ none → z ∈ ω 0 ∪ ω 1 ∪ T ∪ B ∪ V := by
  classical
  obtain ⟨c0, c1, -, d01, d02, d12⟩ := s158_cfg hω
  obtain ⟨hA, h0, h1, -⟩ := s158_G_iff.1 hG
  set S := ω 0
  set C := ω 1
  set R := ω 2
  set O := s158O S C R
  simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ
  obtain ⟨⟨⟨hTR, hTy⟩, ⟨hBO, hBa⟩, ⟨hVO, hVm⟩⟩, dBV⟩ := hτ
  have mO : ∀ v, v ∈ O ↔ v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v => by
    simp [O, s158O, not_or, and_assoc]
  have hBo : ∀ v ∈ B, v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v h => (mO v).1 (hBO h)
  have hVo : ∀ v ∈ V, v ∉ S ∧ v ∉ C ∧ v ∉ R := fun v h => (mO v).1 (hVO h)
  have dj : ∀ (P Q : Finset (Fin n)), (∀ v ∈ P, v ∉ Q) → Disjoint P Q :=
    fun P Q h => Finset.disjoint_left.2 h
  set X : Fin 5 → Finset (Fin n) := ![V, B, T, C, S] with hXdef
  have dVB : Disjoint V B := dBV.symm
  have dVT : Disjoint V T := dj _ _ fun v h ht => (hVo v h).2.2 (hTR ht)
  have dVC : Disjoint V C := dj _ _ fun v h => (hVo v h).2.1
  have dVS : Disjoint V S := dj _ _ fun v h => (hVo v h).1
  have dBT : Disjoint B T := dj _ _ fun v h ht => (hBo v h).2.2 (hTR ht)
  have dBC : Disjoint B C := dj _ _ fun v h => (hBo v h).2.1
  have dBS : Disjoint B S := dj _ _ fun v h => (hBo v h).1
  have dTC : Disjoint T C := dj _ _ fun v h hc => Finset.disjoint_left.1 d12 hc (hTR h)
  have dTS : Disjoint T S := dj _ _ fun v h hs => Finset.disjoint_left.1 d02 hs (hTR h)
  have dCS : Disjoint C S := d01.symm
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dVB | exact dVT | exact dVC | exact dVS | exact dBT | exact dBC | exact dBS
      | exact dTC | exact dTS | exact dCS | exact dVB.symm | exact dVT.symm | exact dVC.symm
      | exact dVS.symm | exact dBT.symm | exact dBC.symm | exact dBS.symm | exact dTC.symm
      | exact dTS.symm | exact dCS.symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · rw [← Finset.card_pos]; show 0 < V.card; omega
    · rw [← Finset.card_pos]; show 0 < B.card; omega
    · rw [← Finset.card_pos]; show 0 < T.card; omega
    · rw [← Finset.card_pos]; show 0 < C.card; omega
    · rw [← Finset.card_pos]; show 0 < S.card; omega
  have hout : ∀ w, w ∉ S ∪ C ∪ T ∪ B ∪ V → ∀ i, w ∉ X i := by
    intro w hw i hi
    simp only [mem_union, not_or] at hw
    fin_cases i
    · exact hw.2 hi
    · exact hw.1.2 hi
    · exact hw.1.1.2 hi
    · exact hw.1.1.1.2 hi
    · exact hw.1.1.1.1 hi
  have hA' : ∀ u v, (u ∈ S ∧ v ∈ S) ∨ (u ∈ C ∧ v ∈ S) ∨ (u ∈ C ∧ v ∈ R) → x (u, v) = false :=
    fun u v h => hA u v (s158_mem_A.2 h)
  obtain ⟨u0, -⟩ := hne 0
  have hW : ∀ z, s059toF X z ≠ none → z ∈ S ∪ C ∪ T ∪ B ∪ V := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    have eV : z ∈ V → z ∈ S ∪ C ∪ T ∪ B ∪ V := fun h => mem_union_right _ h
    have eB : z ∈ B → z ∈ S ∪ C ∪ T ∪ B ∪ V := fun h => mem_union_left _ (mem_union_right _ h)
    have eT : z ∈ T → z ∈ S ∪ C ∪ T ∪ B ∪ V := fun h =>
      mem_union_left _ (mem_union_left _ (mem_union_right _ h))
    have eC : z ∈ C → z ∈ S ∪ C ∪ T ∪ B ∪ V := fun h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have eS : z ∈ S → z ∈ S ∪ C ∪ T ∪ B ∪ V := fun h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    fin_cases i
    · exact eV hi
    · exact eB hi
    · exact eT hi
    · exact eC hi
    · exact eS hi
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩)
    (s165_pm_toF (s017codeFrame 5 16121695) x X hX hne ?_ ?_ ?_)
  · obtain ⟨w, -, hw⟩ := hEv u0
    exact ⟨w, hout w hw⟩
  · -- no arrow where the frame has none
    intro u v hno
    rw [s158_frame_iff, not_not] at hno
    rcases hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact s158_neg hH ((hmem u 1).1 h1) (Or.inr ((hmem v 0).1 h2))
    · exact s158_neg hH ((hmem u 1).1 h1) (Or.inl ((hmem v 2).1 h2))
    · exact hA' u v (Or.inr (Or.inr ⟨(hmem u 3).1 h1, hTR ((hmem v 2).1 h2)⟩))
    · exact hA' u v (Or.inr (Or.inl ⟨(hmem u 3).1 h1, (hmem v 4).1 h2⟩))
    · exact hA' u v (Or.inl ⟨(hmem u 4).1 h1, (hmem v 4).1 h2⟩)
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    have sees : ∀ (i : Fin 5), s055Sees x u (X i) → ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
      fun i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
    have nm : ∀ (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun i h hu =>
      h ((hmem u i).2 hu)
    rw [s158_frame_iff] at ht
    rcases t with _ | j
    · obtain ⟨w, hx, hw⟩ := hEv u
      exact ⟨w, s059toF_none (hout w hw), hx⟩
    · fin_cases j
      · -- into `V`: `u ∉ B`
        have hb := nm 1 fun h => ht (Or.inl ⟨h, rfl⟩)
        refine sees 0 ?_
        by_cases hu : u ∈ C
        · exact (hK u hu).2
        · exact s158_h4 hH (by rw [mem_union, not_or]; exact ⟨hb, hu⟩)
      · -- into `B`
        refine sees 1 ?_
        by_cases hu : u ∈ C
        · exact (hK u hu).1
        · exact s158_h2 hH hu
      · -- into `T`: `u ∉ B`, `u ∉ C`
        have hb := nm 1 fun h => ht (Or.inr (Or.inl ⟨h, rfl⟩))
        have hc' := nm 3 fun h => ht (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        exact sees 2 (s158_h1 hH (by rw [mem_union, not_or]; exact ⟨hc', hb⟩))
      · exact sees 3 (h1 u)
      · -- into `S`: `u ∉ C`, `u ∉ S`
        have hc' := nm 3 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        have hs := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
        exact sees 4 (h0 u (by rw [mem_union, not_or]; exact ⟨hs, hc'⟩))

open Filter Topology

/-- `s158_present_of` for `ℱ^{+r}` (a copy of its proof). -/
theorem s165_158_present_of (h2 : S158Stage2) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 16121695) r) := by
  have hM : ∀ᶠ n : ℕ in atTop, (s158M n : ℝ) ≤ 6 * s059L n := by
    filter_upwards [s158_sizes] with n hs
    obtain ⟨hL, -, -, hy2, hy1L, -, -, -, -, hcL, -, -, -, -, -, -, hm2⟩ := hs
    have hk : ((s158k n : ℕ) : ℝ) + 1 = s158y n := by
      have : s158k n + 1 = s158y n := by simp only [s158k]; omega
      exact_mod_cast this
    have ha : (s158a n : ℝ) = s158y n + 1 := by simp only [s158a]; push_cast; ring
    simp only [s158M]; push_cast; linarith
  obtain ⟨ε₂, hε₂, hQ⟩ := h2
  set ι : ℕ → ℝ := fun n => s158ι0 n * (1 - ε₂ n) with hιdef
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have := s158_ι0_tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hε₂)
    simpa [hιdef] using this
  set D : (n : ℕ) → S062Data n 3 3 := fun n =>
    s158D n (s158k n) (s158c n) (s158s n) (s158y n) (s158a n) (s158m n) with hD
  set i₁ : ℕ → ℕ := fun n => ⌈3 / 5 * s059L n⌉₊ with hi₁
  refine s184_present_half (Modal.s081Plus (s017codeFrame 5 16121695) r) D (c := 127 / 128)
    (by norm_num)
    (by norm_num) (fun n x => s064Ev (s158M n) x ∧ s165Ev r n x) s158α ι i₁ i₁ (K := 5)
    (by norm_num)
    (Eventually.of_forall fun n => s158_valid _ _ _ _ _ _ _) ?_
    (hιlim.eventually (lt_mem_nhds zero_lt_one)) hιlim ?_ ?_ ?_ ?_
    (Eventually.of_forall fun n => Nat.le_ceil _) ?_ ?_ ?_ ?_
  · -- `|A| = α`
    exact Eventually.of_forall fun n ω hω => s158_card_A hω
  · -- the probability of one core
    filter_upwards [s158_sizes, hQ, s158_eps, hε₂.eventually (gt_mem_nhds zero_lt_one)]
      with n hs hQn hεn hε1 ω hω
    obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s158_cfg hω
    obtain ⟨hk, hc, hε3⟩ := hεn
    have hG := s158_pr_G_ge hω hk hc
      (div_nonneg (by linarith [hs.1]) (Nat.cast_nonneg n)) hε3
    have hQω := hQn (ω 0) (ω 1) (ω 2) d01 d02 d12 c0 c1 c2
    have hGQ := s158_pr_good_ge hω (s158y n) (s158a n) (s158m n)
    have hA := s158_card_A hω
    have hsum : ∑ a, (D n).s a = s158k n + s158c n + s158s n := s158_tsum n
    rw [hA] at hG
    change (1 - 1 / 2 : ℝ) ^ s158α n * (s158ι0 n * (1 - ε₂ n)) *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤
        pr (1 / 2) (s158Good (s158y n) (s158a n) (s158m n) ω)
    rw [hsum]
    have hpG := pr_nonneg (p := 1 / 2) (by norm_num) (by norm_num) (s158G ω)
    refine le_trans ?_ hGQ
    calc (1 - 1 / 2 : ℝ) ^ s158α n * (s158ι0 n * (1 - ε₂ n)) *
          s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - (s158k n + s158c n + s158s n))
        = ((1 - 1 / 2 : ℝ) ^ s158α n * s158ι0 n *
          s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - (s158k n + s158c n + s158s n))) *
            (1 - ε₂ n) := by ring
      _ ≤ pr (1 / 2) (s158G ω) * pr (1 / 2) (s158Q (ω 0) (ω 1) (ω 2) (s158y n) (s158a n)
            (s158m n)) := mul_le_mul hG hQω (by linarith) hpG
  · -- the total size
    filter_upwards [s158_t_le] with n ht
    have hsum : ∑ a, (D n).s a = s158t n := s158_tsum n
    rw [hsum]; exact ht
  · -- the requirement sizes
    filter_upwards [s158_eps, s158_sizes] with n hεn hs r
    obtain ⟨hk, hc, -⟩ := hεn
    obtain ⟨hL, hn, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h35 : 3 * s059L n / n ≤ 5 * s059L n / n :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    fin_cases r
    · exact hk.trans h35
    · exact hc.trans h35
    · exact hc.trans h35
  · -- the far pairs
    filter_upwards [s158_sizes] with n hs ω hω ω' hω' hi
    obtain ⟨hL, hn, -, hy2, hy1L, -, -, -, -, hcL, -, -, -, -, hs2, hm1, hm2⟩ := hs
    have hk : ((s158k n : ℕ) : ℝ) + 1 = s158y n := by
      have : s158k n + 1 = s158y n := by simp only [s158k]; omega
      exact_mod_cast this
    have hkM : s158k n ≤ s158m n := by
      have : (s158k n : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    have hcM : s158c n ≤ s158m n := by
      have : (s158c n : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    have htM : s158k n + s158c n + s158s n ≤ 4 * s158m n := by
      have : ((s158k n + s158c n + s158s n : ℕ) : ℝ) ≤ ((4 * s158m n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hiM : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * s158m n := by
      have h1 : ((ω 0 ∩ ω' 0).card : ℝ) ≤ i₁ n := by exact_mod_cast hi
      have h2 : (i₁ n : ℝ) < 3 / 5 * s059L n + 1 := Nat.ceil_lt_add_one (by positivity)
      have : ((4 * (ω 0 ∩ ω' 0).card : ℕ) : ℝ) ≤ ((3 * s158m n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hΛ := s158_Lam hω hω' hkM hcM htM hiM
    have hΛR : (64 : ℝ) * (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤
        63 * s158m n * (s062U ω ∩ s062U ω').card := by exact_mod_cast hΛ
    show (2 : ℝ) ^ (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤
      s184θ (127 / 128) n ^ (s062U ω ∩ s062U ω').card
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hh : (0 : ℝ) ≤ (s062U ω ∩ s062U ω').card := by positivity
    have : (63 : ℝ) * s158m n ≤ 64 * (127 / 128 * s059L n) := by linarith
    nlinarith
  · -- the first moment
    have hE1 := s158_E1
    refine s123_tendsto (a := 1 / 20) (b := 46) (by norm_num) (by norm_num) ?_
    filter_upwards [hE1, hιlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      s158_sizes] with n hE hιn hs
    obtain ⟨hL, -⟩ := hs
    rw [s158_Elow_mul]
    have hℓ : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
    have he : Real.exp (-(1 + Real.log (s059L n))) ≤ 1 / 2 := by
      have h1 : Real.exp (-(1 + Real.log (s059L n))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h4 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsplit : Real.exp (1 / 20 * s059L n - 46 * (1 + Real.log (s059L n))) =
        Real.exp (1 / 20 * s059L n - 45 * (1 + Real.log (s059L n))) *
          Real.exp (-(1 + Real.log (s059L n))) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hE0 : 0 ≤ s062Elow (1 / 2) (D n) (s158α n) 1 := le_trans (Real.exp_pos _).le hE
    calc Real.exp (1 / 20 * s059L n - 45 * (1 + Real.log (s059L n))) *
          Real.exp (-(1 + Real.log (s059L n)))
        ≤ s062Elow (1 / 2) (D n) (s158α n) 1 * (1 / 2) :=
          mul_le_mul hE he (Real.exp_pos _).le hE0
      _ ≤ s062Elow (1 / 2) (D n) (s158α n) 1 * ι n :=
          mul_le_mul_of_nonneg_left hιn.le hE0
      _ = ι n * s062Elow (1 / 2) (D n) (s158α n) 1 := by ring
  · -- no middle range
    simp only [s062Mid, Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_div]
    exact tendsto_const_nhds
  · -- the partition
    filter_upwards [s158_sizes, hM, s165_L_pow_le 1 6 (s165κ_pos r)] with n hs hMn hL6 x ω hω hg hEv
    obtain ⟨hL, -, -, hy2, hy1L, -, -, -, hc1, -, -, -, -, -, -, hm1, -⟩ := hs
    obtain ⟨hG, ⟨T, B, V⟩, hτ, hH, hK⟩ := hg
    obtain ⟨c0, c1, -, -, -, -⟩ := s158_cfg hω
    have hτ' := hτ
    simp only [s158Comp, mem_filter, mem_product, mem_powersetCard] at hτ'
    obtain ⟨⟨⟨-, hTy⟩, ⟨-, hBa⟩, ⟨-, hVm⟩⟩, -⟩ := hτ'
    have hm1' : 1 ≤ s158m n := by
      have : (1 : ℝ) ≤ s158m n := by linarith
      exact_mod_cast this
    have hWc : (ω 0 ∪ ω 1 ∪ T ∪ B ∪ V).card < s158M n := by
      have h1 := card_union_le (ω 0 ∪ ω 1 ∪ T ∪ B) V
      have h2 := card_union_le (ω 0 ∪ ω 1 ∪ T) B
      have h3 := card_union_le (ω 0 ∪ ω 1) T
      have h4 := card_union_le (ω 0) (ω 1)
      simp only [s158M]
      omega
    obtain ⟨f, hsf, hpf, hW⟩ := s165_158_map (k := s158k n) (c := s158c n) (s := s158s n)
      (y := s158y n) (a := s158a n) (m := s158m n) (by simp only [s158k]; omega) hc1 (by omega)
      (by simp only [s158a]; omega) hm1' hω hG hτ hH hK (fun u => s158_central hEv.1 hWc u)
    refine s165_plus_det (s017codeFrame_central 5 16121695) hEv.2 f hsf hpf _ hW ?_
    have hWc' : ((ω 0 ∪ ω 1 ∪ T ∪ B ∪ V).card : ℝ) ≤ s158M n := by exact_mod_cast hWc.le
    simp only [pow_one] at hL6
    linarith
  · -- the central event
    refine s165_notEv_and ?_ r
    refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      ?_ (s136_notEv_tendsto s158M hM)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _

/-- **Corollary 165, row 158** (class S): class 16121695 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_158 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 16121695) r) :=
  s165_158_present_of s158_stage2 r

end Modal.Random
