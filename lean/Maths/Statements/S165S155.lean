import Maths.Statements.S165Gen
import Maths.Statements.S155

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 155 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 20904703 (Theorem 155) with `r`
further complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s155_partition`) has
the clusters `ω 0, ω 1, ω 2`, a subset `V` of `ω 3` and the set `X_V` of `x` points outside `U`;
every other point is central. So the non-central points lie in `U ∪ X_V`, of at most
`t + x ≤ 6L` points (`s155_facts`). The second moment of the Lean proof (`s155_present`) is
rerun with the target `ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`)
gives the `ℱ^{+r}`-partition.

* `s165_155_partition`, `s165_155_map`: `s155_partition`, `s155_map` with the map exposed
  (copies of their proofs).
* `S165_155`.

**Not formalised.** Nothing of this row beyond class 20904703 of the Lean Theorem 155.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

theorem s165_155_partition {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hne : ∀ i, (ω i).Nonempty) {x : Fin n × Fin n → Bool} (hG : s131G false true ω x)
    {V : Finset (Fin n)} {xs : ℕ} (hVD : V ⊆ ω 3) (hVne : V.Nonempty)
    (hH : s154H (ω 2) (univ \ s062U ω) V xs x)
    (hXne : (s154X V (univ \ s062U ω) x).Nonempty)
    (hA : ∀ u, ∃ w, x (u, w) = true ∧ w ∉ s062U ω ∪ s154X V (univ \ s062U ω) x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20904703) f ∧
      ∀ z, f z ≠ none → z ∈ s062U ω ∪ s154X V (univ \ s062U ω) x := by
  classical
  set O := univ \ s062U ω
  set Xv := s154X V O x
  obtain ⟨hHA, -, hHC⟩ := hH
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s079_d hω h hu
  have hXO : Xv ⊆ O := filter_subset _ _
  have hXU : ∀ {u : Fin n} (i : Fin 4), u ∈ Xv → u ∉ ω i := fun i hu h =>
    (mem_sdiff.1 (hXO hu)).2 (s062_mem_U.2 ⟨i, h⟩)
  set X := s155X ω V Xv with hXdef
  have m0 : ∀ u, u ∈ X 0 ↔ u ∈ Xv := fun u => Iff.rfl
  have m1 : ∀ u, u ∈ X 1 ↔ u ∈ ω 1 := fun u => Iff.rfl
  have m2 : ∀ u, u ∈ X 2 ↔ u ∈ V := fun u => Iff.rfl
  have m3 : ∀ u, u ∈ X 3 ↔ u ∈ ω 0 := fun u => Iff.rfl
  have m4 : ∀ u, u ∈ X 4 ↔ u ∈ ω 2 := fun u => Iff.rfl
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV3 : ∀ {u} (i : Fin 4), i ≠ 3 → u ∈ V → u ∉ ω i := fun i hi hu h =>
      d (Ne.symm hi) (hVD hu) h
    have hXV : ∀ {u}, u ∈ Xv → u ∉ V := fun hu h => hXU 3 hu (hVD h)
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hi hj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj
    all_goals first
      | exact hXU 1 ((m0 u).1 hi) ((m1 u).1 hj)
      | exact hXU 1 ((m0 u).1 hj) ((m1 u).1 hi)
      | exact hXV ((m0 u).1 hi) ((m2 u).1 hj)
      | exact hXV ((m0 u).1 hj) ((m2 u).1 hi)
      | exact hXU 0 ((m0 u).1 hi) ((m3 u).1 hj)
      | exact hXU 0 ((m0 u).1 hj) ((m3 u).1 hi)
      | exact hXU 2 ((m0 u).1 hi) ((m4 u).1 hj)
      | exact hXU 2 ((m0 u).1 hj) ((m4 u).1 hi)
      | exact hV3 1 (by decide) ((m2 u).1 hj) ((m1 u).1 hi)
      | exact hV3 1 (by decide) ((m2 u).1 hi) ((m1 u).1 hj)
      | exact hV3 0 (by decide) ((m2 u).1 hj) ((m3 u).1 hi)
      | exact hV3 0 (by decide) ((m2 u).1 hi) ((m3 u).1 hj)
      | exact hV3 2 (by decide) ((m2 u).1 hj) ((m4 u).1 hi)
      | exact hV3 2 (by decide) ((m2 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 0) ((m1 u).1 hi) ((m3 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 0) ((m1 u).1 hj) ((m3 u).1 hi)
      | exact d (by decide : (1 : Fin 4) ≠ 2) ((m1 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 2) ((m1 u).1 hj) ((m4 u).1 hi)
      | exact d (by decide : (0 : Fin 4) ≠ 2) ((m3 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (0 : Fin 4) ≠ 2) ((m3 u).1 hj) ((m4 u).1 hi)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have hU : ∀ {w}, w ∉ s062U ω ∪ Xv → ∀ i, w ∉ X i := by
    intro w hw i hi
    simp only [mem_union, not_or] at hw
    fin_cases i
    · exact hw.2 hi
    · exact hw.1 (s062_mem_U.2 ⟨1, hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨3, hVD hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨0, hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨2, hi⟩)
  have hne' : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · exact hXne
    · exact hne 1
    · exact hVne
    · exact hne 0
    · exact hne 2
  obtain ⟨u0, -⟩ := hne 0
  obtain ⟨w0, -, hw0⟩ := hA u0
  -- the clusters of a point that the frame forbids
  have notIn : ∀ u (i : Fin 5) (t : Option (Fin 5)),
      s017codeFrame 5 20904703 (s059toF X u) t → ¬ s017codeFrame 5 20904703 (some i) t →
        u ∉ X i := by
    intro u i t h1 h2 hu
    rw [s059toF_some hX hu] at h1
    exact h2 h1
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s062U ω ∪ s154X V (univ \ s062U ω) x := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    fin_cases i
    · exact mem_union_right _ ((m0 z).1 hi)
    · exact mem_union_left _ (s062_sub_U ω 1 ((m1 z).1 hi))
    · exact mem_union_left _ (s062_sub_U ω 3 (hVD ((m2 z).1 hi)))
    · exact mem_union_left _ (s062_sub_U ω 0 ((m3 z).1 hi))
    · exact mem_union_left _ (s062_sub_U ω 2 ((m4 z).1 hi))
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩)
    (s165_pm_toF (s017codeFrame 5 20904703) x X hX hne' ⟨w0, hU hw0⟩ ?_ ?_)
  · -- the absent arrows
    intro u v h
    rcases (s155_absent _ _).1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inl ⟨(m1 u).1 ha, (m3 v).1 hb⟩))
    · rw [e] at ha hb
      exact (mem_filter.1 ((m0 v).1 hb)).2 u ((m2 u).1 ha)
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inl ⟨(m3 u).1 ha, (m1 v).1 hb⟩)))
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, (m4 u).1 ha, hVD ((m2 v).1 hb)⟩)))))
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl
        ⟨(m4 u).1 ha, (m3 v).1 hb⟩))))
  · -- the present arrows
    intro u t ht
    rcases t with _ | i
    · obtain ⟨w, hx, hw⟩ := hA u
      exact ⟨w, s059toF_none (hU hw), hx⟩
    fin_cases i
    · -- `y₁`: `u ∉ V`, by (C)
      have h2 : u ∉ V := fun h => notIn u 2 _ ht (by decide) ((m2 u).2 h)
      obtain ⟨o, ho, hx⟩ := hHC u h2
      exact ⟨o, s059toF_some hX ((m0 o).2 ho), hx⟩
    · -- `y₂ = r`: `u ∉ Q`
      have h0 : u ∉ ω 0 := fun h => notIn u 3 _ ht (by decide) ((m3 u).2 h)
      obtain ⟨v, hv, hx⟩ := s131_hit1 hG h0
      exact ⟨v, s059toF_some hX ((m1 v).2 hv), hx⟩
    · -- `y₃ = w`: `u ∉ T`, by (A)
      have h4 : u ∉ ω 2 := fun h => notIn u 4 _ ht (by decide) ((m4 u).2 h)
      obtain ⟨v, hv, hx⟩ := hHA u h4
      exact ⟨v, s059toF_some hX ((m2 v).2 hv), hx⟩
    · -- `y₄ = q'`: `u ∉ R ∪ T`
      have h1 : u ∉ ω 1 := fun h => notIn u 1 _ ht (by decide) ((m1 u).2 h)
      have h2 : u ∉ ω 2 := fun h => notIn u 4 _ ht (by decide) ((m4 u).2 h)
      obtain ⟨v, hv, hx⟩ := s131_hit0 hG h1 h2
      exact ⟨v, s059toF_some hX ((m3 v).2 hv), hx⟩
    · -- `y₅ = t`
      obtain ⟨v, hv, hx⟩ := s131_hit2 hG (fun h => absurd h (by decide))
      exact ⟨v, s059toF_some hX ((m4 v).2 hv), hx⟩

open Filter Topology Modal.S045

lemma s165_155_map : ∀ᶠ n : ℕ in atTop, ∀ x, ∀ ω ∈ s062Cfg n (s155Dn n).s,
    (s155Dn n).Good ω x → s064Ev (s155t n + s154x n + 1) x →
      ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
        IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20904703) f ∧
        ∃ W : Finset (Fin n), (∀ z, f z ≠ none → z ∈ W) ∧ W.card ≤ s155t n + s154x n := by
  filter_upwards [s155_facts, s154_facts] with n hs hf
  obtain ⟨⟨k1, -⟩, ⟨c1, -⟩, ⟨b1, -⟩, -, -, ⟨m1, -⟩, -⟩ := hs
  obtain ⟨-, hL, -, -, -, -, -, -, -, -, -, hxL, -, -, v1, -⟩ := hf
  intro x ω hω hG hE
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s155b n, s154m n] := hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2' c3'
  have hm1 : 1 ≤ s154m n := by
    have : (1 : ℝ) ≤ s154m n := by linarith
    exact_mod_cast this
  have hne : ∀ i, (ω i).Nonempty := by
    have h0 : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0']; omega)
    have h1 : (ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    have h3 : (ω 3).Nonempty := Finset.card_pos.1 (by rw [c3']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  obtain ⟨hG1, V, hV, hH⟩ := hG
  obtain ⟨hVD, hVc⟩ := mem_powersetCard.1 hV
  have hx1 : 1 ≤ s154x n := by
    have : (1 : ℝ) ≤ s154x n := by linarith
    exact_mod_cast this
  have hXc := hH.2.1
  have hWc : (s062U ω ∪ s154X V (univ \ s062U ω) x).card ≤ s155t n + s154x n := by
    have h := card_union_le (s062U ω) (s154X V (univ \ s062U ω) x)
    rw [s062_card_U hω, s155_sum_s, hXc] at h
    exact h
  refine (fun h => ?_) (s165_155_partition hω hne hG1 hVD (Finset.card_pos.1 (by omega)) hH
    (Finset.card_pos.1 (by omega)) fun u => ?_)
  · obtain ⟨f, hsf, hpf, hW⟩ := h
    exact ⟨f, hsf, hpf, _, hW, hWc⟩
  have hZ : (s062U ω ∪ s154X V (univ \ s062U ω) x).card < s155t n + s154x n + 1 := by
    have h := card_union_le (s062U ω) (s154X V (univ \ s062U ω) x)
    rw [s062_card_U hω, s155_sum_s, hXc] at h
    omega
  obtain ⟨w, hx, hw⟩ := s158_central hE hZ u
  exact ⟨w, hx, hw⟩

/-- **Corollary 165, row 155** (class S): class 20904703 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_155 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 20904703) r) := by
  refine s123_present_half (m := 4) (R := 4) (Modal.s081Plus (s017codeFrame 5 20904703) r)
    s155Dn
    (c := 39 / 40) (by norm_num) (by norm_num)
    (fun n x => s064Ev (s155t n + s154x n + 1) x ∧ s165Ev r n x)
    s155αn s155ι s155Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s155_valid _ _ _ _ _ _ _) ?_
    (s155_ι_half.mono fun n h => by linarith) s155_ι_tendsto s155_pi ?_ ?_ s155_Lam
    ?_ s155_close ?_ s155_ClE ?_ ?_
  · exact Eventually.of_forall fun n ω hω => s131_card_A false true hω
  · filter_upwards [s155_facts, s154_facts] with n hs hf
    obtain ⟨-, -, -, -, -, -, ht, -⟩ := hs
    rw [s155_sum_s]
    linarith [hf.2.1]
  · filter_upwards [s155_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s155_Cl_le] with n h; exact h.1
  · filter_upwards [s155_Elow_ge] with n h
    exact lt_of_lt_of_le (Real.exp_pos _) h
  · filter_upwards [s165_155_map, s155_facts, s165_L_pow_le 1 6 (s165κ_pos r)]
      with n hm hs hL x ω hω hG hE
    obtain ⟨f, hsf, hpf, W, hW, hWc⟩ := hm x ω hω hG hE.1
    refine s165_plus_det (s017codeFrame_central 5 20904703) hE.2 f hsf hpf W hW ?_
    have h6 := hs.2.2.2.2.2.2.2.2.1
    have hWc' : (W.card : ℝ) ≤ s155t n + s154x n := by exact_mod_cast hWc
    simp only [pow_one] at hL
    linarith
  · refine s165_notEv_and (s153_pr_notEv_tendsto (fun n => s155t n + s154x n + 1) ?_) r
    filter_upwards [s155_facts] with n hs
    obtain ⟨-, -, -, -, -, -, -, -, h6, -⟩ := hs
    exact_mod_cast h6

end Modal.Random
