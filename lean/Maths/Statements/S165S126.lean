import Maths.Statements.S165Gen2
import Maths.Statements.S126

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 126 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. Class 8252919 (Theorem 126) with `r` further
complete points is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s126_map`) has the
clusters `S, C, T` of the configuration (`|U| = 2k + y ≤ 3L`), `V₁`, the points outside `U`
without an arrow into `C`, and `V₂`, those without an arrow into `T`; every other point is
central. So the non-central points lie in `Z(C) ∪ Z(T) ∪ U`. Here `|C| = k ≥ y` and
`|T| = y` with `2^{-y} ≤ 1/L²`, so `k, y → ∞` (`s165_tendsto_of_pow`), and on the event of
Lemma 162 this set has `o(n)` points (`s165_sizeS2`). The second moment of the Lean proof
(`s126_present`) is rerun with the target `ℱ^{+r}` and the event `s165Ev r` in place of the
trivial one; Lemma 81 (`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_126_map`: `s126_map` with the map exposed (a copy of its proof).
* `S165_126`.

**Not formalised.** Nothing of this row beyond class 8252919 of the Lean Theorem 126.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

theorem s165_126_map {k c y : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y)
    {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) (hG : s126Good ω x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 8252919) f ∧
      ∀ z, f z ≠ none → z ∈ s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s126_cfg hω
  obtain ⟨⟨hA, hO, hSC, hT⟩, hd4, hall⟩ := hG
  set S := ω 0
  set C := ω 1
  set T := ω 2
  set V1 := s126V1 ω x
  set V2 := s126V2 ω x
  set Ar := s126Ar ω x
  have mU : ∀ u, u ∈ s062U ω ↔ u ∈ S ∨ u ∈ C ∨ u ∈ T := fun u => s062_mem_U3
  have mV1 : ∀ u, u ∈ V1 ↔ u ∉ s062U ω ∧ ∀ w ∈ C, x (u, w) = false := fun u => by
    simp only [V1, s126V1, mem_filter, mem_compl]; exact Iff.rfl
  have mV2 : ∀ u, u ∈ V2 ↔ u ∉ s062U ω ∧ ∀ w ∈ T, x (u, w) = false := fun u => by
    simp only [V2, s126V2, mem_filter, mem_compl]; exact Iff.rfl
  have mAr : ∀ u, u ∈ Ar ↔ u ∉ s062U ω ∧ s055Sees x u C ∧ s055Sees x u T := fun u => by
    simp only [Ar, s126Ar, mem_filter, mem_compl]; exact Iff.rfl
  have notsee : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, x (u, w) = false) → ¬ s055Sees x u X := by
    rintro u X h ⟨w, hw, hx⟩
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  set X : Fin 5 → Finset (Fin n) := ![V1, V2, S, C, T] with hXdef
  have X0 : X 0 = V1 := rfl
  have X1 : X 1 = V2 := rfl
  have X2 : X 2 = S := rfl
  have X3 : X 3 = C := rfl
  have X4 : X 4 = T := rfl
  -- disjointness
  have dV12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases hd4 u ((mV1 u).1 h1).1 with h | h
    · exact notsee u C ((mV1 u).1 h1).2 h
    · exact notsee u T ((mV2 u).1 h2).2 h
  have dOut : ∀ Y : Finset (Fin n), (∀ u ∈ Y, u ∉ s062U ω) → ∀ Z : Finset (Fin n),
      Z ⊆ s062U ω → Disjoint Y Z := fun Y hY Z hZ =>
    Finset.disjoint_left.2 fun u hu hz => hY u hu (hZ hz)
  have hV1o : ∀ u ∈ V1, u ∉ s062U ω := fun u h => ((mV1 u).1 h).1
  have hV2o : ∀ u ∈ V2, u ∉ s062U ω := fun u h => ((mV2 u).1 h).1
  have sS : S ⊆ s062U ω := s062_sub_U ω 0
  have sC : C ⊆ s062U ω := s062_sub_U ω 1
  have sT : T ⊆ s062U ω := s062_sub_U ω 2
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons] <;>
      first
      | exact dV12 | exact dV12.symm | exact d01 | exact d02 | exact d12 | exact d01.symm
      | exact d02.symm | exact d12.symm
      | exact dOut _ hV1o _ sS | exact dOut _ hV1o _ sC | exact dOut _ hV1o _ sT
      | exact dOut _ hV2o _ sS | exact dOut _ hV2o _ sC | exact dOut _ hV2o _ sT
      | exact (dOut _ hV1o _ sS).symm | exact (dOut _ hV1o _ sC).symm
      | exact (dOut _ hV1o _ sT).symm | exact (dOut _ hV2o _ sS).symm
      | exact (dOut _ hV2o _ sC).symm | exact (dOut _ hV2o _ sT).symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  -- some point
  have hS0 : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u0, -⟩ := hS0
  have ne : ∀ Y : Finset (Fin n), s055Sees x u0 Y → Y.Nonempty := fun Y ⟨w, hw, _⟩ => ⟨w, hw⟩
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · exact ne _ (hall u0).1
    · exact ne _ (hall u0).2.1
    · rw [← Finset.card_pos]; show 0 < S.card; omega
    · rw [← Finset.card_pos]; show 0 < C.card; omega
    · rw [← Finset.card_pos]; show 0 < T.card; omega
  have hAr : ∀ v ∈ Ar, ∀ i, v ∉ X i := by
    intro v hv i hvi
    obtain ⟨hvU, hvC, hvT⟩ := (mAr v).1 hv
    fin_cases i
    · exact notsee v C ((mV1 v).1 hvi).2 hvC
    · exact notsee v T ((mV2 v).1 hvi).2 hvT
    · exact hvU (sS hvi)
    · exact hvU (sC hvi)
    · exact hvU (sT hvi)
  have hV1W : ∀ z ∈ V1, z ∈ s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω := fun z hz =>
    mem_union_left _ (mem_union_left _ (by simpa [s162Z] using ((mV1 z).1 hz).2))
  have hV2W : ∀ z ∈ V2, z ∈ s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω := fun z hz =>
    mem_union_left _ (mem_union_right _ (by simpa [s162Z] using ((mV2 z).1 hz).2))
  have hUW : ∀ z ∈ s062U ω, z ∈ s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω := fun z hz =>
    mem_union_right _ hz
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    fin_cases i <;>
      first
      | exact hV1W z hi | exact hV2W z hi | exact hUW z (sS hi) | exact hUW z (sC hi)
      | exact hUW z (sT hi)
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩)
    (s165_pm_toF (s017codeFrame 5 8252919) x X hX hne ?_ ?_ ?_)
  · obtain ⟨v, hv⟩ := ne _ (hall u0).2.2
    exact ⟨v, hAr v hv⟩
  · -- no arrow where the frame has none
    intro u v hno
    rw [s126_frame_iff, not_not] at hno
    rcases hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((mV1 u).1 ((hmem u 0).1 h1)).2 v ((hmem v 3).1 h2)
    · exact ((mV2 u).1 ((hmem u 1).1 h1)).2 v ((hmem v 4).1 h2)
    · have a : u ∈ ω 0 := (hmem u 2).1 h1
      have b : v ∈ ω 0 := (hmem v 2).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 1 := (hmem u 3).1 h1
      have b : v ∈ ω 0 := (hmem v 2).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 2 := (hmem u 4).1 h1
      have b : v ∈ ω 1 := (hmem v 3).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 2 := (hmem u 4).1 h1
      have b : v ∈ ω 2 := (hmem v 4).1 h2
      exact hA _ (by simp [s062A15831, a, b])
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    have sees : ∀ (i : Fin 5), s055Sees x u (X i) → ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
      fun i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
    have nm : ∀ (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun i h hu =>
      h ((hmem u i).2 hu)
    rw [s126_frame_iff] at ht
    rcases t with _ | j
    · obtain ⟨w, hw, hx⟩ := (hall u).2.2
      exact ⟨w, s059toF_none (hAr w hw), hx⟩
    · fin_cases j
      · exact sees 0 (hall u).1
      · exact sees 1 (hall u).2.1
      · -- into `S`: `u ∉ S`, `u ∉ C`
        have h2 := nm 2 fun h => ht (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        have h3 := nm 3 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        refine sees 2 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact absurd h h2
          · exact absurd h h3
          · exact hT u h
        · exact hO u hu
      · -- into `C`: `u ∉ V₁`, `u ∉ T`
        have h0 := nm 0 fun h => ht (Or.inl ⟨h, rfl⟩)
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
        refine sees 3 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact (hSC u (mem_union_left _ h)).1
          · exact (hSC u (mem_union_right _ h)).1
          · exact absurd h h4
        · by_contra hno
          refine h0 ((mV1 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩
      · -- into `T`: `u ∉ V₂`, `u ∉ T`
        have h1 := nm 1 fun h => ht (Or.inr (Or.inl ⟨h, rfl⟩))
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))))
        refine sees 4 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact (hSC u (mem_union_left _ h)).2
          · exact (hSC u (mem_union_right _ h)).2
          · exact absurd h h4
        · by_contra hno
          refine h1 ((mV2 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩

open Filter Topology

/-- **Corollary 165, row 126** (class S): class 8252919 with `r` further complete points is
present at `p = 1/2`. -/
theorem S165_126 (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus (s017codeFrame 5 8252919) r) := by
  have hz := s062_ev_small 2 (b := 3 / 5) (by norm_num) (2 * 4 ^ 2) (c := 1 / 4) (by norm_num)
  have hz' := s062_ev_small 1 (b := 1 / 5) (by norm_num) (2 * 4) (c := 1 / 4) (by norm_num)
  have hε0 := s126_tendsto_bound.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine s123_present_half (Modal.s081Plus (s017codeFrame 5 8252919) r) s126Dn
    (c := 4 / 5) (by norm_num)
    (by norm_num) (fun n x => s165Ev r n x) s126αn s126ιn s126Cl
    (fun n ω ω' => (ω 0 ∩ ω' 0).card ≤ s062i15831 n) (K := 4) (by norm_num)
    (Eventually.of_forall fun n => s126_valid _ _ _) ?_ ?_ s126_ι_tendsto ?_ ?_ ?_ ?_ ?_ ?_
    ?_ s126_ClE ?_ ?_
  · exact Eventually.of_forall fun n ω hω => s126_card_A hω
  · filter_upwards [s126_ι_half] with n h; linarith
  · -- `hπ`
    filter_upwards [s126_sizes, s126_eps_ev, hε0] with n hs he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, -, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n < n := by
      have : ((s126k n + s126k n + s126y n : ℕ) : ℝ) < n := by
        push_cast; linarith
      exact_mod_cast this
    have hG := s126_pr_G_ge hyk hyk hω
    have hP := s126_pr_P_ge (k := s126k n) (c := s126k n) (y := s126y n) k1 y1 hN hω
    show (1 - 1 / 2 : ℝ) ^ s126αn n * s126ιn n *
      s062e0 (1 - 1 / 2) (s126Dn n).s (s126Dn n).rq ^ (n - ∑ a, (s126Dn n).s a) ≤
      pr (1 / 2) ((s126Dn n).Good ω)
    rw [s126Dn, s126_e0, s126_t,
      show pr (1 / 2) ((s126D n (s126k n) (s126k n) (s126y n)).Good ω) = _ from s126_pr_good hω]
    unfold s126αn s126α s126ιn s126ι
    have h1 : 0 ≤ 1 - s126eps n (s126k n) (s126k n) (s126y n) := by linarith
    have hy : (1 - 1 / 2 : ℝ) ^ s126y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk : (1 - 1 / 2 : ℝ) ^ s126k n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126y n := by linarith
    have h3 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126k n := by linarith
    calc (1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n + s126y n * (s126k n + s126y n)) *
          ((1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n))) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))
        = ((1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n +
            s126y n * (s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n)) := by ring
      _ ≤ pr (1 / 2) (s126G ω) * pr (1 / 2) (s126P ω) :=
          mul_le_mul hG hP h1 (pr_nonneg (by norm_num) (by norm_num) _)
  · -- `ht`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, k2, -, -, -, -, -, -, -, -, -, -, -, -, hyL⟩ := hs
    rw [s126Dn, s126_t]; push_cast; linarith
  · -- `hε`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, -, -, -, k5, -, -, -, -, -, -, -, hn, -, -⟩ := hs
    intro r
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (s126Dn n).s ((s126Dn n).rq r).1 = s126k n := by
      fin_cases r; rfl
    rw [this, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    linarith
  · -- `hΛ`
    have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
      s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
    filter_upwards [s126_sizes, h1] with n hs hl
    obtain ⟨-, -, -, -, -, -, y3, -, -, hL, -, -, -, -, -⟩ := hs
    intro ω hω ω' hω' hi
    have hL0 : 0 < s059L n := by linarith
    rw [div_le_iff₀ hL0] at hl
    have hΛ := s062_Lam_15831 (s126_cfg15831 hω) (s126_cfg15831 hω')
    have hi' : ((s062i15831 n : ℕ) : ℝ) < 3 / 5 * s059L n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hexp : ((ω 0 ∩ ω' 0).card + 2 * s126y n : ℝ) ≤ 4 / 5 * (s059L n + 1) := by
      have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i15831 n := by exact_mod_cast hi
      have : (s126y n : ℝ) ≤ 3 * Real.log (s059L n) + 1 := y3
      linarith
    unfold s123θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hΛR : ((s062A15831 ω ∩ s062A15831 ω').card : ℝ) ≤
        (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := by
      exact_mod_cast hΛ
    calc (((s126Dn n).A ω ∩ (s126Dn n).A ω').card : ℝ)
        ≤ (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := hΛR
      _ ≤ 4 / 5 * (s059L n + 1) * (s062U ω ∩ s062U ω').card :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
  · filter_upwards [s126_Cl_le] with n h; exact h.1
  · -- `hclose`
    filter_upwards [s126_sizes, hz, hz', s126_ι_half, s126_eps_ev, hε0] with n hs hz hz' hι he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, hn, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n + (s126k n + s126y n) ≤ n := by
      have : ((s126k n + s126k n + s126y n + (s126k n + s126y n) : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
    have hC : s062Close (1 / 2) n (s126k n) (s126k n + s126k n + s126y n) (s062i15831 n) 1 ≤ 2 :=
      s062_close_le_two hn (K := 4) (by norm_num) (by norm_num) (by linarith)
        (by push_cast; linarith) (Nat.le_ceil _) (by linarith)
    exact s126_close_le k1 y1 hyk hN (by linarith) (by linarith) hC hω
  · filter_upwards [s126_Elow_exp] with n h; exact (Real.exp_pos _).trans_le h
  · -- `hmap`
    have hy : Tendsto s126y atTop atTop := by
      refine s165_tendsto_of_pow s126y ?_
      filter_upwards [s126_sizes] with n hs
      exact hs.2.2.2.2.2.2.2.1
    have hk : Tendsto s126k atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hy
      filter_upwards [s126_sizes] with n hs
      exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    filter_upwards [s126_sizes, s165_sizeS2 s126k s126y hk hy 3 (s165κ_pos r)] with n hs hsz
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, -, -, -, -, -, hyL⟩ := hs
    intro x ω hω hG hE
    obtain ⟨f, hsf, hpf, hW⟩ := s165_126_map k1 k1 y1 hω hG
    refine s165_plus_det (s017codeFrame_central 5 8252919) hE f hsf hpf _ hW ?_
    obtain ⟨c0, c1, c2, -⟩ := s126_cfg hω
    have hC : (ω 1).Nonempty := by rw [← Finset.card_pos, c1]; omega
    have hT : (ω 2).Nonempty := by rw [← Finset.card_pos, c2]; omega
    have hZ1 := s165_Z_card hE.2 hC
    have hZ2 := s165_Z_card hE.2 hT
    rw [c1] at hZ1
    rw [c2] at hZ2
    have hu1 := card_union_le (s162Z x (ω 1) ∪ s162Z x (ω 2)) (s062U ω)
    have hu2 := card_union_le (s162Z x (ω 1)) (s162Z x (ω 2))
    have hU : (s062U ω).card = s126k n + s126k n + s126y n := by
      rw [s062_card_U hω]
      show ∑ a, (s126Dn n).s a = _
      simp [s126Dn, s126D, Fin.sum_univ_three]
    have hu : ((s162Z x (ω 1) ∪ s162Z x (ω 2) ∪ s062U ω).card : ℝ) ≤
        (s162Z x (ω 1)).card + (s162Z x (ω 2)).card + (s062U ω).card := by
      exact_mod_cast hu1.trans (Nat.add_le_add_right hu2 _)
    rw [hU] at hu
    push_cast at hu
    linarith
  · exact s165_notEv_tendsto r

end Modal.Random
