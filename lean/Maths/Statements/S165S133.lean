import Maths.Statements.S165Gen2
import Maths.Statements.S133

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 133 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies `S133Hyp` (Theorem 133;
classes 8255407, 16244605, 16119727, 16242685 up to labelling), then `ℱ^{+r}` is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s133_map`) has the four
sets of the configuration (`|U| = k + c + t + y ≤ 4L`) and `P_w`, the points outside `U`
without an arrow into `Y = ω 3`, as clusters, and the rest central. So the non-central points
lie in `Z(Y) ∪ U`, with `|Y| = y`, `2^{-y} ≤ 1/L²`, which has `o(n)` points on the event of
Lemma 162. The second moment of the Lean proof (`s133_present`) is rerun with the target
`ℱ^{+r}` and the event `s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the
`ℱ^{+r}`-partition.

* `s165_133_map`: `s133_map` with the map exposed (a copy of its proof).
* `S165_133`.

**Not formalised.** Nothing more for this row.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

section map

variable {RF : Option (Fin 5) → Option (Fin 5) → Prop} {P : S133P}
  {x : Fin n × Fin n → Bool} {ω : Fin 4 → Finset (Fin n)}

theorem s165_133_map (H : S133Hyp RF P) {k c t y m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (ht : 1 ≤ t)
    (hy : 1 ≤ y) (hm : k + c + t + y ≤ m)
    (hω : ω ∈ s062Cfg n (s133D P.vb P.lp n k c t y).s) (hG : s133Good P.vb P.lp ω x)
    (hE : s059E15831 y m x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
      ∀ z, f z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
  classical
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  simp only [s133D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have hU : (s062U ω).card = k + c + t + y := by
    rw [s062_card_U hω]; simp [s133D, Fin.sum_univ_four]
  set X := s133X P x ω with hXdef
  have Xs : X P.s = ω 0 := s133_X_s
  have Xc : X P.c = ω 1 := s133_X_c H
  have Xt : X P.t = ω 2 := s133_X_t H
  have Xu : X P.u = ω 3 := s133_X_u H
  have Xw : X P.w = s133Pw x ω := s133_X_w H
  have hPwU : ∀ v ∈ s133Pw x ω, v ∉ s062U ω := fun v hv => (mem_sdiff.1 hv).2
  have hPwZ : ∀ v ∈ s133Pw x ω, v ∈ s055Z x (ω 3) := fun v hv => (mem_sdiff.1 hv).1
  -- the two facts from the event
  have hsuccZ : ∀ u, ∃ v ∈ s133Pw x ω, x (u, v) = true := by
    intro u
    have h1 := (hE (ω 3) c3 u).1
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x (ω 3)).filter fun v => x (u, v) = true) ⊆ s062U ω := by
      intro v hv
      rw [mem_filter] at hv
      by_contra hvU
      exact hno v (mem_sdiff.2 ⟨hv.1, hvU⟩) hv.2
    have := card_le_card hsub
    omega
  have hsuccA : ∀ u, ∃ v, v ∉ s062U ω ∧ v ∉ s055Z x (ω 3) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE (ω 3) c3 u).2
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x (ω 3))ᶜ.filter fun v => x (u, v) = true) ⊆ s062U ω := by
      intro v hv
      rw [mem_filter, mem_compl] at hv
      by_contra hvU
      exact hno v hvU hv.1 hv.2
    have := card_le_card hsub
    omega
  -- disjointness
  have hD : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  have hDw : ∀ a : Fin 4, Disjoint (ω a) (s133Pw x ω) := fun a =>
    Finset.disjoint_left.2 fun v hv hv' => hPwU v hv' (s062_sub_U ω a hv)
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases H.cover i with rfl | rfl | rfl | rfl | rfl <;>
    rcases H.cover j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | (simp only [Xs, Xc, Xt, Xu, Xw]
       first
       | exact hD _ _ (by decide)
       | exact hDw _
       | exact (hDw _).symm)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have eS : ∀ v, s059toF X v = some P.s ↔ v ∈ ω 0 := fun v => Xs ▸ e v P.s
  have eC : ∀ v, s059toF X v = some P.c ↔ v ∈ ω 1 := fun v => Xc ▸ e v P.c
  have eT : ∀ v, s059toF X v = some P.t ↔ v ∈ ω 2 := fun v => Xt ▸ e v P.t
  have eY : ∀ v, s059toF X v = some P.u ↔ v ∈ ω 3 := fun v => Xu ▸ e v P.u
  have eW : ∀ v, s059toF X v = some P.w ↔ v ∈ s133Pw x ω := fun v => Xw ▸ e v P.w
  have eA : ∀ v, v ∉ s062U ω → v ∉ s055Z x (ω 3) → s059toF X v = none := by
    intro v hv hz
    refine s059toF_none fun i => ?_
    rw [s133_mem_U] at hv
    push Not at hv
    rcases H.cover i with rfl | rfl | rfl | rfl | rfl
    · rw [Xs]; exact hv.1
    · rw [Xc]; exact hv.2.1
    · rw [Xt]; exact hv.2.2.1
    · rw [Xu]; exact hv.2.2.2
    · rw [Xw]; exact fun h => hz (hPwZ v h)
  have ne : ∀ Z : Finset (Fin n), 1 ≤ Z.card → Z.Nonempty := fun Z hZ => by
    rw [← Finset.card_pos]; omega
  have see : ∀ u (V : Finset (Fin n)) τ, s055Sees x u V → (∀ v ∈ V, s059toF X v = τ) →
      ∃ v, s059toF X v = τ ∧ x (u, v) = true := fun u V τ ⟨v, hv, hx⟩ hV => ⟨v, hV v hv, hx⟩
  -- the arrows of the frame
  have hRF : ∀ a b, ¬ s133Abs P a b → RF (some a) (some b) := fun a b h => (H.arr a b).2 h
  have hnRF : ∀ a b, RF (some a) (some b) → ¬ s133Abs P a b := fun a b h => (H.arr a b).1 h
  have hW : ∀ z, s059toF X z ≠ none → z ∈ s162Z x (ω 3) ∪ s062U ω := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (s165_toF_noncentral X (mem_filter.2 ⟨mem_univ _, hz⟩))
    rcases H.cover i with rfl | rfl | rfl | rfl | rfl
    · rw [Xs] at hi; exact mem_union_right _ (s062_sub_U ω 0 hi)
    · rw [Xc] at hi; exact mem_union_right _ (s062_sub_U ω 1 hi)
    · rw [Xt] at hi; exact mem_union_right _ (s062_sub_U ω 2 hi)
    · rw [Xu] at hi; exact mem_union_right _ (s062_sub_U ω 3 hi)
    · rw [Xw] at hi; exact mem_union_left _ (hPwZ z hi)
  refine (fun h => ⟨s059toF X, h.1, h.2, hW⟩)
    (s165_pm_toF RF x X hX (fun i => ?_) ?_ ?_ ?_)
  · rcases H.cover i with rfl | rfl | rfl | rfl | rfl
    · rw [Xs]; exact ne _ (by omega)
    · rw [Xc]; exact ne _ (by omega)
    · rw [Xt]; exact ne _ (by omega)
    · rw [Xu]; exact ne _ (by omega)
    · rw [Xw]
      obtain ⟨v0, -⟩ := ne (ω 0) (by omega)
      obtain ⟨v, hv, -⟩ := hsuccZ v0
      exact ⟨v, hv⟩
  · obtain ⟨v0, hv0⟩ := ne (ω 0) (by omega)
    obtain ⟨v, hv1, hv2, -⟩ := hsuccA v0
    exact ⟨v, (s059toF_eq_none hX v).1 (eA v hv1 hv2)⟩
  · -- no arrow where the frame has none
    intro u v h
    rcases hu : s059toF X u with _ | a
    · rw [hu] at h; exact absurd (H.cen_out _) h
    rcases hv : s059toF X v with _ | b
    · rw [hu, hv] at h; exact absurd (H.cen_in _) h
    rw [hu, hv] at h
    have hab : s133Abs P a b := by
      by_contra hab; exact h (hRF a b hab)
    have mu : u ∈ X a := (e u a).1 hu
    have mv : v ∈ X b := (e v b).1 hv
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ |
      ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · rw [Xs] at mu mv; exact hG.1 _ (s133_mem_A.2 (Or.inl ⟨mu, mv⟩))
    · rw [Xc] at mu; rw [Xs] at mv; exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inl ⟨mu, mv⟩)))
    · rw [Xt] at mu; rw [Xc] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨mu, mv⟩))))
    · rw [Xw] at mu; rw [Xu] at mv; exact s055_mem_Z.1 (hPwZ u mu) v mv
    · rw [Xt] at mu; rw [Xu] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, mu, mv⟩)))))
    · rw [Xu] at mu; rw [Xt] at mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, mu, mv⟩))))))
    · rw [Xu] at mu mv
      exact hG.1 _ (s133_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, mu, mv⟩))))))
  · -- every arrow of the frame is realised
    intro u τ hτ
    -- where `u` lies
    have notS : (s059toF X u = some P.s ∨ s059toF X u = some P.c) → ¬ RF (s059toF X u)
        (some P.s) := by
      rintro (h | h) <;> rw [h] <;> intro h'
      · exact hnRF _ _ h' (Or.inl ⟨rfl, rfl⟩)
      · exact hnRF _ _ h' (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases τ with _ | b
    · obtain ⟨v, hv1, hv2, hx⟩ := hsuccA u
      exact ⟨v, eA v hv1 hv2, hx⟩
    rcases H.cover b with rfl | rfl | rfl | rfl | rfl
    · -- into `S`
      have h0 : u ∉ ω 0 := fun h => notS (Or.inl ((eS u).2 h)) hτ
      have h1 : u ∉ ω 1 := fun h => notS (Or.inr ((eC u).2 h)) hτ
      exact see u _ _ (s133_g1 hG h0 h1) fun v hv => (eS v).2 hv
    · -- into `C`
      have h2 : u ∉ ω 2 := by
        intro h
        rw [(eT u).2 h] at hτ
        exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact see u _ _ (s133_g2 hG h2) fun v hv => (eC v).2 hv
    · -- into `T`
      have h3 : P.vb = true ∨ u ∉ ω 3 := by
        by_cases hv : P.vb = true
        · exact Or.inl hv
        · right
          intro h
          rw [(eY u).2 h] at hτ
          simp only [Bool.not_eq_true] at hv
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, rfl⟩))))))
      exact see u _ _ (s133_g3 hG h3) fun v hv => (eT v).2 hv
    · -- into `Y`
      refine see u (ω 3) _ ?_ fun v hv => (eY v).2 hv
      by_cases hSC : u ∈ ω 0 ∨ u ∈ ω 1
      · exact s133_g4sc hG hSC
      by_cases hT : u ∈ ω 2
      · have hv : P.vb = false := by
          by_contra hv
          rw [(eT u).2 hT] at hτ
          simp only [Bool.not_eq_false] at hv
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, rfl, rfl⟩)))))
        exact s133_g4t hG hv hT
      by_cases hY : u ∈ ω 3
      · have hl : P.lp = true := by
          by_contra hl
          rw [(eY u).2 hY] at hτ
          simp only [Bool.not_eq_true] at hl
          exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, rfl, rfl⟩))))))
        exact s133_g4y hG hl hY
      have hUu : u ∉ s062U ω := by
        rw [s133_mem_U]; push Not at hSC ⊢; exact ⟨hSC.1, hSC.2, hT, hY⟩
      by_cases hZ : u ∈ s055Z x (ω 3)
      · exfalso
        rw [(eW u).2 (mem_sdiff.2 ⟨hZ, hUu⟩)] at hτ
        exact hnRF _ _ hτ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact s055_not_mem_Z.1 hZ
    · -- into `P_w`
      obtain ⟨v, hv, hx⟩ := hsuccZ u
      exact ⟨v, (eW v).2 hv, hx⟩

end map

open Filter Topology

/-- **Corollary 165, row 133** (class S): a frame with `S133Hyp` and `r` further complete
points is present at `p = 1/2`. -/
theorem S165_133 {RF : Option (Fin 5) → Option (Fin 5) → Prop} {P : S133P}
    (H : S133Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  refine s062_present_half (m := 4) (R := 4) (Modal.s081Plus RF r) (s133Dn P.vb P.lp)
    (fun n x => s059E15831 (s133y n) (s133k n + s133c n + s133t n + s133y n) x ∧
      s165Ev r n x)
    (s133αn P.lp) s133ι s062i1_30639 s062i2_30639 (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s133_valid _ _ _ _ _ _)
    (Eventually.of_forall fun n ω hω => s133_card_A hω) s133_ι_pos s133_ι_tendsto
    ?_ ?_ (s133_hε P.vb P.lp) (s133_Λ P.vb P.lp)
    (Eventually.of_forall fun n => Nat.le_ceil _) (s133_Elow_tendsto P.vb P.lp)
    (s133_mid P.vb P.lp) ?_ (s165_notEv_and s133_notE_tendsto r)
  · filter_upwards [s133_yk] with n hyk
    intro ω hω
    have h := s133_pr_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk.1 hyk.2.1 hyk.2.2 hω
    rw [s133Dn, s133_t_sum]
    exact h
  · filter_upwards [s133_ht] with n h
    simpa [s133Dn, s133_t_sum] using h
  · have hy : Tendsto s133y atTop atTop := by
      refine s165_tendsto_of_pow s133y ?_
      filter_upwards [s133_sizes] with n hs
      exact hs.2.2.2.2.2.2
    filter_upwards [s133_sizes, s133_y_small, s165_sizeS2 s133y s133y hy hy 4 (s165κ_pos r)]
      with n hs hys hsz
    obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, ⟨t1, t2, -, -, -⟩, ⟨y1, -, -, -⟩⟩ := hs
    intro x ω hω hG hE
    obtain ⟨f, hsf, hpf, hW⟩ := s165_133_map H k1 c1 t1 y1 le_rfl hω hG hE.1
    refine s165_plus_det ⟨H.cen_out none, fun u => ⟨H.cen_out u, H.cen_in u⟩⟩ hE.2 f hsf hpf _
      hW ?_
    obtain ⟨-, -, -, c3, -⟩ := s133_cfg hω
    simp only [s133Dn, s133D, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3
    have hT : (ω 3).Nonempty := by rw [← Finset.card_pos, c3]; omega
    have hZ := s165_Z_card hE.2.2 hT
    rw [c3] at hZ
    have hU : (s062U ω).card = s133k n + s133c n + s133t n + s133y n := by
      rw [s062_card_U hω]; exact s133_t_sum _ _ _ _ _ _ _
    have hu := card_union_le (s162Z x (ω 3)) (s062U ω)
    have hu' : ((s162Z x (ω 3) ∪ s062U ω).card : ℝ) ≤
        (s162Z x (ω 3)).card + (s062U ω).card := by exact_mod_cast hu
    rw [hU] at hu'
    push_cast at hu'
    have hp : 0 ≤ 2 * n * (1 / 2 : ℝ) ^ (min (s133y n) ⌈s059L n⌉₊) + s059L n ^ 3 := by
      have := s165_L_nonneg n
      positivity
    linarith [hys.1]

end Modal.Random
