import Maths.Statements.S165Gen
import Maths.Statements.S149Full

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 149, the case `t = 1` in Lean (class L)

**Statement (this row, the case `t = 1`).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies
`S149T1Hyp η ℓ inv` (the frames of Theorem 149 with `t = 1`: classes 8250863, 8254971, 4128559,
8371837 up to labelling), then `ℱ^{+r}` is present.

**Proof (the book's route, class L).** The partition of the Lean proof (`s149t_map`) is
`P_h = Z(T) \ (T ∪ Q)`, `P_z = Q`, `P_s = S`, `P_c = C`, `P_y = T` (`|T| = 3`), and every other
point central. A point of `Pre^*(T)` (outside `T`, an arrow to every point of `T`) is not in
`Z(T)`, so the central cluster contains `Pre^*(T) \ (S ∪ C ∪ Q)`, `|S ∪ C ∪ Q| ≤ 4L`
(`s149t_facts`). Lemma 163 with `V = T`, `a = 3`, `κ = 1/(32(r+1))` (`s165_plusL_det`) applies;
the second moment of the Lean proof (`s149t_ratio`) is reused unchanged, with the target
`ℱ^{+r}` and the event `E_{r,3}` added.

* `s165_149t_map`: `s149t_map` with the map exposed (a copy of its proof).
* `S165_149_t1`.

**Not formalised.** Nothing more for this case.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045 Modal.PatSM

variable {n : ℕ}

theorem s165_149t_map {η ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149T1Hyp η ℓ inv RF) {k c e m : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hm : k + c + 3 + e ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s149tS k c e)) (hG : s149tGood η ℓ ω x) (hE : s059E15831 3 m x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
      (∀ z, z ∉ ω 2 → (∀ v ∈ ω 2, x (z, v) = true) → z ∉ ω 0 ∪ ω 1 ∪ ω 3 → f z = none) ∧
      (ω 0 ∪ ω 1 ∪ ω 3).card ≤ m := by
  classical
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := s149t_f14 η ℓ
  obtain ⟨b21, b22, b32, b43, b04, b44, b14, b41⟩ := s149t_f16 η ℓ
  have c0 : (ω 0).card = k := s149t_card hω 0
  have c1 : (ω 1).card = c := s149t_card hω 1
  have c2 : (ω 2).card = 3 := s149t_card hω 2
  have c3 : (ω 3).card = e := s149t_card hω 3
  have hdis : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  set S := ω 0 with hS
  set C := ω 1 with hC
  set T := ω 2 with hT
  set Q := ω 3 with hQ
  set Ph := s055Z x T \ (T ∪ Q) with hPh
  have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hPhZ : ∀ u ∈ Ph, ∀ v ∈ T, x (u, v) = false := fun u hu =>
    s055_mem_Z.1 (mem_sdiff.1 hu).1
  -- the clusters by role
  set X : Fin 5 → Finset (Fin n) := ![Ph, Q, S, C, T] with hXdef
  have hX0 : X 0 = Ph := rfl
  have hX1 : X 1 = Q := rfl
  have hX2 : X 2 = S := rfl
  have hX3 : X 3 = C := rfl
  have hX4 : X 4 = T := rfl
  have hSCnZ : ∀ u, u ∈ S ∨ u ∈ C → u ∉ s055Z x T := fun u hu => by
    rw [s055_not_mem_Z]
    rcases hu with h | h
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG h f1; exact ⟨v, hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := s149t_hit_in hω hG h f2; exact ⟨v, hv, hx⟩
  have dPQ : Disjoint Ph Q := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_right _ h2)
  have dPT : Disjoint Ph T := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_left _ h2)
  have dPS : Disjoint Ph S := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inl h2) (mem_sdiff.1 h1).1
  have dPC : Disjoint Ph C := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inr h2) (mem_sdiff.1 h1).1
  have hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dPQ | exact dPQ.symm | exact dPT | exact dPT.symm | exact dPS | exact dPS.symm
      | exact dPC | exact dPC.symm
      | exact hdis _ _ (by decide)
  -- the clusters of the frame
  set X' : Fin 5 → Finset (Fin n) := fun b => X (inv b) with hX'
  have hX'd : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := fun i j h =>
    hXd _ _ fun h' => h (H.inv_inj h')
  have hmem : ∀ u (i : Fin 5), s059toF X' u = some i ↔ u ∈ X' i := fun u i =>
    s059toF_eq_some hX'd u i
  -- every point has a successor in `P_h` and in the rest
  have hTQ : (T ∪ Q).card ≤ m := (card_union_le _ _).trans (by rw [c2, c3]; omega)
  have hall : (S ∪ C ∪ T ∪ Q).card ≤ m := by
    have h1 := card_union_le (S ∪ C ∪ T) Q
    have h2 := card_union_le (S ∪ C) T
    have h3 := card_union_le S C
    omega
  have succPh : ∀ u, s055Sees x u Ph := by
    intro u
    have h1 := (hE T c2 u).1
    by_contra hno
    have hsub : ((s055Z x T).filter fun v => x (u, v) = true) ⊆ T ∪ Q := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvTQ
      exact hno ⟨v, Finset.mem_sdiff.2 ⟨hv.1, hvTQ⟩, hv.2⟩
    have := Finset.card_le_card hsub
    omega
  have hrest : ∀ v, v ∉ s055Z x T → v ∉ S ∪ C ∪ T ∪ Q → ∀ i, v ∉ X i := by
    intro v hvZ hv i hvi
    simp only [mem_union, not_or] at hv
    fin_cases i
    · exact hvZ (mem_sdiff.1 hvi).1
    · exact hv.2 hvi
    · exact hv.1.1.1 hvi
    · exact hv.1.1.2 hvi
    · exact hv.1.2 hvi
  have succA : ∀ u, ∃ v, (∀ i, v ∉ X i) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE T c2 u).2
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x T)ᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C ∪ T ∪ Q := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSCQ
      exact hno v (hrest v hv.1 hvSCQ) hv.2
    have := Finset.card_le_card hsub
    omega
  have hA' : ∀ v, (∀ i, v ∉ X i) → ∀ i, v ∉ X' i := fun v h i => h _
  -- nonempty clusters
  have hC0 : C.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u0, hu0⟩ := hC0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨w, hw, -⟩ := succPh u0; exact ⟨w, hw⟩
    · change Q.Nonempty; rw [← Finset.card_pos]; omega
    · change S.Nonempty; rw [← Finset.card_pos]; omega
    · change C.Nonempty; rw [← Finset.card_pos]; omega
    · change T.Nonempty; rw [← Finset.card_pos]; omega
  -- the forbidden arrows are absent
  have hno : ∀ a b : Fin 5, (a, b) ∈ s149tAbs η ℓ → ∀ u ∈ X a, ∀ v ∈ X b, x (u, v) = false := by
    intro a b hab u hu v hv
    have mA : ∀ {p q : Fin 4}, (p, q) ∈ s149tForb η ℓ → u ∈ ω p → v ∈ ω q → x (u, v) = false :=
      fun hp hu' hv' => hG.1 _ (s149t_mem_A hp hu' hv')
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := s149t_f15 η ℓ
    have hab' := s149t_abs_cases η ℓ a b hab
    rcases hab' with h | h | h | h | h | ⟨hl, h⟩ | ⟨hη, h⟩ | ⟨hη, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hPhZ u hu v hv
    · exact mA g4 hu hv
    · exact mA g1 hu hv
    · exact mA g2 hu hv
    · exact mA g3 hu hv
    · exact mA (g5 hl) hu hv
    · exact mA (g6.1 hη) hu hv
    · exact mA (g6.2 hη) hu hv
  -- the required arrows are present
  have hyes : ∀ u (j : Fin 5), (∀ a : Fin 5, u ∈ X a → (a, j) ∉ s149tAbs η ℓ) →
      s055Sees x u (X j) := by
    intro u j hj
    have nA : ∀ a, (a, j) ∈ s149tAbs η ℓ → u ∉ X a := fun a h hu => hj a hu h
    have out : u ∉ s062U ω → ∀ r ∈ s149tReqOut, r ≠ 4 → s055Sees x u (ω (s149tTg r)) := by
      intro hu r hr h4
      obtain ⟨⟨p, q⟩, hi, hx⟩ := s149t_hit_out (ℓ := ℓ) hG hu hr
      simp only [s149tH, h4, ↓reduceIte, mem_product, mem_singleton] at hi
      obtain ⟨rfl, hq⟩ := hi
      exact ⟨q, hq, hx⟩
    have inn : ∀ {a : Fin 4} {r : Fin 5}, u ∈ ω a → r ∈ s149tReqIn η ℓ a →
        s055Sees x u (ω (s149tTg r)) := fun hu hr => s149t_hit_in hω hG hu hr
    have hUc : u ∉ s062U ω ↔ u ∉ S ∧ u ∉ C ∧ u ∉ T ∧ u ∉ Q := by
      constructor
      · intro h; exact ⟨fun h' => h (sU 0 h'), fun h' => h (sU 1 h'), fun h' => h (sU 2 h'),
          fun h' => h (sU 3 h')⟩
      · rintro ⟨h0, h1, h2, h3⟩; exact s149t_out_of h0 h1 h2 h3
    fin_cases j
    · exact succPh u
    · -- `Q`
      have hS' : u ∉ S := nA 2 b21
      by_cases huC : u ∈ C
      · exact inn huC f3
      by_cases huT : u ∈ T
      · cases η
        · exact absurd huT (nA 4 (b41 rfl))
        · exact inn huT (f10 rfl)
      by_cases huQ : u ∈ Q
      · exact inn huQ f4
      exact out (hUc.2 ⟨hS', huC, huT, huQ⟩) 3 (by decide) (by decide)
    · -- `S`
      have hS' : u ∉ S := nA 2 b22
      have hC' : u ∉ C := nA 3 b32
      by_cases huT : u ∈ T
      · exact inn huT f8
      by_cases huQ : u ∈ Q
      · exact inn huQ f9
      exact out (hUc.2 ⟨hS', hC', huT, huQ⟩) 0 (by decide) (by decide)
    · -- `C`
      have hT' : u ∉ T := nA 4 b43
      by_cases huS : u ∈ S
      · exact inn huS f5
      by_cases huC : u ∈ C
      · exact inn huC f6
      by_cases huQ : u ∈ Q
      · exact inn huQ f7
      exact out (hUc.2 ⟨huS, huC, hT', huQ⟩) 1 (by decide) (by decide)
    · -- `T`
      have hPh' : u ∉ Ph := nA 0 b04
      by_cases huS : u ∈ S
      · exact inn huS f1
      by_cases huC : u ∈ C
      · exact inn huC f2
      by_cases huT : u ∈ T
      · cases ℓ
        · exact absurd huT (nA 4 (b44 rfl))
        · exact inn huT (f11 rfl)
      by_cases huQ : u ∈ Q
      · cases η
        · exact inn huQ (f12 rfl)
        · exact absurd huQ (nA 1 (b14 rfl))
      rw [← s055_not_mem_Z]
      intro hZ
      exact hPh' (mem_sdiff.2 ⟨hZ, by simp only [mem_union, not_or]; exact ⟨huT, huQ⟩⟩)
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (inv a, inv b) ∈ s149tAbs η ℓ :=
    fun a b => by rw [H.arr, not_not]
  obtain ⟨v0, hv0, -⟩ := succA u0
  have hcen : ∀ z, z ∉ T → (∀ v ∈ T, x (z, v) = true) → z ∉ S ∪ C ∪ Q →
      s059toF X' z = none := by
    intro z hzT hzv hzX
    simp only [mem_union, not_or] at hzX
    refine s059toF_none (hA' z fun i hi => ?_)
    obtain ⟨t0, ht0⟩ : T.Nonempty := by rw [← Finset.card_pos]; omega
    fin_cases i
    · have := s055_mem_Z.1 (mem_sdiff.1 hi).1 t0 ht0
      rw [hzv t0 ht0] at this; exact absurd this (by decide)
    · exact hzX.2 hi
    · exact hzX.1.1 hi
    · exact hzX.1.2 hi
    · exact hzT hi
  have hSCQ : (S ∪ C ∪ Q).card ≤ m := by
    refine le_trans (card_le_card ?_) hall
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ h
  refine (fun h => ⟨s059toF X', h.1, h.2, hcen, hSCQ⟩)
    (s165_pm_toF RF x X' hX'd (fun i => hne _) ⟨v0, hA' v0 hv0⟩ ?_ ?_)
  · -- no arrow where the frame has none
    intro u v hno'
    rcases hu : s059toF X' u with _ | a
    · rw [hu] at hno'; exact absurd (H.cen_out _) hno'
    rcases hv : s059toF X' v with _ | b
    · rw [hv] at hno'; exact absurd (H.cen_in _) hno'
    rw [hu, hv, habs] at hno'
    exact hno _ _ hno' u ((hmem u a).1 hu) v ((hmem v b).1 hv)
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none (hA' v hv), hx⟩
    have hj : ∀ a : Fin 5, u ∈ X a → (a, inv j) ∉ s149tAbs η ℓ := by
      intro a hua haj
      obtain ⟨b, hb⟩ : ∃ b, inv b = a := by
        have hsurj := Finite.surjective_of_injective H.inv_inj
        exact hsurj a
      have hub : s059toF X' u = some b := (hmem u b).2 (by simp only [hX', hb]; exact hua)
      rw [hub, ← not_not (a := RF (some b) (some j)), habs, hb] at ht
      exact ht haj
    obtain ⟨w, hw, hx⟩ := hyes u (inv j) hj
    exact ⟨w, (hmem w j).2 hw, hx⟩

/-- **Corollary 165, row 149, the case `t = 1`** (class L): a frame with `S149T1Hyp` and `r`
further complete points is present at `p = 1/2`. -/
theorem S165_149_t1 {η ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149T1Hyp η ℓ inv RF) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  obtain ⟨G, hG1, hpos, hG⟩ := s149t_ratio η ℓ
  refine psm_present_half (Modal.s081Plus RF r)
    (fun n x => s059E15831 3 (s149tk n + s107c n + 3 + s107e n) x ∧ s165EvA r 3 n x)
    hG1 hpos hG ?_ (s165_notEvA_and s149t_notE_tendsto r 3)
  filter_upwards [s149t_facts, s165_L_pow_le 1 4 (s165κA_pos r 3)] with n hf hL x ω hω hGx hE
  obtain ⟨f, hsurj, hpm, hcen, hcard⟩ :=
    s165_149t_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 le_rfl hω hGx hE.1
  have hc : IsCentral RF none := ⟨H.cen_out none, fun u => ⟨H.cen_out u, H.cen_in u⟩⟩
  refine s165_plusL_det hc hE.2 f hsurj hpm (ω 2) (ω 0 ∪ ω 1 ∪ ω 3) ?_ ?_ hcen
  · exact (s149t_card hω 2).le
  · have h1 : ((ω 0 ∪ ω 1 ∪ ω 3).card : ℝ) ≤ s149tk n + s107c n + 3 + s107e n := by
      exact_mod_cast hcard
    have h2 := hf.2.2.2.2.2.2.2.2.1
    push_cast at h2
    simp only [pow_one] at hL
    linarith

end Modal.Random
