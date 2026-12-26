import Maths.Statements.S165Gen
import Maths.Statements.S150

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 150 (class L)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies `S150Hyp σ ℓ inv`
((K1)–(K4) of Theorem 150; classes 3657211, 8232443, 3665403, 16113143 up to labelling), then
`ℱ^{+r}` is present.

**Proof (the book's route, class L).** The partition of the Lean proof (`s150_map`) has
`P_y = V` (the anchor, `|V| = 3`), `P_s = S`, `P_c = C`, `P_z ⊆ Z(V)` (`Q`, or `Q^*`), `P_h ⊆ Z(V)`,
and every other point central. A point of `Pre^*(V)` sends an arrow into `V`, so it is not in
`Z(V)`; hence the central cluster contains `Pre^*(V) \ (S ∪ C ∪ Q)`, with
`|S ∪ C ∪ Q| ≤ k + c + 3 + e ≤ 21L` (`s150_facts`; the book: `|X| < 19L`). Lemma 163 with
`a = 3`, `κ = 1/(32(r+1))` (`s165_plusL_det`) applies; the second moment of the Lean proof
(`s150_ratio`) is reused unchanged, with the target `ℱ^{+r}` and the event `E_{r,3}` added.

* `s165_150_map`: `s150_map` with the map exposed (a copy of its proof).
* `S165_150`.

**Not formalised.** The book's bound `|X| < 19L` (only `≤ 21L`, which is enough).

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

theorem s165_150_map {σ ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S150Hyp σ ℓ inv RF) {k c e m : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c) (he : σ = true → 1 ≤ e) (he0 : σ = false → e = 0)
    (hm : k + c + 3 + e ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s150S k c e)) (hG : s150Good σ ℓ ω x) (hE : s150Ev m x) :
    ∃ f : Fin n → Option (Fin 5), Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
      (∀ z, z ∉ ω 2 → (∀ v ∈ ω 2, x (z, v) = true) → z ∉ ω 0 ∪ ω 1 ∪ ω 3 → f z = none) ∧
      (ω 0 ∪ ω 1 ∪ ω 3).card ≤ m := by
  classical
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := s150_f14 σ ℓ
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := s150_f15 ℓ
  obtain ⟨b22, b32, b42, b04, b14, b41, b44, b21⟩ := s150_f16 σ ℓ
  have c0 : (ω 0).card = k := s150_card hω 0
  have c1 : (ω 1).card = c := s150_card hω 1
  have c2 : (ω 2).card = 3 := s150_card hω 2
  have c3 : (ω 3).card = e := s150_card hω 3
  have hdis : ∀ a b : Fin 4, a ≠ b → Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2
  set S := ω 0 with hS
  set C := ω 1 with hC
  set V := ω 2 with hV
  set Q := ω 3 with hQ
  set Z := s055Z x V with hZ
  set T := S ∪ C ∪ V with hT
  set Qs := (Z \ T).filter fun u => ∀ w ∈ V, x (w, u) = false with hQs
  set Pz := if σ then Q else Qs with hPz
  set Ph := Z \ (V ∪ Q ∪ Pz) with hPh
  have sU : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hmA : ∀ {p q : Fin 4}, (p, q) ∈ s150Forb ℓ → ∀ {u v}, u ∈ ω p → v ∈ ω q →
      x (u, v) = false := fun hp _ _ hu hv => hG.1 _ (s150_mem_A hp hu hv)
  have hQe : σ = false → Q = ∅ := fun h => card_eq_zero.1 (by rw [c3, he0 h])
  have hPhZ : ∀ u ∈ Ph, u ∈ Z := fun u hu => (mem_sdiff.1 hu).1
  have hPzZ : ∀ u ∈ Pz, u ∈ Z ∧ ∀ w ∈ V, x (w, u) = false := by
    intro u hu
    cases σ
    · simp only [hPz, Bool.false_eq_true, ↓reduceIte, hQs, mem_filter, mem_sdiff] at hu
      exact ⟨hu.1.1, hu.2⟩
    · simp only [hPz, ↓reduceIte] at hu
      exact ⟨s055_mem_Z.2 fun w hw => hmA g5 hu hw, fun w hw => hmA g6 hw hu⟩
  have hSCnZ : ∀ u, u ∈ S ∨ u ∈ C → u ∉ Z := fun u hu => by
    rw [s055_not_mem_Z]
    rcases hu with h | h
    · obtain ⟨v, hv, hx⟩ := s150_hit_in hω hG h f1; exact ⟨v, hv, hx⟩
    · obtain ⟨v, hv, hx⟩ := s150_hit_in hω hG h f2; exact ⟨v, hv, hx⟩
  have hPzT : ∀ u ∈ Pz, u ∉ S ∧ u ∉ C ∧ u ∉ V := by
    intro u hu
    cases σ
    · simp only [hPz, Bool.false_eq_true, ↓reduceIte, hQs, mem_filter, mem_sdiff, hT,
        mem_union, not_or] at hu
      exact ⟨hu.1.2.1.1, hu.1.2.1.2, hu.1.2.2⟩
    · simp only [hPz, ↓reduceIte] at hu
      exact ⟨s150_disj hω (by decide) hu, s150_disj hω (by decide) hu,
        s150_disj hω (by decide) hu⟩
  -- the clusters by role
  set X : Fin 5 → Finset (Fin n) := ![Ph, Pz, S, C, V] with hXdef
  have dPhPz : Disjoint Ph Pz := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_right _ h2)
  have dPhV : Disjoint Ph V := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_left _ (mem_union_left _ h2))
  have dPhS : Disjoint Ph S := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inl h2) (hPhZ u h1)
  have dPhC : Disjoint Ph C := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inr h2) (hPhZ u h1)
  have dPzS : Disjoint Pz S := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).1 h2
  have dPzC : Disjoint Pz C := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).2.1 h2
  have dPzV : Disjoint Pz V := Finset.disjoint_left.2 fun u h1 h2 => (hPzT u h1).2.2 h2
  have hXd : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dPhPz | exact dPhPz.symm | exact dPhV | exact dPhV.symm | exact dPhS
      | exact dPhS.symm | exact dPhC | exact dPhC.symm | exact dPzS | exact dPzS.symm
      | exact dPzC | exact dPzC.symm | exact dPzV | exact dPzV.symm
      | exact hdis _ _ (by decide)
  set X' : Fin 5 → Finset (Fin n) := fun b => X (inv b) with hX'
  have hX'd : ∀ i j, i ≠ j → Disjoint (X' i) (X' j) := fun i j h =>
    hXd _ _ fun h' => h (H.inv_inj h')
  have hmem : ∀ u (i : Fin 5), s059toF X' u = some i ↔ u ∈ X' i := fun u i =>
    s059toF_eq_some hX'd u i
  -- sizes
  have hall : (S ∪ C ∪ V ∪ Q).card ≤ m := by
    have h1 := card_union_le (S ∪ C ∪ V) Q
    have h2 := card_union_le (S ∪ C) V
    have h3 := card_union_le S C
    omega
  have hVQ : (V ∪ Q).card ≤ m := (card_union_le _ _).trans (by omega)
  have hTm : T.card ≤ m := by
    rw [hT]
    have h2 := card_union_le (S ∪ C) V
    have h3 := card_union_le S C
    omega
  -- every point has a successor in `P_h`
  have succPh : ∀ u, s055Sees x u Ph := by
    intro u
    have h1 := (hE V c2 u).1
    rw [← hZ] at h1
    by_contra hno
    have hsub : (Z.filter fun v => (∃ w ∈ V, x (w, v) = true) ∧ x (u, v) = true) ⊆ V ∪ Q := by
      intro v hv
      obtain ⟨hvZ, ⟨w, hw, hwv⟩, hx⟩ := mem_filter.1 hv
      by_contra hvVQ
      have hvPz : v ∉ Pz := fun h => by
        rw [(hPzZ v h).2 w hw] at hwv; exact Bool.false_ne_true hwv
      exact hno ⟨v, mem_sdiff.2 ⟨hvZ, by
        simp only [mem_union, not_or] at hvVQ ⊢; exact ⟨hvVQ, hvPz⟩⟩, hx⟩
    have := card_le_card hsub
    omega
  -- the rest
  have hrest : ∀ v, v ∉ Z → v ∉ S ∪ C ∪ V ∪ Q → ∀ i, v ∉ X i := by
    intro v hvZ hv i hvi
    simp only [mem_union, not_or] at hv
    fin_cases i
    · exact hvZ (hPhZ v hvi)
    · exact hvZ (hPzZ v hvi).1
    · exact hv.1.1.1 hvi
    · exact hv.1.1.2 hvi
    · exact hv.1.2 hvi
  have succA : ∀ u, ∃ v, (∀ i, v ∉ X i) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE V c2 u).2.1
    rw [← hZ] at h2
    by_contra hno
    push Not at hno
    have hsub : (Zᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C ∪ V ∪ Q := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSCQ
      exact hno v (hrest v hv.1 hvSCQ) hv.2
    have := card_le_card hsub
    omega
  have hA' : ∀ v, (∀ i, v ∉ X i) → ∀ i, v ∉ X' i := fun v h i => h _
  -- a successor in `P_z` (for `¬σ`, from outside `V`)
  have succQs : ∀ u, u ∉ V → s055Sees x u Qs := by
    intro u hu
    have h3 := (hE V c2 u).2.2 hu
    rw [← hZ] at h3
    by_contra hno
    have hsub : (Z.filter fun v => (∀ w ∈ V, x (w, v) = false) ∧ x (u, v) = true) ⊆ T := by
      intro v hv
      obtain ⟨hvZ, hV', hx⟩ := mem_filter.1 hv
      by_contra hvT
      exact hno ⟨v, mem_filter.2 ⟨mem_sdiff.2 ⟨hvZ, hvT⟩, hV'⟩, hx⟩
    have := card_le_card hsub
    omega
  -- nonempty clusters
  have hS0 : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨s0, hs0⟩ := hS0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨w, hw, -⟩ := succPh s0; exact ⟨w, hw⟩
    · show Pz.Nonempty
      cases σ
      · obtain ⟨w, hw, -⟩ := succQs s0 (s150_disj hω (by decide) hs0)
        exact ⟨w, by simpa [hPz] using hw⟩
      · simp only [hPz, ↓reduceIte]; rw [← Finset.card_pos]; have := he rfl; omega
    · exact ⟨s0, hs0⟩
    · change C.Nonempty; rw [← Finset.card_pos]; omega
    · change V.Nonempty; rw [← Finset.card_pos]; omega
  -- the forbidden arrows are absent
  have hno : ∀ a b : Fin 5, (a, b) ∈ s150Abs σ ℓ → ∀ u ∈ X a, ∀ v ∈ X b, x (u, v) = false := by
    intro a b hab u hu v hv
    have hab' := s150_abs_cases σ ℓ a b hab
    rcases hab' with h | h | h | h | h | h | ⟨hl, h⟩ | ⟨hσ, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact hmA g1 hu hv
    · exact hmA g2 hu hv
    · exact hmA g3 hu hv
    · exact s055_mem_Z.1 (hPhZ u hu) v hv
    · exact s055_mem_Z.1 (hPzZ u hu).1 v hv
    · exact (hPzZ v hv).2 u hu
    · exact hmA (g7 hl) hu hv
    · subst hσ
      have hv' : v ∈ Q := by simpa [hXdef, hPz] using hv
      exact hmA g4 hu hv'
  -- the required arrows are present
  have hyes : ∀ u (j : Fin 5), (∀ a : Fin 5, u ∈ X a → (a, j) ∉ s150Abs σ ℓ) →
      s055Sees x u (X j) := by
    intro u j hj
    have nA : ∀ a, (a, j) ∈ s150Abs σ ℓ → u ∉ X a := fun a h hu => hj a hu h
    have out : u ∉ s062U ω → ∀ r ∈ s150ReqOut σ, r ≠ 4 → s055Sees x u (ω (s150Tg r)) := by
      intro hu r hr h4
      obtain ⟨⟨p, q⟩, hi, hx⟩ := s150_hit_out (ℓ := ℓ) hG hu hr
      simp only [s150H, h4, ↓reduceIte, mem_product, mem_singleton] at hi
      obtain ⟨rfl, hq⟩ := hi
      exact ⟨q, hq, hx⟩
    have inn : ∀ {a : Fin 4} {r : Fin 5}, u ∈ ω a → r ∈ s150ReqIn σ ℓ a →
        s055Sees x u (ω (s150Tg r)) := fun hu hr => s150_hit_in hω hG hu hr
    have hUc : u ∉ s062U ω ↔ u ∉ S ∧ u ∉ C ∧ u ∉ V ∧ u ∉ Q := by
      constructor
      · intro h; exact ⟨fun h' => h (sU 0 h'), fun h' => h (sU 1 h'), fun h' => h (sU 2 h'),
          fun h' => h (sU 3 h')⟩
      · rintro ⟨h0, h1, h2, h3⟩; exact s150_out_of h0 h1 h2 h3
    fin_cases j
    · exact succPh u
    · -- `P_z`
      have hV' : u ∉ V := nA 4 b41
      cases σ
      · simpa [hXdef, hPz] using succQs u hV'
      · have hS' : u ∉ S := nA 2 (b21 rfl)
        show s055Sees x u Pz
        simp only [hPz, ↓reduceIte]
        obtain ⟨h3C, h3Q, h3O⟩ := f11 rfl
        by_cases huC : u ∈ C
        · exact inn huC h3C
        by_cases huQ : u ∈ Q
        · exact inn huQ h3Q
        exact out (hUc.2 ⟨hS', huC, hV', huQ⟩) 3 h3O (by decide)
    · -- `S`
      have hS' : u ∉ S := nA 2 b22
      have hC' : u ∉ C := nA 3 b32
      have hV' : u ∉ V := nA 4 b42
      by_cases huQ : u ∈ Q
      · exact inn huQ f7
      exact out (hUc.2 ⟨hS', hC', hV', huQ⟩) 0 f8 (by decide)
    · -- `C`
      by_cases huS : u ∈ S
      · exact inn huS f3
      by_cases huC : u ∈ C
      · exact inn huC f4
      by_cases huV : u ∈ V
      · exact inn huV f5
      by_cases huQ : u ∈ Q
      · exact inn huQ f6
      exact out (hUc.2 ⟨huS, huC, huV, huQ⟩) 1 f9 (by decide)
    · -- `V`
      have hPh' : u ∉ Ph := nA 0 b04
      have hPz' : u ∉ Pz := nA 1 b14
      by_cases huS : u ∈ S
      · exact inn huS f1
      by_cases huC : u ∈ C
      · exact inn huC f2
      by_cases huV : u ∈ V
      · cases ℓ
        · exact absurd huV (nA 4 (b44 rfl))
        · exact inn huV (f10 rfl)
      have huQ : u ∉ Q := by
        cases σ
        · rw [hQe rfl]; exact Finset.notMem_empty u
        · intro h; exact hPz' (by simpa [hPz] using h)
      rw [← s055_not_mem_Z]
      intro hZu
      by_cases hP : u ∈ Pz
      · exact hPz' hP
      · exact hPh' (mem_sdiff.2 ⟨hZu, by simp only [mem_union, not_or]; exact ⟨⟨huV, huQ⟩, hP⟩⟩)
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (inv a, inv b) ∈ s150Abs σ ℓ :=
    fun a b => by rw [H.arr, not_not]
  obtain ⟨v0, hv0, -⟩ := succA s0
  have hcen : ∀ z, z ∉ V → (∀ v ∈ V, x (z, v) = true) → z ∉ S ∪ C ∪ Q →
      s059toF X' z = none := by
    intro z hzV hzv hzX
    simp only [mem_union, not_or] at hzX
    have hzZ : z ∉ Z := by
      obtain ⟨t0, ht0⟩ : V.Nonempty := by rw [← Finset.card_pos]; omega
      intro hz
      have := s055_mem_Z.1 hz t0 ht0
      rw [hzv t0 ht0] at this; exact absurd this (by decide)
    refine s059toF_none (hA' z fun i hi => ?_)
    fin_cases i
    · exact hzZ (hPhZ z hi)
    · exact hzZ (hPzZ z hi).1
    · exact hzX.1.1 hi
    · exact hzX.1.2 hi
    · exact hzV hi
  have hSCQ : (S ∪ C ∪ Q).card ≤ m := by
    refine le_trans (card_le_card ?_) hall
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ h
  refine (fun h => ⟨s059toF X', h.1, h.2, hcen, hSCQ⟩)
    (s165_pm_toF RF x X' hX'd (fun i => hne _) ⟨v0, hA' v0 hv0⟩ ?_ ?_)
  · intro u v hno'
    rcases hu : s059toF X' u with _ | a
    · rw [hu] at hno'; exact absurd (H.cen_out _) hno'
    rcases hv : s059toF X' v with _ | b
    · rw [hv] at hno'; exact absurd (H.cen_in _) hno'
    rw [hu, hv, habs] at hno'
    exact hno _ _ hno' u ((hmem u a).1 hu) v ((hmem v b).1 hv)
  · intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none (hA' v hv), hx⟩
    have hj : ∀ a : Fin 5, u ∈ X a → (a, inv j) ∉ s150Abs σ ℓ := by
      intro a hua haj
      obtain ⟨b, hb⟩ : ∃ b, inv b = a := Finite.surjective_of_injective H.inv_inj a
      have hub : s059toF X' u = some b := (hmem u b).2 (by simp only [hX', hb]; exact hua)
      rw [hub, ← not_not (a := RF (some b) (some j)), habs, hb] at ht
      exact ht haj
    obtain ⟨w, hw, hx⟩ := hyes u (inv j) hj
    exact ⟨w, (hmem w j).2 hw, hx⟩

open Filter Topology in
/-- **Corollary 165, row 150** (class L): a frame with `S150Hyp` ((K1)–(K4) of Theorem 150) and
`r` further complete points is present at `p = 1/2`. -/
theorem S165_150 {σ ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S150Hyp σ ℓ inv RF) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  obtain ⟨G, hG1, hpos, hG⟩ := s150_ratio σ ℓ
  refine psm_present_half (Modal.s081Plus RF r)
    (fun n x => s150Ev (s150k n + s150c n + 3 + s150e σ n) x ∧ s165EvA r 3 n x)
    hG1 hpos hG ?_ (s165_notEvA_and (s150_notEv_tendsto σ) r 3)
  filter_upwards [s150_facts σ, s165_L_pow_le 1 21 (s165κA_pos r 3)] with n hf hL x ω hω hGx hE
  obtain ⟨f, hsurj, hpm, hcen, hcard⟩ :=
    s165_150_map H hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 le_rfl hω hGx hE.1
  have hc : IsCentral RF none := ⟨H.cen_out none, fun u => ⟨H.cen_out u, H.cen_in u⟩⟩
  refine s165_plusL_det hc hE.2 f hsurj hpm (ω 2) (ω 0 ∪ ω 1 ∪ ω 3) ?_ ?_ hcen
  · exact (s150_card hω 2).le
  · have h1 : ((ω 0 ∪ ω 1 ∪ ω 3).card : ℝ) ≤ s150k n + s150c n + 3 + s150e σ n := by
      exact_mod_cast hcard
    have h2 := hf.2.2.2.2.2.2.2.2.2.1
    push_cast at h2
    simp only [pow_one] at hL
    linarith

end Modal.Random
