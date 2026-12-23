import Maths.Random.S112Frame

/-!
# S112, part 2: the partition (Lemma 38)

`s112_mapsOnto`: for a frame with (T1)–(T5) (`S112Hyp`), a non-empty independent set `S` with a
non-empty class `a = Z(S) \ S`, and a configuration outside the failure event `s112Fail`, the
clusters `S`, `a`, the pools, `P_f`, `P_r` and `A` give a surjective p-morphism onto the frame.
The check is the book's list of set equations `Z(P_u) = ⋃_{w ∈ N_u} P_w`, here in the form of
`s059_mapsOnto` (no arrow from `P_a` to `P_b` for an absent arrow `a ↛ b`; every point of `P_a`
sees `P_b` for a present arrow).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ} {P : S112D m} {RF : Option (Fin m) → Option (Fin m) → Prop}

theorem s112_mapsOnto (H : S112Hyp RF P) {w : ℕ} {x : Fin n × Fin n → Bool}
    {S : Finset (Fin n)} (hS : S.Nonempty) (hind : s055Ind S x)
    (ha : (s055cls x S).Nonempty) (hF : ¬ s112Fail P w S (s055cls x S) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  set a := s055cls x S with hadef
  set z := s055Qa S a x with hzdef
  have hSa : Disjoint S a := Finset.disjoint_left.2 fun u hu h => (s055_mem_cls.1 h).2 hu
  have hz : z ⊆ (S ∪ a)ᶜ := filter_subset _ _
  have mz : ∀ u, u ∈ z ↔ u ∈ (S ∪ a)ᶜ ∧ ∀ v ∈ a, x (u, v) = false := fun u => by
    simp [hzdef, s055Qa]
  -- the events
  simp only [s112Fail, s112F1, s112F2, not_or, not_exists, not_and, not_not] at hF
  obtain ⟨h0, -, -, hf, hs, -, -, hT, hr, hA⟩ := hF
  have hr' : P.r.isSome = true → ∀ u ∉ S, s055Sees x u (s112Pr P w S a z x) := by
    intro h u hu
    rw [s112_Pr_eq h]
    exact hr h u (mem_compl.2 hu)
  have hA' : ∀ u ∉ S, s055Sees x u ((s112R0 m w S a \ z) \ s112Pr P w S a z x) := by
    intro u hu
    have := hA u (mem_compl.2 hu)
    unfold s112Pr
    split_ifs with h
    · simpa [h, s112g2] using this
    · simpa [h] using this
  have hT' : ∀ t ∈ s112T' P, ∀ u, (P.fc t = false → u ∉ a) →
      s055Sees x u (s112pool P w S a z x t) := by
    intro t ht u hu
    have := hT t ht u
    by_cases hc : P.fc t = true
    · simp only [hc, ↓reduceIte, mem_univ] at this ⊢
      exact this trivial
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, mem_compl] at this ⊢
      exact this (hu hc)
  -- the clusters
  set X := s112X P w S a z x with hXdef
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := s112_X_disj (w := w) (x := x) H hSa hz
  set Q : Option (Fin m) → Finset (Fin n) := fun o => Option.elim o (s112A P w S a z x) X
    with hQdef
  have hXs : X P.s = S := s112_X_s
  have hXc : X P.c = a := s112_X_c H
  have hXf : X P.f = s112Pf P w S a z x := s112_X_f H
  have hXr : ∀ i, P.r = some i → X i = s112Pr P w S a z x := fun i hi => s112_X_r H hi
  have hXT : ∀ i ∈ s112T' P, X i = s112pool P w S a z x i := fun i hi => s112_X_T hi
  have hAiff : ∀ v, v ∈ s112A P w S a z x ↔ ∀ i, v ∉ X i := by
    intro v
    rw [s112_mem_A]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ i hi
      rcases s112_cases P i with e | e | e | e | e
      · rw [e, hXs] at hi; exact h1 (mem_union_left _ hi)
      · rw [e, hXc] at hi; exact h1 (mem_union_right _ hi)
      · rw [e, hXf] at hi; exact h2 (s112_mem_Pf.1 hi).1
      · rw [hXr i e] at hi; exact h4 hi
      · rw [hXT i e] at hi; exact h3 (s112_mem_U.2 ⟨i, e, hi⟩)
    · intro h
      have n1 : v ∉ S := fun hv => h P.s (by rw [hXs]; exact hv)
      have n2 : v ∉ a := fun hv => h P.c (by rw [hXc]; exact hv)
      have n3 : v ∉ s112U P w S a z x := fun hv => by
        obtain ⟨t, ht, hv⟩ := s112_mem_U.1 hv
        exact h t (by rw [hXT t ht]; exact hv)
      have n4 : v ∉ s112Pr P w S a z x := fun hv => by
        unfold s112Pr at hv
        split_ifs at hv with hh
        · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hh
          exact h i (by rw [hXr i hi, s112_Pr_eq hh]; exact hv)
        · simp at hv
      refine ⟨by simp [n1, n2], fun hz' => h P.f ?_, n3, n4⟩
      rw [hXf]; exact s112_mem_Pf.2 ⟨hz', n3⟩
  have hf' : ∀ v t, s059toF X v = t ↔ v ∈ Q t := by
    intro v t
    rcases t with _ | i
    · rw [s059toF_eq_none hX]; exact (hAiff v).symm
    · exact s059toF_eq_some hX v i
  -- points
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨c0, hc0⟩ := ha
  have hs0a : s0 ∉ a := fun h => Finset.disjoint_left.1 hSa hs0 h
  have hc0S : c0 ∉ S := fun h => Finset.disjoint_left.1 hSa h hc0
  -- membership of the clusters
  have hQS : ∀ o u, u ∈ Q o → u ∈ S → o = some P.s := by
    intro o u hu huS
    rcases o with _ | i
    · exact absurd hu ((hAiff u).not.2 (by push Not; exact ⟨P.s, by rw [hXs]; exact huS⟩))
    · by_contra hne
      have hne' : i ≠ P.s := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX i P.s hne') hu (by rw [hXs]; exact huS)
  have hQa : ∀ o u, u ∈ Q o → u ∈ a → o = some P.c := by
    intro o u hu hua
    rcases o with _ | i
    · exact absurd hu ((hAiff u).not.2 (by push Not; exact ⟨P.c, by rw [hXc]; exact hua⟩))
    · by_contra hne
      have hne' : i ≠ P.c := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX i P.c hne') hu (by rw [hXc]; exact hua)
  -- the point `s` sees `t ∈ T`, `t ≠ r`
  have hsT : ∀ t, t ≠ P.s → t ≠ P.c → P.r ≠ some t → RF (some P.s) (some t) :=
    fun t h1 h2 h3 => (H.t4 t h1 h2).2 h3
  refine s059_mapsOnto RF x (s059toF X) Q hf' ?_ ?_ ?_
  · -- non-empty
    intro o
    rcases o with _ | i
    · obtain ⟨v, hv, -⟩ := hA' c0 hc0S
      exact ⟨v, s112_R0_sub_A hv⟩
    · change (X i).Nonempty
      rcases s112_cases P i with e | e | e | e | e
      · rw [e, hXs]; exact ⟨s0, hs0⟩
      · rw [e, hXc]; exact ⟨c0, hc0⟩
      · rw [e, hXf]; obtain ⟨v, hv, -⟩ := hf s0 (mem_univ _); exact ⟨v, s112_R0z_sub_Pf hv⟩
      · rw [hXr i e]
        obtain ⟨v, hv, -⟩ := hr' (by rw [e]; rfl) c0 hc0S
        exact ⟨v, hv⟩
      · rw [hXT i e]
        obtain ⟨v, hv, -⟩ := hT' i e s0 (fun _ => hs0a)
        exact ⟨v, hv⟩
  · -- no arrows for the absent arrows
    intro o o' hno u hu v hv
    rcases o' with _ | j
    · exact absurd (H.cen_in o) hno
    rcases o with _ | i
    · exact absurd (H.cen_out _) hno
    change u ∈ X i at hu
    change v ∈ X j at hv
    rcases s112_cases P j with ej | ej | ej | ej | ej
    · -- into `S`
      subst ej
      rw [hXs] at hv
      have hi : i = P.s ∨ i = P.c := by
        by_contra hc; push Not at hc; exact hno (H.t1T i hc.1 hc.2)
      rcases hi with hi | hi
      · subst hi; rw [hXs] at hu; exact hind u hu v hv
      · subst hi; rw [hXc] at hu; exact (s055_mem_Z.1 (s055_mem_cls.1 hu).1) v hv
    · -- into `a`
      subst ej
      rw [hXc] at hv
      have hz' : u ∈ z := by
        rcases s112_cases P i with ei | ei | ei | ei | ei
        · subst ei; exact absurd H.t2s hno
        · subst ei; exact absurd H.t2c hno
        · subst ei; rw [hXf] at hu; exact (s112_mem_Pf.1 hu).1
        · exact absurd (H.t4r i ei).1 hno
        · rw [hXT i ei] at hu
          have htc : P.tc i = false := by
            by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.tc_iff i).1 h)
          exact (s112_pool_z hu).2 htc
      exact ((mz u).1 hz').2 v hv
    · -- into `P_f`: impossible
      subst ej
      exfalso
      rcases s112_cases P i with ei | ei | ei | ei | ei
      · subst ei; exact hno (hsT P.f H.fs H.fcne H.rf)
      · subst ei; exact hno H.t5f
      · subst ei; exact hno (H.t3 _ _ H.fs H.fcne H.fs H.fcne)
      · have h1 : i ≠ P.s := fun e => H.rs (e ▸ ei)
        have h2 : i ≠ P.c := fun e => H.rc (e ▸ ei)
        exact hno (H.t3 _ _ h1 h2 H.fs H.fcne)
      · obtain ⟨h1, h2, -, -⟩ := s112_mem_T'.1 ei
        exact hno (H.t3 _ _ h1 h2 H.fs H.fcne)
    · -- into `P_r`
      rw [hXr j ej] at hv
      have hj1 : j ≠ P.s := fun e => H.rs (e ▸ ej)
      have hj2 : j ≠ P.c := fun e => H.rc (e ▸ ej)
      rcases s112_cases P i with ei | ei | ei | ei | ei
      · subst ei; rw [hXs] at hu; exact s112_Pr_noS hu hv
      · subst ei; exact absurd (H.t4r j ej).2 hno
      · subst ei; exact absurd (H.t3 _ _ H.fs H.fcne hj1 hj2) hno
      · have h1 : i ≠ P.s := fun e => H.rs (e ▸ ei)
        have h2 : i ≠ P.c := fun e => H.rc (e ▸ ei)
        exact absurd (H.t3 _ _ h1 h2 hj1 hj2) hno
      · obtain ⟨h1, h2, -, -⟩ := s112_mem_T'.1 ei
        exact absurd (H.t3 _ _ h1 h2 hj1 hj2) hno
    · -- into a pool
      rw [hXT j ej] at hv
      obtain ⟨hj1, hj2, -, hj4⟩ := s112_mem_T'.1 ej
      rcases s112_cases P i with ei | ei | ei | ei | ei
      · subst ei; exact absurd (hsT j hj1 hj2 hj4) hno
      · subst ei
        rw [hXc] at hu
        have hfc : P.fc j = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.fc_iff j).1 h)
        exact s112_pool_NF hfc hv u hu
      · subst ei; exact absurd (H.t3 _ _ H.fs H.fcne hj1 hj2) hno
      · have h1 : i ≠ P.s := fun e => H.rs (e ▸ ei)
        have h2 : i ≠ P.c := fun e => H.rc (e ▸ ei)
        exact absurd (H.t3 _ _ h1 h2 hj1 hj2) hno
      · obtain ⟨h1, h2, -, -⟩ := s112_mem_T'.1 ei
        exact absurd (H.t3 _ _ h1 h2 hj1 hj2) hno
  · -- the arrows that must be present
    intro o o' hyes u hu
    rcases o' with _ | j
    · -- into `A`
      by_cases huS : u ∈ S
      · obtain ⟨v, hv, hx⟩ := hs u huS
        refine ⟨v, s112_R0_sub_A (mem_sdiff.2 ⟨hv, fun hvP => ?_⟩), hx⟩
        rw [s112_Pr_noS huS hvP] at hx; exact Bool.false_ne_true hx
      · obtain ⟨v, hv, hx⟩ := hA' u huS
        exact ⟨v, s112_R0_sub_A hv, hx⟩
    · change ∃ v ∈ X j, x (u, v) = true
      rcases s112_cases P j with ej | ej | ej | ej | ej
      · -- into `S`
        subst ej
        rw [hXs]
        have huS : u ∉ S := fun h => by
          have := hQS o u hu h; subst this; exact H.t1s hyes
        have hua : u ∉ a := fun h => by
          have := hQa o u hu h; subst this; exact H.t1c hyes
        have : u ∉ s055Z x S := fun h => hua (s055_mem_cls.2 ⟨h, huS⟩)
        exact s055_not_mem_Z.1 this
      · -- into `a`
        subst ej
        rw [hXc]
        by_cases hSa' : u ∈ S ∪ a
        · exact h0 u hSa'
        · have hz' : u ∉ z := by
            intro hzu
            rcases o with _ | i
            · exact ((s112_mem_A.1 hu).2.1) hzu
            · change u ∈ X i at hu
              rcases s112_cases P i with ei | ei | ei | ei | ei
              · subst ei; rw [hXs] at hu; exact hSa' (mem_union_left _ hu)
              · subst ei; rw [hXc] at hu; exact hSa' (mem_union_right _ hu)
              · subst ei; exact H.t5t hyes
              · rw [hXr i ei] at hu; exact (mem_sdiff.1 (s112_Pr_sub hu)).2 hzu
              · rw [hXT i ei] at hu
                have h1 := (s112_pool_z hu).1 hzu
                have h2 := (H.tc_iff i).2 hyes
                rw [h1] at h2; exact Bool.false_ne_true h2
          have := (mz u).not.1 hz'
          push Not at this
          obtain ⟨v, hv, hx⟩ := this (mem_compl.2 hSa')
          exact ⟨v, hv, by simpa using hx⟩
      · -- into `P_f`
        subst ej
        rw [hXf]
        obtain ⟨v, hv, hx⟩ := hf u (mem_univ _)
        exact ⟨v, s112_R0z_sub_Pf hv, hx⟩
      · -- into `P_r`
        rw [hXr j ej]
        have huS : u ∉ S := fun h => by
          have := hQS o u hu h; subst this
          exact ((H.t4 j (fun e => H.rs (e ▸ ej)) (fun e => H.rc (e ▸ ej))).1 hyes) ej
        exact hr' (by rw [ej]; rfl) u huS
      · -- into a pool
        rw [hXT j ej]
        refine hT' j ej u fun hfc hua => ?_
        have := hQa o u hu hua; subst this
        have := (H.fc_iff j).2 hyes
        rw [hfc] at this; exact Bool.false_ne_true this

end Modal.Random
