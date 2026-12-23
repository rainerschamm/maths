import Maths.Random.S114Frame

/-!
# S114, part 2: the partition (Lemma 38)

`s114_mapsOnto`: for a frame with (P1)–(P4) (`S114Hyp`), a non-empty independent set `S` with a
non-empty class `C = Z(S) \ S`, a configuration outside the failure event of Theorem 112
(`s112Fail` for `P.toP`), a good set for Lemma 113 (`s114Good`), and every point that must see
`P_a` seeing it, the clusters `S`, `C`, `P_f`, `P_a`, `P_b`, the other pools and `A` give a
surjective p-morphism onto the frame. The check is the book's list of set equations, in the form
of `s059_mapsOnto`.
-/

namespace Modal.Random

open Finset

variable {m n : ℕ} {P : S114D m} {RF : Option (Fin m) → Option (Fin m) → Prop}

lemma s114_cases (P : S114D m) (i : Fin m) :
    i = P.s ∨ i = P.c ∨ i = P.f ∨ i ∈ s112T' P.toP := by
  by_cases h1 : i = P.s; · exact Or.inl h1
  by_cases h2 : i = P.c; · exact Or.inr (Or.inl h2)
  by_cases h3 : i = P.f; · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr (s114_mem_T'.2 ⟨h1, h2, h3⟩)))

theorem s114_mapsOnto (H : S114Hyp RF P) {w ρ τ : ℕ} {x : Fin n × Fin n → Bool}
    {S : Finset (Fin n)} (hS : S.Nonempty) (hind : s055Ind S x)
    (ha : (s055cls x S).Nonempty) (h112 : ¬ s112Fail P.toP w S (s055cls x S) x)
    (h113 : ∃ R, s114Good (s114M P (s055cls x S) (s114pool P w S (s055cls x S) x P.a))
      (s114pool P w S (s055cls x S) x P.a) (s114pool P w S (s055cls x S) x P.b) ρ τ x R)
    (hτ : 1 ≤ τ)
    (hPa : ∀ u, (P.fc P.a = false → u ∉ s055cls x S) →
      s055Sees x u (s114Pa P w S (s055cls x S) ρ τ x)) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  set C := s055cls x S with hCdef
  set z := s055Qa S C x with hzdef
  set Q := s114pool P w S C x P.a with hQdef
  set D := s114pool P w S C x P.b with hDdef
  set Pa := s114Pa P w S C ρ τ x with hPadef
  set Pb := s114Pb P w S C ρ τ x with hPbdef
  have hSC : Disjoint S C := Finset.disjoint_left.2 fun u hu h => (s055_mem_cls.1 h).2 hu
  have hz : z ⊆ (S ∪ C)ᶜ := filter_subset _ _
  have mz : ∀ u, u ∈ z ↔ u ∈ (S ∪ C)ᶜ ∧ ∀ v ∈ C, x (u, v) = false := fun u => by
    simp [hzdef, s055Qa]
  -- the good set
  have hgood : s114Good (s114M P C Q) Q D ρ τ x Pb := s114_sel_spec h113
  have hPaeq : Pa = Q.filter fun u => ∀ v ∈ Pb, x (u, v) = false := rfl
  have hPacard : Pa.card = τ := by rw [hPaeq]; exact hgood.2.2.2
  -- the events of Theorem 112
  simp only [s112Fail, s112F1, s112F2, not_or, not_exists, not_and, not_not] at h112
  obtain ⟨h0, -, -, hf, hs, -, -, hT, -, hA⟩ := h112
  have hA' : ∀ u ∉ S, s055Sees x u (s112R0 m w S C \ z) := by
    intro u hu
    have := hA u (mem_compl.2 hu)
    simpa [S114D.toP] using this
  have hT' : ∀ t ∈ s112T' P.toP, ∀ u, (P.fc t = false → u ∉ C) →
      s055Sees x u (s114pool P w S C x t) := by
    intro t ht u hu
    have := hT t ht u
    by_cases hc : P.fc t = true
    · simp only [S114D.toP, hc, ↓reduceIte, mem_univ] at this
      exact this trivial
    · simp only [Bool.not_eq_true] at hc
      simp only [S114D.toP, hc, Bool.false_eq_true, ↓reduceIte, mem_compl] at this
      exact this (hu hc)
  -- the clusters
  set Y := s114Y P w S C ρ τ x with hYdef
  set U := s114U P w S C ρ τ x with hUdef
  set Pf := s114Pf P w S C ρ τ x with hPfdef
  set A := s114A P w S C ρ τ x with hAdef
  set X := s114X P w S C ρ τ x with hXdef
  have hYsub : ∀ t, Y t ⊆ s114pool P w S C x t := fun t => s114_Y_sub t
  have hYR : ∀ t, Y t ⊆ s112R w S C t := fun t => s114_Y_sub_R t
  have hYc : ∀ t, Y t ⊆ (S ∪ C)ᶜ := fun t => (hYR t).trans (s112_R_sub t)
  have hYW : ∀ t, Y t ⊆ s112W w t := fun t => (hYR t).trans (s114_R_sub_W t)
  have hYa : Y P.a = Pa := by simp [hYdef, s114Y, hPadef]
  have hYb : Y P.b = Pb := by simp [hYdef, s114Y, hPbdef, H.ab.symm]
  have hYo : ∀ t, t ≠ P.a → t ≠ P.b → Y t = s114pool P w S C x t := fun t h1 h2 => by
    simp [hYdef, s114Y, h1, h2]
  have mU : ∀ u, u ∈ U ↔ ∃ t ∈ s112T' P.toP, u ∈ Y t := fun u => by simp [hUdef, s114U, hYdef]
  have hUBig : ∀ u ∈ U, u ∉ s112Big m w := fun u hu => by
    obtain ⟨t, -, ht⟩ := (mU u).1 hu
    exact Finset.disjoint_left.1 (s112_W_Big_disj t) (hYW t ht)
  have mPf : ∀ u, u ∈ Pf ↔ u ∈ z ∧ u ∉ U := fun u => by simp [hPfdef, s114Pf, hzdef, hUdef]
  have mA : ∀ u, u ∈ A ↔ u ∉ S ∪ C ∧ u ∉ z ∧ u ∉ U := fun u => by
    simp only [hAdef, s114A, mem_sdiff, mem_compl, hzdef, hUdef]; tauto
  have hR0A : s112R0 m w S C \ z ⊆ A := by
    intro u hu
    obtain ⟨hR, hzu⟩ := mem_sdiff.1 hu
    exact (mA u).2 ⟨mem_compl.1 (s112_R0_sub hR), hzu, fun hU => hUBig u hU (mem_sdiff.1 hR).1⟩
  have hR0Pf : s112R0 m w S C ∩ z ⊆ Pf := by
    intro u hu
    obtain ⟨hR, hzu⟩ := mem_inter.1 hu
    exact (mPf u).2 ⟨hzu, fun hU => hUBig u hU (mem_sdiff.1 hR).1⟩
  have hXs : X P.s = S := by simp [hXdef, s114X]
  have hXc : X P.c = C := by simp [hXdef, s114X, H.sc.symm]
  have hXf : X P.f = Pf := by simp [hXdef, s114X, H.fs, H.fcne, hPfdef]
  have hXT : ∀ i ∈ s112T' P.toP, X i = Y i := fun i hi => by
    obtain ⟨h1, h2, h3⟩ := s114_mem_T'.1 hi
    simp [hXdef, s114X, h1, h2, h3, hYdef]
  have haT : P.a ∈ s112T' P.toP := s114_mem_T'.2 ⟨H.as, H.ac, H.af⟩
  have hbT : P.b ∈ s112T' P.toP := s114_mem_T'.2 ⟨H.bs, H.bc, H.bf⟩
  -- disjointness
  have dS : ∀ B : Finset (Fin n), B ⊆ (S ∪ C)ᶜ → Disjoint S B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => mem_compl.1 (hB hB') (mem_union_left _ hu)
  have dC : ∀ B : Finset (Fin n), B ⊆ (S ∪ C)ᶜ → Disjoint C B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => mem_compl.1 (hB hB') (mem_union_right _ hu)
  have hPfc : Pf ⊆ (S ∪ C)ᶜ := fun u hu => hz ((mPf u).1 hu).1
  have dfY : ∀ t ∈ s112T' P.toP, Disjoint Pf (Y t) := fun t ht =>
    Finset.disjoint_left.2 fun u hu hY => ((mPf u).1 hu).2 ((mU u).2 ⟨t, ht, hY⟩)
  have dYY : ∀ t t', t ≠ t' → Disjoint (Y t) (Y t') := fun t t' h =>
    (s112_W_disj h).mono (hYW t) (hYW t')
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have key : ∀ i j, i ≠ j → Disjoint (X i) (X j) ∨ Disjoint (X j) (X i) := by
      intro i j hij
      rcases s114_cases P i with hi | hi | hi | hi <;>
      rcases s114_cases P j with hj | hj | hj | hj
      all_goals try (exact absurd (hi.trans hj.symm) hij)
      · subst hi hj; left; rw [hXs, hXc]; exact hSC
      · subst hi hj; left; rw [hXs, hXf]; exact dS _ hPfc
      · subst hi; left; rw [hXs, hXT j hj]; exact dS _ (hYc j)
      · subst hi hj; right; rw [hXs, hXc]; exact hSC
      · subst hi hj; left; rw [hXc, hXf]; exact dC _ hPfc
      · subst hi; left; rw [hXc, hXT j hj]; exact dC _ (hYc j)
      · subst hi hj; right; rw [hXs, hXf]; exact dS _ hPfc
      · subst hi hj; right; rw [hXc, hXf]; exact dC _ hPfc
      · subst hi; left; rw [hXf, hXT j hj]; exact dfY _ hj
      · subst hj; right; rw [hXs, hXT i hi]; exact dS _ (hYc i)
      · subst hj; right; rw [hXc, hXT i hi]; exact dC _ (hYc i)
      · subst hj; right; rw [hXf, hXT i hi]; exact dfY _ hi
      · left; rw [hXT i hi, hXT j hj]; exact dYY _ _ hij
    intro i j hij
    rcases key i j hij with h | h
    · exact h
    · exact h.symm
  set Qc : Option (Fin m) → Finset (Fin n) := fun o => Option.elim o A X with hQcdef
  have hAiff : ∀ v, v ∈ A ↔ ∀ i, v ∉ X i := by
    intro v
    rw [mA]
    constructor
    · rintro ⟨h1, h2, h3⟩ i hi
      rcases s114_cases P i with e | e | e | e
      · rw [e, hXs] at hi; exact h1 (mem_union_left _ hi)
      · rw [e, hXc] at hi; exact h1 (mem_union_right _ hi)
      · rw [e, hXf] at hi; exact h2 ((mPf v).1 hi).1
      · rw [hXT i e] at hi; exact h3 ((mU v).2 ⟨i, e, hi⟩)
    · intro h
      have n1 : v ∉ S := fun hv => h P.s (by rw [hXs]; exact hv)
      have n2 : v ∉ C := fun hv => h P.c (by rw [hXc]; exact hv)
      have n3 : v ∉ U := fun hv => by
        obtain ⟨t, ht, hv⟩ := (mU v).1 hv
        exact h t (by rw [hXT t ht]; exact hv)
      refine ⟨by simp [n1, n2], fun hz' => h P.f ?_, n3⟩
      rw [hXf]; exact (mPf v).2 ⟨hz', n3⟩
  have hf' : ∀ v t, s059toF X v = t ↔ v ∈ Qc t := by
    intro v t
    rcases t with _ | i
    · rw [s059toF_eq_none hX]; exact (hAiff v).symm
    · exact s059toF_eq_some hX v i
  -- a point in two clusters
  have hQX : ∀ o u i, u ∈ Qc o → u ∈ X i → o = some i := by
    intro o u i hu hi
    rcases o with _ | j
    · exact absurd hi ((hAiff u).1 hu i)
    · by_contra hne
      have hne' : j ≠ i := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX j i hne') hu hi
  -- points
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨c0, hc0⟩ := ha
  have hs0C : s0 ∉ C := fun h => Finset.disjoint_left.1 hSC hs0 h
  have hc0S : c0 ∉ S := fun h => Finset.disjoint_left.1 hSC h hc0
  have hQc : Q ⊆ (S ∪ C)ᶜ := (s114_pool_sub_R P.a).trans (s112_R_sub P.a)
  have hs0M : s0 ∈ s114M P C Q := by
    have hs0Q : s0 ∉ Q := fun h => mem_compl.1 (hQc h) (mem_union_left _ hs0)
    unfold s114M; split_ifs
    · exact mem_compl.2 hs0Q
    · simp [hs0Q, hs0C]
  -- the point `s` sees every further point; the arrows among `T`
  have hTT : ∀ i j, i ∈ s112T' P.toP → j ∈ s112T' P.toP → ¬ (i = P.a ∧ j = P.b) →
      RF (some i) (some j) := fun i j hi hj h =>
    (H.t3 i j (s114_mem_T'.1 hi).1 (s114_mem_T'.1 hi).2.1 (s114_mem_T'.1 hj).1
      (s114_mem_T'.1 hj).2.1).2 h
  have hfT : P.f ∉ s112T' P.toP := fun h => (s114_mem_T'.1 h).2.2 rfl
  refine s059_mapsOnto RF x (s059toF X) Qc hf' ?_ ?_ ?_
  · -- non-empty
    intro o
    rcases o with _ | i
    · obtain ⟨v, hv, -⟩ := hA' c0 hc0S
      exact ⟨v, hR0A hv⟩
    · change (X i).Nonempty
      rcases s114_cases P i with e | e | e | e
      · rw [e, hXs]; exact ⟨s0, hs0⟩
      · rw [e, hXc]; exact ⟨c0, hc0⟩
      · rw [e, hXf]; obtain ⟨v, hv, -⟩ := hf s0 (mem_univ _); exact ⟨v, hR0Pf hv⟩
      · rw [hXT i e]
        by_cases hia : i = P.a
        · rw [hia, hYa, ← card_pos, hPacard]; exact hτ
        by_cases hib : i = P.b
        · rw [hib, hYb]
          obtain ⟨v, hv, -⟩ := hgood.2.2.1 s0 hs0M
          exact ⟨v, hv⟩
        · rw [hYo i hia hib]
          obtain ⟨v, hv, -⟩ := hT' i e s0 (fun _ => hs0C)
          exact ⟨v, hv⟩
  · -- no arrows for the absent arrows
    intro o o' hno u hu v hv
    rcases o' with _ | j
    · exact absurd (H.cen_in o) hno
    rcases o with _ | i
    · exact absurd (H.cen_out _) hno
    change u ∈ X i at hu
    change v ∈ X j at hv
    rcases s114_cases P j with ej | ej | ej | ej
    · -- into `S`
      subst ej
      rw [hXs] at hv
      have hi : i = P.s ∨ i = P.c := by
        by_contra hc; push Not at hc; exact hno (H.t1T i hc.1 hc.2)
      rcases hi with hi | hi
      · subst hi; rw [hXs] at hu; exact hind u hu v hv
      · subst hi; rw [hXc] at hu; exact (s055_mem_Z.1 (s055_mem_cls.1 hu).1) v hv
    · -- into `C`
      subst ej
      rw [hXc] at hv
      have hz' : u ∈ z := by
        rcases s114_cases P i with ei | ei | ei | ei
        · subst ei; exact absurd H.t2s hno
        · subst ei; exact absurd H.t2c hno
        · subst ei; rw [hXf] at hu; exact ((mPf u).1 hu).1
        · rw [hXT i ei] at hu
          have htc : P.tc i = false := by
            by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.tc_iff i).1 h)
          exact (s112_pool_z (hYsub i hu)).2 htc
      exact ((mz u).1 hz').2 v hv
    · -- into `P_f`: impossible
      subst ej
      exfalso
      rcases s114_cases P i with ei | ei | ei | ei
      · subst ei; exact hno (H.t2T P.f H.fs H.fcne)
      · subst ei; exact hno H.t5f
      · subst ei
        exact hno ((H.t3 _ _ H.fs H.fcne H.fs H.fcne).2 fun h => H.af h.1.symm)
      · obtain ⟨h1, h2, -⟩ := s114_mem_T'.1 ei
        exact hno ((H.t3 _ _ h1 h2 H.fs H.fcne).2 fun h => H.bf h.2.symm)
    · -- into a further point
      rw [hXT j ej] at hv
      obtain ⟨hj1, hj2, hj3⟩ := s114_mem_T'.1 ej
      rcases s114_cases P i with ei | ei | ei | ei
      · subst ei; exact absurd (H.t2T j hj1 hj2) hno
      · subst ei
        rw [hXc] at hu
        have hfc : P.fc j = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.fc_iff j).1 h)
        exact s112_pool_NF (P := P.toP) hfc (hYsub j hv) u hu
      · subst ei
        exact absurd ((H.t3 _ _ H.fs H.fcne hj1 hj2).2 fun h => H.af h.1.symm) hno
      · rw [hXT i ei] at hu
        have hab : i = P.a ∧ j = P.b := by
          by_contra h; exact hno (hTT i j ei ej h)
        obtain ⟨rfl, rfl⟩ := hab
        rw [hYa] at hu
        rw [hYb] at hv
        exact (mem_filter.1 hu).2 v hv
  · -- the arrows that must be present
    intro o o' hyes u hu
    rcases o' with _ | j
    · -- into `A`
      by_cases huS : u ∈ S
      · obtain ⟨v, hv, hx⟩ := hs u huS
        exact ⟨v, hR0A hv, hx⟩
      · obtain ⟨v, hv, hx⟩ := hA' u huS
        exact ⟨v, hR0A hv, hx⟩
    · change ∃ v ∈ X j, x (u, v) = true
      rcases s114_cases P j with ej | ej | ej | ej
      · -- into `S`
        subst ej
        rw [hXs]
        have huS : u ∉ S := fun h => by
          have := hQX o u P.s hu (by rw [hXs]; exact h); subst this; exact H.t1s hyes
        have huC : u ∉ C := fun h => by
          have := hQX o u P.c hu (by rw [hXc]; exact h); subst this; exact H.t1c hyes
        have : u ∉ s055Z x S := fun h => huC (s055_mem_cls.2 ⟨h, huS⟩)
        exact s055_not_mem_Z.1 this
      · -- into `C`
        subst ej
        rw [hXc]
        by_cases hSC' : u ∈ S ∪ C
        · exact h0 u hSC'
        · have hz' : u ∉ z := by
            intro hzu
            rcases o with _ | i
            · exact ((mA u).1 hu).2.1 hzu
            · change u ∈ X i at hu
              rcases s114_cases P i with ei | ei | ei | ei
              · subst ei; rw [hXs] at hu; exact hSC' (mem_union_left _ hu)
              · subst ei; rw [hXc] at hu; exact hSC' (mem_union_right _ hu)
              · subst ei; exact H.t5t hyes
              · rw [hXT i ei] at hu
                have h1 := (s112_pool_z (hYsub i hu)).1 hzu
                have h2 := (H.tc_iff i).2 hyes
                change P.tc i = false at h1
                rw [h1] at h2; exact Bool.false_ne_true h2
          have := (mz u).not.1 hz'
          push Not at this
          obtain ⟨v, hv, hx⟩ := this (mem_compl.2 hSC')
          exact ⟨v, hv, by simpa using hx⟩
      · -- into `P_f`
        subst ej
        rw [hXf]
        obtain ⟨v, hv, hx⟩ := hf u (mem_univ _)
        exact ⟨v, hR0Pf hv, hx⟩
      · -- into a further point
        rw [hXT j ej]
        by_cases hja : j = P.a
        · subst hja
          rw [hYa]
          refine hPa u fun hfc huC => ?_
          have := hQX o u P.c hu (by rw [hXc]; exact huC); subst this
          have := (H.fc_iff P.a).2 hyes
          rw [hfc] at this; exact Bool.false_ne_true this
        by_cases hjb : j = P.b
        · subst hjb
          rw [hYb]
          by_cases hM : u ∈ s114M P C Q
          · exact hgood.2.2.1 u hM
          · have hQ' : u ∈ Q ∨ (P.fc P.b = false ∧ u ∈ C) := by
              unfold s114M at hM
              split_ifs at hM with hfb
              · exact Or.inl (by simpa using hM)
              · simp only [mem_compl, mem_union, not_not] at hM
                rcases hM with h | h
                · exact Or.inl h
                · exact Or.inr ⟨by simpa using hfb, h⟩
            rcases hQ' with huQ | ⟨hfb, huC⟩
            · by_cases huPa : u ∈ Pa
              · have := hQX o u P.a hu (by rw [hXT P.a haT, hYa]; exact huPa); subst this
                exact absurd hyes ((H.t3 _ _ H.as H.ac H.bs H.bc).1 · ⟨rfl, rfl⟩)
              · rw [hPaeq, mem_filter] at huPa
                push Not at huPa
                obtain ⟨v, hv, hx⟩ := huPa huQ
                exact ⟨v, hv, by simpa using hx⟩
            · have := hQX o u P.c hu (by rw [hXc]; exact huC); subst this
              have := (H.fc_iff P.b).2 hyes
              rw [hfb] at this; exact absurd this Bool.false_ne_true
        · rw [hYo j hja hjb]
          refine hT' j ej u fun hfc huC => ?_
          have := hQX o u P.c hu (by rw [hXc]; exact huC); subst this
          have := (H.fc_iff j).2 hyes
          rw [hfc] at this; exact Bool.false_ne_true this

end Modal.Random
