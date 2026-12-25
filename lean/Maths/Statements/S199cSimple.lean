import Maths.Statements.S199cTheta
import Maths.Statements.S199LemmaA

/-!
# S199(c), the frames of the family are simple (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean` to `S199cTheta.lean`.

* `s199c_simple`: a labelled frame with (F0), (E2) (`Ω`), a good configuration (with `m₀ ≥ 1`),
  and none of the bad events of (E3), (E4) and the witnesses is simple (`S225Simple`). This is
  the book's "Simple frames" paragraph: the frame lies in the family `ℬ`, so by Lemma A
  (`S199_lemmaA`) it has no sink and every congruence with two blocks has the special points as
  blocks on their own; such a congruence with a block of two points gives a witness
  (`s199c_wit_of_cong`).
* `s199c_pr_simple`: `pr(simple) ≥ (1 - δ - s k 2^{-m₀} - 1/10 - 1/31) pr(Ω)` with
  `δ = 2^h 2^{m₀} e^{-(k-s)/(4·4^h)} + 2^{κ₀} e^{-(k-s)/32}`, for `κ₀ ≥ 2^30` and the two
  arithmetic hypotheses of `s199c_pr_wit`.

The special point `u_j` of Lemma A is `sp j = some (j - 1)`, and the vector `c_j` of Lemma A is
`cv j i ↔ cvB (j - 1) (i - 1)`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- The special point `u_j` as a point of `Option (Fin k)`. -/
def s199cSpP (k : ℕ) (j : ℕ) : Option (Fin k) :=
  if hj : j - 1 < k then some ⟨j - 1, hj⟩ else none

/-- The vectors `c_j` of Lemma A. -/
def s199cCv (h : ℕ) (cvB : ℕ → Fin h → Bool) (j i : ℕ) : Prop :=
  ∃ t : Fin h, t.val + 1 = i ∧ cvB (j - 1) t = true

lemma s199cSpP_eq {j : ℕ} (hj : j - 1 < k) : s199cSpP k j = some ⟨j - 1, hj⟩ := by
  simp [s199cSpP, hj]

/-- **The sets `C_j` of Lemma A** are the sets `C_{i+1}` of the frame (`j = i + 1`). -/
lemma s199c_memC (hk : h ≤ k) (hs : s ≤ k) (e : Fin k × Fin k → Bool) {i : ℕ}
    (hi : i ∈ Ico 1 s) (w : Option (Fin k)) :
    w ∈ s199C (s198Frame e) none (s199cSpP k) h s (s199cCv h cvB) (i + 1) ↔
      ∃ w', w = some w' ∧ w' ∈ s199cCset s cvB hk e i := by
  classical
  have hi' := mem_Ico.1 hi
  cases w with
  | none =>
    simp only [s199C, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, false_and, reduceCtorEq,
      false_and, exists_false]
  | some w' =>
    simp only [Option.some.injEq, exists_eq_left']
    unfold s199C s199cCset
    simp only [Set.mem_ofPred_eq, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    -- not special
    have hsp : (∀ i', 1 ≤ i' → i' ≤ s → some w' ≠ s199cSpP k i') ↔ s ≤ w'.val := by
      constructor
      · intro H
        by_contra hlt
        push Not at hlt
        apply H (w'.val + 1) (by omega) (by omega)
        rw [s199cSpP_eq (by simp)]
        simp
      · intro H i' h1 h2 heq
        rw [s199cSpP_eq (by omega)] at heq
        simp only [Option.some.injEq] at heq
        have h3 : w'.val = i' - 1 := by rw [heq]
        omega
    rw [hsp, mem_filter]
    simp only [s199cW0, mem_filter, mem_univ, true_and]
    refine and_congr_right fun hws => ?_
    unfold s199cIn
    by_cases hih : i ≤ h
    · rw [ite_eq_left (by omega : i + 1 ≤ h + 1), ite_eq_left hih]
      constructor
      · intro H t ht
        have := H (t.val + 1) (by omega) (by omega)
        rw [s199cSpP_eq (by omega)] at this
        simp only [s198Frame, add_tsub_cancel_right, Bool.not_eq_true] at this
        exact this
      · intro H i' h1 h2
        rw [s199cSpP_eq (by omega)]
        have := H ⟨i' - 1, by omega⟩ (by simp; omega)
        simp only [s198Frame, Bool.not_eq_true]
        exact this
    · rw [ite_eq_right (by omega : ¬ i + 1 ≤ h + 1), ite_eq_right hih]
      constructor
      · intro H
        funext t
        have := H (t.val + 1) (by omega) (by omega)
        rw [s199cSpP_eq (by omega)] at this
        simp only [s198Frame, add_tsub_cancel_right, s199cCv] at this
        have h2 : (∃ t' : Fin h, t'.val + 1 = t.val + 1 ∧ cvB i t' = true) ↔ cvB i t = true :=
          ⟨fun ⟨t', ht', hc⟩ => by rwa [show t' = t from Fin.ext (by omega)] at hc,
           fun hc => ⟨t, rfl, hc⟩⟩
        rw [h2] at this
        change e (w', Fin.castLE hk t) = cvB i t
        have hc : Fin.castLE hk t = ⟨t.val, by omega⟩ := rfl
        rw [hc]
        cases h3 : cvB i t <;> cases h4 : e (w', ⟨t.val, by omega⟩) <;> simp_all
      · intro H i' h1 h2
        rw [s199cSpP_eq (by omega)]
        simp only [s198Frame, s199cCv, add_tsub_cancel_right]
        have := congr_fun H ⟨i' - 1, by omega⟩
        change e (w', ⟨i' - 1, _⟩) = cvB i ⟨i' - 1, by omega⟩ at this
        constructor
        · intro he; exact ⟨⟨i' - 1, by omega⟩, by simp; omega, this ▸ he⟩
        · rintro ⟨t', ht', hc⟩
          rw [show t' = ⟨i' - 1, by omega⟩ from Fin.ext (by simp; omega)] at hc
          rw [this]; exact hc

/-- A point of `X_j` of Lemma A is a point of `X_{i+1}` (`j = i + 1`). -/
lemma s199c_memX {i : ℕ} (hi : i ∈ Ico 1 s) {v : Fin k}
    (hv : some v ∈ s199X (s199cSpP k) h (i + 1)) : s199cX h i v := by
  have hi' := mem_Ico.1 hi
  unfold s199X at hv
  unfold s199cX
  by_cases hih : i ≤ h
  · rw [ite_eq_left (by omega : i + 1 ≤ h + 1)] at hv
    rw [ite_eq_left hih]
    obtain ⟨i', h1, h2, heq⟩ := hv
    unfold s199cSpP at heq
    split_ifs at heq with h3
    · simp only [Option.some.injEq] at heq
      have : v.val = i' - 1 := by rw [heq]
      omega
  · rw [ite_eq_right (by omega : ¬ i + 1 ≤ h + 1)] at hv
    rw [ite_eq_right hih]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    unfold s199cSpP at hv
    rcases hv with hv | hv | hv <;> split_ifs at hv with h3 <;>
      simp only [Option.some.injEq] at hv
    · left; rw [hv]
    · right; left; rw [hv]
    · right; right; rw [hv]; simp

/-- **A congruence with the special points as blocks and a block of two points gives a
witness.** -/
lemma s199c_wit_of_cong (e : Fin k × Fin k → Bool) (θ : Setoid (Option (Fin k)))
    (hc : IsCongruence (s198Frame e) θ)
    (hsp : ∀ i, 1 ≤ i → i ≤ s → ∀ w, θ w (s199cSpP k i) → w = s199cSpP k i)
    (hnd : ∃ a b, θ a b ∧ a ≠ b) : s199cWit s h e := by
  classical
  have hspec : ∀ v : Fin k, v.val < s → ∀ w, θ w (some v) → w = some v := by
    intro v hv w hw
    have h1 := hsp (v.val + 1) (by omega) (by omega)
    rw [s199cSpP_eq (by simp)] at h1
    simp only [add_tsub_cancel_right, Fin.eta] at h1
    exact h1 w hw
  have hW0 : ∀ v : Fin k, v ∈ s199cW0 s ↔ s ≤ v.val := fun v => by simp [s199cW0]
  -- the least point of a block
  let blk : Fin k → Finset (Fin k) := fun w => univ.filter fun v => θ (some v) (some w)
  have hblk : ∀ w, (blk w).Nonempty := fun w => ⟨w, by simp [blk]⟩
  let rep : Fin k → Fin k := fun w => (blk w).min' (hblk w)
  have hrep : ∀ w, θ (some (rep w)) (some w) := fun w => by
    have := min'_mem (blk w) (hblk w)
    simpa [blk] using this
  have hrep_le : ∀ w v, θ (some v) (some w) → rep w ≤ v := fun w v hv =>
    min'_le _ _ (by simp [blk]; exact hv)
  have hrep_eq : ∀ w w', θ (some w) (some w') → rep w = rep w' := by
    intro w w' hww'
    refine le_antisymm (hrep_le w _ ?_) (hrep_le w' _ ?_)
    · exact θ.trans (hrep w') (θ.symm hww')
    · exact θ.trans (hrep w) hww'
  have hrep_rep : ∀ w, rep (rep w) = rep w := fun w => hrep_eq _ _ (hrep w)
  -- special points are their own representatives and not with `x`
  have hspec_rep : ∀ v : Fin k, v.val < s → rep v = v := fun v hv => by
    have := hspec v hv _ (hrep v)
    simpa using this
  have hspec_x : ∀ v : Fin k, v.val < s → ¬ θ (some v) none := fun v hv hx => by
    have := hspec v hv none (θ.symm hx)
    cases this
  let U := (s199cW0 (k := k) s).filter fun w => θ (some w) none ∨ rep w ≠ w
  let t : Fin k → Option (Fin k) := fun w =>
    if θ (some w) none then none else if rep w ≠ w then some (rep w) else none
  have hUW : U ⊆ s199cW0 s := filter_subset _ _
  have hmemU : ∀ w, w ∈ U ↔ s ≤ w.val ∧ (θ (some w) none ∨ rep w ≠ w) := fun w => by
    simp only [U, mem_filter, hW0]
  -- `rep` of a point outside the special points is outside the special points
  have hrepW : ∀ w : Fin k, rep w ≠ w → s ≤ (rep w).val := by
    intro w hne
    by_contra hlt
    push Not at hlt
    have := hspec (rep w) hlt (some w) (θ.symm (hrep w))
    exact hne (Option.some.inj this).symm
  have hrepU : ∀ w : Fin k, ¬ θ (some w) none → rep w ∉ U := by
    intro w hx hU
    rcases ((hmemU _).1 hU).2 with h1 | h1
    · exact hx (θ.trans (θ.symm (hrep w)) h1)
    · exact h1 (hrep_rep w)
  refine ⟨U, mem_filter.2 ⟨mem_powerset.2 hUW, ?_⟩, t, ?_, ?_⟩
  · -- `U` is not empty
    obtain ⟨a, b, hab, hne⟩ := hnd
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hne
      | some w =>
        have hws : s ≤ w.val := by
          by_contra hlt; exact hspec_x w (by omega) (θ.symm hab)
        exact ⟨w, (hmemU w).2 ⟨hws, Or.inl (θ.symm hab)⟩⟩
    | some w1 =>
      cases b with
      | none =>
        have hws : s ≤ w1.val := by
          by_contra hlt; exact hspec_x w1 (by omega) hab
        exact ⟨w1, (hmemU w1).2 ⟨hws, Or.inl hab⟩⟩
      | some w2 =>
        have hne' : w1 ≠ w2 := fun h => hne (h ▸ rfl)
        have h1s : s ≤ w1.val := by
          by_contra hlt
          exact hne' (Option.some.inj (hspec w1 (by omega) _ (θ.symm hab))).symm
        have h2s : s ≤ w2.val := by
          by_contra hlt
          exact hne' (Option.some.inj (hspec w2 (by omega) _ hab))
        by_cases hr : rep w1 = w1
        · have : rep w2 ≠ w2 := by rw [← hrep_eq _ _ hab, hr]; exact hne'
          exact ⟨w2, (hmemU w2).2 ⟨h2s, Or.inr this⟩⟩
        · exact ⟨w1, (hmemU w1).2 ⟨h1s, Or.inr hr⟩⟩
  · -- `t` is a map of a witness
    refine Fintype.mem_piFinset.2 fun v => ?_
    by_cases hvU : v ∈ U
    · rw [ite_eq_left hvU]
      refine mem_insertNone.2 fun r hr => ?_
      have hr' : t v = some r := hr
      simp only [t] at hr'
      split_ifs at hr' with h1 h2
      cases hr'
      exact mem_sdiff.2 ⟨(hW0 _).2 (hrepW v h2), hrepU v h1⟩
    · rw [ite_eq_right hvU, mem_singleton]
      simp only [t]
      by_cases hvs : s ≤ v.val
      · have : ¬ (θ (some v) none ∨ rep v ≠ v) := fun h => hvU ((hmemU v).2 ⟨hvs, h⟩)
        rw [not_or, not_not] at this
        simp [this.1, this.2]
      · push Not at hvs
        simp [hspec_x v hvs, hspec_rep v hvs]
  · -- the event of the witness
    -- the points of `Q` are blocks on their own
    have hQ : ∀ q ∈ s199cQ h U t, ∀ w, θ w (some q) → w = some q := by
      intro q hq w hw
      obtain ⟨-, -, hqU, hqt⟩ := mem_filter.1 hq
      by_cases hqs : q.val < s
      · exact hspec q hqs w hw
      push Not at hqs
      have hq' : ¬ (θ (some q) none ∨ rep q ≠ q) := fun h => hqU ((hmemU q).2 ⟨hqs, h⟩)
      rw [not_or, not_not] at hq'
      cases w with
      | none => exact absurd (θ.symm hw) hq'.1
      | some w' =>
        by_contra hne
        have hne' : w' ≠ q := fun h => hne (h ▸ rfl)
        have hw's : s ≤ w'.val := by
          by_contra hlt
          exact hne' (Option.some.inj (hspec w' (by omega) _ (θ.symm hw))).symm
        have hrw : rep w' = q := (hrep_eq _ _ hw).trans hq'.2
        have hwx : ¬ θ (some w') none := fun h => hq'.1 (θ.trans (θ.symm hw) h)
        have hwU : w' ∈ U := (hmemU w').2 ⟨hw's, Or.inr (by rw [hrw]; exact hne'.symm)⟩
        refine hqt w' hwU ?_
        simp only [t, hwx, ↓reduceIte, hrw, ne_eq]
        rw [ite_eq_left (Ne.symm hne')]
    intro u hu q hq
    have hsing := hQ q hq
    -- an arrow transferred along the congruence lands on `q`
    have htr : ∀ a b, θ a b → s198Frame e a (some q) → s198Frame e b (some q) := by
      intro a b hab hR
      obtain ⟨v', hR', hv'⟩ := hc a b (some q) hab hR
      rwa [hsing v' (θ.symm hv')] at hR'
    by_cases hux : θ (some u) none
    · simp only [t, hux, ↓reduceIte, Option.elim]
      exact htr none (some u) (θ.symm hux) trivial
    · have hru : rep u ≠ u := by
        rcases ((hmemU u).1 hu).2 with h1 | h1
        · exact absurd h1 hux
        · exact h1
      simp only [t, hux, ↓reduceIte, hru, ne_eq, not_false_eq_true, Option.elim]
      have h1 : e (u, q) = true ↔ e (rep u, q) = true :=
        ⟨fun he => htr (some u) (some (rep u)) (θ.symm (hrep u)) he,
         fun he => htr (some (rep u)) (some u) (hrep u) he⟩
      cases h2 : e (u, q) <;> cases h3 : e (rep u, q) <;> simp_all

/-- **The frames of the family are simple**: (F0), (E2), a good configuration with `m₀ ≥ 1`, and
none of the bad events of (E3), (E4) and the witnesses. -/
theorem s199c_simple (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {e : Fin k × Fin k → Bool} (hΩ : s199cΩ s cvB hk e)
    (hg : s199cGood s hh m₀ κ₀ (s199cConf s hk e)) (h3 : ¬ s199cBad3 s cvB hk e)
    (h4 : ¬ s199cBad4 s cvB hk e) (hw : ¬ s199cWit s h e) :
    S225Simple (s198Frame e) none := by
  classical
  set R := s198Frame e
  set sp := s199cSpP k
  set cv := s199cCv h cvB
  have hspi : ∀ i (hi : i < s), sp (i + 1) = some ⟨i, by omega⟩ := fun i hi => by
    simp only [sp]; rw [s199cSpP_eq (by omega)]; rfl
  have hj : ∀ j, 2 ≤ j → j ≤ s → ∃ i, j = i + 1 ∧ i ∈ Ico 1 s := fun j h1 h2 =>
    ⟨j - 1, by omega, mem_Ico.2 ⟨by omega, by omega⟩⟩
  obtain ⟨hF0a, hF0b⟩ := hΩ.1
  have hlemma := S199_lemmaA (R := R) (x := none) (sp := sp) (h := h) (s := s) (cv := cv)
    (s198Frame_central e) hh hhs
    (fun i h1 h2 => by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hspi i' (by omega)]; exact Option.some_ne_none _)
    (fun j ⟨t, ht, hct⟩ => by
      rw [show t = ⟨0, by omega⟩ from Fin.ext (show t.val = 0 by omega), hc0] at hct
      exact Bool.noConfusion hct)
    (fun v hv hR => by
      cases v with
      | none => exact hv rfl
      | some v' =>
        rw [show sp 1 = some ⟨0, by omega⟩ from hspi 0 (by omega)] at hR
        have := hF0a (⟨0, by omega⟩, v') (mem_product.2 ⟨by simp [s199cZ], mem_univ _⟩)
        change e (⟨0, by omega⟩, v') = true at hR
        rw [hR] at this; exact Bool.noConfusion this)
    (fun i h1 h2 => by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hspi i' (by omega), show sp 1 = some ⟨0, by omega⟩ from hspi 0 (by omega)]
      exact hF0b (⟨i', by omega⟩, ⟨0, by omega⟩) (mem_product.2
        ⟨by simp [s199cSp]; omega, by simp [s199cZ]⟩))
    (fun j h1 h2 w hwC hR => by
      obtain ⟨i, rfl, hi⟩ := hj j h1 h2
      obtain ⟨w', rfl, hw'⟩ := (s199c_memC hk hs e hi w).1 hwC
      obtain ⟨hwW, hin⟩ := mem_filter.1 hw'
      have hi' := mem_Ico.1 hi
      rw [hspi i (by omega)] at hR
      have := hΩ.2 w' hwW ⟨i, by omega⟩ (by simp [s199cSp]; omega) hin
      change e (⟨i, by omega⟩, w') = true at hR
      rw [hR] at this; exact Bool.noConfusion this)
    (fun j h1 h2 => by
      obtain ⟨i, rfl, hi⟩ := hj j h1 h2
      have hi' := mem_Ico.1 hi
      constructor
      · -- `C_{i+1}` is not empty
        let a : Fin h → Bool := if i ≤ h then fun _ => false else cvB i
        have ha : s199cIn h cvB i a := by
          unfold s199cIn
          by_cases hih : i ≤ h
          · rw [ite_eq_left hih]; intro t _; simp [a, hih]
          · rw [ite_eq_right hih]; simp [a, hih]
        obtain ⟨w', hw'⟩ := card_pos.1 (lt_of_lt_of_le hm₀ (hg.1 a))
        obtain ⟨hwW, hwa⟩ := mem_filter.1 hw'
        refine ⟨some w', (s199c_memC hk hs e hi _).2 ⟨w', rfl, mem_filter.2 ⟨hwW, ?_⟩⟩⟩
        rw [← s199cConf_pat hk e (mem_filter.1 hwW).2, hwa]; exact ha
      · intro v hv hvX
        cases v with
        | none => exact absurd rfl hv
        | some v' =>
          have hX : ¬ s199cX h i v' := fun hX' => by
            apply hvX
            unfold s199X s199cX at *
            by_cases hih : i ≤ h
            · rw [ite_eq_left (by omega : i + 1 ≤ h + 1)]
              rw [ite_eq_left hih] at hX'
              exact ⟨v'.val + 1, by omega, by omega, by rw [hspi v'.val (by omega)]⟩
            · rw [ite_eq_right (by omega : ¬ i + 1 ≤ h + 1)]
              rw [ite_eq_right hih] at hX'
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              rcases hX' with h0 | h0 | h0
              · left; rw [hspi 0 (by omega)]; congr 1; exact Fin.ext h0
              · right; left; rw [hspi 1 (by omega)]; congr 1; exact Fin.ext h0
              · right; right; rw [hspi i (by omega)]; congr 1; exact Fin.ext h0
          have : ¬ ∀ w ∈ s199cCset s cvB hk e i, e (v', w) = false :=
            fun H => h3 ⟨i, hi, v', mem_univ _, hX, H⟩
          push Not at this
          obtain ⟨w', hw', hR⟩ := this
          refine ⟨some w', (s199c_memC hk hs e hi _).2 ⟨w', rfl, hw'⟩, ?_⟩
          change e (v', w') = true
          simpa using hR)
    (fun B' hB' ⟨b, hb⟩ hin hcl => by
      have h1 : (1 : ℕ) ∈ Ico 1 s := mem_Ico.2 ⟨le_rfl, by omega⟩
      let C := s199cCset s cvB hk e 1
      let Bf := C.filter fun w => some w ∈ B'
      have hmem : ∀ w, w ∈ s199C R none sp h s cv 2 ↔ ∃ w', w = some w' ∧ w' ∈ C :=
        fun w => s199c_memC hk hs e h1 w
      apply h4
      refine ⟨Bf, filter_subset _ _, ?_, ?_, ?_⟩
      · obtain ⟨b', rfl, hb'⟩ := (hmem b).1 (hB' hb)
        exact ⟨b', mem_filter.2 ⟨hb', hb⟩⟩
      · intro a ha b hb
        have := hin _ (mem_filter.1 ha).2 _ (mem_filter.1 hb).2
        change ¬ e (a, b) = true at this
        simpa using this
      · intro v hv hvB ⟨a, ha, hav⟩
        have hvB' : some v ∉ B' := fun h => hvB (mem_filter.2 ⟨hv, h⟩)
        obtain ⟨b, hb, hvb⟩ := hcl (some v) ((hmem _).2 ⟨v, rfl, hv⟩) hvB'
          ⟨some a, (mem_filter.1 ha).2, hav⟩
        obtain ⟨b', rfl, hb'⟩ := (hmem b).1 (hB' hb)
        exact ⟨b', mem_filter.2 ⟨hb', hb⟩, hvb⟩)
  refine ⟨hlemma.1, fun θ hθ => ?_⟩
  by_cases htot : ∀ u v, θ u v
  · exact Or.inl htot
  · right
    push Not at htot
    have hsp := hlemma.2 θ hθ htot
    by_contra hnd
    push Not at hnd
    obtain ⟨a, b, hab, hne⟩ := hnd
    exact hw (s199c_wit_of_cong e θ hθ hsp ⟨a, b, hab, hne⟩)

end Modal
