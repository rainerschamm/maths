import Maths.Random.S231SigmaMoment

/-!
# S231σ, part 6: on the good event the frame maps onto the book's `𝓗^τ_σ`

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`), "Partition", with
the labels that occur read off as in the proof of Theorem 14.65 (`s231sg_SL_eq`).

`s231sg_maps` (deterministic): let `x` be a frame on `Fin n` with a configuration
(`s231sg_Cf`, `Q = {o, d} ∪ D0 ∪ E0`, `rr = d` for `f = true` (`τ₂''`), `rr = o` for
`f = false` (`τ₂'`)) such that

* the arrows inside `Q` are those of the configuration: none into `{d} ∪ D0` from `Q` except
  `o → d` for `f = false`; none from `o`, `d` into `{o} ∪ E0` except `d → o` for `f = true`;
  `d → o` for `f = true`, `o → d` for `f = false`;
* every point of `T = V \ Q` is a `K`-point (`→ d`, no arrow into `D0`) or has an arrow into
  `D0` and one into `E0` (`s238_RowOK`);
* every `D`-, `E`- and `K`-class has between `lo` and `hi` points, `1 ≤ lo`, `hi ≤ s₀ < 3 lo`,
  `s₀ < |D0|`;
* N2, N3, N4 hold (`s231sg_GoodF`).

Then `x` maps onto `s231sg_RF f fy (s231sg_bookS σ_x)` with `σ_x(t) = [s(t) ≤ s₀]`
(`s(t)` the number of points of the classes of `t`), for every `fy` if `f = true` and for
`fy = false` if `f = false`. The `K`-classes of the partition lemma (`s231sg_inK`) are exactly the
classes of the `K`-points, since every `K`-point has an arrow into both `E`-classes (N2).
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234 Modal.S238

variable {n : ℕ} {D0 E0 : Finset (Fin n)} {o d rr : Fin n} {x : s234_St n}

/-- A count of a filter by the values of `f`. -/
lemma s231sg_card_split {β : Type*} [Fintype β] [DecidableEq β] (P : Finset (Fin n))
    (f : Fin n → β) (M : β → Bool) :
    (P.filter fun w => M (f w) = true).card =
      ∑ i, if M i = true then (P.filter fun w => f w = i).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [filter_filter]
  split_ifs with h
  · congr 1
    exact filter_congr fun w _ => ⟨fun h' => h'.2, fun h' => ⟨by rw [h']; exact h, h'⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨h1, rfl⟩
    exact h h1

/-- `s(t)` for the classes of `x` is the book's sum. -/
lemma s231sg_sF_eq (Ks : Finset (Fin n)) (t : s231sg_Tri) :
    s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) t =
      s231sg_s (s231sg_cnt o D0 x) (s231sg_cnt o E0 x) (s231sg_cntK o rr Ks x) t := by
  change (D0.filter fun w => t.1 (x (w, o)) = true).card +
    (E0.filter fun w => t.2.1 (x (w, o)) = true).card +
    (Ks.filter fun w => t.2.2 (x (rr, w), x (w, o)) = true).card = _
  rw [s231sg_card_split D0 (fun w => x (w, o)) t.1,
    s231sg_card_split E0 (fun w => x (w, o)) t.2.1,
    s231sg_card_split Ks (fun w => (x (rr, w), x (w, o))) t.2.2]
  rfl

/-- The lemma `s231sg_A` on the arrows inside `Q`. -/
lemma s231sg_inQ {f fy : Bool} (hfy : f = false → fy = false) (hc : s231sg_Cf D0 E0 o d)
    (hA1 : ∀ u ∈ s231sg_Q D0 E0 o d, ∀ w ∈ insert d D0, ¬ (f = false ∧ u = o ∧ w = d) →
      x (u, w) = false)
    (hA2 : ∀ u, (u = o ∨ u = d) → ∀ w ∈ insert o E0, ¬ (f = true ∧ u = d ∧ w = o) →
      x (u, w) = false)
    {u w : Fin n} (hu : u ∈ s231sg_Q D0 E0 o d) (hw : w ∈ s231sg_Q D0 E0 o d)
    (hx : x (u, w) = true) :
    s231sg_A f fy (s231sg_cls D0 o d x u) (s231sg_cls D0 o d x w) = true := by
  have hno : ∀ {a b : Fin n}, x (a, b) = false → x (a, b) = true → False := fun h1 h2 => by
    rw [h1] at h2; exact Bool.false_ne_true h2
  rcases s231sg_mem_Q.1 hw with rfl | rfl | hwD | hwE
  · rw [s231sg_cls_o]
    rcases s231sg_mem_Q.1 hu with rfl | rfl | huD | huE
    · exact (hno (hA2 u (Or.inl rfl) u (mem_insert_self _ _)
        fun h => hc.hod h.2.1) hx).elim
    · rw [s231sg_cls_d hc]
      cases f
      · exact (hno (hA2 u (Or.inr rfl) w (mem_insert_self _ _)
          fun h => Bool.false_ne_true h.1) hx).elim
      · simp [s231sg_A]
    · rw [s231sg_cls_D hc huD]; simp [s231sg_A, hx]
    · rw [s231sg_cls_E hc huE]; simp [s231sg_A, hx]
  · rw [s231sg_cls_d hc]
    by_cases h : f = false ∧ u = o
    · obtain ⟨hf, rfl⟩ := h
      rw [s231sg_cls_o]; simp [s231sg_A, hf]
    · exact (hno (hA1 u hu w (mem_insert_self _ _) fun h' => h ⟨h'.1, h'.2.1⟩) hx).elim
  · exact (hno (hA1 u hu w (mem_insert_of_mem hwD) fun h => hc.hdD (h.2.2 ▸ hwD)) hx).elim
  · rw [s231sg_cls_E hc hwE]
    rcases s231sg_mem_Q.1 hu with rfl | rfl | huD | huE
    · exact (hno (hA2 u (Or.inl rfl) w (mem_insert_of_mem hwE)
        fun h => hc.hoE (h.2.2 ▸ hwE)) hx).elim
    · exact (hno (hA2 u (Or.inr rfl) w (mem_insert_of_mem hwE)
        fun h => hc.hoE (h.2.2 ▸ hwE)) hx).elim
    · rw [s231sg_cls_D hc huD]; simp [s231sg_A]
    · rw [s231sg_cls_E hc huE]; simp [s231sg_A]

/-- **On the good event the frame maps onto the book's frame** for the sign pattern
`σ_x(t) = [s(t) ≤ s₀]`. -/
theorem s231sg_maps {f fy : Bool} (hfy : f = false → fy = false) (hc : s231sg_Cf D0 E0 o d)
    (hrr : rr = if f then d else o)
    (hA1 : ∀ u ∈ s231sg_Q D0 E0 o d, ∀ w ∈ insert d D0, ¬ (f = false ∧ u = o ∧ w = d) →
      x (u, w) = false)
    (hA2 : ∀ u, (u = o ∨ u = d) → ∀ w ∈ insert o E0, ¬ (f = true ∧ u = d ∧ w = o) →
      x (u, w) = false)
    (hA3 : f = true → x (d, o) = true) (hA4 : f = false → x (o, d) = true)
    (hrow : ∀ v ∈ s231sg_T D0 E0 o d, s238_RowOK D0 E0 d v x) {lo hi s0 : ℕ}
    (hszD : ∀ i, lo ≤ s231sg_cnt o D0 x i ∧ s231sg_cnt o D0 x i ≤ hi)
    (hszE : ∀ i, lo ≤ s231sg_cnt o E0 x i ∧ s231sg_cnt o E0 x i ≤ hi)
    (hszK : ∀ p, lo ≤ s231sg_cntK o rr (s231sg_KS D0 E0 o d x) x p ∧
      s231sg_cntK o rr (s231sg_KS D0 E0 o d x) x p ≤ hi)
    (hlo1 : 1 ≤ lo) (hhi : hi ≤ s0) (hlo : s0 < 3 * lo) (hsD : s0 < D0.card)
    (hG : s231sg_GoodF D0 E0 o d rr s0 (s231sg_KS D0 E0 o d x) x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true)
      (s231sg_RF f fy (s231sg_bookS fun t => decide (s231sg_s (s231sg_cnt o D0 x)
        (s231sg_cnt o E0 x) (s231sg_cntK o rr (s231sg_KS D0 E0 o d x) x) t ≤ s0))) := by
  classical
  set Q := s231sg_Q D0 E0 o d with hQ
  set Ks := s231sg_KS D0 E0 o d x with hKs
  set B := s231sg_Bk D0 E0 o d Ks with hB
  set F := s231sg_Fxx D0 E0 o d rr Ks x with hF
  obtain ⟨⟨hN2E, hN2K⟩, hN3, hN4⟩ := hG
  have hno : ∀ {a b : Fin n}, x (a, b) = false → x (a, b) = true → False := fun h1 h2 => by
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hoQ : o ∈ Q := s231sg_mem_Q.2 (Or.inl rfl)
  have hdQ : d ∈ Q := s231sg_mem_Q.2 (Or.inr (Or.inl rfl))
  have hrQ : rr ∈ Q := by rw [hrr]; split_ifs <;> [exact hdQ; exact hoQ]
  have hTQ : ∀ {v}, v ∈ s231sg_T D0 E0 o d ↔ v ∉ Q := s231sg_mem_T
  have hKT : ∀ {w}, w ∈ Ks → w ∈ s231sg_T D0 E0 o d := fun h => s231sg_KS_sub h
  have hKp : ∀ {w}, w ∈ Ks → s238_Kp D0 d w x := fun h => (s231sg_mem_KS.1 h).2
  -- the `K`-classes of the partition lemma
  have hinK : ∀ c α w, s231sg_inK D0 E0 o d rr x c α w ↔
      w ∈ Ks ∧ x (rr, w) = c ∧ x (w, o) = α := by
    intro c α w
    constructor
    · rintro ⟨hwQ, h1, h2, h3, h4, -⟩
      refine ⟨s231sg_mem_KS.2 ⟨hTQ.2 hwQ, h3, fun w' hw' => ?_⟩, h1, h2⟩
      have := h4 (x (w', o))
      simp only [s231sg_MD, decide_eq_true_eq] at this
      exact this w' hw' rfl
    · rintro ⟨hw, h1, h2⟩
      refine ⟨hTQ.1 (hKT hw), h1, h2, (hKp hw).1, fun i => ?_, fun i => ?_⟩
      · simp only [s231sg_MD, decide_eq_true_eq]
        exact fun w' hw' _ => (hKp hw).2 w' hw'
      · obtain ⟨e, he, hei, hx⟩ := hN2E w (mem_union_right _ hw) i
        simp only [s231sg_ME, decide_eq_false_iff_not, not_forall]
        exact ⟨e, he, hei, by rw [hx]; decide⟩
  -- the labels
  have hlabF : ∀ v, s231sg_lab D0 E0 o d rr x v = s231sg_labF F x v := by
    intro v
    unfold s231sg_lab s231sg_labF
    rw [hF]
    unfold s231sg_Fxx s231sg_MD s231sg_ME
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext p
    dsimp only
    refine decide_eq_decide.2 ⟨fun h w hw hp => h w ((hinK _ _ w).2 ⟨hw, ?_, ?_⟩),
      fun h w hw => h w ((hinK _ _ w).1 hw).1 ?_⟩
    · rw [← hp]
    · rw [← hp]
    · obtain ⟨-, h1, h2⟩ := (hinK _ _ w).1 hw
      rw [h1, h2]
  have hlabK : ∀ w ∈ Ks, s231sg_lab D0 E0 o d rr x w =
      ((x (rr, w), x (w, o), true), (fun _ => true, fun _ => false, fun _ => false)) := by
    intro w hw
    rw [hlabF]
    unfold s231sg_labF
    rw [hF]
    unfold s231sg_Fxx
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (hKp hw).1)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i
      exact decide_eq_true fun w' hw' _ => (hKp hw).2 w' hw'
    · funext i
      obtain ⟨e, he, hei, hx⟩ := hN2E w (mem_union_right _ hw) i
      exact decide_eq_false fun h => hno (h e he hei) hx
    · funext p
      obtain ⟨w', hw', hp, hx⟩ := hN2K w (mem_union_right _ hw) p
      exact decide_eq_false fun h => hno (h w' hw' hp) hx
  have hisK : ∀ w ∈ Ks, s231sg_isK (s231sg_lab D0 E0 o d rr x w) := fun w hw => by
    rw [hlabK w hw]; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  have hGb : ∀ v ∈ B, s238_Gb D0 E0 v x := fun v hv => by
    obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
    rcases hrow v hT with h | h
    · exact absurd (s231sg_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  have hBadm : ∀ v ∈ B, s231sg_admB (s231sg_lab D0 E0 o d rr x v).2 := fun v hv => by
    rw [hlabF]; exact (s231sg_GdF_iff F v x).2 (hGb v hv)
  have hBnK : ∀ v ∈ B, ¬ s231sg_isK (s231sg_lab D0 E0 o d rr x v) := by
    rintro v hv ⟨-, hD, -⟩
    obtain ⟨i, hi⟩ := (hBadm v hv).1
    rw [hD i] at hi; exact absurd hi (by decide)
  have hBs : ∀ v ∈ B, s231sg_sF F (s231sg_lab D0 E0 o d rr x v).2 ≤ s0 := fun v hv => by
    rw [hlabF]; exact hN3 v hv
  have hTB : ∀ {v}, v ∉ Q → v ∉ Ks → v ∈ B := fun h1 h2 => s231sg_mem_Bk.2 ⟨hTQ.2 h1, h2⟩
  have hrrB : ∀ {v}, v ∉ Q → v ≠ rr := fun h e => h (e ▸ hrQ)
  -- the labels that occur
  have hSL : s231sg_SL D0 E0 o d rr x = s231sg_bookS fun t => decide (s231sg_s
      (s231sg_cnt o D0 x) (s231sg_cnt o E0 x) (s231sg_cntK o rr Ks x) t ≤ s0) := by
    refine s231sg_SL_eq (lo := lo) (hi := hi) (fun l => ?_) hszD hszE hszK hhi hlo
    unfold s231sg_SL
    rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvQ : v ∉ Q := mem_compl.1 hv
      by_cases hvK : v ∈ Ks
      · refine Or.inl ⟨hisK v hvK, ?_⟩
        rw [hlabK v hvK]; rfl
      · have hvB := hTB hvQ hvK
        refine Or.inr ⟨hBnK v hvB, ⟨Or.inr (hBadm v hvB).1, (hBadm v hvB).2⟩, ?_⟩
        rw [← s231sg_sF_eq]; exact hBs v hvB
    · rintro (⟨hK, h0⟩ | ⟨hK, hadm, hs⟩)
      · obtain ⟨⟨c, α, β⟩, MD, ME, MK⟩ := l
        obtain ⟨hβ, hMD, hME⟩ := hK
        simp only at hβ hMD hME h0
        have hMK : ∀ p, MK p = false := fun p => by
          by_contra hp
          have : 0 < s231sg_n4 MK :=
            card_pos.2 ⟨p, mem_filter.2 ⟨mem_univ _, by simpa using hp⟩⟩
          omega
        obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le hlo1 (hszK (c, α)).1)
        obtain ⟨hwK, hwp⟩ := mem_filter.1 hw
        refine ⟨w, mem_compl.2 (hTQ.1 (hKT hwK)), ?_⟩
        rw [hlabK w hwK]
        simp only [Prod.mk.injEq] at hwp
        rw [hwp.1, hwp.2, hβ]
        congr
        · funext i; exact (hMD i).symm
        · funext i; exact (hME i).symm
        · funext p; exact (hMK p).symm
      · rw [← s231sg_sF_eq (d := d)] at hs
        have hadmB : s231sg_admB l.2 := by
          refine ⟨?_, hadm.2⟩
          by_contra hall
          push Not at hall
          have h1 : (F.D0.filter fun w => l.2.1 (F.pD w) = true) = F.D0 :=
            filter_true_of_mem fun w _ => by simpa using hall (F.pD w)
          have h2 : (F.D0.filter fun w => l.2.1 (F.pD w) = true).card ≤ s231sg_sF F l.2 := by
            unfold s231sg_sF
            exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          rw [h1] at h2
          have h3 : F.D0.card = D0.card := rfl
          have h4 : s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks x) l.2 = s231sg_sF F l.2 := rfl
          omega
        set u0 := if f then o else d with hu0
        have hu0r : u0 ≠ rr := by
          rw [hu0, hrr]; split_ifs
          · exact hc.hod
          · exact hc.hod.symm
        obtain ⟨v, hv, hl, -⟩ := hN4 l hadmB hs u0 hu0r
        exact ⟨v, mem_compl.2 (hTQ.1 (s231sg_mem_Bk.1 hv).1), by rw [hlabF]; exact hl⟩
  rw [← hSL]
  refine s231sg_partition hc hrr ?_ ?_ ?_ ?_
  · -- `h1`: the `D`- and `E`-classes are not empty
    intro i
    obtain ⟨u, hu⟩ := card_pos.1 (lt_of_lt_of_le hlo1 (hszD i).1)
    obtain ⟨u', hu'⟩ := card_pos.1 (lt_of_lt_of_le hlo1 (hszE i).1)
    exact ⟨⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩,
      ⟨u', (mem_filter.1 hu').1, (mem_filter.1 hu').2⟩⟩
  · -- `h2`: the arrows inside `Q`
    intro u hu j
    refine ⟨fun hj => ?_, fun hj w hw hcl => ?_⟩
    · rcases s231sg_mem_Q.1 hu with rfl | rfl | huD | huE
      · rw [s231sg_cls_o] at hj
        rcases j with _ | _ | i | i <;> simp [s231sg_A] at hj
        exact ⟨d, hdQ, s231sg_cls_d hc, hA4 hj⟩
      · rw [s231sg_cls_d hc] at hj
        rcases j with _ | _ | i | i <;> simp [s231sg_A] at hj
        have hf : f = true := by
          cases f
          · simp [hfy rfl] at hj
          · rfl
        exact ⟨o, hoQ, s231sg_cls_o, hA3 hf⟩
      · rw [s231sg_cls_D hc huD] at hj
        rcases j with _ | _ | i | i <;> simp [s231sg_A] at hj
        · exact ⟨o, hoQ, s231sg_cls_o, hj⟩
        · obtain ⟨e, he, hei, hx⟩ := hN2E u (by simp [huD]) i
          exact ⟨e, s231sg_mem_Q.2 (Or.inr (Or.inr (Or.inr he))),
            by rw [s231sg_cls_E hc he, hei], hx⟩
      · rw [s231sg_cls_E hc huE] at hj
        rcases j with _ | _ | i | i <;> simp [s231sg_A] at hj
        · exact ⟨o, hoQ, s231sg_cls_o, hj⟩
        · obtain ⟨e, he, hei, hx⟩ := hN2E u (by simp [huE]) i
          exact ⟨e, s231sg_mem_Q.2 (Or.inr (Or.inr (Or.inr he))),
            by rw [s231sg_cls_E hc he, hei], hx⟩
    · by_contra hx
      have := s231sg_inQ (fy := fy) hfy hc hA1 hA2 hu hw (by simpa using hx)
      rw [hcl, hj] at this
      exact Bool.false_ne_true this
  · -- `h3`: the points of `Q` other than `rr`
    intro u hu hur v hv
    by_cases hvK : v ∈ Ks
    · obtain ⟨w, hw, hp, hx⟩ := hN2K u (mem_union_left _ (mem_erase.2 ⟨hur, hu⟩))
        (x (rr, v), x (v, o))
      simp only [Prod.mk.injEq] at hp
      refine ⟨w, hTQ.1 (hKT hw), ?_, hx⟩
      rw [hlabK w hw, hlabK v hvK, hp.1, hp.2]
    · have hvB := hTB hv hvK
      obtain ⟨v', hv', hl, hx⟩ := hN4 _ (hBadm v hvB) (hBs v hvB) u hur
      refine ⟨v', hTQ.1 (s231sg_mem_Bk.1 hv').1, ?_, hx⟩
      rw [hlabF, hl, hlabF]
  · -- `h5`: the points outside `Q`
    intro v hv v' hv' hnot
    by_cases hvK : v' ∈ Ks
    · have hM : (s231sg_lab D0 E0 o d rr x v).2.2.2
          ((s231sg_lab D0 E0 o d rr x v').1.1, (s231sg_lab D0 E0 o d rr x v').1.2.1) = false :=
        by simpa using fun h => hnot ⟨hisK v' hvK, h⟩
      rw [hlabK v' hvK] at hM ⊢
      simp only [s231sg_lab, decide_eq_false_iff_not, not_forall] at hM
      obtain ⟨w, hw, hx⟩ := hM
      obtain ⟨hwK, h1, h2⟩ := (hinK _ _ w).1 hw
      refine ⟨w, hTQ.1 (hKT hwK), ?_, by simpa using hx⟩
      rw [hlabK w hwK, h1, h2]
    · have hvB := hTB hv' hvK
      obtain ⟨v'', hv'', hl, hx⟩ := hN4 _ (hBadm v' hvB) (hBs v' hvB) v (hrrB hv)
      refine ⟨v'', hTQ.1 (s231sg_mem_Bk.1 hv'').1, ?_, hx⟩
      rw [hlabF, hl, hlabF]

end Modal.S231
