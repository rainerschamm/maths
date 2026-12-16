import Maths.Random.S226Event

/-!
# S226: the type of `r` given `D6` and the good events (the book's "Proof of the theorem")

Under the valuation true exactly on the block `S` (the book's `G`) and the roles of colour `1`
(`Val` of Theorem 223), on `D6` and `Good6` (Theorem 223's good events and (S6): every point of
the block has an arrow into the block), the role `r` has the 3-type `(col r, Tcomp small)`
(`tp3_r6`). The 1-types: the block `g₁`; the roles `t₁` (as in Theorem 223); the outside points
`e₀` if in `E`, otherwise `g₀`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S223 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n : ℕ}
  {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ} {x : Modal.S223.St n} {small : Bool}

section types

variable (hv : Valid S ρ k) (hwf : e.WF6) (hD : D6 e S ρ x) (hG : Good6 e S ρ small x)
include hv hD hG

lemma pre6 : (∀ j, ∀ a ∈ S, x (a, ρ j) = e.cv j) ∧
    (∀ j, e.d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = e.d.A j j') := by
  obtain ⟨h1, h2, h3, -⟩ := (D6_iff hv x).1 hD
  exact ⟨h1, h2, h3⟩

lemma tp1_S6 {a : Fin n} (ha : a ∈ S) : tp1 (Rx x) (Val e.d S ρ) a = g1 := by
  refine Prod.ext (col_S hv ha) ?_
  ext b
  cases b
  · simp only [g1, mem_insert, mem_singleton, true_or, iff_true]; exact sees0 hv hG.1 a
  · simp only [g1, mem_insert, mem_singleton, or_true, iff_true]
    obtain ⟨b, hb, hx⟩ := hG.2 a ha
    exact (mem_tp1 a true).2 ⟨b, hx, col_S hv hb⟩

lemma tp1_rho6 (j : ι) : tp1 (Rx x) (Val e.d S ρ) (ρ j) = e.d.t1 j := by
  obtain ⟨-, h3, h4⟩ := pre6 hv hD hG
  refine Prod.ext (col_rho hv j) ?_
  ext b
  cases b
  · simp only [Dat.t1]
    have := sees0 hv hG.1 (ρ j)
    split_ifs <;> simp [this]
  · have e' : true ∈ (tp1 (Rx x) (Val e.d S ρ) (ρ j)).2 ↔
        e.d.cout j = false ∨ ∃ j', e.d.A j j' = true ∧ e.d.col j' = true := by
      rw [mem_tp1]
      constructor
      · rintro ⟨w, hw, hc⟩
        rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
        · left
          by_contra hc'
          have := h3 j (by simpa using hc') w hwS
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
        · right
          refine ⟨j', ?_, by rwa [col_rho hv] at hc⟩
          rw [Rx, h4] at hw; exact hw
        · rw [col_out hv hwZ] at hc; exact absurd hc Bool.false_ne_true
      · rintro (hc | ⟨j', hA, hc⟩)
        · obtain ⟨a, ha, hx⟩ := hG.1.g6 j hc
          exact ⟨a, hx, col_S hv ha⟩
        · exact ⟨ρ j', by rw [Rx, h4]; exact hA, by rw [col_rho hv]; exact hc⟩
    rw [e']
    simp only [Dat.t1]
    split_ifs with hc <;> simp [hc]

omit hD in
lemma tp1_out6 {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp1 (Rx x) (Val e.d S ρ) u = if inE e.d S ρ u x then e0 else g0 := by
  refine Prod.ext ?_ ?_
  · show col (Val e.d S ρ) u = _
    rw [col_out hv hu]; split_ifs <;> rfl
  have h0 := sees0 hv hG.1 u
  have e' : true ∈ (tp1 (Rx x) (Val e.d S ρ) u).2 ↔ ¬ inE e.d S ρ u x := by
    rw [mem_tp1]
    constructor
    · rintro ⟨w, hw, hc⟩ ⟨hnb, he⟩
      rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
      · exact hnb ⟨w, hwS, hw⟩
      · rw [col_rho hv] at hc
        have := he j hc
        simp only [ob] at this
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      · rw [col_out hv hwZ] at hc; exact Bool.false_ne_true hc
    · intro h
      unfold inE at h
      by_cases hb : bulk S u x
      · obtain ⟨a, ha, hx⟩ := hb
        exact ⟨a, hx, col_S hv ha⟩
      · have : ¬ e.d.e0like (ob ρ u x) := fun h' => h ⟨hb, h'⟩
        simp only [Dat.e0like, not_forall] at this
        obtain ⟨j, hc, hx⟩ := this
        refine ⟨ρ j, ?_, by rw [col_rho hv]; exact hc⟩
        simpa [ob, Rx] using hx
  ext b
  cases b
  · split_ifs <;> simp [e0_def, g0, h0]
  · rw [e']; split_ifs with h <;> simp [e0_def, g0, h]

/-- The 2-type of a point of the block. -/
lemma tp2_S6 {a : Fin n} (ha : a ∈ S) : tp2 (Rx x) (Val e.d S ρ) a = e.tS := by
  obtain ⟨h1, -, -⟩ := pre6 hv hD hG
  refine Prod.ext (col_S hv ha) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat6.tS, mem_union, mem_insert, mem_singleton, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [tp1_S6 hv hD hG hwS]; simp
    · rw [Rx, h1 j a ha] at hw
      exact Or.inr ⟨j, hw, (tp1_rho6 hv hD hG j).symm⟩
    · rw [tp1_out6 hv hG hwZ]; split_ifs <;> simp
  · rintro ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG.1 a
      exact ⟨v, hx, by rw [tp1_out6 hv hG hvZ, if_neg fun h => h.1 hb]⟩
    · obtain ⟨b, hb, hx⟩ := hG.2 a ha
      exact ⟨b, hx, tp1_S6 hv hD hG hb⟩
    · obtain ⟨e', heZ, hE, hx⟩ := hG.1.g3S a ha
      exact ⟨e', hx, by rw [tp1_out6 hv hG heZ, if_pos hE]⟩
    · exact ⟨ρ j, by rw [Rx, h1 j a ha]; exact hj, tp1_rho6 hv hD hG j⟩

/-- The 2-type of an outside point. -/
lemma tp2_out6 {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp2 (Rx x) (Val e.d S ρ) u = (false, {g0} ∪ (if bulk S u x then {g1} else ∅) ∪
      e.d.seen (ob ρ u x) ∪
      (if ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (u, e') = true then {e0} else ∅)) := by
  refine Prod.ext (col_out hv hu) ?_
  ext t
  rw [mem_tp2]
  simp only [mem_union, mem_singleton, Dat.seen, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [tp1_S6 hv hD hG hwS, if_pos ⟨w, hwS, hw⟩]; simp
    · rw [tp1_rho6 hv hD hG]
      exact Or.inl (Or.inr ⟨j, by simpa [ob, Rx] using hw, rfl⟩)
    · rw [tp1_out6 hv hG hwZ]
      by_cases hE : inE e.d S ρ w x
      · rw [if_pos hE, if_pos (show ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (u, e') = true from
          ⟨w, hwZ, hE, hw⟩)]
        exact Or.inr (mem_singleton_self _)
      · rw [if_neg hE]; exact Or.inl (Or.inl (Or.inl rfl))
  · rintro (((rfl | ht) | ⟨j, hj, rfl⟩) | ht)
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG.1 u
      exact ⟨v, hx, by rw [tp1_out6 hv hG hvZ, if_neg fun h => h.1 hb]⟩
    · split_ifs at ht with hb
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hb
        exact ⟨a, hx, tp1_S6 hv hD hG ha⟩
      · simp at ht
    · exact ⟨ρ j, by simpa [ob, Rx] using hj, tp1_rho6 hv hD hG j⟩
    · split_ifs at ht with hE
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨e', heZ, hEe, hx⟩ := hE
        exact ⟨e', hx, by rw [tp1_out6 hv hG heZ, if_pos hEe]⟩
      · simp at ht

include hwf in
/-- The 2-type of a role. -/
lemma tp2_rho6 (j : ι) : tp2 (Rx x) (Val e.d S ρ) (ρ j) = e.t2role j := by
  obtain ⟨-, h3, h4⟩ := pre6 hv hD hG
  refine Prod.ext (col_rho hv j) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat6.t2role, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
    · rw [tp1_S6 hv hD hG hwS]
      have hc : e.d.cout j = false := by
        by_contra hc
        have := h3 j (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      simp [hc]
    · rw [tp1_rho6 hv hD hG]
      exact Or.inl (Or.inl (Or.inr ⟨j', by rw [Rx, h4] at hw; exact hw, rfl⟩))
    · rw [tp1_out6 hv hG hwZ]
      by_cases hE : inE e.d S ρ w x
      · rw [if_pos hE]
        by_cases hs : e.d.seesE j = true
        · rw [if_pos hs]; exact Or.inr (mem_singleton_self _)
        · exfalso
          have hok := hD.2.2.2 w (mem_compl.2 hwZ)
          have hf : e.d.forb (ob ρ w x) (ib ρ w x) = false := by
            rcases hok with hb | hf
            · exact absurd hb hE.1
            · exact hf
          have := hwf.wf.notSees j (by simpa using hs) (ob ρ w x) (ib ρ w x) hE.2 hf
          simp only [ib] at this
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
      · rw [if_neg hE]; exact Or.inl (Or.inl (Or.inl rfl))
  · rintro (((rfl | ⟨j', hj, rfl⟩) | ht) | ht)
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG.1 (ρ j)
      exact ⟨v, hx, by rw [tp1_out6 hv hG hvZ, if_neg fun h => h.1 hb]⟩
    · exact ⟨ρ j', by rw [Rx, h4]; exact hj, tp1_rho6 hv hD hG j'⟩
    · split_ifs at ht with hc
      · simp at ht
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hG.1.g6 j (by simpa using hc)
        exact ⟨a, hx, tp1_S6 hv hD hG ha⟩
    · split_ifs at ht with hs
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨e', heZ, hE, hx⟩ := hG.1.g3R j hs
        exact ⟨e', hx, by rw [tp1_out6 hv hG heZ, if_pos hE]⟩
      · simp at ht

end types

omit [DecidableEq ι] in
lemma bT_eq6 (o : ι → Bool) (b : Bool) :
    ((false, {g0} ∪ {g1} ∪ e.d.seen o ∪ (if b then {e0} else ∅)) : T2) = e.bT o b := by
  refine Prod.ext rfl ?_
  ext t; simp only [Dat6.bT, mem_union, mem_insert, mem_singleton]

/-- **The type of `r`** (the book's proof of the theorem, given `D_Z` and (S1) to (S6)). -/
theorem tp3_r6 (hv : Valid S ρ k) (hwf : e.WF6) (hD : D6 e S ρ x) (hG : Good6 e S ρ small x) :
    tp3 (Rx x) (Val e.d S ρ) (ρ e.d.r) = (e.d.col e.d.r, e.Tcomp small) := by
  obtain ⟨-, h3, h4⟩ := pre6 hv hD hG
  refine Prod.ext (col_rho hv _) ?_
  ext σ
  rw [mem_tp3]
  simp only [Dat6.Tcomp, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · have hc : e.d.cout e.d.r = false := by
        by_contra hc
        have := h3 e.d.r (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      rw [tp2_S6 hv hD hG hwS]
      refine Or.inl (Or.inr ?_)
      rw [hc]; exact mem_singleton_self _
    · rw [tp2_rho6 hv hwf hD hG]
      exact Or.inr ⟨j, by rw [Rx, h4] at hw; exact hw, rfl⟩
    · rw [tp2_out6 hv hD hG hwZ]
      by_cases hb : bulk S w x
      · rw [if_pos hb]
        by_cases hE : ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (w, e') = true
        · rw [if_pos hE]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ob ρ w x, by rw [← bT_eq6]; rfl⟩)))
        · rw [if_neg hE]
          have hs : small = true := by
            by_contra hs
            exact hE (hG.1.g4 (by simpa using hs) w hwZ hb)
          refine Or.inl (Or.inl (Or.inr ?_))
          rw [hs, if_pos rfl, mem_image]
          exact ⟨ob ρ w x, mem_univ _, by rw [← bT_eq6 (b := false)]; rfl⟩
      · obtain ⟨e', heZ, hE, hx⟩ := hG.1.g3O w hwZ hb
        rw [if_neg hb, if_pos (show ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (w, e') = true from
          ⟨e', heZ, hE, hx⟩), sT_eq]
        have hf : e.d.forb (ob ρ w x) (ib ρ w x) = false := by
          rcases hD.2.2.2 w (mem_compl.2 hwZ) with h | h
          · exact absurd h hb
          · exact h
        refine Or.inl (Or.inl (Or.inl (Or.inl ⟨(ob ρ w x, ib ρ w x), ⟨?_, hf⟩, rfl⟩)))
        simpa [ib, Rx] using hw
  · rintro ((((⟨⟨o, i⟩, ⟨hi, hf⟩, rfl⟩ | ⟨o, rfl⟩) | h) | h) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.1.g5 o i hf
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib e.d.r
        simp only [ib] at this
        rw [Rx, this]; exact hi
      · obtain ⟨e', heZ, hE, hx⟩ := hG.1.g3O v hvZ hb
        rw [tp2_out6 hv hD hG hvZ, if_neg hb, if_pos (show ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧
          x (v, e') = true from ⟨e', heZ, hE, hx⟩), sT_eq, ho]
    · obtain ⟨v, hvZ, hb, ho, hib, hsm⟩ := hG.1.g2 o (fun _ => true)
      have hE : ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (v, e') = true := by
        rcases hs : small
        · exact hG.1.g4 hs v hvZ hb
        · exact hsm hs
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib e.d.r
        simp only [ib] at this
        rw [Rx, this]
      · rw [tp2_out6 hv hD hG hvZ, if_pos hb, if_pos hE, ← ho, ← bT_eq6]; rfl
    · rcases hs : small
      · rw [hs] at h; simp at h
      · rw [hs, if_pos rfl, mem_image] at h
        obtain ⟨o, -, rfl⟩ := h
        obtain ⟨v, hvZ, hb, ho, hib, hno⟩ := hG.1.g2' hs o (fun _ => true)
        have hE : ¬ ∃ e' ∉ Zs S ρ, inE e.d S ρ e' x ∧ x (v, e') = true := by
          rintro ⟨e', heZ, hEe, hx⟩
          rw [hno e' heZ hEe] at hx; exact Bool.false_ne_true hx
        refine ⟨v, ?_, ?_⟩
        · have := congrFun hib e.d.r
          simp only [ib] at this
          rw [Rx, this]
        · rw [tp2_out6 hv hD hG hvZ, if_pos hb, if_neg hE, ← ho, ← bT_eq6]; rfl
    · rcases hc : e.d.cout e.d.r
      · rw [hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte, mem_singleton] at h
        subst h
        obtain ⟨a, ha, hx⟩ := hG.1.g6 e.d.r hc
        exact ⟨a, hx, tp2_S6 hv hD hG ha⟩
      · rw [hc] at h; simp at h
    · exact ⟨ρ j, by rw [Rx, h4]; exact hj, tp2_rho6 hv hwf hD hG j⟩

end Modal.S226
