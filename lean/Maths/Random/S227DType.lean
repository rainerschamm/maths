import Maths.Random.S227DPair

/-!
# S227D: the type of `r` given `DA` and the good events

Theorem 227's type computation (`Maths/Random/S227Type.lean`, `tp3_r7`) for the event `DA`, in
which the arrows from `S` to the roles of `J` are present (`δ = all`). The proofs are those of
`S227Type` with two changes: a role of colour 1 is not in `J` (so a point of `S` still has the
type `d₁`), and a point of `S` sees exactly the roles of `J` among the roles with a prescribed
block (so the 2-types of the points of `S` seen by `r` are `sP B` with `B j = J j` for `cin j`:
`Dat8.Tcomp`). `tp3_r8`: `r` has the type `(col r, Dat8.Tcomp)`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S227 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {J : ι → Bool} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ} {x : St n}

section types

variable (hv : Valid S ρ k)
include hv

variable (hJ : ∀ j, J j = true → e.d.cin j = true) (hJc : ∀ j, e.d.col j = true → J j = false)
variable (hD : DA S ρ ⟨e, J⟩ x) (hG : Good7 e S ρ x)
include hJ hJc hD hG

lemma pre4A : (∀ a ∈ S, ∀ b ∈ S, x (a, b) = false) ∧
    (∀ j, e.d.cin j = true → J j = false → ∀ a ∈ S, x (a, ρ j) = false) ∧
    (∀ j, e.d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = e.d.A j j') := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := pre8 (f := ⟨e, J⟩) hv hJ hD
  exact ⟨h1, h2, h4, h5⟩

omit hG in
lemma presJ : ∀ j, J j = true → ∀ a ∈ S, x (a, ρ j) = true :=
  (pre8 (f := ⟨e, J⟩) hv hJ hD).2.2.1

omit hG in
lemma okA : ∀ v ∉ Zs S ρ, ok e.d S ρ v x := (pre8 (f := ⟨e, J⟩) hv hJ hD).2.2.2.2.2

lemma tp1_S8 (hwf : e.WF7) {a : Fin n} (ha : a ∈ S) : tp1 (Rx x) (Val7 e S ρ x) a = d1 := by
  obtain ⟨h1, h2, -, -⟩ := pre4A hv hJ hJc hD hG
  refine Prod.ext (col7_S hv ha) ?_
  ext b
  cases b
  · simp only [d1, mem_singleton, iff_true]; exact sees0_7 hv hG a
  · simp only [d1, mem_singleton, Bool.true_eq_false, iff_false]
    rw [mem_tp1]
    rintro ⟨w, hw, hc⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [Rx, h1 a ha w hwS] at hw; exact Bool.false_ne_true hw
    · rw [col7_rho hv] at hc
      rw [Rx, h2 j (hwf.col_cin j hc) (hJc j hc) a ha] at hw; exact Bool.false_ne_true hw
    · rw [col7_out hv hwZ, decide_eq_true_iff] at hc
      exact notW_of ⟨a, ha, hw⟩ hc

lemma tp1_out8 {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp1 (Rx x) (Val7 e S ρ x) u = if inW e S ρ u x then g1 else g0 := by
  have h0 := sees0_7 hv hG u
  have h1 : true ∈ (tp1 (Rx x) (Val7 e S ρ x) u).2 := by
    obtain ⟨v, hvZ, hW, hx⟩ := hG.w1 u hu
    exact (mem_tp1 u true).2 ⟨v, hx, by rw [col7_out hv hvZ, decide_eq_true hW]⟩
  refine Prod.ext ?_ ?_
  · show col (Val7 e S ρ x) u = _
    rw [col7_out hv hu]; split_ifs with h <;> simp [h, g0, g1]
  · ext b; cases b <;> split_ifs <;> simp [g0, g1, h0, h1]

lemma tp1_rho8 (j : ι) : tp1 (Rx x) (Val7 e S ρ x) (ρ j) = e.t1 j := by
  obtain ⟨-, -, h3, h4⟩ := pre4A hv hJ hJc hD hG
  refine Prod.ext (col7_rho hv j) ?_
  ext b
  cases b
  · simp only [Dat7.t1]
    have := sees0_7 hv hG (ρ j)
    split_ifs <;> simp [this]
  · have e' : true ∈ (tp1 (Rx x) (Val7 e S ρ x) (ρ j)).2 ↔
        e.d.cout j = false ∨ e.exc j = false ∨ ∃ j', e.d.A j j' = true ∧ e.d.col j' = true := by
      rw [mem_tp1]
      constructor
      · rintro ⟨w, hw, hc⟩
        rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
        · left
          by_contra hc'
          have := h3 j (by simpa using hc') w hwS
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
        · right; right
          refine ⟨j', ?_, by rwa [col7_rho hv] at hc⟩
          rw [Rx, h4] at hw; exact hw
        · right; left
          rw [col7_out hv hwZ, decide_eq_true_iff] at hc
          by_contra hx
          have := hc.2 j (by simpa using hx)
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
      · rintro (hc | hc | ⟨j', hA, hc⟩)
        · obtain ⟨a, ha, hx⟩ := hG.h6 j hc
          exact ⟨a, hx, col7_S hv ha⟩
        · obtain ⟨v, hvZ, -, hS, -, hi⟩ := hG.w2 (fun _ => true) (fun j' => decide (j' = j))
            (fun j' hj' => by
              rw [decide_eq_false_iff_not]; rintro rfl; rw [hc] at hj'
              exact Bool.false_ne_true hj')
          refine ⟨v, ?_, ?_⟩
          · have := congrFun hi j; simpa [ib, Rx] using this
          · rw [col7_out hv hvZ, decide_eq_true_iff]
            refine ⟨hS, fun j' hj' => ?_⟩
            have := congrFun hi j'
            simp only [ib] at this
            rw [this, decide_eq_false_iff_not]; rintro rfl; rw [hc] at hj'
            exact Bool.false_ne_true hj'
        · exact ⟨ρ j', by rw [Rx, h4]; exact hA, by rw [col7_rho hv]; exact hc⟩
    rw [e']
    simp only [Dat7.t1]
    split_ifs with hc <;> simp [hc]

lemma tp2_S8 {a : Fin n} (ha : a ∈ S) :
    tp2 (Rx x) (Val7 e S ρ x) a = e.sP (fun j => x (a, ρ j)) := by
  obtain ⟨h1, -, -, -⟩ := pre4A hv hJ hJc hD hG
  refine Prod.ext (col7_S hv ha) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat7.sP, Dat7.seen, mem_union, mem_singleton, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [Rx, h1 a ha w hwS] at hw; exact absurd hw Bool.false_ne_true
    · exact Or.inr ⟨j, hw, (tp1_rho8 hv hJ hJc hD hG j).symm⟩
    · rw [tp1_out8 hv hJ hJc hD hG hwZ, if_neg (notW_of ⟨a, ha, hw⟩)]; exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hW, hx⟩ := sees0' hv hG a
      exact ⟨v, hx, by rw [tp1_out8 hv hJ hJc hD hG hvZ, if_neg hW]⟩
    · exact ⟨ρ j, hj, tp1_rho8 hv hJ hJc hD hG j⟩

/-- The 2-type of an outside point. -/
lemma tp2_out8 (hwf : e.WF7) {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp2 (Rx x) (Val7 e S ρ x) u = (decide (inW e S ρ u x), {g0, g1} ∪
      (if bulk S u x then {d1} else ∅) ∪ e.seen (ob ρ u x)) := by
  refine Prod.ext (col7_out hv hu) ?_
  ext t
  rw [mem_tp2]
  simp only [mem_union, mem_insert, mem_singleton, Dat7.seen, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [tp1_S8 hv hJ hJc hD hG hwf hwS, if_pos ⟨w, hwS, hw⟩]; simp
    · rw [tp1_rho8 hv hJ hJc hD hG]
      exact Or.inr ⟨j, by simpa [ob, Rx] using hw, rfl⟩
    · rw [tp1_out8 hv hJ hJc hD hG hwZ]
      split_ifs <;> simp
  · rintro (((rfl | rfl) | ht) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hW, hx⟩ := sees0' hv hG u
      exact ⟨v, hx, by rw [tp1_out8 hv hJ hJc hD hG hvZ, if_neg hW]⟩
    · obtain ⟨v, hvZ, hW, hx⟩ := hG.w1 u hu
      exact ⟨v, hx, by rw [tp1_out8 hv hJ hJc hD hG hvZ, if_pos hW]⟩
    · split_ifs at ht with hb
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hb
        exact ⟨a, hx, tp1_S8 hv hJ hJc hD hG hwf ha⟩
      · simp at ht
    · exact ⟨ρ j, by simpa [ob, Rx] using hj, tp1_rho8 hv hJ hJc hD hG j⟩

lemma tp2_rho8 (hwf : e.WF7) (j : ι) : tp2 (Rx x) (Val7 e S ρ x) (ρ j) = e.t2role j := by
  obtain ⟨-, -, h3, h4⟩ := pre4A hv hJ hJc hD hG
  refine Prod.ext (col7_rho hv j) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat7.t2role, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
    · rw [tp1_S8 hv hJ hJc hD hG hwf hwS]
      have hc : e.d.cout j = false := by
        by_contra hc
        have := h3 j (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      simp [hc]
    · rw [tp1_rho8 hv hJ hJc hD hG]
      exact Or.inl (Or.inl (Or.inr ⟨j', by rw [Rx, h4] at hw; exact hw, rfl⟩))
    · rw [tp1_out8 hv hJ hJc hD hG hwZ]
      by_cases hW : inW e S ρ w x
      · rw [if_pos hW]
        have hx : e.exc j = false := by
          by_contra hx
          have := hW.2 j (by simpa using hx)
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
        simp [hx]
      · rw [if_neg hW]; exact Or.inl (Or.inl (Or.inl rfl))
  · rintro (((rfl | ⟨j', hj, rfl⟩) | ht) | ht)
    · obtain ⟨v, hvZ, hW, hx⟩ := sees0' hv hG (ρ j)
      exact ⟨v, hx, by rw [tp1_out8 hv hJ hJc hD hG hvZ, if_neg hW]⟩
    · exact ⟨ρ j', by rw [Rx, h4]; exact hj, tp1_rho8 hv hJ hJc hD hG j'⟩
    · split_ifs at ht with hc
      · simp at ht
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hG.h6 j (by simpa using hc)
        exact ⟨a, hx, tp1_S8 hv hJ hJc hD hG hwf ha⟩
    · split_ifs at ht with hc
      · simp at ht
      · rw [mem_singleton] at ht; subst ht
        have hc' : e.exc j = false := by simpa using hc
        obtain ⟨v, hvZ, -, hS, -, hi⟩ := hG.w2 (fun _ => true) (fun j' => decide (j' = j))
          (fun j' hj' => by
            rw [decide_eq_false_iff_not]; rintro rfl; rw [hc'] at hj'
            exact Bool.false_ne_true hj')
        refine ⟨v, ?_, ?_⟩
        · have := congrFun hi j; simpa [ib, Rx] using this
        · rw [tp1_out8 hv hJ hJc hD hG hvZ, if_pos]
          refine ⟨hS, fun j' hj' => ?_⟩
          have := congrFun hi j'
          simp only [ib] at this
          rw [this, decide_eq_false_iff_not]; rintro rfl; rw [hc'] at hj'
          exact Bool.false_ne_true hj'

end types

/-- **The type of `r`** (the book's proof of the theorem, given `D_Z`, (S1)–(S6), (W1), (W2)). -/
theorem tp3_r8 (hv : Valid S ρ k) (hJ : ∀ j, J j = true → e.d.cin j = true)
    (hJc : ∀ j, e.d.col j = true → J j = false) (hwf : e.WF7) (hD : DA S ρ ⟨e, J⟩ x)
    (hG : Good7 e S ρ x) :
    tp3 (Rx x) (Val7 e S ρ x) (ρ e.d.r) = (e.d.col e.d.r, Dat8.Tcomp ⟨e, J⟩) := by
  obtain ⟨-, h2, h3, h4⟩ := pre4A hv hJ hJc hD hG
  refine Prod.ext (col7_rho hv _) ?_
  ext σ
  rw [mem_tp3]
  simp only [Dat8.Tcomp, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · have hc : e.d.cout e.d.r = false := by
        by_contra hc
        have := h3 e.d.r (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      rw [tp2_S8 hv hJ hJc hD hG hwS]
      refine Or.inl (Or.inr ?_)
      rw [hc, if_neg (by simp), mem_image]
      refine ⟨_, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩, rfl⟩
      rcases hJj : J j
      · exact h2 j hj hJj w hwS
      · exact presJ hv hJ hJc hD j hJj w hwS
    · rw [tp2_rho8 hv hJ hJc hD hG hwf]
      exact Or.inr ⟨j, by rw [Rx, h4] at hw; exact hw, rfl⟩
    · rw [tp2_out8 hv hJ hJc hD hG hwf hwZ]
      by_cases hW : inW e S ρ w x
      · have hx : e.exc e.d.r = false := by
          by_contra hx
          have := hW.2 e.d.r (by simpa using hx)
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
        have hb := hG.w0 w hwZ hW
        refine Or.inl (Or.inl (Or.inr ?_))
        rw [hx, if_neg (by simp), mem_image]
        refine ⟨ob ρ w x, mem_univ _, ?_⟩
        rw [decide_eq_true hW, if_pos hb]
        refine Prod.ext rfl ?_
        ext t; simp [Dat7.wT]
      · rw [decide_eq_false hW]
        by_cases hb : bulk S w x
        · rw [if_pos hb]
          refine Or.inl (Or.inl (Or.inl (Or.inr ⟨ob ρ w x, ?_⟩)))
          refine Prod.ext rfl ?_
          ext t; simp [Dat7.bT]
        · rw [if_neg hb]
          have hf : e.d.forb (ob ρ w x) (ib ρ w x) = false := by
            rcases okA hv hJ hJc hD w hwZ with h | h
            · exact absurd h hb
            · exact h
          refine Or.inl (Or.inl (Or.inl (Or.inl ⟨(ob ρ w x, ib ρ w x), ⟨?_, hf⟩, ?_⟩)))
          · simpa [ib, Rx] using hw
          · refine Prod.ext rfl ?_
            ext t; simp [Dat7.sT]
  · rintro ((((⟨⟨o, i⟩, ⟨hi, hf⟩, rfl⟩ | ⟨o, rfl⟩) | h) | h) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.h5 o i hf
      have hW : ¬ inW e S ρ v x := fun h => hb (hG.w0 v hvZ h)
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib e.d.r
        simp only [ib] at this
        rw [Rx, this]; exact hi
      · rw [tp2_out8 hv hJ hJc hD hG hwf hvZ, decide_eq_false hW, if_neg hb, ho]
        refine Prod.ext rfl ?_
        ext t; simp [Dat7.sT]
    · obtain ⟨v, hvZ, hb, hS, ho, hib⟩ := hG.h2 o (fun _ => true)
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib e.d.r
        simp only [ib] at this
        rw [Rx, this]
      · rw [tp2_out8 hv hJ hJc hD hG hwf hvZ, decide_eq_false (notW_of hS), if_pos hb, ho]
        refine Prod.ext rfl ?_
        ext t; simp [Dat7.bT]
    · rcases hx : e.exc e.d.r
      · rw [hx, if_neg (by simp), mem_image] at h
        obtain ⟨o, -, rfl⟩ := h
        obtain ⟨v, hvZ, hb, hS, ho, hib⟩ := hG.w2 o (fun j' => decide (j' = e.d.r))
          (fun j' hj' => by
            rw [decide_eq_false_iff_not]; rintro rfl; rw [hx] at hj'
            exact Bool.false_ne_true hj')
        have hW : inW e S ρ v x := by
          refine ⟨hS, fun j' hj' => ?_⟩
          have := congrFun hib j'
          simp only [ib] at this
          rw [this, decide_eq_false_iff_not]; rintro rfl; rw [hx] at hj'
          exact Bool.false_ne_true hj'
        refine ⟨v, ?_, ?_⟩
        · have := congrFun hib e.d.r; simpa [ib, Rx] using this
        · rw [tp2_out8 hv hJ hJc hD hG hwf hvZ, decide_eq_true hW, if_pos hb, ho]
          refine Prod.ext rfl ?_
          ext t; simp [Dat7.wT]
      · rw [hx] at h; simp at h
    · rcases hc : e.d.cout e.d.r
      · rw [hc, if_neg (by simp), mem_image] at h
        obtain ⟨B, hB, rfl⟩ := h
        obtain ⟨a, ha, hx, hab⟩ := hG.h6S hc (fun j => if e.d.cin j then false else B j)
          (fun j hj => by simp [hj])
        refine ⟨a, hx, ?_⟩
        rw [tp2_S8 hv hJ hJc hD hG ha]
        congr 1
        funext j
        rcases hj : e.d.cin j
        · rw [hab j hj]; simp [hj]
        · rw [(mem_filter.1 hB).2 j hj]
          rcases hJj : J j
          · exact h2 j hj hJj a ha
          · exact presJ hv hJ hJc hD j hJj a ha
      · rw [hc] at h; simp at h
    · exact ⟨ρ j, by rw [Rx, h4]; exact hj, tp2_rho8 hv hJ hJc hD hG hwf j⟩

end Modal.S227D
