import Maths.Random.S227Dat

/-!
# S227: the type of `r` given `D_Z` and the good events (the book's "Proof of the theorem")

Under the valuation `Val7` (true on `S ∪ W ∪ P₁`), on `D_Z` (Theorem 223's event for `e.d`) and
`Good7`, the role `r` has the 3-type `(col r, Tcomp)` (`tp3_r7`):

* a point of `S` has the type `d₁`, a point of `W` `g₁`, every other outside point `g₀`, and role
  `j` the type `t1 j`;
* a point of `S` has the 2-type `sP B` (`B`: the roles it sees), an outside point
  `(col, {g₀, g₁} ∪ [d₁ if bulk] ∪ seen)`, role `j` the 2-type `t2role j`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat7 ι} {n : ℕ}
variable {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ} {x : St n}

/-- An outside point with an arrow from `S` is not in `W`. -/
lemma notW_of {v : Fin n} (h : ∃ a ∈ S, x (a, v) = true) : ¬ inW e S ρ v x := by
  rintro ⟨hw, -⟩
  obtain ⟨a, ha, hx⟩ := h
  rw [hw a ha] at hx; exact Bool.false_ne_true hx

section types

variable (hv : Valid S ρ k)
include hv

lemma col7 (u : Fin n) : col (Val7 e S ρ x) u = true ↔
    u ∈ S ∨ (u ∉ Zs S ρ ∧ inW e S ρ u x) ∨ ∃ j, ρ j = u ∧ e.d.col j = true := by
  rw [col_eq_true]; rfl

lemma col7_S {a : Fin n} (ha : a ∈ S) : col (Val7 e S ρ x) a = true := (col7 hv a).2 (Or.inl ha)

lemma col7_rho (j : ι) : col (Val7 e S ρ x) (ρ j) = e.d.col j := by
  rcases h : e.d.col j
  · rw [col_eq_false, ← col_eq_true, col7 hv]
    rintro (h' | ⟨h', -⟩ | ⟨j', e', h'⟩)
    · exact hv.2.2 j h'
    · exact h' (rho_mem_Zs j)
    · rw [hv.2.1 e'] at h'; rw [h] at h'; exact Bool.false_ne_true h'
  · exact (col7 hv _).2 (Or.inr (Or.inr ⟨j, rfl, h⟩))

lemma col7_out {u : Fin n} (hu : u ∉ Zs S ρ) :
    col (Val7 e S ρ x) u = decide (inW e S ρ u x) := by
  have h := notMem_Zs.1 hu
  by_cases hw : inW e S ρ u x
  · rw [decide_eq_true hw]; exact (col7 hv u).2 (Or.inr (Or.inl ⟨hu, hw⟩))
  · rw [decide_eq_false hw, col_eq_false, ← col_eq_true, col7 hv]
    rintro (h' | ⟨-, h'⟩ | ⟨j, e', -⟩)
    · exact h.1 h'
    · exact hw h'
    · exact h.2 j e'

variable (hD : D e.d S ρ x) (hG : Good7 e S ρ x)
include hD hG

lemma pre4' : (∀ a ∈ S, ∀ b ∈ S, x (a, b) = false) ∧
    (∀ j, e.d.cin j = true → ∀ a ∈ S, x (a, ρ j) = false) ∧
    (∀ j, e.d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = e.d.A j j') := (Pre_iff hv x).1 hD.1

omit hD in
/-- Every point has a successor of colour `0`. -/
lemma sees0' (u : Fin n) : ∃ v ∉ Zs S ρ, ¬ inW e S ρ v x ∧ Rx x u v := by
  by_cases hu : u ∈ univ.image ρ
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hu
    obtain ⟨v, hv', -, hS, -, hi⟩ := hG.h2 (fun _ => true) (fun _ => true)
    refine ⟨v, hv', notW_of hS, ?_⟩
    have := congrFun hi j
    simpa [ib, Rx] using this
  · obtain ⟨v, hv', -, hS, h⟩ := hG.h1 u hu
    exact ⟨v, hv', notW_of hS, h⟩

omit hD in
lemma sees0_7 (u : Fin n) : false ∈ (tp1 (Rx x) (Val7 e S ρ x) u).2 := by
  obtain ⟨v, hvZ, hW, h⟩ := sees0' hv hG u
  exact (mem_tp1 u false).2 ⟨v, h, by rw [col7_out hv hvZ, decide_eq_false hW]⟩

lemma tp1_S7 (hwf : e.WF7) {a : Fin n} (ha : a ∈ S) : tp1 (Rx x) (Val7 e S ρ x) a = d1 := by
  obtain ⟨h1, h2, -, -⟩ := pre4' hv hD hG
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
      rw [Rx, h2 j (hwf.col_cin j hc) a ha] at hw; exact Bool.false_ne_true hw
    · rw [col7_out hv hwZ, decide_eq_true_iff] at hc
      exact notW_of ⟨a, ha, hw⟩ hc

lemma tp1_out7 {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp1 (Rx x) (Val7 e S ρ x) u = if inW e S ρ u x then g1 else g0 := by
  have h0 := sees0_7 hv hG u
  have h1 : true ∈ (tp1 (Rx x) (Val7 e S ρ x) u).2 := by
    obtain ⟨v, hvZ, hW, hx⟩ := hG.w1 u hu
    exact (mem_tp1 u true).2 ⟨v, hx, by rw [col7_out hv hvZ, decide_eq_true hW]⟩
  refine Prod.ext ?_ ?_
  · show col (Val7 e S ρ x) u = _
    rw [col7_out hv hu]; split_ifs with h <;> simp [h, g0, g1]
  · ext b; cases b <;> split_ifs <;> simp [g0, g1, h0, h1]

lemma tp1_rho7 (j : ι) : tp1 (Rx x) (Val7 e S ρ x) (ρ j) = e.t1 j := by
  obtain ⟨-, -, h3, h4⟩ := pre4' hv hD hG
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

lemma tp2_S7 {a : Fin n} (ha : a ∈ S) :
    tp2 (Rx x) (Val7 e S ρ x) a = e.sP (fun j => x (a, ρ j)) := by
  obtain ⟨h1, -, -, -⟩ := pre4' hv hD hG
  refine Prod.ext (col7_S hv ha) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat7.sP, Dat7.seen, mem_union, mem_singleton, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [Rx, h1 a ha w hwS] at hw; exact absurd hw Bool.false_ne_true
    · exact Or.inr ⟨j, hw, (tp1_rho7 hv hD hG j).symm⟩
    · rw [tp1_out7 hv hD hG hwZ, if_neg (notW_of ⟨a, ha, hw⟩)]; exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hW, hx⟩ := sees0' hv hG a
      exact ⟨v, hx, by rw [tp1_out7 hv hD hG hvZ, if_neg hW]⟩
    · exact ⟨ρ j, hj, tp1_rho7 hv hD hG j⟩

/-- The 2-type of an outside point. -/
lemma tp2_out7 (hwf : e.WF7) {u : Fin n} (hu : u ∉ Zs S ρ) :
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
    · rw [tp1_S7 hv hD hG hwf hwS, if_pos ⟨w, hwS, hw⟩]; simp
    · rw [tp1_rho7 hv hD hG]
      exact Or.inr ⟨j, by simpa [ob, Rx] using hw, rfl⟩
    · rw [tp1_out7 hv hD hG hwZ]
      split_ifs <;> simp
  · rintro (((rfl | rfl) | ht) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hW, hx⟩ := sees0' hv hG u
      exact ⟨v, hx, by rw [tp1_out7 hv hD hG hvZ, if_neg hW]⟩
    · obtain ⟨v, hvZ, hW, hx⟩ := hG.w1 u hu
      exact ⟨v, hx, by rw [tp1_out7 hv hD hG hvZ, if_pos hW]⟩
    · split_ifs at ht with hb
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hb
        exact ⟨a, hx, tp1_S7 hv hD hG hwf ha⟩
      · simp at ht
    · exact ⟨ρ j, by simpa [ob, Rx] using hj, tp1_rho7 hv hD hG j⟩

lemma tp2_rho7 (hwf : e.WF7) (j : ι) : tp2 (Rx x) (Val7 e S ρ x) (ρ j) = e.t2role j := by
  obtain ⟨-, -, h3, h4⟩ := pre4' hv hD hG
  refine Prod.ext (col7_rho hv j) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat7.t2role, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
    · rw [tp1_S7 hv hD hG hwf hwS]
      have hc : e.d.cout j = false := by
        by_contra hc
        have := h3 j (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      simp [hc]
    · rw [tp1_rho7 hv hD hG]
      exact Or.inl (Or.inl (Or.inr ⟨j', by rw [Rx, h4] at hw; exact hw, rfl⟩))
    · rw [tp1_out7 hv hD hG hwZ]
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
      exact ⟨v, hx, by rw [tp1_out7 hv hD hG hvZ, if_neg hW]⟩
    · exact ⟨ρ j', by rw [Rx, h4]; exact hj, tp1_rho7 hv hD hG j'⟩
    · split_ifs at ht with hc
      · simp at ht
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hG.h6 j (by simpa using hc)
        exact ⟨a, hx, tp1_S7 hv hD hG hwf ha⟩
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
        · rw [tp1_out7 hv hD hG hvZ, if_pos]
          refine ⟨hS, fun j' hj' => ?_⟩
          have := congrFun hi j'
          simp only [ib] at this
          rw [this, decide_eq_false_iff_not]; rintro rfl; rw [hc'] at hj'
          exact Bool.false_ne_true hj'

end types

/-- **The type of `r`** (the book's proof of the theorem, given `D_Z`, (S1)–(S6), (W1), (W2)). -/
theorem tp3_r7 (hv : Valid S ρ k) (hwf : e.WF7) (hD : D e.d S ρ x) (hG : Good7 e S ρ x) :
    tp3 (Rx x) (Val7 e S ρ x) (ρ e.d.r) = (e.d.col e.d.r, e.Tcomp) := by
  obtain ⟨-, h2, h3, h4⟩ := pre4' hv hD hG
  refine Prod.ext (col7_rho hv _) ?_
  ext σ
  rw [mem_tp3]
  simp only [Dat7.Tcomp, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · have hc : e.d.cout e.d.r = false := by
        by_contra hc
        have := h3 e.d.r (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      rw [tp2_S7 hv hD hG hwS]
      refine Or.inl (Or.inr ?_)
      rw [hc, if_neg (by simp), mem_image]
      exact ⟨_, mem_filter.2 ⟨mem_univ _, fun j hj => h2 j hj w hwS⟩, rfl⟩
    · rw [tp2_rho7 hv hD hG hwf]
      exact Or.inr ⟨j, by rw [Rx, h4] at hw; exact hw, rfl⟩
    · rw [tp2_out7 hv hD hG hwf hwZ]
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
            rcases hD.2 w (mem_compl.2 hwZ) with h | h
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
      · rw [tp2_out7 hv hD hG hwf hvZ, decide_eq_false hW, if_neg hb, ho]
        refine Prod.ext rfl ?_
        ext t; simp [Dat7.sT]
    · obtain ⟨v, hvZ, hb, hS, ho, hib⟩ := hG.h2 o (fun _ => true)
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib e.d.r
        simp only [ib] at this
        rw [Rx, this]
      · rw [tp2_out7 hv hD hG hwf hvZ, decide_eq_false (notW_of hS), if_pos hb, ho]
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
        · rw [tp2_out7 hv hD hG hwf hvZ, decide_eq_true hW, if_pos hb, ho]
          refine Prod.ext rfl ?_
          ext t; simp [Dat7.wT]
      · rw [hx] at h; simp at h
    · rcases hc : e.d.cout e.d.r
      · rw [hc, if_neg (by simp), mem_image] at h
        obtain ⟨B, hB, rfl⟩ := h
        obtain ⟨a, ha, hx, hab⟩ := hG.h6S hc B (mem_filter.1 hB).2
        refine ⟨a, hx, ?_⟩
        rw [tp2_S7 hv hD hG ha]
        congr 1
        funext j
        rcases hj : e.d.cin j
        · exact hab j hj
        · rw [h2 j hj a ha, (mem_filter.1 hB).2 j hj]
      · rw [hc] at h; simp at h
    · exact ⟨ρ j, by rw [Rx, h4]; exact hj, tp2_rho7 hv hD hG hwf j⟩

end Modal.S227
