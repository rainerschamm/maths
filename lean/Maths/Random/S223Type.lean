import Maths.Random.S223Prob

/-!
# S223: the type of `r` given `D_Z` and the good events (the book's "Proof of the theorem")

Under the valuation true exactly on `S` and the roles of colour `1` (`Val`), on `D_Z` and the good
event `Good` (the book's (S1) to (S6), in the form used here), the role `r` has the 3-type
`(col r, Tcomp small)` (`tp3_r`). With (H1), `Tcomp small = T`, this is the type `τ`.

`Good small` (with `E` the outside points that are not bulk and `e₀`-like, `inE`):
* `g1`: every point that is not a role has an arrow to a bulk point;
* `g2`: every pattern `(o, i)` occurs at a bulk point, which sees `E` if `small`;
* `g2'`: if `small`, every pattern occurs at a bulk point that does not see `E`;
* `g4`: if not `small`, every bulk point sees `E`;
* `g3S`, `g3R`, `g3O`: every point of `S`, every role with `seesE`, every outside point that is
  not bulk, sees `E`;
* `g5`: every pattern that is not forbidden occurs at an outside point that is not bulk;
* `g6`: every role with `cout = false` has an arrow into `S`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Dat ι) {n : ℕ}
variable (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The valuation: true on `S` and on the roles of colour `1`. -/
def Val : ℕ → Set (Fin n) := fun _ => {u | u ∈ S ∨ ∃ j, ρ j = u ∧ d.col j = true}

/-- The good events. -/
structure Good (small : Bool) (x : St n) : Prop where
  g1 : ∀ w, w ∉ univ.image ρ → ∃ v ∉ Zs S ρ, bulk S v x ∧ x (w, v) = true
  g2 : ∀ o i, ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧
    (small = true → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true)
  g2' : small = true → ∀ o i, ∃ v ∉ Zs S ρ, bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i ∧
    ∀ e ∉ Zs S ρ, inE d S ρ e x → x (v, e) = false
  g4 : small = false → ∀ v ∉ Zs S ρ, bulk S v x → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true
  g3S : ∀ a ∈ S, ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (a, e) = true
  g3R : ∀ j, d.seesE j = true → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (ρ j, e) = true
  g3O : ∀ v ∉ Zs S ρ, ¬ bulk S v x → ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true
  g5 : ∀ o i, d.forb o i = false → ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i
  g6 : ∀ j, d.cout j = false → ∃ a ∈ S, x (ρ j, a) = true

instance (v : Fin n) (x : St n) : Decidable (bulk S v x) := by unfold bulk; infer_instance

instance (v : Fin n) (x : St n) : Decidable (inE d S ρ v x) := by unfold inE; infer_instance

variable {d S ρ} {k : ℕ} {x : St n} {small : Bool}

lemma e0_def : e0 = (false, {false}) := rfl

section types

variable (hv : Valid S ρ k) (hwf : d.WF)
include hv

lemma col_Val (u : Fin n) :
    col (Val d S ρ) u = true ↔ u ∈ S ∨ ∃ j, ρ j = u ∧ d.col j = true := by
  rw [col_eq_true]; rfl

lemma col_S {a : Fin n} (ha : a ∈ S) : col (Val d S ρ) a = true := (col_Val hv a).2 (Or.inl ha)

lemma col_rho (j : ι) : col (Val d S ρ) (ρ j) = d.col j := by
  rcases h : d.col j
  · rw [col_eq_false, ← col_eq_true, col_Val hv]
    rintro (h' | ⟨j', e, h'⟩)
    · exact hv.2.2 j h'
    · rw [hv.2.1 e] at h'; rw [h] at h'; exact Bool.false_ne_true h'
  · exact (col_Val hv _).2 (Or.inr ⟨j, rfl, h⟩)

lemma col_out {u : Fin n} (hu : u ∉ Zs S ρ) : col (Val d S ρ) u = false := by
  rw [col_eq_false, ← col_eq_true, col_Val hv]
  have := notMem_Zs.1 hu
  rintro (h | ⟨j, e, -⟩)
  · exact this.1 h
  · exact this.2 j e

lemma point_cases (u : Fin n) : u ∈ S ∨ (∃ j, ρ j = u) ∨ u ∉ Zs S ρ := by
  by_cases h : u ∈ Zs S ρ
  · rcases mem_Zs.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

variable (hD : D d S ρ x) (hG : Good d S ρ small x)
include hD hG

lemma pre4 : (∀ a ∈ S, ∀ b ∈ S, x (a, b) = false) ∧
    (∀ j, d.cin j = true → ∀ a ∈ S, x (a, ρ j) = false) ∧
    (∀ j, d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = d.A j j') := (Pre_iff hv x).1 hD.1

omit hD in
/-- Every point has a successor of colour `0` (a bulk point). -/
lemma sees_bulk (u : Fin n) : ∃ v ∉ Zs S ρ, bulk S v x ∧ Rx x u v := by
  by_cases hu : u ∈ univ.image ρ
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hu
    obtain ⟨v, hv, hb, -, hi, -⟩ := hG.g2 (fun _ => true) (fun _ => true)
    refine ⟨v, hv, hb, ?_⟩
    have := congrFun hi j
    simpa [ib, Rx] using this
  · obtain ⟨v, hv, hb, h⟩ := hG.g1 u hu
    exact ⟨v, hv, hb, h⟩

omit hD in
lemma sees0 (u : Fin n) : false ∈ (tp1 (Rx x) (Val d S ρ) u).2 := by
  obtain ⟨v, hvZ, -, h⟩ := sees_bulk hv hG u
  exact (mem_tp1 u false).2 ⟨v, h, col_out hv hvZ⟩

omit hD in
/-- A colour-0 point has the 1-type `g₀` or `e₀`. -/
lemma tp1_col0 {u : Fin n} (hu : col (Val d S ρ) u = false) :
    tp1 (Rx x) (Val d S ρ) u = g0 ∨ tp1 (Rx x) (Val d S ρ) u = e0 := by
  have h0 := sees0 hv hG u
  by_cases h1 : true ∈ (tp1 (Rx x) (Val d S ρ) u).2
  · left
    refine Prod.ext hu ?_
    ext b; cases b <;> simp [g0, h0, h1]
  · right
    refine Prod.ext hu ?_
    ext b; cases b <;> simp [e0_def, h0, h1]

include hwf in
lemma tp1_S {a : Fin n} (ha : a ∈ S) : tp1 (Rx x) (Val d S ρ) a = d1 := by
  obtain ⟨h1, h2, -, -⟩ := pre4 hv hD hG
  refine Prod.ext (col_S hv ha) ?_
  ext b
  cases b
  · simp only [d1, mem_singleton, iff_true]; exact sees0 hv hG a
  · simp only [d1, mem_singleton, Bool.true_eq_false, iff_false]
    rw [mem_tp1]
    rintro ⟨w, hw, hc⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [Rx, h1 a ha w hwS] at hw; exact Bool.false_ne_true hw
    · rw [col_rho hv] at hc
      rw [Rx, h2 j (hwf.col_cin j hc) a ha] at hw; exact Bool.false_ne_true hw
    · rw [col_out hv hwZ] at hc; exact Bool.false_ne_true hc

lemma tp1_rho (j : ι) : tp1 (Rx x) (Val d S ρ) (ρ j) = d.t1 j := by
  obtain ⟨-, -, h3, h4⟩ := pre4 hv hD hG
  refine Prod.ext (col_rho hv j) ?_
  ext b
  cases b
  · simp only [Dat.t1]
    have := sees0 hv hG (ρ j)
    split_ifs <;> simp [this]
  · have e : true ∈ (tp1 (Rx x) (Val d S ρ) (ρ j)).2 ↔
        d.cout j = false ∨ ∃ j', d.A j j' = true ∧ d.col j' = true := by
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
        · obtain ⟨a, ha, hx⟩ := hG.g6 j hc
          exact ⟨a, hx, col_S hv ha⟩
        · exact ⟨ρ j', by rw [Rx, h4]; exact hA, by rw [col_rho hv]; exact hc⟩
    rw [e]
    simp only [Dat.t1]
    split_ifs with hc <;> simp [hc]

lemma tp1_out {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp1 (Rx x) (Val d S ρ) u = if inE d S ρ u x then e0 else g0 := by
  refine Prod.ext ?_ ?_
  · show col (Val d S ρ) u = _
    rw [col_out hv hu]; split_ifs <;> rfl
  have h0 := sees0 hv hG u
  have e : true ∈ (tp1 (Rx x) (Val d S ρ) u).2 ↔ ¬ inE d S ρ u x := by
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
      · have : ¬ d.e0like (ob ρ u x) := fun h' => h ⟨hb, h'⟩
        simp only [Dat.e0like, not_forall] at this
        obtain ⟨j, hc, hx⟩ := this
        refine ⟨ρ j, ?_, by rw [col_rho hv]; exact hc⟩
        simpa [ob, Rx] using hx
  ext b
  cases b
  · split_ifs <;> simp [e0_def, g0, h0]
  · rw [e]; split_ifs with h <;> simp [e0_def, g0, h]

include hwf in
lemma tp2_S {a : Fin n} (ha : a ∈ S) : tp2 (Rx x) (Val d S ρ) a = (true, {g0, e0}) := by
  obtain ⟨h1, h2, -, -⟩ := pre4 hv hD hG
  refine Prod.ext (col_S hv ha) ?_
  ext t
  rw [mem_tp2]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [Rx, h1 a ha w hwS] at hw; exact absurd hw Bool.false_ne_true
    · have hc : d.col j = false := by
        by_contra hc
        have := h2 j (hwf.col_cin j (by simpa using hc)) a ha
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      have := tp1_col0 hv hG (u := ρ j) (by rw [col_rho hv]; exact hc)
      rcases this with h | h <;> rw [h] <;> simp
    · rw [tp1_out hv hD hG hwZ]; split_ifs <;> simp
  · intro ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG a
      refine ⟨v, hx, ?_⟩
      rw [tp1_out hv hD hG hvZ, if_neg fun h => h.1 hb]
    · obtain ⟨e, heZ, hE, hx⟩ := hG.g3S a ha
      exact ⟨e, hx, by rw [tp1_out hv hD hG heZ, if_pos hE]⟩

include hwf in
/-- The 2-type of an outside point. -/
lemma tp2_out {u : Fin n} (hu : u ∉ Zs S ρ) :
    tp2 (Rx x) (Val d S ρ) u = (false, {g0} ∪ (if bulk S u x then {d1} else ∅) ∪
      d.seen (ob ρ u x) ∪
      (if ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (u, e) = true then {e0} else ∅)) := by
  refine Prod.ext (col_out hv hu) ?_
  ext t
  rw [mem_tp2]
  simp only [mem_union, mem_singleton, Dat.seen, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · rw [tp1_S hv hwf hD hG hwS, if_pos ⟨w, hwS, hw⟩]; simp
    · rw [tp1_rho hv hD hG]
      exact Or.inl (Or.inr ⟨j, by simpa [ob, Rx] using hw, rfl⟩)
    · rw [tp1_out hv hD hG hwZ]
      by_cases hE : inE d S ρ w x
      · rw [if_pos hE, if_pos (show ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (u, e) = true from
          ⟨w, hwZ, hE, hw⟩)]
        exact Or.inr (mem_singleton_self _)
      · rw [if_neg hE]; exact Or.inl (Or.inl (Or.inl rfl))
  · rintro (((rfl | ht) | ⟨j, hj, rfl⟩) | ht)
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG u
      exact ⟨v, hx, by rw [tp1_out hv hD hG hvZ, if_neg fun h => h.1 hb]⟩
    · split_ifs at ht with hb
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hb
        exact ⟨a, hx, tp1_S hv hwf hD hG ha⟩
      · simp at ht
    · exact ⟨ρ j, by simpa [ob, Rx] using hj, tp1_rho hv hD hG j⟩
    · split_ifs at ht with hE
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨e, heZ, hEe, hx⟩ := hE
        exact ⟨e, hx, by rw [tp1_out hv hD hG heZ, if_pos hEe]⟩
      · simp at ht

include hwf in
lemma tp2_rho (j : ι) : tp2 (Rx x) (Val d S ρ) (ρ j) = d.t2role j := by
  obtain ⟨-, -, h3, h4⟩ := pre4 hv hD hG
  refine Prod.ext (col_rho hv j) ?_
  ext t
  rw [mem_tp2]
  simp only [Dat.t2role, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j', rfl⟩ | hwZ
    · rw [tp1_S hv hwf hD hG hwS]
      have hc : d.cout j = false := by
        by_contra hc
        have := h3 j (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      simp [hc]
    · rw [tp1_rho hv hD hG]
      exact Or.inl (Or.inl (Or.inr ⟨j', by rw [Rx, h4] at hw; exact hw, rfl⟩))
    · rw [tp1_out hv hD hG hwZ]
      by_cases hE : inE d S ρ w x
      · rw [if_pos hE]
        by_cases hs : d.seesE j = true
        · rw [if_pos hs]; exact Or.inr (mem_singleton_self _)
        · exfalso
          have hok := hD.2 w (mem_compl.2 hwZ)
          have hf : d.forb (ob ρ w x) (ib ρ w x) = false := by
            rcases hok with hb | hf
            · exact absurd hb hE.1
            · exact hf
          have := hwf.notSees j (by simpa using hs) (ob ρ w x) (ib ρ w x) hE.2 hf
          simp only [ib] at this
          rw [Rx, this] at hw; exact Bool.false_ne_true hw
      · rw [if_neg hE]; exact Or.inl (Or.inl (Or.inl rfl))
  · rintro (((rfl | ⟨j', hj, rfl⟩) | ht) | ht)
    · obtain ⟨v, hvZ, hb, hx⟩ := sees_bulk hv hG (ρ j)
      exact ⟨v, hx, by rw [tp1_out hv hD hG hvZ, if_neg fun h => h.1 hb]⟩
    · exact ⟨ρ j', by rw [Rx, h4]; exact hj, tp1_rho hv hD hG j'⟩
    · split_ifs at ht with hc
      · simp at ht
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨a, ha, hx⟩ := hG.g6 j (by simpa using hc)
        exact ⟨a, hx, tp1_S hv hwf hD hG ha⟩
    · split_ifs at ht with hs
      · rw [mem_singleton] at ht; subst ht
        obtain ⟨e, heZ, hE, hx⟩ := hG.g3R j hs
        exact ⟨e, hx, by rw [tp1_out hv hD hG heZ, if_pos hE]⟩
      · simp at ht

end types

omit [DecidableEq ι] in
lemma sT_eq (o : ι → Bool) : ((false, {g0} ∪ ∅ ∪ d.seen o ∪ {e0}) : T2) = d.sT o := by
  refine Prod.ext rfl ?_
  ext t; simp only [Dat.sT, mem_union, mem_insert, mem_singleton, notMem_empty, or_false]
  tauto

omit [DecidableEq ι] in
lemma bT_eq (o : ι → Bool) (e : Bool) :
    ((false, {g0} ∪ {d1} ∪ d.seen o ∪ (if e then {e0} else ∅)) : T2) = d.bT o e := by
  refine Prod.ext rfl ?_
  ext t; simp only [Dat.bT, mem_union, mem_insert, mem_singleton]

/-- **The type of `r`** (the book's proof of the theorem, given `D_Z` and (S1) to (S6)). -/
theorem tp3_r (hv : Valid S ρ k) (hwf : d.WF) (hD : D d S ρ x) (hG : Good d S ρ small x) :
    tp3 (Rx x) (Val d S ρ) (ρ d.r) = (d.col d.r, d.Tcomp small) := by
  obtain ⟨-, -, h3, h4⟩ := pre4 hv hD hG
  refine Prod.ext (col_rho hv _) ?_
  ext σ
  rw [mem_tp3]
  simp only [Dat.Tcomp, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases point_cases hv w with hwS | ⟨j, rfl⟩ | hwZ
    · have hc : d.cout d.r = false := by
        by_contra hc
        have := h3 d.r (by simpa using hc) w hwS
        rw [Rx, this] at hw; exact Bool.false_ne_true hw
      rw [tp2_S hv hwf hD hG hwS]
      refine Or.inl (Or.inr ?_)
      rw [hc]; exact mem_singleton_self _
    · rw [tp2_rho hv hwf hD hG]
      exact Or.inr ⟨j, by rw [Rx, h4] at hw; exact hw, rfl⟩
    · rw [tp2_out hv hwf hD hG hwZ]
      by_cases hb : bulk S w x
      · rw [if_pos hb]
        by_cases hE : ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (w, e) = true
        · rw [if_pos hE]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ob ρ w x, by rw [← bT_eq]; rfl⟩)))
        · rw [if_neg hE]
          have hs : small = true := by
            by_contra hs
            exact hE (hG.g4 (by simpa using hs) w hwZ hb)
          refine Or.inl (Or.inl (Or.inr ?_))
          rw [hs, if_pos rfl, mem_image]
          exact ⟨ob ρ w x, mem_univ _, by rw [← bT_eq (e := false)]; rfl⟩
      · obtain ⟨e, heZ, hE, hx⟩ := hG.g3O w hwZ hb
        rw [if_neg hb, if_pos (show ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (w, e) = true from
          ⟨e, heZ, hE, hx⟩), sT_eq]
        have hf : d.forb (ob ρ w x) (ib ρ w x) = false := by
          rcases hD.2 w (mem_compl.2 hwZ) with h | h
          · exact absurd h hb
          · exact h
        refine Or.inl (Or.inl (Or.inl (Or.inl ⟨(ob ρ w x, ib ρ w x), ⟨?_, hf⟩, rfl⟩)))
        simpa [ib, Rx] using hw
  · rintro ((((⟨⟨o, i⟩, ⟨hi, hf⟩, rfl⟩ | ⟨o, rfl⟩) | h) | h) | ⟨j, hj, rfl⟩)
    · obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.g5 o i hf
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib d.r
        simp only [ib] at this
        rw [Rx, this]; exact hi
      · obtain ⟨e, heZ, hE, hx⟩ := hG.g3O v hvZ hb
        rw [tp2_out hv hwf hD hG hvZ, if_neg hb, if_pos (show ∃ e ∉ Zs S ρ, inE d S ρ e x ∧
          x (v, e) = true from ⟨e, heZ, hE, hx⟩), sT_eq, ho]
    · obtain ⟨v, hvZ, hb, ho, hib, hsm⟩ := hG.g2 o (fun _ => true)
      have hE : ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true := by
        rcases hs : small
        · exact hG.g4 hs v hvZ hb
        · exact hsm hs
      refine ⟨v, ?_, ?_⟩
      · have := congrFun hib d.r
        simp only [ib] at this
        rw [Rx, this]
      · rw [tp2_out hv hwf hD hG hvZ, if_pos hb, if_pos hE, ← ho, ← bT_eq]; rfl
    · rcases hs : small
      · rw [hs] at h; simp at h
      · rw [hs, if_pos rfl, mem_image] at h
        obtain ⟨o, -, rfl⟩ := h
        obtain ⟨v, hvZ, hb, ho, hib, hno⟩ := hG.g2' hs o (fun _ => true)
        have hE : ¬ ∃ e ∉ Zs S ρ, inE d S ρ e x ∧ x (v, e) = true := by
          rintro ⟨e, heZ, hEe, hx⟩
          rw [hno e heZ hEe] at hx; exact Bool.false_ne_true hx
        refine ⟨v, ?_, ?_⟩
        · have := congrFun hib d.r
          simp only [ib] at this
          rw [Rx, this]
        · rw [tp2_out hv hwf hD hG hvZ, if_pos hb, if_neg hE, ← ho, ← bT_eq]; rfl
    · rcases hc : d.cout d.r
      · rw [hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte, mem_singleton] at h
        subst h
        obtain ⟨a, ha, hx⟩ := hG.g6 d.r hc
        exact ⟨a, hx, tp2_S hv hwf hD hG ha⟩
      · rw [hc] at h; simp at h
    · exact ⟨ρ j, by rw [Rx, h4]; exact hj, tp2_rho hv hwf hD hG j⟩

end Modal.S223
