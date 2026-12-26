import Maths.Statements.S108ClsTools

/-!
# `cor:jointly-forced`: the refined criterion for five six-point classes

Monograph chapter 5, section "Refinements of the criterion", `cor:jointly-forced` (book
Corollary 5.19, after Theorem 108); `thesis/statements/108-jointly-forced-clusters.md`.

**Verified** (`p = 1/2`, frames `s017codeFrame 5 c`, `y_i = some (i - 1)`): for each of the
classes 7577083, 7716603, 7839483, 7843579, 7847675, `s108Criterion (s017codeFrame 5 c) (1 / 2)`
(`s108c_crit<c>`): every proper set `S` of points is excluded (Theorem 88, by `decide`) except
four, and those four are crudely bounded (`s091_crude_of`, condition (U3) by integer values) or
sharply bounded in the sense of `s108Sharp` with explicit data (`s108c_D<c>_<k>`):

* `{y3, y4, y5}` in all five classes: the core `{c}` with the leaf `y3` and the paid point `u`
  of the book's table (`c, u = y4, y5` in 7577083, `y5, y4` otherwise); `u` is jointly forced
  with the leaf (Theorem 108 (2)), so the gain is unbounded; the leaf costs `1` (`Θ = 1/2`) or,
  in 7847675, `2` (capped by a large point, Theorem 108 (1)).
* `{y1, y3, y4, y5}` (except 7843579, where it is crudely bounded): the same core and leaf, the
  pendant `y1 → y3`, and `u` paid with requirement (S): cost `1` against `γ(2, 1) ≥ 2`
  (7577083, 7839483), cost `2` against `γ(3, 2)` (7716603) or `γ(2, 2)` (7847675), both `> 2`.
* `{y1, …, y5}` in 7847675: as `{y1, y3, y4, y5}` with the second pendant `y2 → y4`.
* All other non-excluded sets are crudely bounded (one or two pendants).

The sets and the data were found by a reimplementation of `CentralFrames.criterionRule` (session
scratch script, not kept); all conditions are checked by `decide +kernel` except the real-number
ones (`Θ`, the costs and the gains, `S108ClsTools.lean`).

**Not formalised.** Nothing of the claim is left out at `p = 1/2`; absence follows in
`S108Cls.lean`. The book's remark "absent for every `p` for which the other sets satisfy
Theorem 90" is not formalised (only `p = 1/2`).

Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.Random

open Finset

/-- The points of a six-point frame. -/
local notation "V5" => Option (Fin 5)

/-! ## Class `7577083` -/

/-- Class `7577083`, `{y3, y4, y5}`: core `{y4}`; `y3` a leaf of `y4`,
`y5` paid; cost 1; unbounded gain (`y5` jointly forced, Theorem 108). -/
noncomputable def s108c_D7577083_1 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2}, U := ∅, Pd := {some 4},
         α := fun v => if v = some 2 then some 3 else v,
         own := fun v => if v = some 2 then (some 2, some 3) else (v, v),
         Gv := {(some 2, some 4), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 3, some 4)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7577083_1 : s108Sharp (s017codeFrame 5 7577083) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7577083_1, ?_⟩
  set D := s108c_D7577083_1 with hD
  have hf : s088Forced (s017codeFrame 5 7577083) ({some 2, some 3,
      some 4} : Finset V5) = {some 3} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 3} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 3) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7577083`, `{y1, y3, y4, y5}`: core `{y4}`; `y1` a pendant of `y3`, `y3` a leaf of `y4`,
`y5` paid; cost 1; gain `γ(2, 1)`. -/
noncomputable def s108c_D7577083_2 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 3 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 3) else (v, v),
         Gv := {(some 2, some 4), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 3, some 4)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7577083_2 : s108Sharp (s017codeFrame 5 7577083) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7577083_2, ?_⟩
  set D := s108c_D7577083_2 with hD
  have hf : s088Forced (s017codeFrame 5 7577083) ({some 0, some 2, some 3,
      some 4} : Finset V5) = {some 0, some 2, some 3} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 3} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 3) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 3} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7577083) {some 0, some 2, some 3,
            some 4} (some 4)).card = 1 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `7577083`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude7577083_3 : s088Crude (s017codeFrame 5 7577083) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7577083`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y5). -/
lemma s108c_crude7577083_4 : s088Crude (s017codeFrame 5 7577083) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7577083`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7577083 : s108Criterion (s017codeFrame 5 7577083) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7577083_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7577083_2))
    · exact Or.inl s108c_crude7577083_3
    · exact Or.inl s108c_crude7577083_4)

/-! ## Class `7716603` -/

/-- Class `7716603`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` paid; cost 1; unbounded gain (`y4` jointly forced, Theorem 108). -/
noncomputable def s108c_D7716603_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := ∅, Pd := {some 3},
         α := fun v => if v = some 2 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else (v, v),
         Gv := {(some 3, some 2), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 3, some 2), (some 4,
             some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7716603_1 : s108Sharp (s017codeFrame 5 7716603) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7716603_1, ?_⟩
  set D := s108c_D7716603_1 with hD
  have hf : s088Forced (s017codeFrame 5 7716603) ({some 2, some 3,
      some 4} : Finset V5) = {some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7716603`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 2; gain `γ(3, 2)`. -/
noncomputable def s108c_D7716603_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 3, some 2), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7716603_2 : s108Sharp (s017codeFrame 5 7716603) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7716603_2, ?_⟩
  set D := s108c_D7716603_2 with hD
  have hf : s088Forced (s017codeFrame 5 7716603) ({some 0, some 2, some 3,
      some 4} : Finset V5) = {some 0, some 2, some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        exact Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 3) - D.ccnt (some 3) = 3 := by decide
        have hi : (D.pins' (s017codeFrame 5 7716603) {some 0, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `7716603`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4). -/
lemma s108c_crude7716603_3 : s088Crude (s017codeFrame 5 7716603) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7716603`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude7716603_4 : s088Crude (s017codeFrame 5 7716603) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7716603`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7716603 : s108Criterion (s017codeFrame 5 7716603) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7716603_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7716603_2))
    · exact Or.inl s108c_crude7716603_3
    · exact Or.inl s108c_crude7716603_4)

/-! ## Class `7839483` -/

/-- Class `7839483`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` paid; cost 1; unbounded gain (`y4` jointly forced, Theorem 108). -/
noncomputable def s108c_D7839483_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := ∅, Pd := {some 3},
         α := fun v => if v = some 2 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else (v, v),
         Gv := {(some 2, some 3), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7839483_1 : s108Sharp (s017codeFrame 5 7839483) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7839483_1, ?_⟩
  set D := s108c_D7839483_1 with hD
  have hf : s088Forced (s017codeFrame 5 7839483) ({some 2, some 3,
      some 4} : Finset V5) = {some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7839483`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 1; gain `γ(2, 1)`. -/
noncomputable def s108c_D7839483_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 2, some 3), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7839483_2 : s108Sharp (s017codeFrame 5 7839483) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7839483_2, ?_⟩
  set D := s108c_D7839483_2 with hD
  have hf : s088Forced (s017codeFrame 5 7839483) ({some 0, some 2, some 3,
      some 4} : Finset V5) = {some 0, some 2, some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 3) - D.ccnt (some 3) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7839483) {some 0, some 2, some 3,
            some 4} (some 3)).card = 1 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `7839483`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4). -/
lemma s108c_crude7839483_3 : s088Crude (s017codeFrame 5 7839483) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7839483`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude7839483_4 : s088Crude (s017codeFrame 5 7839483) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7839483`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7839483 : s108Criterion (s017codeFrame 5 7839483) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7839483_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7839483_2))
    · exact Or.inl s108c_crude7839483_3
    · exact Or.inl s108c_crude7839483_4)

/-! ## Class `7843579` -/

/-- Class `7843579`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` paid; cost 1; unbounded gain (`y4` jointly forced, Theorem 108). -/
noncomputable def s108c_D7843579_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := ∅, Pd := {some 3},
         α := fun v => if v = some 2 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else (v, v),
         Gv := {(some 2, some 2), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7843579_1 : s108Sharp (s017codeFrame 5 7843579) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7843579_1, ?_⟩
  set D := s108c_D7843579_1 with hD
  have hf : s088Forced (s017codeFrame 5 7843579) ({some 2, some 3,
      some 4} : Finset V5) = {some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 2} := by decide
        have hd : D.d.dcnt (some 2) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

set_option maxRecDepth 100000 in
/-- Class `7843579`: `{y1, y3, y4, y5}` is crudely bounded (pendants y1 → y3). -/
lemma s108c_crude7843579_2 : s088Crude (s017codeFrame 5 7843579) ({some 0, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0} (s091α1 (some 0) (some 2))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7843579`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4, y3 → y5). -/
lemma s108c_crude7843579_3 : s088Crude (s017codeFrame 5 7843579) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1, some 2} (s091α2 (some 1) (some 3) (some 2) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7843579`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude7843579_4 : s088Crude (s017codeFrame 5 7843579) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7843579`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7843579 : s108Criterion (s017codeFrame 5 7843579) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7843579_1))
    · exact Or.inl s108c_crude7843579_2
    · exact Or.inl s108c_crude7843579_3
    · exact Or.inl s108c_crude7843579_4)

/-! ## Class `7847675` -/

/-- Class `7847675`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` paid; cost 2; unbounded gain (`y4` jointly forced, Theorem 108). -/
noncomputable def s108c_D7847675_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := ∅, Pd := {some 3},
         α := fun v => if v = some 2 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else (v, v),
         Gv := {(some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7847675_1 : s108Sharp (s017codeFrame 5 7847675) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7847675_1, ?_⟩
  set D := s108c_D7847675_1 with hD
  have hf : s088Forced (s017codeFrame 5 7847675) ({some 2, some 3,
      some 4} : Finset V5) = {some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by s108c_dec,
          by rw [s108c_lg4]; rfl⟩))))
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7847675`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D7847675_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7847675_2 : s108Sharp (s017codeFrame 5 7847675) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7847675_2, ?_⟩
  set D := s108c_D7847675_2 with hD
  have hf : s088Forced (s017codeFrame 5 7847675) ({some 0, some 2, some 3,
      some 4} : Finset V5) = {some 0, some 2, some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        exact Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 3) - D.ccnt (some 3) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7847675) {some 0, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `7847675`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4, y3 → y5). -/
lemma s108c_crude7847675_3 : s088Crude (s017codeFrame 5 7847675) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1, some 2} (s091α2 (some 1) (some 3) (some 2) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

/-- Class `7847675`, `{y1, y2, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`,
`y2` a pendant of `y4`, `y3` a leaf of `y5`, `y4` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D7847675_4 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0, some 1}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 1 then some 3 else if v = some 2
             then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 1 then (some 1,
             some 3) else if v = some 2 then (some 2, some 4) else (v, v),
         Gv := {(some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7847675_4 : s108Sharp (s017codeFrame 5 7847675) (1 / 2) ({some 0, some 1, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7847675_4, ?_⟩
  set D := s108c_D7847675_4 with hD
  have hf : s088Forced (s017codeFrame 5 7847675) ({some 0, some 1, some 2, some 3,
      some 4} : Finset V5) = {some 0, some 1, some 2, some 3, some 4} := by s108c_dec
  exact
    { core_sub := by rw [hf]; decide
      cycles := by s108c_dec
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := s108c_injOn (by decide)
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      free := by s108c_dec
      reserved := Or.inl rfl
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        exact Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 3) - D.ccnt (some 3) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7847675) {some 0, some 1, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- **Class `7847675`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7847675 : s108Criterion (s017codeFrame 5 7847675) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7847675_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7847675_2))
    · exact Or.inl s108c_crude7847675_3
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7847675_4)))

end Modal.Random
