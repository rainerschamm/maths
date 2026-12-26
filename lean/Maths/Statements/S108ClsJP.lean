import Maths.Statements.S108ClsTools

/-!
# `cor:joint-pairs`: the refined criterion for eleven six-point classes

Monograph chapter 5, section "Refinements of the criterion", `cor:joint-pairs` (book
Corollary 5.23, after Theorem 109); `thesis/statements/109-joint-pairs.md`.

**Verified** (`p = 1/2`, frames `s017codeFrame 5 c`, `y_i = some (i - 1)`): for each of the
eleven classes 3534327, 3796471, 3923451, 7712247, 7978747, 8101371, 8109757, 8232699, 8240891,
16097019, 16105211, `s108Criterion (s017codeFrame 5 c) (1 / 2)` (`s108c_crit<c>`). Every proper
set is excluded (by `decide`) except four, which are:

* the set of the joint pair (`{y3, y4, y5}`, in 8109757 `{y2, y4, y5}`): the core point without
  a loop with two leaves, both capped by large points, cost `3 log_2 3` (Theorem 109 (1)); the
  two leaves form a joint pair with a reserved absent arrow between them ((G1); in 8109757 the
  two absent loops, (G2)), so the gain is unbounded (Theorem 109 (2));
* `{y1, y3, y4, y5}`: one leaf with a pendant `y1` and a paid point, requirement (S) with cost
  `1` against `γ(2, 1)` or `γ(2, 2) ≥ 2`, or cost `2` against `γ(2, 2)`, `γ(2, 3) > 2`; crudely
  bounded in 3796471, excluded in 8109757;
* `{y2, y3, y4, y5}`: crudely bounded, except in 8232699, 8240891, 16097019, 16105211 where it
  is sharply bounded (leaf `y4`, pendant `y2 → y4`, paid `y3`, (S) as above);
* `{y1, …, y5}` (and `{y1, y2, y4, y5}` in 8109757): crudely bounded.

The data of each sharp set is in the docstring of its `s108c_D<c>_<k>`. The sets and the data
were found by a reimplementation of `CentralFrames.criterionRule` (scratch script, not kept);
all conditions are checked by `decide +kernel` except the real-number ones
(`S108ClsTools.lean`).

**Not formalised.** The two classes 8101627 and 8363771 of the corollary are done in
`S091Add.lean` (Theorem 91 with the addendum). Only `p = 1/2`.

Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.Random

open Finset

/-- The points of a six-point frame. -/
local notation "V5" => Option (Fin 5)

/-! ## Class `3534327` -/

/-- Class `3534327`, `{y3, y4, y5}`: core `{y3}`; `y4` a leaf of `y3`,
`y5` a leaf of `y3`; the reserved pair `y4 ↛ y5` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D3534327_1 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 3 then some 2 else if v = some 4 then some 2 else v,
         own := fun v => if v = some 3 then (some 3, some 2) else if v = some 4 then (some 4,
             some 2) else (v, v),
         Gv := {(some 4, some 3), (some 4, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 3, some 4)}

set_option maxRecDepth 100000 in
lemma s108c_sharp3534327_1 : s108Sharp (s017codeFrame 5 3534327) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D3534327_1, ?_⟩
  set D := s108c_D3534327_1 with hD
  have hf : s088Forced (s017codeFrame 5 3534327) ({some 2, some 3,
      some 4} : Finset V5) = {some 2} := by s108c_dec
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
      reserved := Or.inr ⟨rfl, some 3, some 4, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hc : (s090leaves D.d.Lf D.d.α (some 2)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `3534327`, `{y1, y3, y4, y5}`: core `{y3}`; `y1` a pendant of `y4`, `y4` a leaf of `y3`,
`y5` paid; cost 1; gain `γ(2, 2)`. -/
noncomputable def s108c_D3534327_2 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 3 else if v = some 3 then some 2 else v,
         own := fun v => if v = some 0 then (some 0, some 3) else if v = some 3 then (some 3,
             some 2) else (v, v),
         Gv := {(some 3, some 4), (some 4, some 2), (some 4, some 3)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp3534327_2 : s108Sharp (s017codeFrame 5 3534327) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D3534327_2, ?_⟩
  set D := s108c_D3534327_2 with hD
  have hf : s088Forced (s017codeFrame 5 3534327) ({some 0, some 2, some 3,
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
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 2) = {some 3} := by decide
        have hd : D.d.dcnt (some 3) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 3534327) {some 0, some 2, some 3,
            some 4} (some 4)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `3534327`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude3534327_3 : s088Crude (s017codeFrame 5 3534327) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `3534327`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y4, y2 → y5). -/
lemma s108c_crude3534327_4 : s088Crude (s017codeFrame 5 3534327) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `3534327`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit3534327 : s108Criterion (s017codeFrame 5 3534327) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp3534327_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp3534327_2))
    · exact Or.inl s108c_crude3534327_3
    · exact Or.inl s108c_crude3534327_4)

/-! ## Class `3796471` -/

/-- Class `3796471`, `{y3, y4, y5}`: core `{y3}`; `y4` a leaf of `y3`,
`y5` a leaf of `y3`; the reserved pair `y5 ↛ y4` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D3796471_1 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 3 then some 2 else if v = some 4 then some 2 else v,
         own := fun v => if v = some 3 then (some 3, some 2) else if v = some 4 then (some 4,
             some 2) else (v, v),
         Gv := {(some 3, some 3), (some 4, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 4, some 3)}

set_option maxRecDepth 100000 in
lemma s108c_sharp3796471_1 : s108Sharp (s017codeFrame 5 3796471) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D3796471_1, ?_⟩
  set D := s108c_D3796471_1 with hD
  have hf : s088Forced (s017codeFrame 5 3796471) ({some 2, some 3,
      some 4} : Finset V5) = {some 2} := by s108c_dec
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
      reserved := Or.inr ⟨rfl, some 4, some 3, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hc : (s090leaves D.d.Lf D.d.α (some 2)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

set_option maxRecDepth 100000 in
/-- Class `3796471`: `{y1, y3, y4, y5}` is crudely bounded (pendants y1 → y4). -/
lemma s108c_crude3796471_2 : s088Crude (s017codeFrame 5 3796471) ({some 0, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0} (s091α1 (some 0) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `3796471`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude3796471_3 : s088Crude (s017codeFrame 5 3796471) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `3796471`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y4, y2 → y5). -/
lemma s108c_crude3796471_4 : s088Crude (s017codeFrame 5 3796471) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `3796471`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit3796471 : s108Criterion (s017codeFrame 5 3796471) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp3796471_1))
    · exact Or.inl s108c_crude3796471_2
    · exact Or.inl s108c_crude3796471_3
    · exact Or.inl s108c_crude3796471_4)

/-! ## Class `3923451` -/

/-- Class `3923451`, `{y3, y4, y5}`: core `{y4}`; `y3` a leaf of `y4`,
`y5` a leaf of `y4`; the reserved pair `y5 ↛ y3` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D3923451_1 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 3 else if v = some 4 then some 3 else v,
         own := fun v => if v = some 2 then (some 2, some 3) else if v = some 4 then (some 4,
             some 3) else (v, v),
         Gv := {(some 4, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 4, some 2)}

set_option maxRecDepth 100000 in
lemma s108c_sharp3923451_1 : s108Sharp (s017codeFrame 5 3923451) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D3923451_1, ?_⟩
  set D := s108c_D3923451_1 with hD
  have hf : s088Forced (s017codeFrame 5 3923451) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 4, some 2, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 3)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `3923451`, `{y1, y3, y4, y5}`: core `{y4}`; `y1` a pendant of `y3`, `y3` a leaf of `y4`,
`y5` paid; cost 2; gain `γ(2, 3)`. -/
noncomputable def s108c_D3923451_2 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 3 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 3) else (v, v),
         Gv := {(some 4, some 2), (some 4, some 3)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp3923451_2 : s108Sharp (s017codeFrame 5 3923451) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D3923451_2, ?_⟩
  set D := s108c_D3923451_2 with hD
  have hf : s088Forced (s017codeFrame 5 3923451) ({some 0, some 2, some 3,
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
        exact Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 3} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 3923451) {some 0, some 2, some 3,
            some 4} (some 4)).card = 3 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `3923451`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude3923451_3 : s088Crude (s017codeFrame 5 3923451) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `3923451`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y5). -/
lemma s108c_crude3923451_4 : s088Crude (s017codeFrame 5 3923451) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `3923451`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit3923451 : s108Criterion (s017codeFrame 5 3923451) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp3923451_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp3923451_2))
    · exact Or.inl s108c_crude3923451_3
    · exact Or.inl s108c_crude3923451_4)

/-! ## Class `7712247` -/

/-- Class `7712247`, `{y3, y4, y5}`: core `{y3}`; `y4` a leaf of `y3`,
`y5` a leaf of `y3`; the reserved pair `y4 ↛ y5` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D7712247_1 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 3 then some 2 else if v = some 4 then some 2 else v,
         own := fun v => if v = some 3 then (some 3, some 2) else if v = some 4 then (some 2,
             some 4) else (v, v),
         Gv := {(some 4, some 3), (some 4, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 3, some 4)}

set_option maxRecDepth 100000 in
lemma s108c_sharp7712247_1 : s108Sharp (s017codeFrame 5 7712247) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7712247_1, ?_⟩
  set D := s108c_D7712247_1 with hD
  have hf : s088Forced (s017codeFrame 5 7712247) ({some 2, some 3,
      some 4} : Finset V5) = {some 2} := by s108c_dec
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
      reserved := Or.inr ⟨rfl, some 3, some 4, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
      reserved_own := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      coupled := by decide
      paid_two := by decide
      cost := by
        intro t ht
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hc : (s090leaves D.d.Lf D.d.α (some 2)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7712247`, `{y1, y3, y4, y5}`: core `{y3}`; `y1` a pendant of `y4`, `y4` a leaf of `y3`,
`y5` paid; cost 1; gain `γ(2, 1)`. -/
noncomputable def s108c_D7712247_2 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 3 else if v = some 3 then some 2 else v,
         own := fun v => if v = some 0 then (some 0, some 3) else if v = some 3 then (some 3,
             some 2) else (v, v),
         Gv := {(some 2, some 4), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 2, some 4)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7712247_2 : s108Sharp (s017codeFrame 5 7712247) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7712247_2, ?_⟩
  set D := s108c_D7712247_2 with hD
  have hf : s088Forced (s017codeFrame 5 7712247) ({some 0, some 2, some 3,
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
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        rw [hR, Finset.mem_singleton] at ht
        subst ht
        have hl : s090leaves D.d.Lf D.d.α (some 2) = {some 3} := by decide
        have hd : D.d.dcnt (some 3) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7712247) {some 0, some 2, some 3,
            some 4} (some 4)).card = 1 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `7712247`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude7712247_3 : s088Crude (s017codeFrame 5 7712247) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7712247`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y4, y2 → y5). -/
lemma s108c_crude7712247_4 : s088Crude (s017codeFrame 5 7712247) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7712247`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7712247 : s108Criterion (s017codeFrame 5 7712247) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7712247_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7712247_2))
    · exact Or.inl s108c_crude7712247_3
    · exact Or.inl s108c_crude7712247_4)

/-! ## Class `7978747` -/

/-- Class `7978747`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` a leaf of `y5`; the reserved pair `y4 ↛ y3` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D7978747_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 4,
             some 3) else (v, v),
         Gv := {(some 3, some 3)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 3, some 2)}

set_option maxRecDepth 100000 in
lemma s108c_sharp7978747_1 : s108Sharp (s017codeFrame 5 7978747) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7978747_1, ?_⟩
  set D := s108c_D7978747_1 with hD
  have hf : s088Forced (s017codeFrame 5 7978747) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 3, some 2, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 4)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7978747`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D7978747_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 3, some 2), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7978747_2 : s108Sharp (s017codeFrame 5 7978747) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7978747_2, ?_⟩
  set D := s108c_D7978747_2 with hD
  have hf : s088Forced (s017codeFrame 5 7978747) ({some 0, some 2, some 3,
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
        have hi : (D.pins' (s017codeFrame 5 7978747) {some 0, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `7978747`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4). -/
lemma s108c_crude7978747_3 : s088Crude (s017codeFrame 5 7978747) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `7978747`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude7978747_4 : s088Crude (s017codeFrame 5 7978747) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7978747`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7978747 : s108Criterion (s017codeFrame 5 7978747) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7978747_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7978747_2))
    · exact Or.inl s108c_crude7978747_3
    · exact Or.inl s108c_crude7978747_4)

/-! ## Class `8101371` -/

/-- Class `8101371`, `{y3, y4, y5}`: core `{y4}`; `y3` a leaf of `y4`,
`y5` a leaf of `y4`; the reserved pair `y3 ↛ y5` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D8101371_1 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 3 else if v = some 4 then some 3 else v,
         own := fun v => if v = some 2 then (some 2, some 3) else if v = some 4 then (some 4,
             some 3) else (v, v),
         Gv := {(some 4, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 2, some 4)}

set_option maxRecDepth 100000 in
lemma s108c_sharp8101371_1 : s108Sharp (s017codeFrame 5 8101371) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8101371_1, ?_⟩
  set D := s108c_D8101371_1 with hD
  have hf : s088Forced (s017codeFrame 5 8101371) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 2, some 4, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 3)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `8101371`, `{y1, y3, y4, y5}`: core `{y4}`; `y1` a pendant of `y3`, `y3` a leaf of `y4`,
`y5` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D8101371_2 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 3 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 3) else (v, v),
         Gv := {(some 2, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 2, some 4)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp8101371_2 : s108Sharp (s017codeFrame 5 8101371) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8101371_2, ?_⟩
  set D := s108c_D8101371_2 with hD
  have hf : s088Forced (s017codeFrame 5 8101371) ({some 0, some 2, some 3,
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
        exact Or.inr (Or.inr (Or.inl ⟨some 2, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 3} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 8101371) {some 0, some 2, some 3,
            some 4} (some 4)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `8101371`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y5). -/
lemma s108c_crude8101371_3 : s088Crude (s017codeFrame 5 8101371) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `8101371`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y5). -/
lemma s108c_crude8101371_4 : s088Crude (s017codeFrame 5 8101371) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `8101371`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit8101371 : s108Criterion (s017codeFrame 5 8101371) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8101371_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8101371_2))
    · exact Or.inl s108c_crude8101371_3
    · exact Or.inl s108c_crude8101371_4)

/-! ## Class `8109757` -/

/-- Class `8109757`, `{y2, y4, y5}`: core `{y4}`; `y2` a leaf of `y4`,
`y5` a leaf of `y4`; the reserved pairs `y2 ↛ y2`, `y5 ↛ y5` of a joint pair (Theorem 109); cost `3
log_2 3` (Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D8109757_1 : S108Data V5 where
  d := { R0 := {some 3}, σ := Equiv.refl _, Lf := {some 1, some 4}, U := ∅, Pd := ∅,
         α := fun v => if v = some 1 then some 3 else if v = some 4 then some 3 else v,
         own := fun v => if v = some 1 then (some 1, some 3) else if v = some 4 then (some 4,
             some 3) else (v, v),
         Gv := ∅,
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 1, some 1), (some 4, some 4)}

set_option maxRecDepth 100000 in
lemma s108c_sharp8109757_1 : s108Sharp (s017codeFrame 5 8109757) (1 / 2) ({some 1, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8109757_1, ?_⟩
  set D := s108c_D8109757_1 with hD
  have hf : s088Forced (s017codeFrame 5 8109757) ({some 1, some 3,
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
      reserved := Or.inr ⟨rfl, some 1, some 4, by s108c_dec, Or.inr ⟨rfl, by decide, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 3)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

set_option maxRecDepth 100000 in
/-- Class `8109757`: `{y1, y2, y4, y5}` is crudely bounded (pendants y1 → y2, y5 → y4). -/
lemma s108c_crude8109757_2 : s088Crude (s017codeFrame 5 8109757) ({some 0, some 1, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 4} (s091α2 (some 0) (some 1) (some 4) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `8109757`: `{y2, y3, y4, y5}` is crudely bounded (pendants y2 → y4, y3 → y5). -/
lemma s108c_crude8109757_3 : s088Crude (s017codeFrame 5 8109757) ({some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 1, some 2} (s091α2 (some 1) (some 3) (some 2) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- Class `8109757`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y2, y3 → y5). -/
lemma s108c_crude8109757_4 : s088Crude (s017codeFrame 5 8109757) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 2} (s091α2 (some 0) (some 1) (some 2) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `8109757`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit8109757 : s108Criterion (s017codeFrame 5 8109757) (1 / 2) :=
  s108c_crit_of [({some 1, some 3, some 4} : Finset V5), ({some 0, some 1, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8109757_1))
    · exact Or.inl s108c_crude8109757_2
    · exact Or.inl s108c_crude8109757_3
    · exact Or.inl s108c_crude8109757_4)

/-! ## Class `8232699` -/

/-- Class `8232699`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` a leaf of `y5`; the reserved pair `y3 ↛ y4` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D8232699_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 4,
             some 3) else (v, v),
         Gv := {(some 3, some 2)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 2, some 3)}

set_option maxRecDepth 100000 in
lemma s108c_sharp8232699_1 : s108Sharp (s017codeFrame 5 8232699) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8232699_1, ?_⟩
  set D := s108c_D8232699_1 with hD
  have hf : s088Forced (s017codeFrame 5 8232699) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 2, some 3, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 4)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `8232699`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 1; gain `γ(2, 1)`. -/
noncomputable def s108c_D8232699_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 2, some 3), (some 3, some 2), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp8232699_2 : s108Sharp (s017codeFrame 5 8232699) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8232699_2, ?_⟩
  set D := s108c_D8232699_2 with hD
  have hf : s088Forced (s017codeFrame 5 8232699) ({some 0, some 2, some 3,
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
        have hi : (D.pins' (s017codeFrame 5 8232699) {some 0, some 2, some 3,
            some 4} (some 3)).card = 1 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

/-- Class `8232699`, `{y2, y3, y4, y5}`: core `{y5}`; `y2` a pendant of `y4`, `y3` paid,
`y4` a leaf of `y5`; cost 1; gain `γ(2, 2)`. -/
noncomputable def s108c_D8232699_3 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 3}, U := {some 1}, Pd := {some 2},
         α := fun v => if v = some 1 then some 3 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 1 then (some 1, some 3) else if v = some 3 then (some 4,
             some 3) else (v, v),
         Gv := {(some 2, some 3), (some 2, some 4), (some 3, some 2)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp8232699_3 : s108Sharp (s017codeFrame 5 8232699) (1 / 2) ({some 1, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8232699_3, ?_⟩
  set D := s108c_D8232699_3 with hD
  have hf : s088Forced (s017codeFrame 5 8232699) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 3, some 4} := by s108c_dec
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
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 3} := by decide
        have hd : D.d.dcnt (some 3) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 2) - D.ccnt (some 2) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 8232699) {some 1, some 2, some 3,
            some 4} (some 2)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 2} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `8232699`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude8232699_4 : s088Crude (s017codeFrame 5 8232699) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `8232699`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit8232699 : s108Criterion (s017codeFrame 5 8232699) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8232699_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8232699_2))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8232699_3))
    · exact Or.inl s108c_crude8232699_4)

/-! ## Class `8240891` -/

/-- Class `8240891`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` a leaf of `y5`; the reserved pair `y4 ↛ y3` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D8240891_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 4,
             some 3) else (v, v),
         Gv := ∅,
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 3, some 2)}

set_option maxRecDepth 100000 in
lemma s108c_sharp8240891_1 : s108Sharp (s017codeFrame 5 8240891) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8240891_1, ?_⟩
  set D := s108c_D8240891_1 with hD
  have hf : s088Forced (s017codeFrame 5 8240891) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 3, some 2, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 4)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `8240891`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D8240891_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 3, some 2), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp8240891_2 : s108Sharp (s017codeFrame 5 8240891) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8240891_2, ?_⟩
  set D := s108c_D8240891_2 with hD
  have hf : s088Forced (s017codeFrame 5 8240891) ({some 0, some 2, some 3,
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
        have hi : (D.pins' (s017codeFrame 5 8240891) {some 0, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

/-- Class `8240891`, `{y2, y3, y4, y5}`: core `{y5}`; `y2` a pendant of `y4`, `y3` paid,
`y4` a leaf of `y5`; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D8240891_3 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 3}, U := {some 1}, Pd := {some 2},
         α := fun v => if v = some 1 then some 3 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 1 then (some 1, some 3) else if v = some 3 then (some 4,
             some 3) else (v, v),
         Gv := {(some 2, some 4), (some 3, some 2)},
         rcv := fun e => if e ∈ ({(some 3, some 2)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp8240891_3 : s108Sharp (s017codeFrame 5 8240891) (1 / 2) ({some 1, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D8240891_3, ?_⟩
  set D := s108c_D8240891_3 with hD
  have hf : s088Forced (s017codeFrame 5 8240891) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 3, some 4} := by s108c_dec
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
        exact Or.inr (Or.inr (Or.inl ⟨some 3, by decide, by rw [hf]; decide,
          ⟨some 1, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 2) - D.ccnt (some 2) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 8240891) {some 1, some 2, some 3,
            some 4} (some 2)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 2} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `8240891`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude8240891_4 : s088Crude (s017codeFrame 5 8240891) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `8240891`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit8240891 : s108Criterion (s017codeFrame 5 8240891) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8240891_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8240891_2))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp8240891_3))
    · exact Or.inl s108c_crude8240891_4)

/-! ## Class `16097019` -/

/-- Class `16097019`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` a leaf of `y5`; the reserved pair `y3 ↛ y4` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D16097019_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 3,
             some 4) else (v, v),
         Gv := {(some 3, some 2)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 2, some 3)}

set_option maxRecDepth 100000 in
lemma s108c_sharp16097019_1 : s108Sharp (s017codeFrame 5 16097019) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16097019_1, ?_⟩
  set D := s108c_D16097019_1 with hD
  have hf : s088Forced (s017codeFrame 5 16097019) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 2, some 3, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 4)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `16097019`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 1; gain `γ(2, 2)`. -/
noncomputable def s108c_D16097019_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 2, some 3), (some 3, some 2), (some 3, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp16097019_2 : s108Sharp (s017codeFrame 5 16097019) (1 / 2) ({some 0, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16097019_2, ?_⟩
  set D := s108c_D16097019_2 with hD
  have hf : s088Forced (s017codeFrame 5 16097019) ({some 0, some 2, some 3,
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
        have hi : (D.pins' (s017codeFrame 5 16097019) {some 0, some 2, some 3,
            some 4} (some 3)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

/-- Class `16097019`, `{y2, y3, y4, y5}`: core `{y5}`; `y2` a pendant of `y4`, `y3` paid,
`y4` a leaf of `y5`; cost 1; gain `γ(2, 2)`. -/
noncomputable def s108c_D16097019_3 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 3}, U := {some 1}, Pd := {some 2},
         α := fun v => if v = some 1 then some 3 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 1 then (some 1, some 3) else if v = some 3 then (some 3,
             some 4) else (v, v),
         Gv := {(some 2, some 3), (some 2, some 4), (some 3, some 2)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 1 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp16097019_3 : s108Sharp (s017codeFrame 5 16097019) (1 / 2) ({some 1, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16097019_3, ?_⟩
  set D := s108c_D16097019_3 with hD
  have hf : s088Forced (s017codeFrame 5 16097019) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 3, some 4} := by s108c_dec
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
        have hl : s090leaves D.d.Lf D.d.α (some 4) = {some 3} := by decide
        have hd : D.d.dcnt (some 3) = 1 := by decide
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [s108c_theta_one _ hl hd]; norm_num
        · rw [s108c_theta_one _ hl hd, s108c_lg2]; rfl
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 2) - D.ccnt (some 2) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 16097019) {some 1, some 2, some 3,
            some 4} (some 2)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 2} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (1 : ℝ) < _
        exact lt_of_lt_of_le one_lt_two (s108c_gain_ge_two (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `16097019`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude16097019_4 : s088Crude (s017codeFrame 5 16097019) ({some 0, some 1, some 2,
    some 3, some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `16097019`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit16097019 : s108Criterion (s017codeFrame 5 16097019) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16097019_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16097019_2))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16097019_3))
    · exact Or.inl s108c_crude16097019_4)

/-! ## Class `16105211` -/

/-- Class `16105211`, `{y3, y4, y5}`: core `{y5}`; `y3` a leaf of `y5`,
`y4` a leaf of `y5`; the reserved pair `y4 ↛ y3` of a joint pair (Theorem 109); cost `3 log_2 3`
(Theorem 109 (1)); unbounded gain (a reserved joint pair). -/
noncomputable def s108c_D16105211_1 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 3,
             some 4) else (v, v),
         Gv := ∅,
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 3 * s090lg (1 - 1 / 2) 3 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := {(some 3, some 2)}

set_option maxRecDepth 100000 in
lemma s108c_sharp16105211_1 : s108Sharp (s017codeFrame 5 16105211) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16105211_1, ?_⟩
  set D := s108c_D16105211_1 with hD
  have hf : s088Forced (s017codeFrame 5 16105211) ({some 2, some 3,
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
      reserved := Or.inr ⟨rfl, some 3, some 2, by s108c_dec, Or.inl ⟨rfl, by decide⟩⟩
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
        have hc : (s090leaves D.d.Lf D.d.α (some 4)).card = 2 := by decide
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hc], by s108c_dec, by decide, ?_⟩))))
        rw [hc]; change (3 * s090lg (1 - 1 / 2) 3 : ℝ) = _; push_cast; norm_num
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `16105211`, `{y1, y3, y4, y5}`: core `{y5}`; `y1` a pendant of `y3`, `y3` a leaf of `y5`,
`y4` paid; cost 2; gain `γ(2, 3)`. -/
noncomputable def s108c_D16105211_2 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2}, U := {some 0}, Pd := {some 3},
         α := fun v => if v = some 0 then some 2 else if v = some 2 then some 4 else v,
         own := fun v => if v = some 0 then (some 0, some 2) else if v = some 2 then (some 2,
             some 4) else (v, v),
         Gv := {(some 3, some 2), (some 3, some 4)},
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp16105211_2 : s108Sharp (s017codeFrame 5 16105211) (1 / 2) ({some 0, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16105211_2, ?_⟩
  set D := s108c_D16105211_2 with hD
  have hf : s088Forced (s017codeFrame 5 16105211) ({some 0, some 2, some 3,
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
        have hi : (D.pins' (s017codeFrame 5 16105211) {some 0, some 2, some 3,
            some 4} (some 3)).card = 3 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

/-- Class `16105211`, `{y2, y3, y4, y5}`: core `{y5}`; `y2` a pendant of `y4`, `y3` paid,
`y4` a leaf of `y5`; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D16105211_3 : S108Data V5 where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 3}, U := {some 1}, Pd := {some 2},
         α := fun v => if v = some 1 then some 3 else if v = some 3 then some 4 else v,
         own := fun v => if v = some 1 then (some 1, some 3) else if v = some 3 then (some 3,
             some 4) else (v, v),
         Gv := {(some 2, some 4), (some 3, some 2)},
         rcv := fun e => if e ∈ ({(some 3, some 2)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp16105211_3 : s108Sharp (s017codeFrame 5 16105211) (1 / 2) ({some 1, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16105211_3, ?_⟩
  set D := s108c_D16105211_3 with hD
  have hf : s088Forced (s017codeFrame 5 16105211) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 3, some 4} := by s108c_dec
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
        exact Or.inr (Or.inr (Or.inl ⟨some 3, by decide, by rw [hf]; decide,
          ⟨some 1, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 4} := by decide
        have he : D.d.dcnt (some 2) - D.ccnt (some 2) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 16105211) {some 1, some 2, some 3,
            some 4} (some 2)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 2} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

set_option maxRecDepth 100000 in
/-- Class `16105211`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y3, y2 → y4). -/
lemma s108c_crude16105211_4 : s088Crude (s017codeFrame 5 16105211) ({some 0, some 1, some 2,
    some 3, some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `16105211`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit16105211 : s108Criterion (s017codeFrame 5 16105211) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16105211_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16105211_2))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp16105211_3))
    · exact Or.inl s108c_crude16105211_4)

end Modal.Random
