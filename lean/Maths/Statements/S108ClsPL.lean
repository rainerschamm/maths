import Maths.Statements.S108ClsTools

/-!
# `cor:pinned-leaves` and `cor:pinning-families`: the refined criterion for three classes

Monograph chapter 5, section "Refinements of the criterion", `cor:pinned-leaves` (book
Corollary 5.27, after Theorem 110) and `cor:pinning-families` (book Corollary 5.30, after
Theorem 144); `thesis/statements/110-pinned-leaves.md`, `144-merged-leaves-as-pins.md`.

**Verified** (`p = 1/2`, frames `s017codeFrame 5 c`, `y_i = some (i - 1)`):
`s108Criterion (s017codeFrame 5 c) (1 / 2)` for `c = 7728631, 16236157, 4126639`.

* 7728631 (the book's proof): `{y2, y3, y4, y5}` with the core `{y3, y5}`, the leaf `y2` of
  `y5`, `y5` coupled to the paid point `y4` (Theorem 110 (1)): cost `0`, gain `γ(3 - 1, 2 - 1)`;
  `{y3, y4, y5}` with the core `y3`, the leaf `y4` capped by the large point `y1` (cost `2`,
  Theorem 108 (1)) and the free partner `y5` of `y4` (Theorem 110 (2), unbounded gain);
  `{y1, y3, y4, y5}` (leaf `y4` with the pendant `y1`, paid `y5`: cost `2` against
  `γ(2, 2) > 2`); `{y1, …, y5}` crudely bounded; all other sets excluded.
* 16236157 and 4126639 (the book's proof for 16236157; 4126639 is the same up to renaming): the
  set of the four points other than the host (`{y2, …, y5}`) is sharply bounded with pinning
  families (`s144Sharp`): the core point without a loop has the two merged leaves (cost
  `log_2 ζ_2 = log_2 (27/4)`), the paid point has the given family of two pairs (`e = 2`,
  `J = 1`), one pin and the pinning family of the two merged leaves, so `i = 3` and
  `log_2 (27/4) < γ(2, 3)` (`s108c_merged_gain`); `{y1, …, y5}` is crudely bounded; all other
  sets are excluded.

The data were found by a reimplementation of `CentralFrames.criterionRule` (scratch script, not
kept); all conditions are checked by `decide +kernel` except the real-number ones
(`S108ClsTools.lean`).

**Not formalised.** Only `p = 1/2`.

Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.Random

open Finset

/-- The points of a six-point frame. -/
local notation "V5" => Option (Fin 5)

/-! ## Class `7728631` -/

/-- Class `7728631`, `{y3, y4, y5}`: core `{y3}`; `y4` a leaf of `y3`,
`y5` a free partner of `y4`; cost 2; unbounded gain (a free partner, Theorem 110). -/
noncomputable def s108c_D7728631_1 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3}, U := ∅, Pd := ∅,
         α := fun v => if v = some 3 then some 2 else v,
         own := fun v => if v = some 3 then (some 3, some 2) else (v, v),
         Gv := ∅,
         rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := {some 4}
  fp := fun v => if v = some 4 then some 3 else v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7728631_1 : s108Sharp (s017codeFrame 5 7728631) (1 / 2) ({some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7728631_1, ?_⟩
  set D := s108c_D7728631_1 with hD
  have hf : s088Forced (s017codeFrame 5 7728631) ({some 2, some 3,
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
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨some 3, by decide, by s108c_dec,
          by rw [s108c_lg4]; rfl⟩))))
      req := Or.inl (by unfold S108Data.Unbounded; s108c_dec) }

/-- Class `7728631`, `{y1, y3, y4, y5}`: core `{y3}`; `y1` a pendant of `y4`, `y4` a leaf of `y3`,
`y5` paid; cost 2; gain `γ(2, 2)`. -/
noncomputable def s108c_D7728631_2 : S108Data V5 where
  d := { R0 := {some 2}, σ := Equiv.refl _, Lf := {some 3}, U := {some 0}, Pd := {some 4},
         α := fun v => if v = some 0 then some 3 else if v = some 3 then some 2 else v,
         own := fun v => if v = some 0 then (some 0, some 3) else if v = some 3 then (some 3,
             some 2) else (v, v),
         Gv := {(some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 3, some 4)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 2 }
  Fr := ∅
  fp := fun v => v
  Cp := ∅
  cpl := fun v => v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7728631_2 : s108Sharp (s017codeFrame 5 7728631) (1 / 2) ({some 0, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7728631_2, ?_⟩
  set D := s108c_D7728631_2 with hD
  have hf : s088Forced (s017codeFrame 5 7728631) ({some 0, some 2, some 3,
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
        exact Or.inr (Or.inr (Or.inl ⟨some 3, by decide, by rw [hf]; decide,
          ⟨some 0, by decide, by decide, by rw [hf]; decide⟩, by rw [s108c_lg4]; rfl⟩))
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        have he : D.d.dcnt (some 4) - D.ccnt (some 4) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7728631) {some 0, some 2, some 3,
            some 4} (some 4)).card = 2 := by decide
        rw [hR, show D.d.Pd = {some 4} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (2 : ℝ) < _
        exact s108c_gain_gt_two (by norm_num)) }

/-- Class `7728631`, `{y2, y3, y4, y5}`: core `{y3, y5}`; `y2` a leaf of `y5`,
`y4` paid; `y5` coupled to `y4` (Theorem 110); cost 0; gain `γ(2, 1)`. -/
noncomputable def s108c_D7728631_3 : S108Data V5 where
  d := { R0 := {some 2, some 4}, σ := Equiv.refl _, Lf := {some 1}, U := ∅, Pd := {some 3},
         α := fun v => if v = some 1 then some 4 else v,
         own := fun v => if v = some 1 then (some 1, some 4) else (v, v),
         Gv := {(some 3, some 2), (some 3, some 4), (some 4, some 3)},
         rcv := fun e => if e ∈ ({(some 4, some 3)} : Finset (V5 × V5)) then e.2 else e.1,
         Mg := ∅, rep := id, δ := fun _ => 0 }
  Fr := ∅
  fp := fun v => v
  Cp := {some 4}
  cpl := fun v => if v = some 4 then some 3 else v
  Rs := ∅

set_option maxRecDepth 100000 in
lemma s108c_sharp7728631_3 : s108Sharp (s017codeFrame 5 7728631) (1 / 2) ({some 1, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D7728631_3, ?_⟩
  set D := s108c_D7728631_3 with hD
  have hf : s088Forced (s017codeFrame 5 7728631) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 2, some 4} := by s108c_dec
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
        exact Or.inl ⟨by decide, rfl⟩
      req := Or.inr (by
        have hR : D.d.R0 \ D.Cp = {some 2} := by decide
        have he : D.d.dcnt (some 3) - D.ccnt (some 3) = 2 := by decide
        have hi : (D.pins' (s017codeFrame 5 7728631) {some 1, some 2, some 3,
            some 4} (some 3)).card = 1 := by decide
        rw [hR, show D.d.Pd = {some 3} from rfl, Finset.sum_singleton, Finset.sum_singleton, he, hi]
        change (0 : ℝ) < _
        exact lt_of_lt_of_le one_pos (s108c_gain_ge_one (by norm_num))) }

set_option maxRecDepth 100000 in
/-- Class `7728631`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y4, y2 → y5). -/
lemma s108c_crude7728631_4 : s088Crude (s017codeFrame 5 7728631) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 3) (some 1) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `7728631`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit7728631 : s108Criterion (s017codeFrame 5 7728631) (1 / 2) :=
  s108c_crit_of [({some 2, some 3, some 4} : Finset V5), ({some 0, some 2, some 3,
      some 4} : Finset V5), ({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1,
          some 2, some 3, some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7728631_1))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7728631_2))
    · exact Or.inr (Or.inr (Or.inr s108c_sharp7728631_3))
    · exact Or.inl s108c_crude7728631_4)

/-! ## Class `16236157` -/

/-- Class `16236157`, `{y2, y3, y4, y5}`: core {y5} with the merged leaves y3, y4; y2 paid with the
pinning family of the merged leaves; cost `log_2 ζ_2`, gain `γ(2, 1 + 2)`. -/
noncomputable def s108c_D16236157_1 : S090Data V5 where
  R0 := {some 4}
  σ := Equiv.refl _
  Lf := {some 2, some 3}
  U := ∅
  Pd := {some 1}
  α := fun v => if v = some 2 then some 4 else if v = some 3 then some 4 else v
  own := fun v => if v = some 2 then (some 2, some 4) else if v = some 3 then (some 3,
      some 4) else (v, v)
  Gv := {(some 1, some 2), (some 1, some 3)}
  rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1
  Mg := {some 4}
  rep := fun _ => some 2
  δ := fun _ => s090lg (1 - 1 / 2) (s090zeta 2)

set_option maxRecDepth 100000 in
lemma s108c_sharp16236157_1 : s144Sharp (s017codeFrame 5 16236157) (1 / 2) ({some 1, some 2,
    some 3, some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D16236157_1, ?_, ?_⟩
  · have hf : s088Forced (s017codeFrame 5 16236157) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 2, some 3, some 4} := by s108c_dec
    exact
      { core_sub := by rw [hf]; decide
        cycles := by s108c_dec
        roles := by decide
        disj_LU := by decide
        disj_LP := by decide
        disj_UP := by decide
        leaf := by decide
        pend := by decide
        pend_inj := s108c_injOn (by decide)
        pend_noReturn := s091_noReturn (by decide)
        own_mem := by decide
        own_abs := by decide
        given := by decide
        rcv_end := by decide
        rcv_ok := by rw [hf]; decide
        paid_two := by decide
        Mg_sub := by decide
        merged := by
          intro t ht
          rw [show s108c_D16236157_1.Mg = {some 4} from rfl, Finset.mem_singleton] at ht
          subst ht
          have hJ : s108c_D16236157_1.J (some 4) = 1 := by decide
          refine ⟨by decide, by rw [hf]; decide, by decide, ?_, by decide, by rw [hJ],
            by rw [hJ]; norm_num⟩
          intro e he
          rw [show s108c_D16236157_1.Gv = {(some 1, some 2), (some 1, some 3)} from rfl] at he
          fin_cases he
          · exact fun _ => ⟨by decide, fun h => absurd h (by decide), fun _ => by decide⟩
          · exact fun _ => ⟨by decide, fun h => absurd h (by decide), fun _ => by decide⟩
        cost := by
          intro t ht
          rw [show s108c_D16236157_1.R0 = {some 4} from rfl, Finset.mem_singleton] at ht
          subst ht
          have hc : (s090leaves s108c_D16236157_1.Lf s108c_D16236157_1.α (some 4)).card = 2
              := by decide
          exact Or.inl ⟨by decide, by rw [hc]; rfl⟩ }
  · have hp : (s108c_D16236157_1.pins (s017codeFrame 5 16236157) ({some 1, some 2, some 3,
      some 4} : Finset V5) (some 1)).card = 1 := by decide
    have hfam : s108c_D16236157_1.pinFam (s017codeFrame 5 16236157) (some 1) = 2 := by
      unfold S090Data.pinFam
      rw [Finset.filter_true_of_mem (by decide)]
      rw [show s108c_D16236157_1.Mg = {some 4} from rfl, Finset.sum_singleton]
      decide
    have hd : s108c_D16236157_1.dcnt (some 1) = 2 := by decide
    rw [show s108c_D16236157_1.R0 = {some 4} from rfl, show s108c_D16236157_1.Pd = {some 1} from
        rfl, Finset.sum_singleton,
      Finset.sum_singleton, hp, hfam, hd]
    exact s108c_merged_gain

set_option maxRecDepth 100000 in
/-- Class `16236157`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y2). -/
lemma s108c_crude16236157_2 : s088Crude (s017codeFrame 5 16236157) ({some 0, some 1, some 2,
    some 3, some 4} : Finset V5) :=
  s091_crude_of _ {some 0} (s091α1 (some 0) (some 1))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `16236157`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit16236157 : s108Criterion (s017codeFrame 5 16236157) (1 / 2) :=
  s108c_crit_of [({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1, some 2, some 3,
      some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl s108c_sharp16236157_1))
    · exact Or.inl s108c_crude16236157_2)

/-! ## Class `4126639` -/

/-- Class `4126639`, `{y2, y3, y4, y5}`: core {y2} with the merged leaves y3, y4; y5 paid with the
pinning family of the merged leaves; cost `log_2 ζ_2`, gain `γ(2, 1 + 2)`. -/
noncomputable def s108c_D4126639_1 : S090Data V5 where
  R0 := {some 1}
  σ := Equiv.refl _
  Lf := {some 2, some 3}
  U := ∅
  Pd := {some 4}
  α := fun v => if v = some 2 then some 1 else if v = some 3 then some 1 else v
  own := fun v => if v = some 2 then (some 2, some 1) else if v = some 3 then (some 3,
      some 1) else (v, v)
  Gv := {(some 4, some 2), (some 4, some 3)}
  rcv := fun e => if e ∈ (∅ : Finset (V5 × V5)) then e.2 else e.1
  Mg := {some 1}
  rep := fun _ => some 2
  δ := fun _ => s090lg (1 - 1 / 2) (s090zeta 2)

set_option maxRecDepth 100000 in
lemma s108c_sharp4126639_1 : s144Sharp (s017codeFrame 5 4126639) (1 / 2) ({some 1, some 2, some 3,
    some 4} : Finset V5) := by
  refine ⟨by s108c_dec, s108c_D4126639_1, ?_, ?_⟩
  · have hf : s088Forced (s017codeFrame 5 4126639) ({some 1, some 2, some 3,
      some 4} : Finset V5) = {some 1, some 2, some 3} := by s108c_dec
    exact
      { core_sub := by rw [hf]; decide
        cycles := by s108c_dec
        roles := by decide
        disj_LU := by decide
        disj_LP := by decide
        disj_UP := by decide
        leaf := by decide
        pend := by decide
        pend_inj := s108c_injOn (by decide)
        pend_noReturn := s091_noReturn (by decide)
        own_mem := by decide
        own_abs := by decide
        given := by decide
        rcv_end := by decide
        rcv_ok := by rw [hf]; decide
        paid_two := by decide
        Mg_sub := by decide
        merged := by
          intro t ht
          rw [show s108c_D4126639_1.Mg = {some 1} from rfl, Finset.mem_singleton] at ht
          subst ht
          have hJ : s108c_D4126639_1.J (some 1) = 1 := by decide
          refine ⟨by decide, by rw [hf]; decide, by decide, ?_, by decide, by rw [hJ],
            by rw [hJ]; norm_num⟩
          intro e he
          rw [show s108c_D4126639_1.Gv = {(some 4, some 2), (some 4, some 3)} from rfl] at he
          fin_cases he
          · exact fun _ => ⟨by decide, fun h => absurd h (by decide), fun _ => by decide⟩
          · exact fun _ => ⟨by decide, fun h => absurd h (by decide), fun _ => by decide⟩
        cost := by
          intro t ht
          rw [show s108c_D4126639_1.R0 = {some 1} from rfl, Finset.mem_singleton] at ht
          subst ht
          have hc : (s090leaves s108c_D4126639_1.Lf s108c_D4126639_1.α (some 1)).card = 2
              := by decide
          exact Or.inl ⟨by decide, by rw [hc]; rfl⟩ }
  · have hp : (s108c_D4126639_1.pins (s017codeFrame 5 4126639) ({some 1, some 2, some 3,
      some 4} : Finset V5) (some 4)).card = 1 := by decide
    have hfam : s108c_D4126639_1.pinFam (s017codeFrame 5 4126639) (some 4) = 2 := by
      unfold S090Data.pinFam
      rw [Finset.filter_true_of_mem (by decide)]
      rw [show s108c_D4126639_1.Mg = {some 1} from rfl, Finset.sum_singleton]
      decide
    have hd : s108c_D4126639_1.dcnt (some 4) = 2 := by decide
    rw [show s108c_D4126639_1.R0 = {some 1} from rfl, show s108c_D4126639_1.Pd = {some 4} from rfl,
        Finset.sum_singleton,
      Finset.sum_singleton, hp, hfam, hd]
    exact s108c_merged_gain

set_option maxRecDepth 100000 in
/-- Class `4126639`: `{y1, y2, y3, y4, y5}` is crudely bounded (pendants y1 → y5). -/
lemma s108c_crude4126639_2 : s088Crude (s017codeFrame 5 4126639) ({some 0, some 1, some 2, some 3,
    some 4} : Finset V5) :=
  s091_crude_of _ {some 0} (s091α1 (some 0) (some 4))
    (by s108c_dec) (by decide) (by s108c_dec) (by decide) (by decide) (by s108c_dec)

set_option maxRecDepth 100000 in
/-- **Class `4126639`**: the refined criterion holds at `p = 1/2`. -/
theorem s108c_crit4126639 : s108Criterion (s017codeFrame 5 4126639) (1 / 2) :=
  s108c_crit_of [({some 1, some 2, some 3, some 4} : Finset V5), ({some 0, some 1, some 2, some 3,
      some 4} : Finset V5)]
    (by s108c_dec) (by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl s108c_sharp4126639_1))
    · exact Or.inl s108c_crude4126639_2)

end Modal.Random
