import Maths.Random.S108Ev

/-!
# S108, S109, S110, S144 (monograph section `sec:refinements`): the refinements of the criterion

Source: `thesis/statements/108-*.md`, `109-*.md`, `110-*.md`, `144-*.md` and the monograph,
chapter 5, section "Refinements of the criterion" (`def:jointly-forced`, `thm:jointly-forced`,
`def:joint-pairs`, `thm:joint-pairs`, `def:pinned-leaves`, `thm:pinned-leaves`,
`def:pinning-families`, `thm:pinning-families`). Built on Theorem 90
(`Maths/Statements/S090.lean`, `Maths/Random/S090*.lean`) and Theorem 88, which are imported and
not changed.

## The criterion (definitions; matched with the classifier by reading)

* `s108CapLarge` (capped by a large point), `s108Missed`, `s108JointPair`, `s108JointForced`
  (`LARGE_CAP`, `PAIR`, `JOINT` of `CentralFrames.criterionRule`).
* Theorem 144: `S090Data.pinFam` (the pinning families of a paid point), `S090Data.ValidNoReq`
  (all of `S090Data.Valid` but (S); `valid_iff_noReq`), `s144Sharp` ((S) with
  `i_u + pinFam u` pins).
* Theorems 108–110: `S108Data` (the choices of Theorem 90 plus free points `Fr` with partners
  `fp`, coupled core points `Cp` with `cpl`, reserved pairs `Rs`), `S108Data.Valid`, `s108Sharp`.
  The cost lines are Theorem 90's (no leaf, `Θ < 1`, capped, tied) plus 108 (1) (one leaf capped
  by a large point, `log_{1/q} 4`) and 109 (1) (`m ≥ 2` leaves all capped by large points, the
  core point a cycle by itself in `σ`, `(m+1) log_{1/q}(m+1)`); coupled core points have no cost
  and their paid point counts `e_u - c_u ≥ 2` pairs and the pins `pins'` without their leaves;
  the requirement is "unbounded" (a free point, a reserved joint pair (G1)/(G2), or a jointly
  forced paid point) or (S) for these numbers.
* `s108Criterion RF p`: every `S ⊊ V` is excluded, crudely bounded, `s090SharpLeaves`,
  `s144Sharp` or `s108Sharp`. `s108_of_s090`, `s144_of_s090`, `s108_gain_mono`.

Comparison with `CentralFrames.criterion(e, true)` (flags `jointAllowed`, `pinnedAllowed`,
`pinFamilyAllowed` on, `TIES` off), by reading, not machine-checked: every set the classifier
accepts satisfies one disjunct. `sharpMerged` (taken only when no point is free) is a special
case of `s144Sharp` (it requires all leaves forced; its pinning-family loop adds `leaves[t]` pins
when every merged leaf of `t` has an arrow to `u`, which is `pinFam`). `sharpPick` (no merged
leaves) is `s108Sharp` with `Mg = ∅`: `got`/`choice` are the given pairs and receivers, `used`
the own pairs and the free pairs (`frPairs`), `JOINT_GAIN` the unbounded case (it exceeds every
sum of costs for frames of the sizes used), `LARGE_CAP` the 108 (1) line (`capped[t] == 1`, cost
2), `c5`/`ownCycles`/`ownCycle` the 109 (1) line with `σ t = t`. The joint-pair loop of
`sharpArrows` is `Rs` with `{(t,u)}` (either order) or `{(t,t),(u,u)}`, not with free points.
`sharpPinned` is `Cp`/`cpl` (`leaves[t] == 1`, `!e[t][t]`, `own[t]`, `eu = g - coupled ≥ 2`,
`lostPins` only for forced leaves = `pins'`). The FREE role of `sharpRoles` is `Fr`/`fp`. The
Lean definition is in places more permissive (the merged leaves of Theorem 90 in general), never
less.

## What is verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`S108`**: for `0 < p < 1` and a finite frame with `s108Criterion RF p`, there are `ε > 0`
  and `C` (here `C = 0`) with `Pr(𝒢_n ↠ ℱ) ≤ n^{-ε} (log n)^C` for all large `n`;
  `S108_absent` (`Absent p RF`) and `S108_chi` (`χ_ℱ ∈ ML^as` for this `p`). This is the
  statement of Theorems 108, 109, 110 and 144 together (with the rate `n^{-ε}`), for every
  `p`, not only `p = 1/2`.

## The proof (files)

* `Maths/Random/S108Base.lean`, `S108Thr.lean` (written by a parallel session): the thresholds
  `B_j = s088B p M' n (ix j)` with
  `M' = s108Mp M` and `ix j = 10·5^j - 10`, so that `B_{j+1} ≥ c (L B_j)⁴` for every constant
  `c` (`s108T_gap`); the excluded and crudely bounded sets with these thresholds
  (`s108T_crude_ev`, a copy of Theorem 88's `j`-bound with the threshold constant `M'`), and
  the assembly (`s108T_main`, `s108T_absent`, `s108T_chi`).
* `Maths/Random/S108Lemmas.lean`: the new notions, the thin configurations
  (`s108_thin_total`), the one-variable sums of the refinements, the window of a joint pair
  (`s108_window`), the paid sum with couplings (`s108_paid_sum`), the hang on two clusters.
* `Maths/Random/S108Sharp.lean` (adapted copies of Theorem 90's `S090Defs`, `S090Expo`,
  `S090Sharp`): the extended data `S108D` (free points, coupled core points, reserved pairs,
  the jointly forced paid points `JF`, the core points `CB` of capped leaves) and conditions
  `S108V`; the pins `PinsG` (pinning families at the representative, coupled leaves' arrows);
  `good_union'`; the pointwise bound and the sum over a sub-box (`sharp_total`): the core points
  of `CB` are weighted indices with weight `1/(m+1)` and constant `(m+1)^{m k*}` (this covers
  108 (1) and 109 (1)), a coupled core point and its leaf are summed together
  (`s110_cycle_sum`) and hang on their paid point.
* `Maths/Random/S108Ev.lean`: the reduction of the reserved pairs and the free points (summed on
  their partners) on the configurations that are not thin (`reduce`), one gap (`j_gen`,
  `j_sharp`), all large `n` (`sharp_ev`).

## Differences from the book

* (N5) is used with the factor `p^{2M}` of the Lean (N2), not `p^M`; the gap is chosen to fit.
* The thresholds are Theorem 88's for a larger constant and a sparse set of indices, instead of
  `B_{j+1} = ⌈c₃ L⁴ B_j⁴⌉`; the gain of a joint pair and of a free partner is `n^{-(J+2)}`.
* The line 109 (1) is proved by the weight `1/(m+1)` in Lemma 87, which does not need the core
  point to be a cycle by itself (the definition keeps the condition, as the classifier).
* Merged leaves are not combined with 108–110 (as in the classifier).
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-! ## Theorem 144: merged leaves as pins -/

section s144

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

namespace S090Data

variable {RF}
variable (d : S090Data V)

variable (RF) in
open Classical in
/-- The pinning families of a paid point `u` (`def:pinning-families`): the merged core points
`t ∈ Mg` all of whose leaves have an arrow to `u`; each counts as `|leaves t|` pins. -/
noncomputable def pinFam (u : V) : ℕ :=
  ∑ t ∈ d.Mg.filter (fun t => ∀ l ∈ s090leaves d.Lf d.α t, RF l u),
    (s090leaves d.Lf d.α t).card

variable (RF) in
/-- All conditions of `S090Data.Valid` except the requirement (S). -/
structure ValidNoReq (p : ℝ) (S : Finset V) : Prop where
  core_sub : d.R0 ⊆ s088Forced RF S
  cycles : s088CycleCover RF d.R0 d.σ
  roles : d.Lf ∪ d.U ∪ d.Pd = S \ d.R0
  disj_LU : Disjoint d.Lf d.U
  disj_LP : Disjoint d.Lf d.Pd
  disj_UP : Disjoint d.U d.Pd
  leaf : ∀ u ∈ d.Lf, d.α u ∈ d.R0
  pend : ∀ u ∈ d.U, d.α u ∈ s088Forced RF S ∧ d.α u ∉ d.R0 ∧ d.α u ≠ u
  pend_inj : Set.InjOn d.α d.U
  pend_noReturn : s088NoReturn d.U d.α
  own_mem : ∀ u ∈ d.Lf ∪ d.U, d.own u = (u, d.α u) ∨ d.own u = (d.α u, u)
  own_abs : ∀ u ∈ d.Lf ∪ d.U, ¬ RF (d.own u).1 (d.own u).2
  given : ∀ e ∈ d.Gv, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧ ¬ (e.1 ∈ d.R0 ∧ e.2 ∈ d.R0) ∧
    ∀ w ∈ d.Lf ∪ d.U, e ≠ d.own w
  rcv_end : ∀ e ∈ d.Gv, d.rcv e = e.1 ∨ d.rcv e = e.2
  rcv_ok : ∀ e ∈ d.Gv, d.rcv e ∈ d.Lf ∨
    (d.rcv e ∈ d.Pd ∧ s090other e (d.rcv e) ∈ s088Forced RF S)
  paid_two : ∀ u ∈ d.Pd, 2 ≤ d.dcnt u
  Mg_sub : d.Mg ⊆ d.R0
  merged : ∀ t ∈ d.Mg,
    2 ≤ (s090leaves d.Lf d.α t).card ∧
    (∀ l ∈ s090leaves d.Lf d.α t, l ∈ s088Forced RF S ∧ ∀ w ∈ d.U, d.α w ≠ l) ∧
    ((∀ l ∈ s090leaves d.Lf d.α t, d.own l = (l, t)) ∨
      (∀ l ∈ s090leaves d.Lf d.α t, d.own l = (t, l))) ∧
    (∀ e ∈ d.Gv, (e.1 ∈ s090leaves d.Lf d.α t ∨ e.2 ∈ s090leaves d.Lf d.α t) →
      d.rcv e ∈ d.Pd ∧
      (d.rcv e = e.2 → ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧ d.rcv (l, e.2) = e.2) ∧
      (d.rcv e = e.1 → ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧ d.rcv (e.1, l) = e.1)) ∧
    d.rep t ∈ s090leaves d.Lf d.α t ∧ 1 ≤ d.J t ∧ (1 - p) ^ d.J t ≤ 1 / 2
  cost : ∀ t ∈ d.R0,
    (t ∈ d.Mg ∧ d.δ t = s090lg (1 - p) (s090zeta (s090leaves d.Lf d.α t).card)) ∨
    (t ∉ d.Mg ∧
      ((s090leaves d.Lf d.α t = ∅ ∧ d.δ t = 0) ∨
       (d.Θ (1 - p) t < 1 ∧ d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
          d.δ t = s090lg (1 - p) 4 - d.dcnt l)))

/-- `Valid` is `ValidNoReq` together with (S). -/
lemma valid_iff_noReq {p : ℝ} {S : Finset V} :
    d.Valid RF p S ↔ d.ValidNoReq RF p S ∧
      ∑ t ∈ d.R0, d.δ t < ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card := by
  constructor
  · intro h
    exact ⟨⟨h.core_sub, h.cycles, h.roles, h.disj_LU, h.disj_LP, h.disj_UP, h.leaf, h.pend,
      h.pend_inj, h.pend_noReturn, h.own_mem, h.own_abs, h.given, h.rcv_end, h.rcv_ok,
      h.paid_two, h.Mg_sub, h.merged, h.cost⟩, h.req⟩
  · rintro ⟨h, hr⟩
    exact ⟨h.core_sub, h.cycles, h.roles, h.disj_LU, h.disj_LP, h.disj_UP, h.leaf, h.pend,
      h.pend_inj, h.pend_noReturn, h.own_mem, h.own_abs, h.given, h.rcv_end, h.rcv_ok,
      h.paid_two, h.Mg_sub, h.merged, h.cost, hr⟩

end S090Data

/-- **Sharply bounded with pinning families** for `p` (`def:pinning-families`): the choices of
Theorem 90, with the requirement (S) for the pins `i_u` counted with the pinning families. -/
def s144Sharp (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ d : S090Data V, d.ValidNoReq RF p S ∧
    ∑ t ∈ d.R0, d.δ t <
      ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) ((d.pins RF S u).card + d.pinFam RF u)

/-- The gain is monotone in the number of pins. -/
lemma s108_gain_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e i j : ℕ} (he : 1 ≤ e)
    (hij : i ≤ j) : s090gain (1 - p) e i ≤ s090gain (1 - p) e j := by
  unfold s090gain
  refine ciInf_mono ⟨0, by rintro _ ⟨k, rfl⟩; exact s090_gain_term_nonneg hp0 hp1 he k⟩
    fun k => ?_
  have hq : (1 - p) ^ (k + 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have h1 : 1 ≤ 1 / (1 - (1 - p) ^ (k + 1)) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) (k + 1)]
  have := s090_lg_nonneg hp0 hp1 h1
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

/-- A set that is sharply bounded with leaves is sharply bounded with pinning families. -/
lemma s144_of_s090 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (h : s090SharpLeaves RF p S) : s144Sharp RF p S := by
  obtain ⟨hS, d, hd⟩ := h
  obtain ⟨hv, hr⟩ := (d.valid_iff_noReq).1 hd
  refine ⟨hS, d, hv, lt_of_lt_of_le hr (Finset.sum_le_sum fun u hu => ?_)⟩
  exact s108_gain_mono hp0 hp1 (by have := hv.paid_two u hu; omega) (Nat.le_add_right _ _)

end s144

/-! ## Theorems 108, 109, 110: the data and the definition -/

section s108

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- The choices of `def:jointly-forced`, `def:joint-pairs` and `def:pinned-leaves`, on top of
those of Theorem 90 (`d`; its merged leaves are not used here, `Mg = ∅`, as in the classifier's
`sharpPick`). -/
structure S108Data (V : Type*) where
  /-- the choices of Theorem 90 -/
  d : S090Data V
  /-- the free points (Theorem 110, change (2)) -/
  Fr : Finset V
  /-- the partner of a free point -/
  fp : V → V
  /-- the coupled core points (Theorem 110, change (1)) -/
  Cp : Finset V
  /-- the paid point a coupled core point is coupled to -/
  cpl : V → V
  /-- the pairs reserved for the gain of a joint pair (Theorem 109, change (2)) -/
  Rs : Finset (V × V)

namespace S108Data

variable {RF}
variable (D : S108Data V)

/-- The pairs of the free points: `(t, u)`, `(u, t)`, `(u, u)` for `u` free with partner `t`. -/
def frPairs : Finset (V × V) :=
  D.Fr.biUnion fun u => {(D.fp u, u), (u, D.fp u), (u, u)}

/-- `c_u`: the number of core points coupled to `u`. -/
def ccnt (u : V) : ℕ := (D.Cp.filter fun t => D.cpl t = u).card

/-- The leaves of the core points coupled to `u`. -/
def cLeaves (u : V) : Finset V :=
  (D.Cp.filter fun t => D.cpl t = u).biUnion fun t => s090leaves D.d.Lf D.d.α t

variable (RF) in
/-- `i'_u`: the pins of `u` without the leaves of the core points coupled to it. -/
def pins' (S : Finset V) (u : V) : Finset V := D.d.pins RF S u \ D.cLeaves u

variable (RF) in
/-- The gain is *unbounded* (`(S)` replaced by "every core point with a leaf has a cost"):
a jointly forced paid point (108 (2)), a joint pair that gains (109 (2)), or a free point
(110 (2)). -/
def Unbounded (S : Finset V) : Prop :=
  D.Fr.Nonempty ∨ D.Rs.Nonempty ∨ ∃ u ∈ D.d.Pd, s108JointForced RF S u

variable (RF) in
/-- The conditions of `def:jointly-forced`, `def:joint-pairs`, `def:pinned-leaves`. -/
structure Valid (p : ℝ) (S : Finset V) : Prop where
  -- the core (as in Theorem 90)
  core_sub : D.d.R0 ⊆ s088Forced RF S
  cycles : s088CycleCover RF D.d.R0 D.d.σ
  no_merged : D.d.Mg = ∅
  -- the roles: leaves, pendants, paid points, free points
  roles : D.d.Lf ∪ D.d.U ∪ D.d.Pd ∪ D.Fr = S \ D.d.R0
  disj_LU : Disjoint D.d.Lf D.d.U
  disj_LP : Disjoint D.d.Lf D.d.Pd
  disj_UP : Disjoint D.d.U D.d.Pd
  disj_F : Disjoint D.Fr (D.d.Lf ∪ D.d.U ∪ D.d.Pd)
  leaf : ∀ u ∈ D.d.Lf, D.d.α u ∈ D.d.R0
  pend : ∀ u ∈ D.d.U, D.d.α u ∈ s088Forced RF S ∧ D.d.α u ∉ D.d.R0 ∧ D.d.α u ≠ u
  pend_inj : Set.InjOn D.d.α D.d.U
  pend_noReturn : s088NoReturn D.d.U D.d.α
  own_mem : ∀ u ∈ D.d.Lf ∪ D.d.U, D.d.own u = (u, D.d.α u) ∨ D.d.own u = (D.d.α u, u)
  own_abs : ∀ u ∈ D.d.Lf ∪ D.d.U, ¬ RF (D.d.own u).1 (D.d.own u).2
  -- free points (110 (2)): a joint pair with a partner that has a role, no arrows between
  -- them and no loop at the free point
  free : ∀ u ∈ D.Fr, D.fp u ∉ D.Fr ∧ D.fp u ∉ D.d.R0 ∧ s108JointPair RF S (D.fp u) u ∧
    ¬ RF (D.fp u) u ∧ ¬ RF u (D.fp u) ∧ ¬ RF u u
  -- the reserved pairs of a joint pair that gains (109 (2), (G1) or (G2)); not with free points
  reserved : D.Rs = ∅ ∨ (D.Fr = ∅ ∧ ∃ t u, s108JointPair RF S t u ∧
    ((D.Rs = {(t, u)} ∧ ¬ RF t u) ∨ (D.Rs = {(t, t), (u, u)} ∧ ¬ RF t t ∧ ¬ RF u u)))
  reserved_own : ∀ e ∈ D.Rs, ∀ w ∈ D.d.Lf ∪ D.d.U, e ≠ D.d.own w
  -- the given pairs
  given : ∀ e ∈ D.d.Gv, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧ ¬ (e.1 ∈ D.d.R0 ∧ e.2 ∈ D.d.R0) ∧
    (∀ w ∈ D.d.Lf ∪ D.d.U, e ≠ D.d.own w) ∧ e ∉ D.Rs ∧ e ∉ D.frPairs
  rcv_end : ∀ e ∈ D.d.Gv, D.d.rcv e = e.1 ∨ D.d.rcv e = e.2
  rcv_ok : ∀ e ∈ D.d.Gv, D.d.rcv e ∈ D.d.Lf ∨
    (D.d.rcv e ∈ D.d.Pd ∧ s090other e (D.d.rcv e) ∈ s088Forced RF S)
  -- coupled core points (110 (1)): no loop (a cycle by itself), exactly one leaf, which has an
  -- arrow to the paid point
  coupled : ∀ t ∈ D.Cp, t ∈ D.d.R0 ∧ D.d.σ t = t ∧ D.cpl t ∈ D.d.Pd ∧
    ∃ l, s090leaves D.d.Lf D.d.α t = {l} ∧ RF l (D.cpl t)
  -- every paid point keeps `e_u - c_u ≥ 2` pairs
  paid_two : ∀ u ∈ D.d.Pd, D.ccnt u + 2 ≤ D.d.dcnt u
  -- the costs of the core points that are not coupled: the lines of Theorem 90, and
  -- 108 (1) (one leaf, capped by a large point) and 109 (1) (`m ≥ 2` leaves, all capped by
  -- large points, the core point a cycle by itself)
  cost : ∀ t ∈ D.d.R0 \ D.Cp,
    (s090leaves D.d.Lf D.d.α t = ∅ ∧ D.d.δ t = 0) ∨
    (D.d.Θ (1 - p) t < 1 ∧ D.d.δ t = s090lg (1 - p) (1 / (1 - D.d.Θ (1 - p) t))) ∨
    (∃ l, s090leaves D.d.Lf D.d.α t = {l} ∧ l ∈ s088Forced RF S ∧
        (∃ w ∈ D.d.U, D.d.α w = l ∧ w ∈ s088Forced RF S) ∧ D.d.δ t = s090lg (1 - p) 4) ∨
    (∃ l, s090leaves D.d.Lf D.d.α t = {l} ∧ l ∈ s088Forced RF S ∧
        1 ≤ D.d.dcnt l + D.d.mcnt l ∧ (1 - p) ^ (D.d.dcnt l + D.d.mcnt l) ≤ 1 / 2 ∧
        D.d.δ t = s090lg (1 - p) 4 - D.d.dcnt l) ∨
    (∃ l, s090leaves D.d.Lf D.d.α t = {l} ∧ s108CapLarge RF S l ∧
        D.d.δ t = s090lg (1 - p) 4) ∨
    (2 ≤ (s090leaves D.d.Lf D.d.α t).card ∧
        (∀ l ∈ s090leaves D.d.Lf D.d.α t, s108CapLarge RF S l) ∧ D.d.σ t = t ∧
        D.d.δ t = ((s090leaves D.d.Lf D.d.α t).card + 1 : ℝ) *
          s090lg (1 - p) ((s090leaves D.d.Lf D.d.α t).card + 1))
  -- the requirement: unbounded gain, or (S) with the coupled core points left out and the
  -- paid points counted with `e_u - c_u` pairs and `i'_u` pins
  req : D.Unbounded RF S ∨
    ∑ t ∈ D.d.R0 \ D.Cp, D.d.δ t <
      ∑ u ∈ D.d.Pd, s090gain (1 - p) (D.d.dcnt u - D.ccnt u) (D.pins' RF S u).card

end S108Data

/-- **Sharply bounded with joint forcing, joint pairs or pinned leaves** for `p`
(`def:jointly-forced`, `def:joint-pairs`, `def:pinned-leaves`, without merged leaves). -/
def s108Sharp (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ D : S108Data V, D.Valid RF p S

/-- **The refined criterion** (hypothesis of Theorems 108, 109, 110 and 144 together): every
`S ⊊ V` is excluded, crudely bounded, sharply bounded with leaves (Theorem 90), sharply bounded
with pinning families (Theorem 144), or sharply bounded with joint forcing, joint pairs or
pinned leaves (Theorems 108 to 110). -/
def s108Criterion (p : ℝ) : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S ∨
    s144Sharp RF p S ∨ s108Sharp RF p S

/-- Theorem 90's criterion implies the refined one. -/
lemma s108_of_s090 {p : ℝ} (h : s090Criterion RF p) : s108Criterion RF p := fun S hS =>
  (h S hS).elim Or.inl fun h' => Or.inr (h'.elim Or.inl fun h'' => Or.inr (Or.inl h''))

end s108


/-! ## The theorem: the refined criterion implies absence -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The extended data of a set that is sharply bounded with pinning families. -/
def s108ofS090 (d : S090Data V) : S108D V :=
  { toS090Data := d, Fr := ∅, fp := id, Cp := ∅, cpl := id, Rs := ∅, JF := ∅, CB := ∅ }

open Classical in
/-- The extended data of a set that is sharply bounded with joint forcing, joint pairs or
pinned leaves. -/
noncomputable def s108ofData (RF : V → V → Prop) [DecidableRel RF] (S : Finset V) (p : ℝ)
    (D : S108Data V) : S108D V :=
  { toS090Data := D.d, Fr := D.Fr, fp := D.fp, Cp := D.Cp, cpl := D.cpl, Rs := D.Rs,
    JF := D.d.Pd.filter (s108JointForced RF S),
    CB := (D.d.R0 \ D.Cp).filter fun t => 1 ≤ (s090leaves D.d.Lf D.d.α t).card ∧
      (∀ l ∈ s090leaves D.d.Lf D.d.α t, s108CapLarge RF S l) ∧
      D.d.δ t = ((s090leaves D.d.Lf D.d.α t).card + 1 : ℝ) *
        s090lg (1 - p) ((s090leaves D.d.Lf D.d.α t).card + 1) }

lemma s108_ev_of_s144 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V)
    {S : Finset V} (h : s144Sharp RF p S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
        s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-η) := by
  classical
  obtain ⟨hS, d, hv, hr⟩ := h
  set D := s108ofS090 d with hD
  have hV : S108V RF p S D := by
    refine ⟨hS, hv.core_sub, hv.cycles, ?_, hv.disj_LU, hv.disj_LP, hv.disj_UP,
      Finset.disjoint_empty_left _, hv.leaf, hv.pend, hv.pend_inj, hv.pend_noReturn, hv.own_mem,
      hv.own_abs, hv.given, hv.rcv_end, hv.rcv_ok, ?_, hv.Mg_sub, hv.merged, ?_, ?_,
      fun t ht _ _ => hv.cost t ht, Finset.empty_subset _, ?_, Or.inl rfl, ?_, ?_⟩
    · simpa [hD, s108ofS090] using hv.roles
    · intro u hu; simpa [hD, s108ofS090, S108D.ccnt] using hv.paid_two u hu
    · intro t ht; simp [hD, s108ofS090] at ht
    · intro t ht; simp [hD, s108ofS090] at ht
    · intro u hu; simp [hD, s108ofS090] at hu
    · intro e he; simp [hD, s108ofS090] at he
    · intro e _ he; simp [hD, s108ofS090, S108D.Dx, S108D.frPairs] at he
  refine hV.sharp_ev hp0 hp1 hMV (fun u hu => by simp [hD, s108ofS090] at hu) (Or.inl
    ⟨rfl, rfl, rfl, ?_⟩)
  have hR : D.R0 \ D.Cp = d.R0 := by simp [hD, s108ofS090]
  rw [hR]
  refine lt_of_lt_of_le hr (le_of_eq (Finset.sum_congr rfl fun u hu => ?_))
  have hc : D.ccnt u = 0 := by simp [hD, s108ofS090, S108D.ccnt]
  have hpc : D.pinCnt RF S u = (d.pins RF S u).card + d.pinFam RF u := by
    simp [S108D.pinCnt, S108D.pinsG, S108D.cLeaves, S108D.Cl, S108D.fam, hD, s108ofS090,
      S090Data.pinFam]
  show _ = s090gain (1 - p) (D.dcnt u - D.ccnt u) (D.pinCnt RF S u)
  rw [hc, hpc, Nat.sub_zero]; rfl

lemma s108_ev_of_s108 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hMV : 1 ≤ Fintype.card V)
    {S : Finset V} (h : s108Sharp RF p S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s108B p (Fintype.card V) n j) S,
        s088Ev RF S P (s108B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-η) := by
  classical
  obtain ⟨hS, D, hv⟩ := h
  set E := s108ofData RF S p D with hE
  have hMg : D.d.Mg = ∅ := hv.no_merged
  have hML : D.d.ML = ∅ := by simp [S090Data.ML, hMg]
  have hlg4 : s090lg (1 - p) 4 = ((1 : ℕ) + 1 : ℝ) * s090lg (1 - p) ((1 : ℕ) + 1) := by
    unfold s090lg
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hV : S108V RF p S E := by
    refine ⟨hS, hv.core_sub, hv.cycles, hv.roles, hv.disj_LU, hv.disj_LP, hv.disj_UP,
      hv.disj_F, hv.leaf, hv.pend, hv.pend_inj, hv.pend_noReturn, hv.own_mem, hv.own_abs,
      fun e he => ⟨(hv.given e he).1, (hv.given e he).2.1, (hv.given e he).2.2.1,
        (hv.given e he).2.2.2.1, (hv.given e he).2.2.2.2.1⟩, hv.rcv_end, hv.rcv_ok,
      hv.paid_two, by simp [hE, s108ofData, hMg], by simp [hE, s108ofData, hMg], ?_, ?_, ?_,
      Finset.filter_subset _ _, hv.free, hv.reserved, hv.reserved_own, ?_⟩
    · intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := hv.coupled t ht
      exact ⟨h1, by simp [hE, s108ofData, hMg], h2, h3, h4⟩
    · intro t ht
      simp only [hE, s108ofData, Finset.mem_filter, Finset.mem_sdiff] at ht
      exact ⟨ht.1.1, by show t ∉ D.d.Mg; simp [hMg], ht.1.2, ht.2.1, ht.2.2.1, ht.2.2.2⟩
    · intro t ht hC hB
      have hB' : ¬ (1 ≤ (s090leaves D.d.Lf D.d.α t).card ∧
          (∀ l ∈ s090leaves D.d.Lf D.d.α t, s108CapLarge RF S l) ∧
          D.d.δ t = ((s090leaves D.d.Lf D.d.α t).card + 1 : ℝ) *
            s090lg (1 - p) ((s090leaves D.d.Lf D.d.α t).card + 1)) := fun h =>
        hB (by simp only [hE, s108ofData, Finset.mem_filter, Finset.mem_sdiff]
               exact ⟨⟨ht, hC⟩, h⟩)
      refine Or.inr ⟨by show t ∉ D.d.Mg; simp [hMg], ?_⟩
      rcases hv.cost t (Finset.mem_sdiff.2 ⟨ht, hC⟩) with h | h | h | h | ⟨l, hl, hc, hδ⟩ |
        ⟨hm, hc, -, hδ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exfalso; apply hB'
        refine ⟨by rw [hl]; simp, fun l' hl' => ?_, ?_⟩
        · rw [hl, Finset.mem_singleton] at hl'; rw [hl']; exact hc
        · rw [hδ, hl, Finset.card_singleton]; push_cast at hlg4 ⊢; exact hlg4
      · exfalso; exact hB' ⟨by omega, hc, hδ⟩
    · intro e he hx
      obtain ⟨-, -, -, -, -, h1, h2⟩ := hv.given e he
      rcases Finset.mem_union.1 hx with h | h
      · exact h1 h
      · exact h2 h
  refine hV.sharp_ev hp0 hp1 hMV (fun u hu => (Finset.mem_filter.1 hu).2) ?_
  by_cases hun : D.Unbounded RF S
  · refine Or.inr ?_
    rcases hun with h | h | ⟨u, hu, hJ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, Finset.mem_filter.2 ⟨hu, hJ⟩⟩)
  · rcases hv.req with h | h
    · exact absurd h hun
    · unfold S108Data.Unbounded at hun
      push Not at hun
      refine Or.inl ⟨hun.1, hun.2.1, ?_, ?_⟩
      · show D.d.Pd.filter (s108JointForced RF S) = ∅
        exact Finset.filter_eq_empty_iff.2 fun u hu => hun.2.2 u hu
      · refine lt_of_lt_of_le h (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
        have hpc : E.pinCnt RF S u = (D.pins' RF S u).card := by
          have hfam : E.fam RF u = ∅ := by simp [S108D.fam, hE, s108ofData, hMg]
          simp only [S108D.pinCnt, hfam, Finset.sum_empty, add_zero]
          congr 1
          ext l
          simp [S108D.pinsG, S108D.cLeaves, S108D.Cl, S108Data.pins', S108Data.cLeaves,
            hE, s108ofData, s090leaves]
          tauto
        show _ = s090gain (1 - p) (E.dcnt u - E.ccnt u) (E.pinCnt RF S u)
        rw [hpc]; rfl

/-- **S108–S110, S144 (monograph Theorems 5.21, 5.23, 5.25, 5.27).** Let `0 < p < 1` and let
`ℱ` be a finite frame satisfying the refined criterion `s108Criterion`. Then there are
`ε > 0` and `C` with `Pr(𝒢_n ↠ ℱ) ≤ n^{-ε} (log n)^C` for all large `n` (here `C = 0`). -/
theorem S108 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s108Criterion RF p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ (n : ℝ) ^ (-ε) * Real.log n ^ C := by
  refine s108T_main hp0 hp1 fun S hS hE1 => ?_
  have hMV : 1 ≤ Fintype.card V := by
    by_contra h
    push Not at h
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
    exact hS (Finset.eq_univ_of_forall fun v => isEmptyElim v)
  rcases hcrit S hS with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (s108_ev_of_s144 hp0 hp1 hMV (s144_of_s090 RF hp0 hp1 h))
  · exact Or.inr (s108_ev_of_s144 hp0 hp1 hMV h)
  · exact Or.inr (s108_ev_of_s108 hp0 hp1 hMV h)

/-- **S108, consequence**: the frame is absent for this `p`. -/
theorem S108_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s108Criterion RF p) :
    Absent p RF := by
  refine s108T_absent hp0 hp1 fun S hS hE1 => ?_
  have hMV : 1 ≤ Fintype.card V := by
    by_contra h
    push Not at h
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by omega)
    exact hS (Finset.eq_univ_of_forall fun v => isEmptyElim v)
  rcases hcrit S hS with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (s108_ev_of_s144 hp0 hp1 hMV (s144_of_s090 RF hp0 hp1 h))
  · exact Or.inr (s108_ev_of_s144 hp0 hp1 hMV h)
  · exact Or.inr (s108_ev_of_s108 hp0 hp1 hMV h)

/-- **S108, consequence**: `χ_ℱ ∈ ML^as` for this `p`. -/
theorem S108_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s108Criterion RF p) :
    Modal.chi RF ∈ MLas p V :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S108_absent hp0 hp1 hcrit)

end main

end Modal.Random
