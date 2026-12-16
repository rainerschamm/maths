import Maths.Statements.S017
import Maths.Random.S091AddChain
import Maths.Random.S091AddLeaves
import Maths.Random.S091AddSeed

/-!
# The addendum to Theorem 109: Theorems 91, 106, 145, 111 with the refined criterion

Source: the monograph, chapter 5, proof of `thm:joint-pairs` ("The addendum") and
`cor:joint-pairs`; `thesis/statements/109-joint-pairs.md`, `091-chain-with-hosted-point.md`.
The tie theorems (`Maths/Statements/S091.lean`) assume that every set `S ≠ S₀` satisfies the
criterion of Theorem 90; the addendum says that the refined criterion of Theorems 108 and 109
suffices, because the proofs use the other sets only through a bound `L^C n^{-ε}`, and the
treatment of `S₀` works with any polylogarithmic thresholds.

## Statements (verified, `p = 1/2`)

* **`S091A`** (`S091AHyp`): Theorem 91 with hypothesis (4) replaced by: every other `S ⊊ V` is
  excluded, crudely bounded, or sharply bounded by Theorem 90, 144 or 108–110 (`s091AOk`, the
  disjuncts of `s108Criterion`). Then `ℱ` is absent; `S091A_chi`: `χ_ℱ ∈ ML^as`.
* **`S106A`**, **`S145A`**, **`S111A`**: the same change for Theorems 106, 145 and 111
  (`S106AHyp`, `S145AHyp`, `S111AHyp`). The book's addendum names 91 and 106 (and 92); for 111
  the book's statement already allows 88 to 110.
* **Rates** (`S091A_rate`, ...): `Pr(𝒢_n ↠ ℱ) ≤ (|V| + 1) F(M', log₂ n) + n^{-η}` with the
  functions `F` of `Maths/Statements/S091.lean` evaluated at `M' = s108Mp |V|` instead of `|V|`
  (still `O(log log n/√log n)` etc.; the book's sharper rates are not verified).
* **Corollary** (`S091A_cor`, `cor:joint-pairs`, the two classes "with the addendum"): the
  classes `8101627` and `8363771` (`s017codeFrame 5`) are absent, `χ ∈ ML^as \ ML^r`. Here
  `S₀ = {y₁, y₃, y₄, y₅}` with `s, c, b, y = y₅, y₃, y₁, y₄`; the other sets are excluded except
  `{y₁, …, y₅}` (crudely bounded, pendants `y₁ → y₃`, `y₂ → y₄`), `{y₃, y₄, y₅}` (Theorem 109:
  core `y₅`, leaves `y₃`, `y₄` both capped by large points, the joint pair `y₃, y₄` with the
  reserved pair `y₃ ↛ y₄`, i.e. (G1); `s091A_sharp_S2`) and `{y₂, y₃, y₄, y₅}` (in 8101627
  crudely bounded with the pendant `y₂ → y₄`; in 8363771 sharply bounded with leaves, Theorem 90:
  core `y₅`, leaf `y₄` capped by the pendant `y₂`, paid point `y₃` with two pairs and three pins,
  `2 < γ(2, 3) ≈ 3.245`, `s091A_sharp_S3`). The witnesses were found by probing the classifier
  (`CentralFrames.criterionRule`); all conditions are checked by `decide` except the real-number
  ones (the costs, and `γ(2, 3) > 2`, `s091A_gain`).

## How (files)

* `Maths/Random/S091AddTools.lean`: `s091A_reduce(_good)` (the reduction of `S091Tools` for a
  threshold constant `Mp ≥ |V|`, any index `i ≤ Mp` and any upper threshold `B'`), and the top
  level `s091A_bound_of_S0` / `s091A_absent_of_S0` with the thresholds of Theorem 108
  (`s108B = s088B p M' n (ix j)`, `M' = s108Mp |V|`): the other sets through `s108T_crude_ev`,
  `s108_ev_of_s144`, `s108_ev_of_s108` (each `≤ n^{-η}`), `S₀` through any bound `f n → 0`
  valid at every index `i ≤ M'` and every `B'`.
* `S091AddChain.lean`, `S091AddLeaves.lean`, `S091AddSeed.lean`: the `S₀` analyses of
  `S091Chain`, `S091LeavesMain`, `S091Seed` copied with `Mp` in place of `|V|` (the lemmas taking
  the hypothesis structures are copied for the new structures; the pure analysis is reused). As
  the addendum says, the `S₀` analysis needs of the thresholds only that they are polylogarithmic
  (`b ≤ b_max(Mp) L`, `τ ≤ c_τ(Mp) L^{Mp+3}`, `K₁ ≥ L/2`); the upper threshold `B'` is never used.

## Not verified

The axiom-frame claims of `cor:joint-pairs` (no kernel, no smaller absent image); Theorem 92's
part of the addendum; the book's sharper rates; that the classifier's `chainTie` agrees with
`S091AHyp` beyond these two classes.
-/

namespace Modal.Random

open Finset Filter Topology

section theorems

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]
variable {s c b y : V}

/-- **S91 with the addendum to Theorem 109**: under `S091AHyp` (the other sets by the refined
criterion), the frame is absent for `p = 1/2`. -/
theorem S091A (H : S091AHyp RF s c b y) : Absent (1 / 2) RF := s091A_absent H

/-- **S91 with the addendum, with a rate.** -/
theorem S091A_rate (H : S091AHyp RF s c b y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) *
          s091F91 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) + (n : ℝ) ^ (-η) :=
  s091A_rate H

/-- **S91 with the addendum, consequence**: `χ_ℱ ∈ ML^as` for `p = 1/2`. -/
theorem S091A_chi (H : S091AHyp RF s c b y) : Modal.chi RF ∈ MLas (1 / 2) V :=
  (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S091A H)

variable {l1 l2 r q : V}

/-- **S106 with the addendum**: under `S106AHyp`, absent for `p = 1/2`. -/
theorem S106A (H : S106AHyp RF s c b l1 l2) : Absent (1 / 2) RF := s106A_absent H

/-- **S106 with the addendum, with a rate.** -/
theorem S106A_rate (H : S106AHyp RF s c b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s106A_rate H

/-- **S145 with the addendum**: under `S145AHyp`, absent for `p = 1/2`. -/
theorem S145A (H : S145AHyp RF r q b l1 l2) : Absent (1 / 2) RF := s145A_absent H

/-- **S145 with the addendum, with a rate.** -/
theorem S145A_rate (H : S145AHyp RF r q b l1 l2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s106Fb (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s145A_rate H

variable {a z t0 : V} {σ : Equiv.Perm V}

/-- **S111 with the refined criterion for the other sets** (as the book states it): under
`S111AHyp`, absent for `p = 1/2`. -/
theorem S111A (H : S111AHyp RF a b c z t0 σ) : Absent (1 / 2) RF := s111A_absent H

/-- **S111 with the refined criterion, with a rate.** -/
theorem S111A_rate (H : S111AHyp RF a b c z t0 σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
        ((Fintype.card V : ℝ) + 1) * s111F111 (s108Mp (Fintype.card V)) (s087L (1 - 1 / 2) n) +
          (n : ℝ) ^ (-η) := s111A_rate H

/-- The hypothesis on the other sets from finite checks: every set other than `S₀` and those of
the list `Ls` is excluded, and those of `Ls` satisfy the refined criterion. -/
lemma s091A_others_of {p : ℝ} (S0 : Finset V) (Ls : List (Finset V))
    (hEx : ∀ S : Finset V, S ≠ univ → S ≠ S0 → S ∉ Ls → s088Excluded RF S)
    (hL : ∀ S ∈ Ls, s091AOk RF p S) :
    ∀ S : Finset V, S ≠ univ → S ≠ S0 → s091AOk RF p S := by
  intro S hS hS0
  by_cases h : S ∈ Ls
  · exact hL S h
  · exact Or.inl (hEx S hS hS0 h)

end theorems

/-! ## The corollary: classes 8101627 and 8363771 -/

/-- Unfold the definitions of Theorems 88 and 108 and decide. -/
macro "s091A_dec" : tactic => `(tactic| (
  try unfold s108JointPair
  try unfold s108CapLarge
  try unfold s108Missed
  try unfold s088Excluded
  try unfold s088E1
  try unfold s088E2
  try unfold s088E3
  try unfold s088Forced
  try unfold s088Qpairs
  try unfold s091fZ
  try unfold s088PiStar
  try unfold s088Gstar
  try unfold s088pattern
  decide))

/-- The set `{y₃, y₄, y₅}`. -/
def s091A_S2 : Finset (Option (Fin 5)) := {some 2, some 3, some 4}

/-- The choices of Theorem 109 for `{y₃, y₄, y₅}`. -/
noncomputable def s091A_D2 : S108Data (Option (Fin 5)) where
  d := { R0 := {some 4}, σ := Equiv.refl _, Lf := {some 2, some 3}, U := ∅, Pd := ∅,
         α := fun _ => some 4,
         own := fun u => if u = some 2 then (some 2, some 4) else (some 4, some 3),
         Gv := ∅, rcv := fun e => e.1, Mg := ∅, rep := id,
         δ := fun t => ((s090leaves {some 2, some 3} (fun _ => some 4) t).card + 1 : ℝ) *
            s090lg (1 - 1 / 2) ((s090leaves {some 2, some 3} (fun _ => some 4) t).card + 1) }
  Fr := ∅
  fp := id
  Cp := ∅
  cpl := id
  Rs := {(some 2, some 3)}

lemma s091A_sharp_S2 {RF : Option (Fin 5) → Option (Fin 5) → Prop} [DecidableRel RF]
    (hnex : ¬ s088Excluded RF s091A_S2) (hf : some 4 ∈ s088Forced RF s091A_S2)
    (h44 : ¬ RF (some 4) (some 4)) (h24 : ¬ RF (some 2) (some 4))
    (h43 : ¬ RF (some 4) (some 3))
    (hjp : s108JointPair RF s091A_S2 (some 2) (some 3)) (h23 : ¬ RF (some 2) (some 3)) :
    s108Sharp RF (1 / 2) s091A_S2 := by
  refine ⟨hnex, s091A_D2, ?_⟩
  have hl : s090leaves s091A_D2.d.Lf s091A_D2.d.α (some 4) = {some 2, some 3} := by decide
  refine
    { core_sub := by simpa [s091A_D2] using hf
      cycles := by
        intro x hx
        simp only [s091A_D2, Finset.mem_singleton] at hx
        subst hx
        exact ⟨Finset.mem_singleton_self _, fun _ => h44, fun h => absurd rfl h,
          fun h => absurd rfl h⟩
      no_merged := rfl
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      disj_F := by decide
      leaf := by decide
      pend := by simp [s091A_D2]
      pend_inj := by simp [s091A_D2]
      pend_noReturn := fun u hu => by simp [s091A_D2] at hu
      own_mem := by decide
      own_abs := by
        intro u hu
        simp only [s091A_D2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hu
        rcases hu with rfl | rfl <;> simp [s091A_D2, h24, h43]
      free := by simp [s091A_D2]
      reserved := Or.inr ⟨rfl, some 2, some 3, hjp, Or.inl ⟨rfl, h23⟩⟩
      reserved_own := by decide
      given := by simp [s091A_D2]
      rcv_end := by simp [s091A_D2]
      rcv_ok := by simp [s091A_D2]
      coupled := by simp [s091A_D2]
      paid_two := by simp [s091A_D2]
      cost := by
        intro t ht
        simp only [s091A_D2, Finset.sdiff_empty, Finset.mem_singleton] at ht
        subst ht
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, rfl, rfl⟩))))
        · rw [hl]; decide
        · rw [hl]
          intro l hl'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
          rcases hl' with rfl | rfl
          · exact hjp.2.1
          · exact hjp.2.2.1
      req := Or.inl (Or.inr (Or.inl ⟨_, Finset.mem_singleton_self _⟩)) }

/-- `log_2 4 = 2 < γ(2, 3) = min_k (k + 3 log_2(1/(1 - 2^{-k})))` (about `3.245`, at `k = 2`). -/
lemma s091A_gain : s090lg (1 - 1 / 2) 4 < s090gain (1 - 1 / 2) 2 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (1 / (1 - 1 / 2) : ℝ) = 2 := by norm_num
  have h4 : s090lg (1 - 1 / 2) 4 = 2 := by
    unfold s090lg
    rw [hq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp; norm_num
  set c : ℝ := Real.log (8 / 7) / Real.log 2 with hc
  have hc0 : 0 < c := div_pos (Real.log_pos (by norm_num)) hl2
  have hc3 : 3 * c ≤ 1 := by
    rw [hc, mul_div_assoc', div_le_one hl2, ← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num)
  have hlg : ∀ k : ℕ, 0 ≤ s090lg (1 - 1 / 2) (1 / (1 - (1 - 1 / 2 : ℝ) ^ (k + 1))) := by
    intro k
    unfold s090lg
    rw [hq]
    refine div_nonneg (Real.log_nonneg ?_) hl2.le
    have h0 : (0 : ℝ) ≤ (1 - 1 / 2) ^ (k + 1) := by positivity
    have h1 : ((1 : ℝ) - 1 / 2) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact one_le_one_div (by linarith) (by linarith)
  have hbound : ∀ k : ℕ, 2 + 3 * c ≤
      ((k : ℝ) + 1) * (((2 : ℕ) : ℝ) - 1) +
        ((3 : ℕ) : ℝ) * s090lg (1 - 1 / 2) (1 / (1 - (1 - 1 / 2 : ℝ) ^ (k + 1))) := by
    intro k
    have hk := hlg k
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · unfold s090lg
        rw [hq]
        norm_num
        linarith
      · unfold s090lg
        rw [hq]
        norm_num
        have : Real.log (8 / 7) ≤ Real.log (4 / 3) := Real.log_le_log (by norm_num) (by norm_num)
        rw [hc]
        have := div_le_div_of_nonneg_right this hl2.le
        linarith
    · have : (3 : ℝ) ≤ k + 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      push_cast
      nlinarith
  have hge : 2 + 3 * c ≤ s090gain (1 - 1 / 2) 2 3 := le_ciInf hbound
  rw [h4]
  linarith

/-- The set `{y₂, y₃, y₄, y₅}`. -/
def s091A_S3 : Finset (Option (Fin 5)) := {some 1, some 2, some 3, some 4}

/-- The choices of Theorem 90 for `{y₂, y₃, y₄, y₅}` in class `8363771`: the core `y₅`, its leaf
`y₄` capped by the pendant `y₂`, and the paid point `y₃` with the pairs `y₃y₅`, `y₃y₄`. -/
noncomputable def s091A_d3 : S090Data (Option (Fin 5)) where
  R0 := {some 4}
  σ := Equiv.refl _
  Lf := {some 3}
  U := {some 1}
  Pd := {some 2}
  α := fun u => if u = some 1 then some 3 else some 4
  own := fun u => if u = some 1 then (some 1, some 3) else (some 4, some 3)
  Gv := {(some 2, some 4), (some 2, some 3)}
  rcv := fun e => e.1
  Mg := ∅
  rep := id
  δ := fun _ => s090lg (1 - 1 / 2) 4

set_option maxRecDepth 100000 in
lemma s091A_sharp_S3 : s090SharpLeaves (s017codeFrame 5 8363771) (1 / 2) s091A_S3 := by
  refine ⟨by unfold s091A_S3; s091A_dec, s091A_d3, ?_⟩
  have hl : s090leaves s091A_d3.Lf s091A_d3.α (some 4) = {some 3} := by decide
  have hf : s088Forced (s017codeFrame 5 8363771) s091A_S3 = {some 1, some 3, some 4} := by
    unfold s091A_S3; s091A_dec
  refine
    { core_sub := by rw [hf]; decide
      cycles := by
        intro x hx
        simp only [s091A_d3, Finset.mem_singleton] at hx
        subst hx
        exact ⟨Finset.mem_singleton_self _, fun _ => by decide, fun h => absurd rfl h,
          fun h => absurd rfl h⟩
      roles := by decide
      disj_LU := by decide
      disj_LP := by decide
      disj_UP := by decide
      leaf := by decide
      pend := by rw [hf]; decide
      pend_inj := by simp [s091A_d3]
      pend_noReturn := s091_noReturn (by decide)
      own_mem := by decide
      own_abs := by decide
      given := by decide
      rcv_end := by decide
      rcv_ok := by rw [hf]; decide
      paid_two := by decide
      Mg_sub := by decide
      merged := by simp [s091A_d3]
      cost := by
        intro t ht
        simp only [s091A_d3, Finset.mem_singleton] at ht
        subst ht
        refine Or.inr ⟨by simp [s091A_d3], Or.inr (Or.inr (Or.inl ⟨some 3, hl, ?_,
          ⟨some 1, by decide, by decide, ?_⟩, rfl⟩))⟩
        · rw [hf]; decide
        · rw [hf]; decide
      req := by
        have hd : s091A_d3.dcnt (some 2) = 2 := by decide
        have hp : (s091A_d3.pins (s017codeFrame 5 8363771) s091A_S3 (some 2)).card = 3 := by
          unfold S090Data.pins; rw [hf]; decide
        have hR : ∑ t ∈ s091A_d3.R0, s091A_d3.δ t = s090lg (1 - 1 / 2) 4 := by
          simp [s091A_d3]
        have hP : ∑ u ∈ s091A_d3.Pd, s090gain (1 - 1 / 2) (s091A_d3.dcnt u)
            (s091A_d3.pins (s017codeFrame 5 8363771) s091A_S3 u).card =
            s090gain (1 - 1 / 2) 2 3 := by
          rw [show s091A_d3.Pd = {some 2} from rfl, Finset.sum_singleton, hd, hp]
        rw [hR, hP]
        exact s091A_gain }

/-- The set of all five non-central points. -/
def s091A_S1 : Finset (Option (Fin 5)) := {some 0, some 1, some 2, some 3, some 4}

set_option maxRecDepth 100000 in
/-- `{y₁, …, y₅}` is crudely bounded in both classes (pendants `y₁ → y₃`, `y₂ → y₄`). -/
lemma s091A_crude_S1 (code : ℕ) (hc : code = 8101627 ∨ code = 8363771) :
    s088Crude (s017codeFrame 5 code) s091A_S1 := by
  rcases hc with rfl | rfl
  · exact s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
      (by unfold s091A_S1; s091A_dec) (by decide) (by unfold s091A_S1; s091A_dec) (by decide)
      (by decide) (by unfold s091A_S1; s091A_dec)
  · exact s091_crude_of _ {some 0, some 1} (s091α2 (some 0) (some 2) (some 1) (some 3))
      (by unfold s091A_S1; s091A_dec) (by decide) (by unfold s091A_S1; s091A_dec) (by decide)
      (by decide) (by unfold s091A_S1; s091A_dec)

set_option maxRecDepth 100000 in
/-- In class `8101627`, `{y₂, y₃, y₄, y₅}` is crudely bounded (pendant `y₂ → y₄`). -/
lemma s091A_crude_S3 : s088Crude (s017codeFrame 5 8101627) s091A_S3 :=
  s091_crude_of _ {some 1} (s091α1 (some 1) (some 3))
    (by unfold s091A_S3; s091A_dec) (by decide) (by unfold s091A_S3; s091A_dec) (by decide)
    (by decide) (by unfold s091A_S3; s091A_dec)

set_option maxRecDepth 100000 in
/-- `{y₃, y₄, y₅}` is sharply bounded by Theorem 109 in both classes. -/
lemma s091A_sharp_S2' (code : ℕ) (hc : code = 8101627 ∨ code = 8363771) :
    s108Sharp (s017codeFrame 5 code) (1 / 2) s091A_S2 := by
  rcases hc with rfl | rfl
  · exact s091A_sharp_S2 (by unfold s091A_S2; s091A_dec) (by unfold s091A_S2; s091A_dec)
      (by decide) (by decide) (by decide) (by unfold s091A_S2; s091A_dec) (by decide)
  · exact s091A_sharp_S2 (by unfold s091A_S2; s091A_dec) (by unfold s091A_S2; s091A_dec)
      (by decide) (by decide) (by decide) (by unfold s091A_S2; s091A_dec) (by decide)

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 with the addendum for class `8101627`. -/
theorem S091A_hyp_8101627 :
    S091AHyp (s017codeFrame 5 8101627) (some 4) (some 2) (some 0) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091A_dec
  forced := by s091A_dec
  loop := by s091A_dec
  cs := by s091A_dec
  cb := by s091A_dec
  miss := by s091A_dec
  others := s091A_others_of _ [s091A_S1, s091A_S2, s091A_S3]
    (by unfold s091A_S1 s091A_S2 s091A_S3; s091A_dec) (by
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact Or.inr (Or.inl (s091A_crude_S1 _ (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (s091A_sharp_S2' _ (Or.inl rfl)))))
      · exact Or.inr (Or.inl s091A_crude_S3))

set_option maxRecDepth 100000 in
/-- The hypotheses of Theorem 91 with the addendum for class `8363771`. -/
theorem S091A_hyp_8363771 :
    S091AHyp (s017codeFrame 5 8363771) (some 4) (some 2) (some 0) (some 3) where
  hsc := by decide
  hsb := by decide
  hsy := by decide
  hcb := by decide
  hcy := by decide
  hby := by decide
  notExcl := by s091A_dec
  forced := by s091A_dec
  loop := by s091A_dec
  cs := by s091A_dec
  cb := by s091A_dec
  miss := by s091A_dec
  others := s091A_others_of _ [s091A_S1, s091A_S2, s091A_S3]
    (by unfold s091A_S1 s091A_S2 s091A_S3; s091A_dec) (by
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact Or.inr (Or.inl (s091A_crude_S1 _ (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (s091A_sharp_S2' _ (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inl s091A_sharp_S3)))

/-- **`cor:joint-pairs`, the two classes "with the addendum"**: `8101627` and `8363771` are
absent at `p = 1/2` by Theorem 91 with the addendum to Theorem 109, and their characteristic
formulae are in `ML^as \ ML^r`. -/
theorem S091A_cor : ∀ code ∈ [8101627, 8363771],
    Absent (1 / 2) (s017codeFrame 5 code) ∧
      Modal.chi (s017codeFrame 5 code) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 code) ∉ MLr (Option (Fin 5)) := by
  intro code hcode
  have hA : Absent (1 / 2) (s017codeFrame 5 code) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcode
    rcases hcode with rfl | rfl
    · exact S091A S091A_hyp_8101627
    · exact S091A S091A_hyp_8363771
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 code⟩⟩

end Modal.Random
