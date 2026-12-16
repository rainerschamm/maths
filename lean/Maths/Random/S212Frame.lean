import Maths.Random.S236Types
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# S212: the frame `ℱ_x` with 56 points, its central point, and part (a)

Source: `thesis/statements/212-a-frame-for-the-types-of-the-central-point.md`, monograph
chapter 12 (`\stno{212}`).

**The frame `ℱ_x`** (`Pt`, `arr`): the points `x₀, r, s₁, s₀`; eight *small* points
`q_{ab}` (`sm (false, a, b)`) and `u_{ab}` (`sm (true, a, b)`); 44 *big* points
`z_{ab}^{β,m}` (`bg a b κ`, with `κ = b10, b01` or `b11 m`, `m : Option Sm` the small point
it has no arrow to, `none` for `∅`). The arrows are the book's:

* `x₀ → r, s₁, s₀` and all big points;
* `r →` all small and all big points;
* `s₁ → x₀`, the `q_{ab}` and all big points; `s₀ →` the `q_{ab}` and all big points;
* `q_{ab} → x₀` iff `a`, `→ r` iff `b`, to all small and big points; `u_{ab}`: the same and
  `→ s₁, s₀`;
* `z_{ab}^{β,m} → x₀` iff `a`, `→ r` iff `b`, `→ s₁, s₀` by `β`, to all small points but `m`,
  to all big points.

The central point is `z_{11}^{11,∅}` (`central`). 56 points (`card_Pt`), 128 absent arrows
among the 55 non-central ones (`absent_count`).

**Types** (one variable, `Maths/Random/S236Types.lean`): `g₀ = (0,{0,1})`, `g₁ = (1,{0,1})`,
`d₁ = (1,{0})`, `e₀ = (0,{0})`; `A = (0,{g₀,g₁,d₁})`, `B = (1,{g₀,g₁})`, `C = (1,{g₀})`,
`A' = (0,{g₀,g₁,e₀})`, `C' = (0,{g₀})`; `T₃ = (0,{A,B,C})`, `T₄ = (0,{A',B,C'})`
(Theorem 211 of the source).

**Part (a)** (`partA3`, `partA4`): `x₀` has the type `T₃` under the valuation true at
`r, s₁, s₀` and the four `u_{ab}`, and `T₄` under the valuation true at `r` and the `u_{ab}`.
Proved from the frame's structure (types of all points, then of the successors of `x₀`), with
`decide` only on closed statements about `Pt`.
-/

namespace Modal.S212

open Modal.S236 Finset

/-! ## Types -/

def g0 : T1 := (false, {false, true})
def g1 : T1 := (true, {false, true})
def d1 : T1 := (true, {false})
def e0 : T1 := (false, {false})
def tA : T2 := (false, {g0, g1, d1})
def tB : T2 := (true, {g0, g1})
def tC : T2 := (true, {g0})
def tA' : T2 := (false, {g0, g1, e0})
def tC' : T2 := (false, {g0})
/-- `T₃ = (0, {A, B, C})`. -/
def T3t : T3 := (false, {tA, tB, tC})
/-- `T₄ = (0, {A', B, C'})`. -/
def T4t : T3 := (false, {tA', tB, tC'})

/-- `φ_{T₃}`: "this point does not have the type `T₃`". -/
noncomputable def phiT3 : Formula ℕ := Formula.neg (hat3 T3t)
/-- `φ_{T₄}`. -/
noncomputable def phiT4 : Formula ℕ := Formula.neg (hat3 T4t)

/-! ## The frame -/

/-- Small points: `(kind, a, b)`, kind `false` for `q`, `true` for `u`. -/
abbrev Sm := Bool × Bool × Bool

/-- The `β`-and-`m` index of a big point. -/
inductive Kd
  | b10
  | b01
  | b11 (m : Option Sm)
  deriving DecidableEq

/-- The points of `ℱ_x`. -/
inductive Pt
  | x0
  | r
  | s1
  | s0
  | sm (i : Sm)
  | bg (a b : Bool) (κ : Kd)
  deriving DecidableEq

/-- The eight small indices. -/
def smList : List Sm :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

lemma mem_smList (i : Sm) : i ∈ smList := by
  obtain ⟨a, b, c⟩ := i; cases a <;> cases b <;> cases c <;> decide

/-- The eleven big kinds. -/
def kdList : List Kd := [Kd.b10, Kd.b01, Kd.b11 none] ++ smList.map fun i => Kd.b11 (some i)

instance : Fintype Kd where
  elems := ⟨(kdList : Multiset Kd), by decide⟩
  complete k := by
    show k ∈ kdList
    rcases k with _ | _ | _ | i
    · decide
    · decide
    · decide
    · simp only [kdList, List.mem_append, List.mem_map]
      exact Or.inr ⟨i, mem_smList i, rfl⟩

/-- All 56 points. -/
def ptList : List Pt :=
  [Pt.x0, Pt.r, Pt.s1, Pt.s0] ++ smList.map Pt.sm ++
    ([false, true].flatMap fun a => [false, true].flatMap fun b => kdList.map (Pt.bg a b))

instance : Fintype Pt where
  elems := ⟨(ptList : Multiset Pt), by decide⟩
  complete u := by
    show u ∈ ptList
    rcases u with _ | _ | _ | _ | i | ⟨a, b, κ⟩
    · decide
    · decide
    · decide
    · decide
    · simp only [ptList, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨i, mem_smList i, rfl⟩)
    · simp only [ptList, List.mem_append, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨a, by cases a <;> decide, b, by cases b <;> decide, κ,
        Fintype.complete κ, rfl⟩

namespace Kd

/-- Arrow into `s₁`. -/
def h1 : Kd → Bool
  | b10 => true
  | b01 => false
  | b11 _ => true

/-- Arrow into `s₀`. -/
def h0 : Kd → Bool
  | b10 => false
  | b01 => true
  | b11 _ => true

/-- The missed small point. -/
def miss : Kd → Option Sm
  | b11 m => m
  | _ => none

end Kd

open Pt

/-- The arrows of `ℱ_x`. -/
def arr : Pt → Pt → Bool
  | x0, x0 => false
  | x0, r => true
  | x0, s1 => true
  | x0, s0 => true
  | x0, sm _ => false
  | x0, bg _ _ _ => true
  | r, sm _ => true
  | r, bg _ _ _ => true
  | r, _ => false
  | s1, x0 => true
  | s1, sm i => !i.1
  | s1, bg _ _ _ => true
  | s1, _ => false
  | s0, sm i => !i.1
  | s0, bg _ _ _ => true
  | s0, _ => false
  | sm i, x0 => i.2.1
  | sm i, r => i.2.2
  | sm i, s1 => i.1
  | sm i, s0 => i.1
  | sm _, sm _ => true
  | sm _, bg _ _ _ => true
  | bg a _ _, x0 => a
  | bg _ b _, r => b
  | bg _ _ κ, s1 => κ.h1
  | bg _ _ κ, s0 => κ.h0
  | bg _ _ κ, sm j => decide (κ.miss ≠ some j)
  | bg _ _ _, bg _ _ _ => true

/-- `ℱ_x` as a relation. -/
def Fx : Pt → Pt → Prop := fun a b => arr a b = true

instance : DecidableRel Fx := fun a b => inferInstanceAs (Decidable (arr a b = true))

/-- The central point `z_{11}^{11,∅}`. -/
def central : Pt := bg true true (Kd.b11 none)

theorem card_Pt : Fintype.card Pt = 56 := by decide

theorem isCentral : IsCentral Fx central := by
  refine ⟨rfl, fun u => ?_⟩
  revert u; decide

set_option maxRecDepth 20000 in
/-- 128 absent arrows among the 55 non-central points. -/
theorem absent_count :
    ((univ : Finset (Pt × Pt)).filter fun e => e.1 ≠ central ∧ e.2 ≠ central ∧
      arr e.1 e.2 = false).card = 128 := by decide

/-! ## Part (a) -/

/-- The colours of the valuation for `T₃` (`t = true`) and `T₄` (`t = false`). -/
def colT (t : Bool) : Pt → Bool
  | r => true
  | s1 => t
  | s0 => t
  | sm i => i.1
  | _ => false

/-- The valuation. -/
def Val (t : Bool) : ℕ → Set Pt := fun _ => {u | colT t u = true}

lemma col_Val (t : Bool) (u : Pt) : col (Val t) u = colT t u := by
  cases h : colT t u
  · rw [col_eq_false]; simp [Val, h]
  · rw [col_eq_true]; simp [Val, h]

/-- A computable 1-type. -/
def tp1c (t : Bool) (u : Pt) : T1 :=
  (colT t u, univ.filter fun c => ∃ w, arr u w = true ∧ colT t w = c)

lemma tp1_eq (t : Bool) (u : Pt) : tp1 Fx (Val t) u = tp1c t u := by
  refine Prod.ext (col_Val t u) ?_
  ext c
  rw [mem_tp1]
  simp only [tp1c, mem_filter, mem_univ, true_and, col_Val, Fx]

/-- The 1-types as codes: `0 = g₀`, `1 = g₁`, `2 = d₁`, `3 = e₀`. -/
def code1 : T1 → Fin 5 := fun τ =>
  if τ = g0 then 0 else if τ = g1 then 1 else if τ = d1 then 2 else if τ = e0 then 3 else 4

/-- The expected 1-type codes. -/
def f1 (t : Bool) : Pt → Fin 5
  | r => 1
  | s1 => if t then 2 else 3
  | s0 => if t then 2 else 3
  | sm i => if i.1 then 1 else 0
  | _ => 0

lemma tp1c_code (t : Bool) : ∀ u, code1 (tp1c t u) = f1 t u := by
  revert t; decide

def dec1 : Fin 5 → T1 := ![g0, g1, d1, e0, (true, ∅)]

lemma tp1c_eq (t : Bool) (u : Pt) : tp1c t u = dec1 (f1 t u) := by
  have h := tp1c_code t u
  have hne : f1 t u ≠ 4 := by revert u; revert t; decide
  unfold code1 at h
  split_ifs at h with h0 h1 h2 h3
  · rw [h0, ← h]; rfl
  · rw [h1, ← h]; rfl
  · rw [h2, ← h]; rfl
  · rw [h3, ← h]; rfl
  · exact absurd h.symm hne

/-- The successors of `x₀` and their 2-types. -/
lemma tp2_succ (t : Bool) (w : Pt) :
    tp2 Fx (Val t) w = (colT t w, univ.filter fun τ => ∃ v, arr w v = true ∧
      dec1 (f1 t v) = τ) := by
  refine Prod.ext (col_Val t w) ?_
  ext τ
  rw [mem_tp2]
  simp only [mem_filter, mem_univ, true_and, Fx, tp1_eq, tp1c_eq]

/-- The 2-type codes of the successors of `x₀`. -/
def f2 (w : Pt) : Fin 3 :=
  match w with
  | r => 1
  | s1 => 2
  | s0 => 2
  | _ => 0

/-- The set of 1-type codes of the successors. -/
def succ1 (t : Bool) (w : Pt) : Finset (Fin 5) :=
  univ.filter fun c => ∃ v, arr w v = true ∧ f1 t v = c

lemma succ1_spec (t : Bool) :
    ∀ w, arr x0 w = true → succ1 t w =
      (if f2 w = 0 then {0, 1, if t then 2 else 3} else if f2 w = 1 then {0, 1} else {0}) := by
  revert t; decide

lemma dec1_inj : Function.Injective dec1 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [dec1, g0, g1, d1, e0] <;> exact absurd h (by decide)

lemma image_dec1 (t : Bool) (w : Pt) :
    (univ.filter fun τ => ∃ v, arr w v = true ∧ dec1 (f1 t v) = τ) =
      (succ1 t w).image dec1 := by
  ext τ
  simp only [succ1, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨f1 t v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨c, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩

/-- The 2-type of a successor of `x₀`. -/
def T2of (t : Bool) : Fin 3 → T2 := ![if t then tA else tA', tB, if t then tC else tC']

lemma tp2_x0succ (t : Bool) (w : Pt) (hw : Fx x0 w) : tp2 Fx (Val t) w = T2of t (f2 w) := by
  rw [tp2_succ t w, image_dec1, succ1_spec t w hw]
  have hc : ∀ w, arr x0 w = true → colT t w = (if f2 w = 0 then false else if f2 w = 1 then true
      else t) := by revert t; decide
  rw [hc w hw]
  generalize f2 w = c
  fin_cases c <;> cases t <;> simp [T2of, tA, tA', tB, tC, tC', dec1]

lemma f2_range : ∀ c : Fin 3, ∃ w, arr x0 w = true ∧ f2 w = c := by decide

/-- **Part (a)**: `x₀` has the type `T₃` (`t = true`) or `T₄` (`t = false`). -/
theorem partA (t : Bool) : tp3 Fx (Val t) x0 = if t then T3t else T4t := by
  have hset : (tp3 Fx (Val t) x0).2 = univ.image (T2of t) := by
    ext σ
    rw [mem_tp3]
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨f2 w, (tp2_x0succ t w hw).symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨w, hw, rfl⟩ := f2_range c
      exact ⟨w, hw, tp2_x0succ t w hw⟩
  refine Prod.ext ?_ ?_
  · show col (Val t) x0 = _
    rw [col_Val]; cases t <;> rfl
  · rw [hset]
    cases t <;> decide

theorem partA3 : tp3 Fx (Val true) x0 = T3t := partA true
theorem partA4 : tp3 Fx (Val false) x0 = T4t := partA false

/-- `φ_{T₃}` and `φ_{T₄}` fail at `x₀`. -/
theorem not_validOn_phiT3 : ¬ ValidOn Fx phiT3 := fun h => by
  have := h (Val true) x0
  simp only [phiT3, sat_neg, sat_hat3] at this
  exact this partA3

theorem not_validOn_phiT4 : ¬ ValidOn Fx phiT4 := fun h => by
  have := h (Val false) x0
  simp only [phiT4, sat_neg, sat_hat3] at this
  exact this partA4

end Modal.S212
