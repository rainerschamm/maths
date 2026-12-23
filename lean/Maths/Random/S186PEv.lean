import Maths.Random.S186Ev
import Maths.Random.S185PEta

/-!
# S186P, part 1: the sizes and their facts for large `n`

`b = ⌈ξ L⌉` (`s186gB`); the sizes `s186qk`: `s185pk` at every frame point but the remainder leaf,
`b - k_c` for the remainder (the leaf `u₀`, or `Q`), `Q` empty when `u ≠ none`.
`S186qFacts`: the facts of `S185P` (`S185PFacts`) and the facts about `b`; `s186q_facts`: they hold
for large `n` when `ξ > 1` (and `ξ ≥ 2` when `u ≠ none`, the book's `ξ ≥ r + 1`) and `c` is
critical.

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Ev` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Ev`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}

/-- **The sizes.** -/
noncomputable def s186qk (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ)
    (i : Fin (m + 1)) : ℕ :=
  match s186gLift i with
  | some t =>
    if ch.u = some t then s186gB ξ n - s185pk ch.sc a rg n ch.c else s185pk ch.sc a rg n t
  | none => if ch.u = none then s186gB ξ n - s185pk ch.sc a rg n ch.c else 0

variable {ch : S186gScheme m} {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ} {n : ℕ}

lemma s186q_k_cs (t : Fin m) : s186qk ch a rg ξ n t.castSucc =
    if ch.u = some t then s186gB ξ n - s185pk ch.sc a rg n ch.c else s185pk ch.sc a rg n t := by
  simp [s186qk]

lemma s186q_k_last : s186qk ch a rg ξ n (Fin.last m) =
    if ch.u = none then s186gB ξ n - s185pk ch.sc a rg n ch.c else 0 := by
  simp [s186qk]

lemma s186q_k_Q : ch.u = none ∨ s186qk ch a rg ξ n (Fin.last m) = 0 := by
  rw [s186q_k_last]
  by_cases h : ch.u = none
  · exact Or.inl h
  · right; simp [h]

lemma s186q_k_t {RF : Option (Fin m) → Option (Fin m) → Prop} (hsc : S186gIs RF ch)
    {t : Fin m} (ht : ch.u ≠ some t) : s186qk ch a rg ξ n t.castSucc = s185pk ch.sc a rg n t := by
  rw [s186q_k_cs, if_neg ht]

lemma s186q_k_c {RF : Option (Fin m) → Option (Fin m) → Prop} (hsc : S186gIs RF ch) :
    s186qk ch a rg ξ n ch.c.castSucc = s185pk ch.sc a rg n ch.c :=
  s186q_k_t hsc fun h => (hsc.rem_some h).2.1 rfl

lemma s186q_k_R : s186qk ch a rg ξ n (s186gRi ch) = s186gB ξ n - s185pk ch.sc a rg n ch.c := by
  cases hu : ch.u with
  | none => rw [s186g_Ri_none hu, s186q_k_last, if_pos hu]
  | some u₀ => rw [s186g_Ri_some hu, s186q_k_cs, if_pos hu]

/-- The facts about the sizes at one `n`. -/
structure S186qFacts (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ) :
    Prop where
  hr1 : ∀ g, 1 ≤ rg g
  F : S185PFacts ch.sc a rg n
  bL : ξ * s059L n ≤ s186gB ξ n
  bL' : (s186gB ξ n : ℝ) < ξ * s059L n + 1
  kcb : s185pk ch.sc a rg n ch.c + 1 ≤ s186gB ξ n
  rem : (ξ - 1) * s059L n ≤ ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ)
  rem2 : ch.u ≠ none → s059L n ≤ ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ)

/-- **The facts hold for large `n`.** -/
theorem s186q_facts (hr1 : ∀ g, 1 ≤ rg g) (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) (hξ2 : ch.u ≠ none
    → 2 ≤ ξ) :
    ∀ᶠ n in atTop, S186qFacts ch a rg ξ n := by
  filter_upwards [s185p_facts ch.sc a rg hr1, s059_tendsto_L.eventually_ge_atTop (2 / (ξ - 1))] with
    n F hL
  have hL0 : 0 < s059L n := by linarith [F.L2]
  have hξ1 : 0 < ξ - 1 := by linarith
  have hkc : (s185pk ch.sc a rg n ch.c : ℝ) ≤ s059L n := (F.crit_L _ hc).1
  have hb1 : ξ * s059L n ≤ s186gB ξ n := Nat.le_ceil _
  have hb2 : (s186gB ξ n : ℝ) < ξ * s059L n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrem2 : 2 ≤ (ξ - 1) * s059L n := by
    rw [div_le_iff₀ hξ1] at hL; linarith
  have hlt : (s185pk ch.sc a rg n ch.c : ℝ) + 1 ≤ s186gB ξ n := by nlinarith
  have hkcb : s185pk ch.sc a rg n ch.c + 1 ≤ s186gB ξ n := by exact_mod_cast hlt
  have hsub : ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) =
      (s186gB ξ n : ℝ) - s185pk ch.sc a rg n ch.c := by
    rw [Nat.cast_sub (by omega)]
  refine ⟨hr1, F, hb1, hb2, hkcb, ?_, fun hu => ?_⟩
  · rw [hsub]; nlinarith
  · have := hξ2 hu
    rw [hsub]; nlinarith

end Modal.GenSM
