import Maths.Statements.S159

/-!
# S161 = Theorem 161 (monograph chapter 8): the Poisson limit — partial

Source: `thesis/statements/161-poisson-limit.md`, monograph chapter 8.

## Status

**Theorem 161 itself is not verified.** What is verified here and in `S159.lean`:

* **Claim 1 of the proof** (the new ingredient, "the dependency graph"): the event `H_ω` of
  Theorem 93 is determined by the arrows that *end* in a point of `S_ω = V ∪ R ∪ Q ∪ T`
  (`s161_dep`); so configurations with disjoint point sets have independent events
  (`s161_indep`), and `H_ω` is independent of every event determined by the arrows ending
  outside `S_ω` (`s161_indep_out`; this is `b₃ = 0` in the Chen–Stein bound). Sizes are
  arbitrary (`s062Cfg n s`), not only those of the windows.
* From Theorem 159 (`S159_part2`, `S159_part3_window_seq`): `limsup Pr ≤ λ*` and, along the
  sizes with parameter `a`, `limsup ≤ λ(a)`; since `1 - e^{-λ} ≤ λ`, these are consistent with
  (and weaker than) part 2 of Theorem 161.

## What is missing for Theorem 161

1. The Chen–Stein theorem in the form of Arratia, Goldstein and Gordon (1989, Theorem 1) for a
   finite sum of indicators with a dependency graph: not in Mathlib, and not formalised here.
2. `b₁, b₂ → 0` uniformly over the sizes with `|μ - q| ≤ A₀ √q`: this needs the pair analysis
   of Theorem 93 (`Maths/Random/S093*.lean`) for the windows `I_A` (that file has the window
   `𝒩_q` of Corollary 94 and the constant `Φ ≤ 2` instead of `1 + o(1)`), and the new class of
   pairs with `a = 0`, `v' ≠ v`, `v ∈ 𝒰'` or `v' ∈ 𝒰` (the last bullet of step 2).
3. `E[W_{q,A}] → φ(a)² (Φ(a) - Φ(a - A))` (Claim 3(i)): the upper bound follows from the
   estimates of `S159Tail.lean`; the lower bound needs a local limit theorem from below (the
   Lean S93 has only `E[W] ≥ e^{-35}`).
4. The box minus the window (Claim 3(ii)) and the passage from `W_{q,A}` to the partitions.

So the exact upper limit `1 - e^{-λ*} = 0.0860` and the lower bound `λ*/(1+λ*)` of Corollary 160
are not verified; the verified bounds are `c_* ≤ limsup ≤ λ* ≤ 0.0908` (`S159_six`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- **Claim 1**: `H_ω` is determined by the arrows ending in `S_ω`. -/
theorem s161_dep {s : Fin 4 → ℕ} (β : Fin 4 → Bool) {ω : Fin 4 → Finset (Fin n)}
    (_hω : ω ∈ s062Cfg n s) :
    DependsOn (s093H β ω) {e : Fin n × Fin n | e.2 ∈ s062U ω} := by
  intro x y hxy
  have hC : ∀ u, ∀ a ∈ s093C ω u, a ∈ s062U ω := fun u a ha => by
    have := s093_C_sub (ω := ω) u ha
    simp only [mem_union] at this
    rcases this with (h | h) | h
    · exact s062_mem_U.2 ⟨0, h⟩
    · exact s062_mem_U.2 ⟨1, h⟩
    · exact s062_mem_U.2 ⟨2, h⟩
  have hX : ∀ i, s093X ω i ⊆ s062U ω := s093_X_sub ω
  unfold s093H s093Row s093Pat s093Req s200N
  refine forall_congr' fun u => and_congr (forall₂_congr fun a ha => ?_) ?_
  · rw [hxy (u, a) (hC u a ha)]
  · refine forall₂_congr fun i _ => not_congr (forall₂_congr fun v hv => ?_)
    rw [hxy (u, v) (hX i hv)]

/-- **Configurations with disjoint point sets have independent events.** -/
theorem s161_indep {s s' : Fin 4 → ℕ} (β : Fin 4 → Bool) {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s') (hd : Disjoint (s062U ω) (s062U ω')) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) =
      pr (1 / 2 : ℝ) (s093H β ω) * pr (1 / 2 : ℝ) (s093H β ω') := by
  refine pr_and (s161_dep β hω) (s161_dep β hω') ?_
  refine Set.disjoint_left.2 fun e h1 h2 => ?_
  exact Finset.disjoint_left.1 hd h1 h2

/-- **`b₃ = 0`**: `H_ω` is independent of every event determined by the arrows ending outside
`S_ω` (for instance any function of the events `H_{ω'}` with `S_{ω'} ∩ S_ω = ∅`). -/
theorem s161_indep_out {s : Fin 4 → ℕ} (β : Fin 4 → Bool) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) {B : (Fin n × Fin n → Bool) → Prop}
    (hB : DependsOn B {e : Fin n × Fin n | e.2 ∉ s062U ω}) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ B x) = pr (1 / 2 : ℝ) (s093H β ω) * pr (1 / 2 : ℝ) B :=
  pr_and (s161_dep β hω) hB (Set.disjoint_left.2 fun _ h1 h2 => h2 h1)

end Modal.Random
