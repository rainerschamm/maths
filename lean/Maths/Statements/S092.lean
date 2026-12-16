import Maths.Random.S092Bound
import Maths.Random.S092Dens
import Maths.Statements.S071
import Maths.Statements.S091

/-!
# S92 (monograph Theorem 5.33, `thm:ties-almost-absent`): ties make a frame almost absent

Source: `thesis/statements/092-ties-almost-absent.md` and the monograph, chapter 5, section
`sec:ties` (`def:sharply-bounded-equality`, `thm:ties-almost-absent`), with
`lem:capped-clusters`(b) (S89(b)).

## Definitions

* `s092SharpEq RF p S` (`def:sharply-bounded-equality`): `S` is not excluded and there are
  choices `d : S090Data V` satisfying every condition of "sharply bounded with leaves" of
  Theorem 90 except (S) (`S090Data.ValidE`, which is `S090Data.Valid` without its field `req`),
  with `∑_{t ∈ R₀} δ_t = ∑_{u paid} γ_u`, and a core point `t ∉ Mg` whose cost is not the line
  `Θ_t < 1` (`t ∉ d.Pl p`). By the field `cost`, the cost of such a point is the line of a capped
  leaf or the line of a tied leaf (`s092_cost_of_eq`): this is the book's "for at least one core
  point `t` the cost `δ_t` is taken from the line for a capped leaf or from the line for a tied
  leaf", **except** when that line has the same value as the line `Θ_t < 1` (`Θ_t = 3/4` for a
  capped leaf, `Θ_t = 1/2` for a tied leaf). The second exception is covered anyway (see `W`
  below); the first one (`q^{d_ℓ} = 3/4` for the single capped leaf `ℓ`) is not, and never occurs
  at `p = 1/2`.
* `s092Criterion RF p`: every `S ⊊ V` is excluded, crudely bounded, sharply bounded with leaves
  (Theorem 90), or sharply bounded with equality.
* `s092g q c₅ n = min(c₅, inf_{k ∈ ℤ} φ(n q^k/(2K)))`, `φ(t) = t - 1 - ln t`,
  `K = s087K q n = ⌊L - log_{1/q} L⌋`, `L = s087L q n = log_{1/q} n`
  (`Maths/Random/S092Cycle.lean`).

## Statements (all verified, no `sorry`)

* **Theorem 92** (`S092`): for `0 < p < 1` and a finite frame with `s092Criterion RF p` there
  are `c₅ > 0` and `C` with `Pr(𝒢_n ↠ ℱ) ≤ (log n)^C e^{-K g(n)}` for all large `n`
  (`g = s092g (1 - p) c₅`). The constant `c₅` depends on `ℱ` and `p`, as in the book.
* **The sizes** (`S092_sizes`): with these `c₅, C`, `Pr(𝒢_n ↠ ℱ) → 0` along the sizes with
  `g(n) ≥ 2(C+1) ln L/L`, and the other sizes have density `0` (density as in
  `Maths/Statements/S096.lean`).
* `S092_almostAbsent`: `ℱ` is almost absent for `p` (`s071AlmostAbsent`, `def:categories`).
* `S092_MLd`: `χ_ℱ ∈ ML^d` for `p` (for a frame on a finite type).
* `S092W`, `S092W_almostAbsent`, `S092W_MLd`: the same under the weaker hypothesis
  `s092CriterionW` (`s092SharpEqW`, `Maths/Random/S092Bound.lean`): equality in (S) and a core
  point of weight `ρ_t = 1/2` (`S090Data.ρc`): a capped or tied leaf, or a core point with
  `Θ_t = 1/2`. The last case is a weight `ρ = 1/2`, whose exceptional position is the same
  `n q^k = 2K` (the book's remark: "Lemma 89(b) has an analogue for weights, with the
  exceptional position at `1/ρ`").
* **Application** (`S092_hyp_16096495`, …, `S092_hyp_20446843`, `S092_cor`): the six classes
  with five non-central points of the book's remark, `16096495`, `16103279`, `16113007`,
  `20315515`, `20446587`, `20446843` (`s017codeFrame 5`), satisfy the hypothesis at `p = 1/2`,
  so they are almost absent and `χ_ℱ ∈ ML^d` at `p = 1/2`. In each, `S₀ = {y₂, y₃, y₄, y₅}` is
  sharply bounded with equality (`s092dat`): a core of two points with no arrows between them,
  a tied leaf (`d = 0`, `m = 1`) of one of them (cost `δ = 2`), and a paid point with two given
  pairs and one pin or three given pairs and no pin (gain `γ = 2`); for `16103279` (absent
  arrows `15 23 32 35 43 45 55`) the core is `{y₂, y₃}`, the leaf `y₄` of `y₃`, the paid point
  `y₅` with `(y₃,y₅)`, `(y₄,y₅)` and the pin `y₂`. The set `{y₁, …, y₅}` is crudely bounded
  with the pendant `y₁` (`s091_crude_of`) and every other set is excluded (by `decide`). These
  classes are oscillating by Corollary 94 (not formalised here); Theorem 92 gives only that
  they are almost absent, as the book says.

## The proof (differences from the book)

* The book's proof is "Theorem 90's proof, with Lemma 89(b) at the capped or tied index". The
  formalisation of Theorem 90 (`Maths/Statements/S090.lean`) does not use Lemma 89: a capped or
  a tied leaf turns its core point into a **weighted** index of Lemma 87 with weight `1/2`
  (Chernoff bounds `s090_capped_sum`, `s090_tied_sum`). So here Lemma 89(b) is replaced by its
  analogue for a weighted index of weight `1/2` (`s092_single_sum` in
  `Maths/Random/S092Cycle.lean`): the term of the index is `ρ^{-K} e^{-K φ(ρ μ q^a) + …}` and
  `ρ μ q^a = n q^{K+a}/(2K)`, so `φ ≥ g(n)` gives the factor `e^{-K g(n)}`; the tails are
  absorbed as in Lemma 87 because `c₅ ≤ c/2`. Lemma 89(b) itself is not formalised.
* The lemmas of Theorem 90 that take a `Valid` hypothesis do not use the requirement (S); they
  are repeated verbatim for `ValidE` (`Maths/Random/S092Valid.lean`, `S092Sharp.lean`), with
  `core_sum`/`sharp_total` generalised to any bound per core point (`core_sum_gen`,
  `sharp_total_gen`), and `s092_j_sharp`, `s092_eq_ev` (`Maths/Random/S092J.lean`) follow
  `s090_j_sharp`, `s090_sharp_ev`. The combination over all sets (`s092_bound`) is `S090`'s with
  `c₅ ≤ min(c_max, η ω)`, so that `n^{-η} ≤ e^{-K g(n)}`, as in the book.
* The sizes: the book counts the sizes with `|n q^k/(2K) - 1| ≤ √(3δ_L)` in blocks `[N, N/q)`;
  here (`s092_density`, `Maths/Random/S092Dens.lean`) the count is over pairs `(κ, m)`
  (`κ = K(n)`, `|m - κ| ≤ c₄`) of intervals of relative width `r`, at most
  `C₁ r N + C₂ (K(N) + 1)` sizes below `N`, for every `r ∈ (0, 1/2]`; so for every `δ_n → 0`
  the sizes with `g(n) < δ_n` have density `0`.
-/

namespace Modal.Random

open Finset Filter Topology

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- **Sharply bounded with equality** (`def:sharply-bounded-equality`). -/
def s092SharpEq (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ d : S090Data V, d.ValidE RF p S ∧
    ∑ t ∈ d.R0, d.δ t = ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card ∧
    ∃ t ∈ d.R0, t ∉ d.Mg ∧ t ∉ d.Pl p

/-- **The hypothesis of Theorem 92.** -/
def s092Criterion (p : ℝ) : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S ∨
    s092SharpEq RF p S

/-- The hypothesis with the weight form `s092SharpEqW`. -/
def s092CriterionW (p : ℝ) : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S ∨
    s092SharpEqW RF p S

end defs

section basic

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The special core point of `s092SharpEq` has its cost from the line of a capped leaf or from
the line of a tied leaf. -/
theorem s092_cost_of_eq {p : ℝ} {S : Finset V} {d : S090Data V} (hd : d.ValidE RF p S)
    {t : V} (ht : t ∈ d.R0) (hM : t ∉ d.Mg) (hP : t ∉ d.Pl p) :
    (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
    (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
      d.δ t = s090lg (1 - p) 4 - d.dcnt l) := by
  classical
  have hPl : ∀ (h1 : d.Θ (1 - p) t < 1), d.δ t ≠ s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t)) :=
    fun h1 h2 => hP (Finset.mem_filter.2 ⟨ht, hM, h1, h2⟩)
  rcases hd.cost t ht with ⟨hM', -⟩ | ⟨-, h⟩
  · exact absurd hM' hM
  rcases h with ⟨h0, hδ⟩ | ⟨h1, h2⟩ | h | h
  · exfalso
    have hΘ : d.Θ (1 - p) t = 0 := by simp [S090Data.Θ, h0]
    apply hPl (by rw [hΘ]; norm_num)
    rw [hδ, hΘ]; simp [s090lg]
  · exact absurd h2 (hPl h1)
  · exact Or.inl h
  · exact Or.inr h

/-- The book's form implies the weight form. -/
theorem s092SharpEq.toW {p : ℝ} {S : Finset V} (h : s092SharpEq RF p S) : s092SharpEqW RF p S := by
  obtain ⟨hnex, d, hd, heq, t, ht, hM, hP⟩ := h
  refine ⟨hnex, d, hd, heq, t, ht, ?_⟩
  classical
  unfold S090Data.ρc
  simp [hM, hP]

theorem s092Criterion.toW {p : ℝ} (h : s092Criterion RF p) : s092CriterionW RF p := by
  intro S hS
  rcases h S hS with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.toW))

/-- Theorem 90's hypothesis implies Theorem 92's. -/
theorem s092Criterion_of_s090 {p : ℝ} (h : s090Criterion RF p) : s092Criterion RF p := by
  intro S hS
  rcases h S hS with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end basic

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- **S92W**: Theorem 92 under the weight form of the hypothesis. -/
theorem S092W {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionW RF p) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) :=
  s092_bound hp0 hp1 hcrit

/-- **S92 (Theorem 92, monograph Theorem 5.33).** Let `0 < p < 1` and let `ℱ` be a finite frame
such that every `S ⊊ V` is excluded, crudely bounded, sharply bounded with leaves, or sharply
bounded with equality, for `p`. Then there are `c₅ > 0` and `C` with
`Pr(𝒢_n ↠ ℱ) ≤ (log n)^C e^{-K g(n)}` for all large `n`. -/
theorem S092 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092Criterion RF p) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) :=
  S092W hp0 hp1 hcrit.toW

/-- `2(C+1) ln L / L → 0`. -/
lemma s092_thr_tendsto {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (C : ℕ) :
    Tendsto (fun n : ℕ => 2 * ((C : ℝ) + 1) * Real.log (s087L q n) / s087L q n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (s087_L_tendsto hq0 hq1)
  have h2 := h.const_mul (2 * ((C : ℝ) + 1))
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- **The sizes** (from a bound of the form of Theorem 92): `Pr → 0` along the sizes with
`g(n) ≥ 2(C+1) ln L/L`, and the other sizes have density `0`. -/
theorem s092_sizes_of_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c5 : ℝ} (hc5 : 0 < c5) {C : ℕ}
    (hb : ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n))) :
    Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF))
        (atTop ⊓ 𝓟 {n | 2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n ≤
          s092g (1 - p) c5 n}) (𝓝 0) ∧
      DensityZero {n | s092g (1 - p) c5 n <
        2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n} := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  refine ⟨?_, s092_density hq0 hq1 hc5 (s092_thr_tendsto hq0 hq1 C)⟩
  set ω := Real.log (1 / (1 - p)) with hωdef
  have hω : 0 < ω := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  -- on the set, the bound is at most `ω^C / L`
  have hlim : Tendsto (fun n : ℕ => ω ^ C / s087L (1 - p) n) atTop (𝓝 0) :=
    (s087_L_tendsto hq0 hq1).const_div_atTop _
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
    (hlim.mono_left inf_le_left)
  have h1 : ∀ᶠ n : ℕ in atTop, (prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) ∧
        (1 ≤ s087L (1 - p) n ∧ s087L (1 - p) n / 2 ≤ s087K (1 - p) n) ∧ 1 ≤ n) := by
    filter_upwards [hb, s087_eventually hq0 hq1 (c0 := 1) zero_le_one 0,
      eventually_ge_atTop 1] with n h1 h2 h3
    exact ⟨h1, ⟨h2.1, h2.2.2.1⟩, h3⟩
  have hev := (h1.filter_mono (inf_le_left (b := 𝓟 {n | 2 * ((C : ℝ) + 1) *
    Real.log (s087L (1 - p) n) / s087L (1 - p) n ≤ s092g (1 - p) c5 n}))).and
    (Eventually.filter_mono inf_le_right (mem_principal_self _))
  filter_upwards [hev] with n hn
  obtain ⟨⟨hbn, ⟨hL1, hKL⟩, hn1⟩, hg⟩ := hn
  set L := s087L (1 - p) n with hL
  set K := s087K (1 - p) n with hK
  set g := s092g (1 - p) c5 n with hgdef
  have hLpos : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : Real.log n = ω * L := by
    rw [hL, s087L, ← hωdef, mul_div_cancel₀ _ hω.ne']
  -- `K g ≥ (C+1) ln L`
  have hKg : ((C : ℝ) + 1) * Real.log L ≤ K * g := by
    have h1 : 2 * ((C : ℝ) + 1) * Real.log L ≤ g * L := by rwa [div_le_iff₀ hLpos] at hg
    have hg0 : 0 ≤ g := le_trans (by positivity) hg
    nlinarith
  have hexp : Real.exp (-(K * g)) ≤ Real.exp (-(((C : ℝ) + 1) * Real.log L)) :=
    Real.exp_le_exp.2 (by linarith)
  have hexpL : Real.exp (-(((C : ℝ) + 1) * Real.log L)) = 1 / L ^ (C + 1) := by
    rw [Real.exp_neg, show ((C : ℝ) + 1) * Real.log L = Real.log (L ^ (C + 1)) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]
  calc _ ≤ Real.log n ^ C * Real.exp (-(K * g)) := hbn
    _ ≤ (ω * L) ^ C * (1 / L ^ (C + 1)) := by
        rw [hlogn, ← hexpL]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ω ^ C / L := by
        rw [mul_pow, pow_succ]; field_simp

/-- **S92, the sizes** (the book's "Hence"): with the constants of `S092`, `Pr(𝒢_n ↠ ℱ) → 0`
along every sequence of sizes with `g(n) ≥ 2(C+1) ln L/L`, and these are all sizes outside a
set of density `0`. -/
theorem S092_sizes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092Criterion RF p) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ,
      (∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n))) ∧
      Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF))
        (atTop ⊓ 𝓟 {n | 2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n ≤
          s092g (1 - p) c5 n}) (𝓝 0) ∧
      DensityZero {n | s092g (1 - p) c5 n <
        2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n} := by
  obtain ⟨c5, hc5, C, hb⟩ := S092 hp0 hp1 hcrit
  exact ⟨c5, hc5, C, hb, s092_sizes_of_bound hp0 hp1 hc5 hb⟩

/-- Almost absent from the weight form. -/
theorem S092W_almostAbsent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionW RF p) :
    s071AlmostAbsent p RF := by
  obtain ⟨c5, hc5, C, hb⟩ := S092W hp0 hp1 hcrit
  obtain ⟨hT, hD⟩ := s092_sizes_of_bound hp0 hp1 hc5 hb
  refine ⟨{n | 2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n ≤
    s092g (1 - p) c5 n}, ?_, hT⟩
  unfold DensityOne
  convert hD using 1
  ext n; simp

/-- **S92, consequence**: `ℱ` is almost absent for `p` (`def:categories`). -/
theorem S092_almostAbsent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092Criterion RF p) :
    s071AlmostAbsent p RF :=
  S092W_almostAbsent hp0 hp1 hcrit.toW

end main

section logic

variable {V : Type} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- `χ_ℱ ∈ ML^d` from the weight form. -/
theorem S092W_MLd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionW RF p) :
    Modal.chi RF ∈ MLd p V := by
  rw [MLd_eq hp0.le hp1.le]
  refine s096_chi_mem hp0 hp1.le densityFilter_le_atTop RF ?_
  rw [tendsto_densityFilter_iff]
  obtain ⟨B, hB, hT⟩ := S092W_almostAbsent hp0 hp1 hcrit
  exact ⟨B, hB, hT⟩

/-- **S92, consequence** (part of S96(d)): `χ_ℱ ∈ ML^d` for `p`. -/
theorem S092_MLd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092Criterion RF p) :
    Modal.chi RF ∈ MLd p V :=
  S092W_MLd hp0 hp1 hcrit.toW

end logic

section apply

/-! ## Application: the six classes with five non-central points -/

/-- `S₀ = {y₂, y₃, y₄, y₅}`. -/
def s092S0 : Finset (Option (Fin 5)) := {some 1, some 2, some 3, some 4}

/-- The choices of the application: core `{a, b}` (a cycle of length two), the tied leaf `l` of
`b`, the paid point `u` with the given pairs `Gv`; costs `δ_a = 0`, `δ_b = log_2 4`. -/
noncomputable def s092dat (a b l u : Option (Fin 5))
    (Gv : Finset (Option (Fin 5) × Option (Fin 5))) : S090Data (Option (Fin 5)) where
  R0 := {a, b}
  σ := Equiv.swap a b
  Lf := {l}
  U := ∅
  Pd := {u}
  α := fun v => if v = l then b else v
  own := fun v => (v, if v = l then b else v)
  Gv := Gv
  rcv := fun _ => u
  Mg := ∅
  rep := id
  δ := fun v => if v = b then s090lg (1 / 2) 4 else 0

lemma s092_lg4 : s090lg (1 / 2) 4 = 2 := by
  unfold s090lg
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp; norm_num

/-- `γ = 2` for `e = 2` given pairs and one pin at `p = 1/2`. -/
lemma s092_gain_2_1 : s090gain (1 / 2) 2 1 = 2 := by
  unfold s090gain
  have hterm : ∀ k : ℕ, 2 ≤ ((k : ℝ) + 1) * (((2 : ℕ) : ℝ) - 1) +
      ((1 : ℕ) : ℝ) * s090lg (1 / 2) (1 / (1 - (1 / 2) ^ (k + 1))) := by
    intro k
    have hq : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      rw [pow_succ]; have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h1 : 1 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
      have : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      rw [le_div_iff₀ (by linarith)]; linarith
    have hlg : 0 ≤ s090lg (1 / 2) (1 / (1 - (1 / 2) ^ (k + 1))) :=
      div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : s090lg (1 / 2) (1 / (1 - (1 / 2) ^ (0 + 1))) = 1 := by
        unfold s090lg; norm_num
      rw [this]; norm_num
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; nlinarith
  refine le_antisymm ?_ (le_ciInf hterm)
  refine (ciInf_le ⟨2, by rintro _ ⟨k, rfl⟩; exact hterm k⟩ 0).trans (le_of_eq ?_)
  unfold s090lg; norm_num

/-- `γ = 2` for `e = 3` given pairs and no pin. -/
lemma s092_gain_3_0 : s090gain (1 / 2) 3 0 = 2 := by
  unfold s090gain
  have hterm : ∀ k : ℕ, 2 ≤ ((k : ℝ) + 1) * (((3 : ℕ) : ℝ) - 1) +
      ((0 : ℕ) : ℝ) * s090lg (1 / 2) (1 / (1 - (1 / 2) ^ (k + 1))) := by
    intro k; push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine le_antisymm ?_ (le_ciInf hterm)
  refine (ciInf_le ⟨2, by rintro _ ⟨k, rfl⟩; exact hterm k⟩ 0).trans (le_of_eq ?_)
  norm_num

/-! ### Class `16103279` -/

/-- The choices for `S₀` in class `16103279`. -/
noncomputable def s092d_16103279 : S090Data (Option (Fin 5)) :=
  s092dat (some 1) (some 2) (some 3) (some 4) {(some 2, some 4), (some 3, some 4)}

set_option maxRecDepth 100000 in
lemma s092_forced_16103279 :
    s088Forced (s017codeFrame 5 16103279) s092S0 = {some 1, some 2, some 3} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_16103279 : s092d_16103279.ValidE (s017codeFrame 5 16103279) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_16103279]; decide
  cycles := by unfold s088CycleCover s092d_16103279 s092dat; decide
  roles := by unfold s092d_16103279 s092dat s092S0; decide
  disj_LU := by unfold s092d_16103279 s092dat; decide
  disj_LP := by unfold s092d_16103279 s092dat; decide
  disj_UP := by unfold s092d_16103279 s092dat; decide
  leaf := by unfold s092d_16103279 s092dat; decide
  pend := by simp [s092d_16103279, s092dat]
  pend_inj := by simp [s092d_16103279, s092dat]
  pend_noReturn := by simp [s092d_16103279, s092dat, s088NoReturn]
  own_mem := by unfold s092d_16103279 s092dat; decide
  own_abs := by unfold s092d_16103279 s092dat; decide
  given := by unfold s092d_16103279 s092dat s092S0; decide
  rcv_end := by unfold s092d_16103279 s092dat; decide
  rcv_ok := by rw [s092_forced_16103279]; unfold s092d_16103279 s092dat; decide
  paid_two := by unfold s092d_16103279 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_16103279, s092dat]
  merged := by simp [s092d_16103279, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_16103279.R0 = {some 1, some 2} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_16103279, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_16103279 s092dat s090leaves; decide, ?_⟩
      show (if (some 1 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_16103279.dcnt (some 3) = 0 := by
        unfold s092d_16103279 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_16103279.dcnt (some 3) + s092d_16103279.mcnt (some 3) = 1 := by
        unfold s092d_16103279 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 3, by unfold s092d_16103279 s092dat s090leaves; decide,
        by rw [s092_forced_16103279]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 2 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_16103279 : s092SharpEq (s017codeFrame 5 16103279) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 16103279) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_16103279, s092_valid_16103279, ?_, some 2, by simp [s092d_16103279, s092dat],
    by simp [s092d_16103279, s092dat], ?_⟩
  · have hR : s092d_16103279.R0 = {some 1, some 2} := rfl
    have hP : s092d_16103279.Pd = {some 4} := rfl
    have hpins : (s092d_16103279.pins (s017codeFrame 5 16103279) s092S0 (some 4)).card = 1 := by
      unfold S090Data.pins; rw [s092_forced_16103279]
      unfold s092d_16103279 s092dat S090Data.ML; decide
    have hdc : s092d_16103279.dcnt (some 4) = 2 := by
      unfold s092d_16103279 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_16103279.δ (some 1) = 0 := by
      show (if (some 1 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_16103279.δ (some 2) = s090lg (1 / 2) 4 := by
      show (if (some 2 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_2_1, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_16103279.Θ (1 - 1 / 2) (some 2) = 1 := by
      have hl : s090leaves s092d_16103279.Lf s092d_16103279.α (some 2) = {some 3} := by
        unfold s092d_16103279 s092dat s090leaves; decide
      have hd : s092d_16103279.dcnt (some 3) = 0 := by
        unfold s092d_16103279 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `16103279`** at `p = 1/2`. -/
theorem S092_hyp_16103279 : s092Criterion (s017codeFrame 5 16103279) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16103279) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16103279) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_16103279))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)

/-! ### Class `16096495` -/

/-- The choices for `S₀` in class `16096495`. -/
noncomputable def s092d_16096495 : S090Data (Option (Fin 5)) :=
  s092dat (some 2) (some 3) (some 1) (some 4) {(some 1, some 4), (some 2, some 4), (some 3, some 4)}

set_option maxRecDepth 100000 in
lemma s092_forced_16096495 :
    s088Forced (s017codeFrame 5 16096495) s092S0 = {some 2, some 3, some 1} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_16096495 : s092d_16096495.ValidE (s017codeFrame 5 16096495) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_16096495]; decide
  cycles := by unfold s088CycleCover s092d_16096495 s092dat; decide
  roles := by unfold s092d_16096495 s092dat s092S0; decide
  disj_LU := by unfold s092d_16096495 s092dat; decide
  disj_LP := by unfold s092d_16096495 s092dat; decide
  disj_UP := by unfold s092d_16096495 s092dat; decide
  leaf := by unfold s092d_16096495 s092dat; decide
  pend := by simp [s092d_16096495, s092dat]
  pend_inj := by simp [s092d_16096495, s092dat]
  pend_noReturn := by simp [s092d_16096495, s092dat, s088NoReturn]
  own_mem := by unfold s092d_16096495 s092dat; decide
  own_abs := by unfold s092d_16096495 s092dat; decide
  given := by unfold s092d_16096495 s092dat s092S0; decide
  rcv_end := by unfold s092d_16096495 s092dat; decide
  rcv_ok := by rw [s092_forced_16096495]; unfold s092d_16096495 s092dat; decide
  paid_two := by unfold s092d_16096495 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_16096495, s092dat]
  merged := by simp [s092d_16096495, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_16096495.R0 = {some 2, some 3} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_16096495, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_16096495 s092dat s090leaves; decide, ?_⟩
      show (if (some 2 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_16096495.dcnt (some 1) = 0 := by
        unfold s092d_16096495 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_16096495.dcnt (some 1) + s092d_16096495.mcnt (some 1) = 1 := by
        unfold s092d_16096495 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 1, by unfold s092d_16096495 s092dat s090leaves; decide,
        by rw [s092_forced_16096495]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 3 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_16096495 : s092SharpEq (s017codeFrame 5 16096495) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 16096495) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_16096495, s092_valid_16096495, ?_, some 3, by simp [s092d_16096495, s092dat],
    by simp [s092d_16096495, s092dat], ?_⟩
  · have hR : s092d_16096495.R0 = {some 2, some 3} := rfl
    have hP : s092d_16096495.Pd = {some 4} := rfl
    have hpins : (s092d_16096495.pins (s017codeFrame 5 16096495) s092S0 (some 4)).card = 0 := by
      unfold S090Data.pins; rw [s092_forced_16096495]
      unfold s092d_16096495 s092dat S090Data.ML; decide
    have hdc : s092d_16096495.dcnt (some 4) = 3 := by
      unfold s092d_16096495 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_16096495.δ (some 2) = 0 := by
      show (if (some 2 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_16096495.δ (some 3) = s090lg (1 / 2) 4 := by
      show (if (some 3 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_3_0, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_16096495.Θ (1 - 1 / 2) (some 3) = 1 := by
      have hl : s090leaves s092d_16096495.Lf s092d_16096495.α (some 3) = {some 1} := by
        unfold s092d_16096495 s092dat s090leaves; decide
      have hd : s092d_16096495.dcnt (some 1) = 0 := by
        unfold s092d_16096495 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `16096495`** at `p = 1/2`. -/
theorem S092_hyp_16096495 : s092Criterion (s017codeFrame 5 16096495) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16096495) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16096495) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_16096495))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)

/-! ### Class `16113007` -/

/-- The choices for `S₀` in class `16113007`. -/
noncomputable def s092d_16113007 : S090Data (Option (Fin 5)) :=
  s092dat (some 3) (some 2) (some 1) (some 4) {(some 1, some 4), (some 3, some 4)}

set_option maxRecDepth 100000 in
lemma s092_forced_16113007 :
    s088Forced (s017codeFrame 5 16113007) s092S0 = {some 3, some 2, some 1} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_16113007 : s092d_16113007.ValidE (s017codeFrame 5 16113007) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_16113007]; decide
  cycles := by unfold s088CycleCover s092d_16113007 s092dat; decide
  roles := by unfold s092d_16113007 s092dat s092S0; decide
  disj_LU := by unfold s092d_16113007 s092dat; decide
  disj_LP := by unfold s092d_16113007 s092dat; decide
  disj_UP := by unfold s092d_16113007 s092dat; decide
  leaf := by unfold s092d_16113007 s092dat; decide
  pend := by simp [s092d_16113007, s092dat]
  pend_inj := by simp [s092d_16113007, s092dat]
  pend_noReturn := by simp [s092d_16113007, s092dat, s088NoReturn]
  own_mem := by unfold s092d_16113007 s092dat; decide
  own_abs := by unfold s092d_16113007 s092dat; decide
  given := by unfold s092d_16113007 s092dat s092S0; decide
  rcv_end := by unfold s092d_16113007 s092dat; decide
  rcv_ok := by rw [s092_forced_16113007]; unfold s092d_16113007 s092dat; decide
  paid_two := by unfold s092d_16113007 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_16113007, s092dat]
  merged := by simp [s092d_16113007, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_16113007.R0 = {some 3, some 2} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_16113007, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_16113007 s092dat s090leaves; decide, ?_⟩
      show (if (some 3 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_16113007.dcnt (some 1) = 0 := by
        unfold s092d_16113007 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_16113007.dcnt (some 1) + s092d_16113007.mcnt (some 1) = 1 := by
        unfold s092d_16113007 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 1, by unfold s092d_16113007 s092dat s090leaves; decide,
        by rw [s092_forced_16113007]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 2 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_16113007 : s092SharpEq (s017codeFrame 5 16113007) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 16113007) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_16113007, s092_valid_16113007, ?_, some 2, by simp [s092d_16113007, s092dat],
    by simp [s092d_16113007, s092dat], ?_⟩
  · have hR : s092d_16113007.R0 = {some 3, some 2} := rfl
    have hP : s092d_16113007.Pd = {some 4} := rfl
    have hpins : (s092d_16113007.pins (s017codeFrame 5 16113007) s092S0 (some 4)).card = 1 := by
      unfold S090Data.pins; rw [s092_forced_16113007]
      unfold s092d_16113007 s092dat S090Data.ML; decide
    have hdc : s092d_16113007.dcnt (some 4) = 2 := by
      unfold s092d_16113007 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_16113007.δ (some 3) = 0 := by
      show (if (some 3 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_16113007.δ (some 2) = s090lg (1 / 2) 4 := by
      show (if (some 2 : Option (Fin 5)) = some 2 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_2_1, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_16113007.Θ (1 - 1 / 2) (some 2) = 1 := by
      have hl : s090leaves s092d_16113007.Lf s092d_16113007.α (some 2) = {some 1} := by
        unfold s092d_16113007 s092dat s090leaves; decide
      have hd : s092d_16113007.dcnt (some 1) = 0 := by
        unfold s092d_16113007 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `16113007`** at `p = 1/2`. -/
theorem S092_hyp_16113007 : s092Criterion (s017codeFrame 5 16113007) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16113007) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16113007) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_16113007))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)

/-! ### Class `20315515` -/

/-- The choices for `S₀` in class `20315515`. -/
noncomputable def s092d_20315515 : S090Data (Option (Fin 5)) :=
  s092dat (some 3) (some 4) (some 1) (some 2) {(some 1, some 2), (some 3, some 2), (some 4, some 2)}

set_option maxRecDepth 100000 in
lemma s092_forced_20315515 :
    s088Forced (s017codeFrame 5 20315515) s092S0 = {some 3, some 4, some 1} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_20315515 : s092d_20315515.ValidE (s017codeFrame 5 20315515) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_20315515]; decide
  cycles := by unfold s088CycleCover s092d_20315515 s092dat; decide
  roles := by unfold s092d_20315515 s092dat s092S0; decide
  disj_LU := by unfold s092d_20315515 s092dat; decide
  disj_LP := by unfold s092d_20315515 s092dat; decide
  disj_UP := by unfold s092d_20315515 s092dat; decide
  leaf := by unfold s092d_20315515 s092dat; decide
  pend := by simp [s092d_20315515, s092dat]
  pend_inj := by simp [s092d_20315515, s092dat]
  pend_noReturn := by simp [s092d_20315515, s092dat, s088NoReturn]
  own_mem := by unfold s092d_20315515 s092dat; decide
  own_abs := by unfold s092d_20315515 s092dat; decide
  given := by unfold s092d_20315515 s092dat s092S0; decide
  rcv_end := by unfold s092d_20315515 s092dat; decide
  rcv_ok := by rw [s092_forced_20315515]; unfold s092d_20315515 s092dat; decide
  paid_two := by unfold s092d_20315515 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_20315515, s092dat]
  merged := by simp [s092d_20315515, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_20315515.R0 = {some 3, some 4} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_20315515, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_20315515 s092dat s090leaves; decide, ?_⟩
      show (if (some 3 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_20315515.dcnt (some 1) = 0 := by
        unfold s092d_20315515 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_20315515.dcnt (some 1) + s092d_20315515.mcnt (some 1) = 1 := by
        unfold s092d_20315515 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 1, by unfold s092d_20315515 s092dat s090leaves; decide,
        by rw [s092_forced_20315515]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 4 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_20315515 : s092SharpEq (s017codeFrame 5 20315515) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 20315515) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_20315515, s092_valid_20315515, ?_, some 4, by simp [s092d_20315515, s092dat],
    by simp [s092d_20315515, s092dat], ?_⟩
  · have hR : s092d_20315515.R0 = {some 3, some 4} := rfl
    have hP : s092d_20315515.Pd = {some 2} := rfl
    have hpins : (s092d_20315515.pins (s017codeFrame 5 20315515) s092S0 (some 2)).card = 0 := by
      unfold S090Data.pins; rw [s092_forced_20315515]
      unfold s092d_20315515 s092dat S090Data.ML; decide
    have hdc : s092d_20315515.dcnt (some 2) = 3 := by
      unfold s092d_20315515 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_20315515.δ (some 3) = 0 := by
      show (if (some 3 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_20315515.δ (some 4) = s090lg (1 / 2) 4 := by
      show (if (some 4 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_3_0, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_20315515.Θ (1 - 1 / 2) (some 4) = 1 := by
      have hl : s090leaves s092d_20315515.Lf s092d_20315515.α (some 4) = {some 1} := by
        unfold s092d_20315515 s092dat s090leaves; decide
      have hd : s092d_20315515.dcnt (some 1) = 0 := by
        unfold s092d_20315515 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `20315515`** at `p = 1/2`. -/
theorem S092_hyp_20315515 : s092Criterion (s017codeFrame 5 20315515) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20315515) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20315515) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_20315515))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)

/-! ### Class `20446587` -/

/-- The choices for `S₀` in class `20446587`. -/
noncomputable def s092d_20446587 : S090Data (Option (Fin 5)) :=
  s092dat (some 3) (some 4) (some 1) (some 2) {(some 1, some 2), (some 4, some 2)}

set_option maxRecDepth 100000 in
lemma s092_forced_20446587 :
    s088Forced (s017codeFrame 5 20446587) s092S0 = {some 3, some 4, some 1} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_20446587 : s092d_20446587.ValidE (s017codeFrame 5 20446587) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_20446587]; decide
  cycles := by unfold s088CycleCover s092d_20446587 s092dat; decide
  roles := by unfold s092d_20446587 s092dat s092S0; decide
  disj_LU := by unfold s092d_20446587 s092dat; decide
  disj_LP := by unfold s092d_20446587 s092dat; decide
  disj_UP := by unfold s092d_20446587 s092dat; decide
  leaf := by unfold s092d_20446587 s092dat; decide
  pend := by simp [s092d_20446587, s092dat]
  pend_inj := by simp [s092d_20446587, s092dat]
  pend_noReturn := by simp [s092d_20446587, s092dat, s088NoReturn]
  own_mem := by unfold s092d_20446587 s092dat; decide
  own_abs := by unfold s092d_20446587 s092dat; decide
  given := by unfold s092d_20446587 s092dat s092S0; decide
  rcv_end := by unfold s092d_20446587 s092dat; decide
  rcv_ok := by rw [s092_forced_20446587]; unfold s092d_20446587 s092dat; decide
  paid_two := by unfold s092d_20446587 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_20446587, s092dat]
  merged := by simp [s092d_20446587, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_20446587.R0 = {some 3, some 4} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_20446587, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_20446587 s092dat s090leaves; decide, ?_⟩
      show (if (some 3 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_20446587.dcnt (some 1) = 0 := by
        unfold s092d_20446587 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_20446587.dcnt (some 1) + s092d_20446587.mcnt (some 1) = 1 := by
        unfold s092d_20446587 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 1, by unfold s092d_20446587 s092dat s090leaves; decide,
        by rw [s092_forced_20446587]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 4 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_20446587 : s092SharpEq (s017codeFrame 5 20446587) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 20446587) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_20446587, s092_valid_20446587, ?_, some 4, by simp [s092d_20446587, s092dat],
    by simp [s092d_20446587, s092dat], ?_⟩
  · have hR : s092d_20446587.R0 = {some 3, some 4} := rfl
    have hP : s092d_20446587.Pd = {some 2} := rfl
    have hpins : (s092d_20446587.pins (s017codeFrame 5 20446587) s092S0 (some 2)).card = 1 := by
      unfold S090Data.pins; rw [s092_forced_20446587]
      unfold s092d_20446587 s092dat S090Data.ML; decide
    have hdc : s092d_20446587.dcnt (some 2) = 2 := by
      unfold s092d_20446587 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_20446587.δ (some 3) = 0 := by
      show (if (some 3 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_20446587.δ (some 4) = s090lg (1 / 2) 4 := by
      show (if (some 4 : Option (Fin 5)) = some 4 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_2_1, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_20446587.Θ (1 - 1 / 2) (some 4) = 1 := by
      have hl : s090leaves s092d_20446587.Lf s092d_20446587.α (some 4) = {some 1} := by
        unfold s092d_20446587 s092dat s090leaves; decide
      have hd : s092d_20446587.dcnt (some 1) = 0 := by
        unfold s092d_20446587 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `20446587`** at `p = 1/2`. -/
theorem S092_hyp_20446587 : s092Criterion (s017codeFrame 5 20446587) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20446587) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20446587) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_20446587))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)

/-! ### Class `20446843` -/

/-- The choices for `S₀` in class `20446843`. -/
noncomputable def s092d_20446843 : S090Data (Option (Fin 5)) :=
  s092dat (some 4) (some 3) (some 1) (some 2) {(some 1, some 2), (some 4, some 2)}

set_option maxRecDepth 100000 in
lemma s092_forced_20446843 :
    s088Forced (s017codeFrame 5 20446843) s092S0 = {some 4, some 3, some 1} := by
  unfold s088Forced s088PiStar s088Gstar s088pattern s092S0; decide

set_option maxRecDepth 100000 in
lemma s092_valid_20446843 : s092d_20446843.ValidE (s017codeFrame 5 20446843) (1 / 2) s092S0 where
  core_sub := by rw [s092_forced_20446843]; decide
  cycles := by unfold s088CycleCover s092d_20446843 s092dat; decide
  roles := by unfold s092d_20446843 s092dat s092S0; decide
  disj_LU := by unfold s092d_20446843 s092dat; decide
  disj_LP := by unfold s092d_20446843 s092dat; decide
  disj_UP := by unfold s092d_20446843 s092dat; decide
  leaf := by unfold s092d_20446843 s092dat; decide
  pend := by simp [s092d_20446843, s092dat]
  pend_inj := by simp [s092d_20446843, s092dat]
  pend_noReturn := by simp [s092d_20446843, s092dat, s088NoReturn]
  own_mem := by unfold s092d_20446843 s092dat; decide
  own_abs := by unfold s092d_20446843 s092dat; decide
  given := by unfold s092d_20446843 s092dat s092S0; decide
  rcv_end := by unfold s092d_20446843 s092dat; decide
  rcv_ok := by rw [s092_forced_20446843]; unfold s092d_20446843 s092dat; decide
  paid_two := by unfold s092d_20446843 s092dat S090Data.dcnt s090cnt; decide
  Mg_sub := by simp [s092d_20446843, s092dat]
  merged := by simp [s092d_20446843, s092dat]
  cost := by
    intro t ht
    right
    have hR : s092d_20446843.R0 = {some 4, some 3} := rfl
    rw [hR] at ht
    refine ⟨by simp [s092d_20446843, s092dat], ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · left
      refine ⟨by unfold s092d_20446843 s092dat s090leaves; decide, ?_⟩
      show (if (some 4 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    · rw [Finset.mem_singleton] at ht
      subst ht
      right; right; right
      have hd : s092d_20446843.dcnt (some 1) = 0 := by
        unfold s092d_20446843 s092dat S090Data.dcnt s090cnt; decide
      have hm : s092d_20446843.dcnt (some 1) + s092d_20446843.mcnt (some 1) = 1 := by
        unfold s092d_20446843 s092dat S090Data.dcnt S090Data.mcnt s090cnt s090mcnt s090other
        decide
      refine ⟨some 1, by unfold s092d_20446843 s092dat s090leaves; decide,
        by rw [s092_forced_20446843]; decide, by rw [hm], by rw [hm]; norm_num, ?_⟩
      rw [hd]
      show (if (some 3 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]; norm_num

set_option maxRecDepth 100000 in
lemma s092_S0_20446843 : s092SharpEq (s017codeFrame 5 20446843) (1 / 2) s092S0 := by
  have hnex : ¬ s088Excluded (s017codeFrame 5 20446843) s092S0 := by unfold s092S0; s091_dec
  refine ⟨hnex, s092d_20446843, s092_valid_20446843, ?_, some 3, by simp [s092d_20446843, s092dat],
    by simp [s092d_20446843, s092dat], ?_⟩
  · have hR : s092d_20446843.R0 = {some 4, some 3} := rfl
    have hP : s092d_20446843.Pd = {some 2} := rfl
    have hpins : (s092d_20446843.pins (s017codeFrame 5 20446843) s092S0 (some 2)).card = 1 := by
      unfold S090Data.pins; rw [s092_forced_20446843]
      unfold s092d_20446843 s092dat S090Data.ML; decide
    have hdc : s092d_20446843.dcnt (some 2) = 2 := by
      unfold s092d_20446843 s092dat S090Data.dcnt s090cnt; decide
    have h1 : s092d_20446843.δ (some 4) = 0 := by
      show (if (some 4 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = 0
      rw [if_neg (by decide)]
    have h2 : s092d_20446843.δ (some 3) = s090lg (1 / 2) 4 := by
      show (if (some 3 : Option (Fin 5)) = some 3 then s090lg (1 / 2) 4 else 0) = _
      rw [if_pos rfl]
    rw [hR, hP, Finset.sum_pair (by decide), Finset.sum_singleton, hdc, hpins,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s092_gain_2_1, h1, h2, s092_lg4]
    norm_num
  · intro h
    obtain ⟨-, -, hΘ, -⟩ := Finset.mem_filter.1 h
    have : s092d_20446843.Θ (1 - 1 / 2) (some 3) = 1 := by
      have hl : s090leaves s092d_20446843.Lf s092d_20446843.α (some 3) = {some 1} := by
        unfold s092d_20446843 s092dat s090leaves; decide
      have hd : s092d_20446843.dcnt (some 1) = 0 := by
        unfold s092d_20446843 s092dat S090Data.dcnt s090cnt; decide
      unfold S090Data.Θ; rw [hl, Finset.sum_singleton, hd, pow_zero]
    linarith

set_option maxRecDepth 100000 in
/-- **The hypothesis of Theorem 92 for class `20446843`** at `p = 1/2`. -/
theorem S092_hyp_20446843 : s092Criterion (s017codeFrame 5 20446843) (1 / 2) := by
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20446843) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20446843) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  intro S hS
  by_cases h0 : S = s092S0
  · subst h0; exact Or.inr (Or.inr (Or.inr s092_S0_20446843))
  by_cases h1 : S = s091S1
  · subst h1; exact Or.inr (Or.inl hcr)
  · exact Or.inl (hex S hS h0 h1)


/-- **Corollary**: the six classes with five non-central points named in the remark after
Theorem 92 (16096495, 16103279, 16113007, 20315515, 20446587, 20446843) satisfy the
hypothesis of Theorem 92 at `p = 1/2`; so they are almost absent and `χ_ℱ ∈ ML^d`. -/
theorem S092_cor : ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    s092Criterion (s017codeFrame 5 code) (1 / 2) ∧
    s071AlmostAbsent (1 / 2) (s017codeFrame 5 code) ∧
    Modal.chi (s017codeFrame 5 code) ∈ MLd (1 / 2) (Option (Fin 5)) := by
  intro code hc
  have key : ∀ c : ℕ, s092Criterion (s017codeFrame 5 c) (1 / 2) →
      s092Criterion (s017codeFrame 5 c) (1 / 2) ∧
      s071AlmostAbsent (1 / 2) (s017codeFrame 5 c) ∧
      Modal.chi (s017codeFrame 5 c) ∈ MLd (1 / 2) (Option (Fin 5)) := fun c h =>
    ⟨h, S092_almostAbsent (by norm_num) (by norm_num) h, S092_MLd (by norm_num) (by norm_num) h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ S092_hyp_16096495
  · exact key _ S092_hyp_16103279
  · exact key _ S092_hyp_16113007
  · exact key _ S092_hyp_20315515
  · exact key _ S092_hyp_20446587
  · exact key _ S092_hyp_20446843

end apply

end Modal.Random
