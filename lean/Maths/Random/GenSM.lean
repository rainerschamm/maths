import Maths.Random.GenSMMoment

/-!
# GenSM: a general second-moment framework for presence proofs

Namespace `Modal.GenSM`. Files: `GenSMSpec` (arrow events), `GenSMMoment` (the abstract second
moment), this file (the pair ratio and the guide), `GenSMS062` / `GenSMS062Re` / `GenSMS062App`
(the old `S062Data` machinery as an instance; `s062_present_half` and frame 30639 re-derived),
`GenSM30191` (test: frame 30191, Theorems 77/186, the probabilistic part).

## What the framework provides

**1. Good events as specifications** (`Spec n`, `GenSMSpec.lean`). A specification has a
support `U`, prescribed present arrows `Pos` and absent arrows `Neg` (inside `U × U`, disjoint),
and requirements `req r = ⟨out, X, O⟩`: "every point `v ∉ O` has an arrow into `X`" (`out`) or
"from `X`" (`¬ out`). `X ⊆ U` and `O` are arbitrary finite sets *determined by the
configuration*: unions of classes, parts of a class split by index or by the order of its
points (`L₂` = the last points of `L`), the complement of a set (a requirement only for the
points of a set `T`: take `O = Tᶜ`), and so on. `Holds` = all of it; `Core` = prescriptions and
the requirements of the points outside `U`.

* `gsm_pr_core`: `Pr(Core) = p^{|Pos|} q^{|Neg|} ∏_{v ∉ U} Pr(E_v)` (exact).
* `gsm_pr_holds_ge`: `Pr(Holds) ≥ Pr(Core) (1 - ∑_{v ∈ U} ∑_r q^{|H_r(v) \ (Pos ∪ Neg)|})`.
  No disjointness of requirement sets is needed (requirements of points of the support are
  handled by a union bound; they are increasing events).
* `gsm_pr_E_eq` (exact product when the arrows of the requirements at `v` are disjoint, see
  `gsm_H_disj`) and `gsm_pr_E_ge` (`Pr(E_v) ≥ 1 - ∑_r q^{|X_r|}`, always).
* `gsm_pr_pair_le` (Step 1 for two configurations): `Pr(Holds σ ∧ Holds σ') ≤
  Pr(Pre σ ∧ Pre σ') ∏_{v ∉ U ∪ U'} (Pr(E_v) Pr(E'_v) + ∑_{r,r'} q^{|H_r(v) ∪ H'_{r'}(v)|})`,
  with `gsm_pr_pre_pair` (`= p^{|Pos ∪ Pos'|} q^{|Neg ∪ Neg'|}`) and `gsm_pr_pre_pair_zero`
  (a present arrow of one prescribed absent by the other: probability `0`).
* `gsm_pr_pair_ratio` (here): the same bound as a ratio to `Pr(Core σ) Pr(Core σ')`, with the
  overlap factor `p^{-|Pos ∩ Pos'|} q^{-|Neg ∩ Neg'|}` (the book's `2^{Λ}`), the factor
  `∏_{v ∉ U ∪ U'} (1 + δ_v/(e_v e'_v))` of the outside points and the points of `U' \ U`,
  `U \ U'` that the pair bound drops.
* `gsm_pr_holds_pre_le`: one specification and prescribed arrows only (e.g. "`S'`
  independent", "`P'` sends no arrow into `D'`"): the close-pair bound.

**2. The abstract second moment** (`GenSMMoment.lean`). Configurations are elements of any type
`α` (tuples of sets, tuples with an index, a seed with a choice, …) taken from a finite set `C`,
with weights `w ≥ 0` and any good events `G ω`; `gsm_W C w G = ∑ w ω 1[G ω]`.

* `gsm_ex_W`, `gsm_ex_W_sq`, `gsm_ex_W_sq_split` (split the pairs by any finite
  classification into ranges);
* **`gsm_close_le`**: close pairs by a *multiplicity bound* instead of uniqueness: if pointwise
  `∑_{key ω' = κ} w ω' 1[G ω'] ≤ M κ 1[D κ]`, then
  `∑_{ω' ∈ T} w ω' Pr(A ∧ G ω') ≤ ∑_{κ ∈ N} M κ Pr(A ∧ D κ)`. The pointwise hypothesis comes
  from `gsm_mult_of_card` (at most `M` good configurations with key `κ`, all inside `D κ`; for
  example `W_S ≤ C(b, p)` of Theorem 77, `W_S ≤ C(z, b)` of Theorem 179) or
  `gsm_mult_of_unique` (`M = 1`, the old uniqueness);
* `gsm_ex_W_sq_le`: `E[W²] ≤ ∑_ω w ω (Far ω + ∑_{κ ∈ N ω} M κ Pr(G ω ∧ D κ))`;
  `gsm_ratio_le`: `E[W²]/E[W]² ≤ 1 + ε + δ` from `Far ω ≤ (1+ε) Pr(G ω) E[W]` and a close part
  `≤ δ E[W]²`;
* conclusions for any count `f n` with "`f n x ≠ 0` and `Ev n x` give a partition":
  `gsm_present_of_ratio` (`E[f²]/E[f]² ≤ G n → 1` and `Pr(¬Ev) → 0` ⇒ present),
  `gsm_pz` (Paley–Zygmund, every `p`), `gsm_frequently_ge` and `gsm_not_absent`
  (`E[f²] ≤ K E[f]²` infinitely often ⇒ probability `≥ 1/(2K)` infinitely often ⇒ not absent).

## How to apply it (for Theorems 178, 179, 185, 186, 187, 191)

1. *Configurations.* Choose `α` and `C`. Tuples of disjoint sets: `s062Cfg n s`
   (`Fin m → Finset (Fin n)`), with `s062U ω` as support. A class split by index (leaf groups,
   Theorem 185) is simply several entries of the tuple; a class split by order
   (Theorem 178, `L = L₁ ∪ L₂`) can be two entries with the order condition put into `C`
   (filter) or into the good event.
2. *The good event.* Write `σ ω : Spec n` and prove `Valid` (as `s186_valid`). Take
   `G ω := (σ ω).Holds` (then the lower bound `gsm_pr_holds_ge` applies directly), or any
   event with `G ω x → (σ ω).Holds x` (enough for all upper bounds). Prove that a good
   configuration gives a partition (as `s186_good77` + `s077_mapsOnto_of_good`).
3. *First moment.* `gsm_ex_W` with `gsm_pr_holds_ge`, `gsm_pr_core`, `gsm_pr_E_eq`; the
   counting of `C` with `s062_card_cfg_ge` etc. (`S062Gen`).
4. *What a seed determines.* Prove the multiplicity bound pointwise (as `s186_determined`,
   `s186_mult`): from `G ω x` the classes are explicit sets of `x` and the seed; the remaining
   freedom is counted.
5. *Second moment.* Classify pairs (`gsm_ex_W_sq_split` or the two-way `gsm_ex_W_sq_le`): far
   pairs by `gsm_pr_pair_le`/`gsm_pr_pair_ratio` with the overlap `Λ = |Neg ∩ Neg'|` bounded by
   the statement's lemma (Lemma 78 `s078_coinciding`, Lemma 80, the certificates
   `s184_overlap_cert`/`s184_card_AA_le`) and summed with the elementary-symmetric bound
   (`s062_sum_theta`, `s062_sum_cfg_le`, `s062_sum_meet_le`, `s062P`); close pairs by
   `gsm_close_le` with `D κ` an event of prescribed arrows, bounded by `gsm_pr_holds_pre_le`;
   pairs with the same seed but different choices (Lemma E of Theorem 186) again by
   `gsm_pr_pair_le` (the prescribed arrows they share give `Pr(E₀)`; the outside points give
   the book's `exp(C L 2^{-m'})`).
6. *Conclusion.* `gsm_present_of_ratio` (limit 1) or `gsm_not_absent` (positive lim sup).
   `GenSM30191.lean` (`s186_present_of_bound`) shows steps 1–5 assembled for frame 30191, with
   the analytic estimate of the explicit ratio left as the hypothesis.

What the framework does *not* contain: the asymptotic layer. `s062_present_half` /
`s184_present_half` (`θ = 2^{cL}`) package the far-pair summation and the window asymptotics
for `S062Data` only; for a configuration space that is not an `S062Data` the far-pair sum has
to be estimated in the application (the per-point factor is `gsm_pr_EE_le`, the generating
functions are those of `S062Moment`).
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The per-point excess of a pair: `δ_v = ∑_{r, r'} q^{|H_r(v) ∪ H'_{r'}(v)|}`. -/
noncomputable def gsm_delta (p : ℝ) (σ σ' : Spec n) (v : Fin n) : ℝ :=
  ∑ r ∈ σ.act v, ∑ r' ∈ σ'.act v, (1 - p) ^ ((σ.req r).H v ∪ (σ'.req r').H v).card

lemma gsm_delta_nonneg (hp1 : p ≤ 1) (σ σ' : Spec n) (v : Fin n) : 0 ≤ gsm_delta p σ σ' v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _

/-- `∏_{univ \ U} e = ∏_{univ \ (U ∪ U')} e · ∏_{U' \ U} e`. -/
lemma gsm_prod_split (U U' : Finset (Fin n)) (e : Fin n → ℝ) :
    ∏ v ∈ univ \ U, e v = (∏ v ∈ univ \ (U ∪ U'), e v) * ∏ v ∈ U' \ U, e v := by
  rw [← Finset.prod_union]
  · congr 1; ext v; simp only [mem_sdiff, mem_univ, true_and, mem_union]; tauto
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact (mem_sdiff.1 h1).2 (mem_union_right _ (mem_sdiff.1 h2).1)

/-- **The pair bound as a ratio to the product of the cores.** -/
theorem gsm_pr_pair_ratio (hp : 0 < p) (hp1 : p < 1) (σ σ' : Spec n) (hv : σ.Valid)
    (hv' : σ'.Valid) (he : ∀ v, 0 < pr p (σ.E v)) (he' : ∀ v, 0 < pr p (σ'.E v)) :
    pr p (fun x => σ.Holds x ∧ σ'.Holds x) ≤
      pr p σ.Core * pr p σ'.Core *
        ((p ^ (σ.Pos ∩ σ'.Pos).card)⁻¹ * ((1 - p) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹) *
        (∏ v ∈ univ \ (σ.U ∪ σ'.U),
          (1 + gsm_delta p σ σ' v / (pr p (σ.E v) * pr p (σ'.E v)))) /
        ((∏ v ∈ σ'.U \ σ.U, pr p (σ.E v)) * ∏ v ∈ σ.U \ σ'.U, pr p (σ'.E v)) := by
  have hq : 0 < 1 - p := by linarith
  have h1 := gsm_pr_pair_le hp.le hp1.le σ σ' hv hv'
  set W := univ \ (σ.U ∪ σ'.U)
  set e := fun v => pr p (σ.E v)
  set e' := fun v => pr p (σ'.E v)
  have hb : 0 < ∏ v ∈ σ'.U \ σ.U, e v := Finset.prod_pos fun v _ => he v
  have hb' : 0 < ∏ v ∈ σ.U \ σ'.U, e' v := Finset.prod_pos fun v _ => he' v
  have hPi : 0 ≤ ∏ v ∈ W, (1 + gsm_delta p σ σ' v / (e v * e' v)) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg hp1.le σ σ' v
      have := he v; have := he' v
      positivity
  have hR0 : 0 ≤ pr p σ.Core * pr p σ'.Core *
      ((p ^ (σ.Pos ∩ σ'.Pos).card)⁻¹ * ((1 - p) ^ (σ.Neg ∩ σ'.Neg).card)⁻¹) *
      (∏ v ∈ W, (1 + gsm_delta p σ σ' v / (e v * e' v))) /
      ((∏ v ∈ σ'.U \ σ.U, e v) * ∏ v ∈ σ.U \ σ'.U, e' v) := by
    have := pr_nonneg hp.le hp1.le σ.Core
    have := pr_nonneg hp.le hp1.le σ'.Core
    positivity
  by_cases hd : Disjoint (σ.Pos ∪ σ'.Pos) (σ.Neg ∪ σ'.Neg)
  swap
  · rw [gsm_pr_pre_pair_zero σ σ' hd, zero_mul] at h1
    exact h1.trans hR0
  refine h1.trans (le_of_eq ?_)
  rw [gsm_pr_pre_pair σ σ' hd, gsm_pr_core σ hv, gsm_pr_core σ' hv',
    gsm_prod_split σ.U σ'.U e, gsm_prod_split σ'.U σ.U e', union_comm σ'.U σ.U]
  have hpow : ∀ (a : ℝ) (A B : Finset (Fin n × Fin n)), 0 < a →
      a ^ (A ∪ B).card = a ^ A.card * a ^ B.card * (a ^ (A ∩ B).card)⁻¹ := by
    intro a A B ha
    have := Finset.card_union_add_card_inter A B
    have hpos : 0 < a ^ (A ∩ B).card := pow_pos ha _
    field_simp
    rw [← pow_add, ← pow_add, this]
  rw [hpow p _ _ hp, hpow (1 - p) _ _ hq]
  have hprod : ∏ v ∈ W, (e v * e' v + gsm_delta p σ σ' v) =
      (∏ v ∈ W, e v) * (∏ v ∈ W, e' v) *
        ∏ v ∈ W, (1 + gsm_delta p σ σ' v / (e v * e' v)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h1 : 0 < e v := he v
    have h2 : 0 < e' v := he' v
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
  change _ * ∏ v ∈ W, (e v * e' v + gsm_delta p σ σ' v) = _
  rw [hprod]
  have hpP := pow_pos hp (σ.Pos ∩ σ'.Pos).card
  have hqN := pow_pos hq (σ.Neg ∩ σ'.Neg).card
  field_simp
  ring

end Modal.GenSM
