import Maths.Random.S090Sharp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# S90 (monograph Theorem 5.15, `thm:criterion-with-leaves`) and S89 (Lemma 5.12(a))

Source: `thesis/statements/090-*.md`, `089-*.md` and the monograph, chapter 5, section
"Leaves" (`lem:capped-clusters`, `def:sharply-bounded-with-leaves`,
`thm:criterion-with-leaves`).

## Statements

* The definition `s090SharpLeaves RF p S` ("sharply bounded with leaves" for `p`) and the
  hypothesis `s090Criterion RF p` are in `Maths/Random/S090Defs.lean` (structure `S090Data` of
  the choices, `S090Data.Valid` of the conditions: core and cycles, roles leaf/pendant/paid,
  own pairs, given pairs `Gv` with their receiving ends, merged leaves with families, the costs
  `δ_t` line by line, and the requirement (S) with the gains `s090gain` and the pins).
* **Theorem 90** (`S090`): for `0 < p < 1` and a finite frame with `s090Criterion RF p`, there
  are `ε > 0` and `C` with `Pr(𝒢_n ↠ ℱ) ≤ n^{-ε} (log n)^C` for all large `n` (proved with
  `C = 0`; the statement is the book's, which is existential in `ε` and `C`). Consequences:
  `S090_absent`, `S090_chi` (`χ_ℱ ∈ ML^as` for this `p`).
* **Lemma 89(a)** (`S089`, in `Maths/Random/S090Sums.lean`), with one added hypothesis
  `h ≥ 0` (see there; a finding).
* `s090_of_s088`: Theorem 88's criterion implies Theorem 90's for every `p` (a set sharply
  bounded in the sense of Theorem 88 is sharply bounded with leaves, with no leaves);
  `s090_example`: the hypothesis is not vacuous.

## What is verified

Everything above, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. The
book's frame has a central point; it is not used (as in Theorem 88), so `ℱ` is any finite
frame. The rate is `n^{-ε}` for some `ε > 0` (in the proof `ε = min(η, 1/2)/2` with `η` the
least margin of (S) over the sets, or `1/2`); the book's `ε = min ε_S` with `(log n)^C` is not
tracked. Lemma 89(b) is not formalised (Theorem 90 does not use it).

## The proof (differences from the book)

* Steps 1–5 of Theorem 88 are reused (`s088_gap`, `s088Ev`, `s088_bad`, `s088_j_bound` for the
  excluded and crudely bounded sets). (N4) is added in `s090_master`, and the probability of
  (N1), the forcing and (N4) together is `s090_prob_core`/`s090_good_core`.
* Merged leaves: the union bound is taken over `Φ P` (the clusters of the merged leaves of a
  core point replaced by their union `Z*`, `S090Data.Phi`), as in the book; `good_union`.
* The exponent of `q` is split among the points (`S090Data.Valid.expo_split`); a family of `m`
  given pairs is represented by one pair at the representative leaf.
* Lemma 89 is not used. Instead each special core point becomes a *weighted* index of Lemma 87
  by a Chernoff bound on the sum over its leaf (`s090_tied_sum`, `s090_merged_sum`,
  `s090_capped_sum`): a capped or tied leaf turns the forcing `e^{-y}` of its core point into
  `e^{-y/2}` (cost `2^K` from Lemma 87, times `2·2^{k*}` resp. `2^{K₁} q^{dK₁}`), merged
  leaves of multiplicity `m` into `e^{-y/(1+m)}` (cost `(1+m)^K`, times `((1+m)/m)^{mK₁}`):
  in all cases the book's `4^K`, `4^K n^{-d}`, `ζ_m^K`. The numbers `θ` of tied and merged
  leaves are fixed, `q^{d+m}` and `q^J` (the "simpler way" of the remark after the proof):
  the pairs given to paid points contribute `q^{k_u k_ℓ} ≤ q^{K₁ k_u} q^{k_ℓ - K₁}`.
* `k* = K + c₂` with a fixed `c₂` (`n q^{k*} ≤ K₁/e²`), not the least such `k`.
* The paid points: `s090_paid_sum`, as the book.

## Comparison with the classifier

`s090Criterion RF (1/2)` was compared by reading with `CentralFrames.criterion(e, true)`
(`criterionRule`, `sharplyBounded`, `sharpRoles`, `sharpArrows`, `sharpPick`, `sharpMerged`,
`paidGain`) with `pinsAllowed`, `cappedAllowed`, `tiedAllowed`, `mergedAllowed` on and the
later refinements off (`jointAllowed = false`, so `LARGE_CAP`, `JOINT`, `PAIR` are empty, no
`FREE` roles, no `sharpPinned`, no Theorem-109 costs; `pinFamilyAllowed = false`; `TIES` off).
Then every set the Java accepts is sharply bounded with leaves in the sense here: the roles,
the own pair `(u, α u)` if absent else `(α u, u)`, the giving rule (`toC`/`toU`), `Θ` as the sum
of `2^{-d}`, capped (forced leaf with a forced pendant, cost 2), tied (`d + m ≥ 1`, cost
`2 - d`), the pins, `paidGain` (minimum over `k ≤ 64`, equal to the infimum for frames with at
most 64 points) and the strict inequality. `sharpMerged` is a special case of the merged
definition here (it also requires every leaf of the set to be forced and treats single leaves
only by the capped or tied line with `d = 0`). Not machine-checked.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

/-! ## The gain -/

lemma s090_lg_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ s090lg (1 - p) x :=
  div_nonneg (Real.log_nonneg hx) (s088ω_pos hp0 hp1).le

lemma s090_gain_term_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e i : ℕ} (he : 1 ≤ e)
    (k : ℕ) :
    0 ≤ ((k : ℝ) + 1) * ((e : ℝ) - 1) + i * s090lg (1 - p) (1 / (1 - (1 - p) ^ (k + 1))) := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hq : (1 - p) ^ (k + 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hq0 : 0 ≤ (1 - p) ^ (k + 1) := pow_nonneg (by linarith) _
  have h1 : 1 ≤ 1 / (1 - (1 - p) ^ (k + 1)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have := s090_lg_nonneg hp0 hp1 h1
  have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have : (0 : ℝ) ≤ (e : ℝ) - 1 := by linarith
  positivity

lemma s090_gain_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e i : ℕ} (he : 1 ≤ e) {k : ℕ}
    (hk : 1 ≤ k) :
    s090gain (1 - p) e i ≤ k * ((e : ℝ) - 1) +
      i * (Real.log (1 / (1 - (1 - p) ^ k)) / Real.log (1 / (1 - p))) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have := ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact s090_gain_term_nonneg hp0 hp1 he j⟩ k'
    (f := fun k : ℕ => ((k : ℝ) + 1) * ((e : ℝ) - 1) +
      i * s090lg (1 - p) (1 / (1 - (1 - p) ^ (k + 1))))
  unfold s090gain
  convert this using 2
  · push_cast; ring
  · rw [add_comm 1 k']; rfl

lemma s090_gain_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e i : ℕ} (he : 1 ≤ e) :
    0 ≤ s090gain (1 - p) e i :=
  le_ciInf fun k => s090_gain_term_nonneg hp0 hp1 he k

/-! ## Powers of `L` against powers of `n` -/

/-- `L^D ≤ n^ε` for large `n`, for every real `D` and `ε > 0`. -/
lemma s090_L_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s087L q n ^ D ≤ (n : ℝ) ^ ε := by
  have hω : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  have h := (isLittleO_log_rpow_rpow_atTop D hε).bound (c := Real.log (1 / q) ^ D)
    (by positivity)
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with n hn
  obtain ⟨hb, hn1⟩ := hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  rw [s087L, Real.div_rpow hlog hω.le, div_le_iff₀ (by positivity)]
  linarith [mul_comm (Real.log (1 / q) ^ D) ((n : ℝ) ^ ε)]

lemma s090_L_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ s087L q n :=
  (s087_L_tendsto hq0 hq1).eventually (eventually_ge_atTop c)


/-! ## One `j`: a set that is sharply bounded with leaves -/

section onej

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

set_option maxHeartbeats 2000000 in
open Classical in
/-- **One `j ≤ M` and one set `S` that is sharply bounded with leaves** (data `d`): the
probability that the clusters of `S` form a configuration satisfying (N1)–(N4) is at most
`1/n + 2 ∏_{t ∈ R0} (2^{c₂+1} τ_m^{|Gv|} n^{δ_t} C₈₇) ∏_{u paid} (⌈γ_u⌉+2) τ_m^{…} n^{-γ_u}`,
for `n` large in the sense of the hypotheses (`τ_m = c_τ L^{M+3}` bounds every `τ`). -/
theorem s090_j_sharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {n j : ℕ} (hj : j ≤ Fintype.card V) (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p (Fintype.card V) ≤ s087L (1 - p) n)
    (hε2 : ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤
      s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hfac' : (Fintype.card V : ℝ) ^ 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) *
      (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
      (Fintype.card V ^ 2) ≤ n)
    (hMb' : Fintype.card V * s088bmax p (Fintype.card V) (s087L (1 - p) n) ≤ n / 2)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    {S : Finset V} (hS : ¬ s088Excluded RF S) {d : S090Data V} (hd : d.Valid RF p S)
    (s c2 : ℕ) (hs : ∀ t ∈ d.R0, Real.exp (-s088ω p * s) ≤ d.ρc p t)
    (hbigs : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * (s + 1))) (s088ω p / 2) * s087K (1 - p) n)
    (h4τ : 4 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^ 2 ≤ n)
    (hτL : s087L (1 - p) n * Real.exp (2 * s088ω p) ≤
      12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hc2 : (1 - p) ^ c2 * (4 * Real.exp (s088ω p + 2)) ≤ 1) :
    prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
      1 / n + 2 * ((∏ t ∈ d.R0, (2 ^ (c2 + 1) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^ d.Gv.card *
          (n : ℝ) ^ (d.δ t) * s090C87 (s088ω p) s ((Fintype.card V : ℝ) + 4) (s087L (1 - p) n))) *
        ∏ u ∈ d.Pd, ((⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
            (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
            (((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
              Real.log (1 / (1 - p)))) *
          (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card))) := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  set b := s088B p M n j with hb
  set B' := s088B p M n (j + 1) with hB'
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  set K := s087K (1 - p) n with hKdef
  set A := K - K1 with hA
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set τm := s088cτ p M * L ^ (M + 3) with hτm
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hLpos : 0 < L := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hττm : τ ≤ τm := hτmax
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hbbm : (M : ℝ) * b ≤ M * s088bmax p M L := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hfac : (M : ℝ) * (M * b) * (τ / n) ≤ Real.log 2 := by
    rw [show (M : ℝ) * (M * b) * (τ / n) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hττm hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hLn : Real.log n = ω * L := by rw [hn, Real.log_exp]
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKle : (K : ℝ) ≤ L - Real.log L / ω := by
    have harg : 0 ≤ L - Real.log L / ω := by linarith
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.floor_le harg
  have hKgt : L - Real.log L / ω < K + 1 := by
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.lt_floor_add_one _
  have hKL : (K : ℝ) ≤ L := by have := div_nonneg hlogL0 hω.le; linarith
  have hKA : K - A ≤ K1 := by omega
  have hAL : ω * (A : ℝ) ≤ ((M : ℝ) + 4) * Real.log L := by
    rcases le_or_gt K K1 with h | h
    · have : A = 0 := by omega
      rw [this]; simp; positivity
    · have hAc : (A : ℝ) = K - K1 := by rw [hA, Nat.cast_sub h.le]
      rw [hAc]
      have h1 : (K : ℝ) - K1 ≤ Real.log τ / ω := by
        have := div_nonneg hlogL0 hω.le
        linarith
      have h2 := (le_div_iff₀' hω).1 h1
      linarith
  -- `K₁ ≤ K`
  have hK1K : K1 ≤ K := by
    have hτL' : L * Real.exp (2 * ω) ≤ τ := by
      refine hτL.trans ?_
      have : (12 : ℝ) * M * ω * L ^ 2 / p ^ (2 * M) = 4 * M * (3 * L) * ω * L / p ^ (2 * M) := by
        ring
      rw [this, hτ, s088τ]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h4 : (0 : ℝ) ≤ 4 * M := by positivity
      have := mul_le_mul_of_nonneg_left hb3 h4
      have hωL : 0 ≤ ω * L := by positivity
      rw [← hωdef, ← hL]
      nlinarith
    have hlt : Real.log L + 2 * ω ≤ Real.log τ := by
      have := Real.log_le_log (by positivity) hτL'
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
    have : (K1 : ℝ) < K + 1 := by
      have h1 : Real.log τ / ω ≥ Real.log L / ω + 2 := by
        rw [ge_iff_le, div_add' _ _ _ hω.ne', div_le_div_iff_of_pos_right hω]; linarith
      linarith
    exact_mod_cast (show K1 < K + 1 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  -- `k* = K + c₂`
  have hK1half : L / 2 ≤ K1 := by
    have : Real.log τ / ω ≤ L / 2 := by
      refine le_trans (div_le_div_of_nonneg_right hlogτ hω.le) hε2
    linarith
  have hks : (n : ℝ) * (1 - p) ^ (K + c2) ≤ K1 / Real.exp 2 := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hnqK : (n : ℝ) * (1 - p) ^ K ≤ 2 * Real.exp ω * K := by
      rw [s088_qpow hp1]
      have := hμ2
      rw [div_le_iff₀ hKpos] at this
      convert this using 2; rw [← hωdef]; ring_nf
    have hqc : (1 - p) ^ c2 ≤ 1 / (4 * Real.exp (ω + 2)) := by
      rw [le_div_iff₀ (by positivity)]; exact hc2
    calc (n : ℝ) * (1 - p) ^ (K + c2) = ((n : ℝ) * (1 - p) ^ K) * (1 - p) ^ c2 := by
          rw [pow_add]; ring
      _ ≤ (2 * Real.exp ω * K) * (1 / (4 * Real.exp (ω + 2))) :=
          mul_le_mul hnqK hqc (by positivity) (by positivity)
      _ = K / (2 * Real.exp 2) := by
          rw [Real.exp_add]; field_simp; ring
      _ ≤ K1 / Real.exp 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (K : ℝ) ≤ 2 * K1 := by linarith
          nlinarith [Real.exp_pos 2]
  have h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4 := by
    have hqK1 : (1 - p) ^ K1 ≤ τ / n := by rw [le_div_iff₀ hnpos]; linarith
    calc (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ τ * (τ / n) :=
          mul_le_mul hτK1 hqK1 (by positivity) hτ0
      _ ≤ τm * (τm / n) := mul_le_mul hττm (div_le_div_of_nonneg_right hττm hnpos.le)
          (by positivity) (by linarith)
      _ ≤ 1 / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  -- the bad configurations
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hT1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr (by positivity) hτ0 hτeq
  set cfg := s088Configs n b S with hcfg
  set good := cfg.filter (fun P => ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hgood
  set bad := cfg.filter (fun P => ¬ ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) with hbad
  have hbadp : prob p (fun E : Config n => ∃ P ∈ bad, s088Ev RF S P B' E) ≤ 1 / n := by
    refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
    refine le_trans ?_ hT1
    calc ∑ P ∈ bad, prob p (s088Ev RF S P B') ≤ ∑ _P ∈ cfg,
          Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          refine le_trans (Finset.sum_le_sum fun P hP => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => (Real.exp_pos _).le)
          obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
          push Not at hPb
          obtain ⟨t, ht, hkt⟩ := hPb
          exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hPc ht hkt
      _ = cfg.card * Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le
  have hgoodp := hd.good_union hp0 hp1 hS (B' := B') hτK1 hn1 hfac
  -- the sum over the sizes
  have hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K := by
    have : 2 * ω * (A : ℝ) ≤ 2 * ((M : ℝ) + 4) * Real.log L := by linarith only [hAL]
    show Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤ min (ω ^ 2 / (2 * (s + 1))) (ω / 2) * K
    linarith only [this, hbigs]
  have hst := hd.sharp_total (b := b) (ks := K + c2) (s := s) (c0 := (M : ℝ) + 4) (L := L)
    hp0 hp1 hn1
    hK11 hK hKA hks h4 hμ hμ1 hμ2 hs (by linarith) (by positivity) hAL hKbig
  have hC87 : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
  have hτm1 : 1 ≤ τm := hτ1.trans hττm
  -- the core points
  have hcore : ∀ t ∈ d.R0, d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log (1 / d.ρc p t)) *
      s090C87 (Real.log (1 / (1 - p))) s ((M : ℝ) + 4) L ≤
      2 ^ (c2 + 1) * τm ^ d.Gv.card * (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L := by
    intro t ht
    refine mul_le_mul_of_nonneg_right ?_ hC87
    refine (hd.cost_le hp0 hp1 hn1 hn hKL hK1K hτK1 hτ1 ht).trans ?_
    have : τ ^ d.Gv.card ≤ τm ^ d.Gv.card := pow_le_pow_left₀ hτ0 hττm _
    have h0 : (0 : ℝ) ≤ 2 ^ (c2 + 1) := by positivity
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (d.δ t) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
  -- the paid points
  have hpaid : ∀ u ∈ d.Pd, ∑ x ∈ d.box RF S K1 b u, d.fP RF S p n K1 u x ≤
      (⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) *
        τm ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) *
        τm ^ (((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
          Real.log (1 / (1 - p)))) *
        (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card) := by
    intro u hu
    have he2 := hd.paid_two u hu
    have heM : d.dcnt u ≤ M ^ 2 := by
      have := Finset.card_le_univ (d.Gv.filter fun e => d.rcv e = u)
      simpa [S090Data.dcnt, s090cnt, Fintype.card_prod, hMdef, sq] using this
    have hτn : 2 * τ ^ d.dcnt u ≤ n := by
      have h1 : τ ^ d.dcnt u ≤ τm ^ (M ^ 2) :=
        (pow_le_pow_right₀ hτ1 heM).trans (pow_le_pow_left₀ hτ0 hττm _)
      linarith
    have huML : u ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) hu
    have huR : u ∉ d.Reps := fun h => huML (hd.reps_ML h)
    have hbox : ∀ x ∈ d.box RF S K1 b u, 1 ≤ x := by
      intro x hx
      simp only [S090Data.box, huR, huML, ↓reduceIte, s088gBx, hd.pd_S hu] at hx
      split_ifs at hx <;> simp only [Finset.mem_Icc] at hx <;> omega
    have hγ : ∀ k : ℕ, 1 ≤ k → s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card ≤
        k * ((d.dcnt u : ℝ) - 1) + (d.pins RF S u).card *
          (Real.log (1 / (1 - (1 - p) ^ k)) / Real.log (1 / (1 - p))) :=
      fun k hk => s090_gain_le hp0 hp1 (by omega) hk
    have hsum := s090_paid_sum (q := 1 - p) (τ := τ) (L := L) (by linarith) (by linarith)
      (n := n) (K1 := K1) (e := d.dcnt u) (i := (d.pins RF S u).card) hn1
      (by rw [hLn]; rfl) he2 hτ1 hτK1 hK1ge hτn
      (s090_gain_nonneg hp0 hp1 (by omega)) hγ _ hbox
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hsum.trans ?_)
    · simp only [S090Data.fP]; ring_nf
    · have hlam : 0 ≤ ((d.pins RF S u).card : ℝ) * (Real.log (1 / (1 - (1 - p))) /
          Real.log (1 / (1 - p))) := by
        have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this)
          (s088ω_pos hp0 hp1).le)
      have h1 : τ ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) ≤
          τm ^ (d.dcnt u * ⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊) :=
        pow_le_pow_left₀ hτ0 hττm _
      have h2 := Real.rpow_le_rpow hτ0 hττm hlam
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (-s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card) := by
        positivity
      have h4 : (0 : ℝ) ≤ (⌈s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card⌉₊ + 2 : ℝ) := by
        positivity
      gcongr
  have hXc0 : ∀ t, 0 ≤ d.Xc RF S p K1 (K + c2) t := fun t => by
    unfold S090Data.Xc; split_ifs <;> positivity
  have hfP0 : ∀ u x, 0 ≤ d.fP RF S p n K1 u x := fun u x => by
    unfold S090Data.fP
    have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 (by linarith); linarith
    positivity
  -- together
  calc prob p (fun E : Config n => ∃ P ∈ cfg, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => (∃ P ∈ bad, s088Ev RF S P B' E) ∨
          ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ?_
        by_cases hg : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card
        · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv, hN4⟩
        · exact Or.inl ⟨P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩
    _ ≤ 1 / n + _ := (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hbadp hgoodp)
    _ ≤ _ := by
        refine add_le_add le_rfl (hst.trans (mul_le_mul_of_nonneg_left (mul_le_mul
          (Finset.prod_le_prod₀ (fun t _ => ?_) hcore)
          (Finset.prod_le_prod₀ (fun u _ => Finset.sum_nonneg fun x _ => ?_) hpaid)
          (Finset.prod_nonneg fun u _ => Finset.sum_nonneg fun x _ => ?_)
          (Finset.prod_nonneg fun t _ => ?_)) (by norm_num)))
        · exact mul_nonneg (mul_nonneg (hXc0 t) (Real.exp_pos _).le)
            (by unfold s090C87; positivity)
        · exact hfP0 _ _
        · exact hfP0 _ _
        · exact mul_nonneg (by positivity) hC87

end onej

/-! ## A set that is sharply bounded with leaves, for all large `n` -/

section sharpev

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- `2^{c+1} τ_m^G C₈₇ ≤ L^D` for large `L`. -/
lemma s090_core_factor {cτ ω c0 L : ℝ} {M G c2 a : ℕ} (hcτ0 : 0 ≤ cτ) (hc0 : 0 ≤ c0)
    (hL2 : 2 ≤ L) (hcτ : cτ ≤ L)
    (hA : ((a : ℝ) * (2 * Real.exp ω) ^ a + 2) ≤ L) :
    2 ^ (c2 + 1) * (cτ * L ^ (M + 3)) ^ G *
        (((a : ℝ) * (2 * Real.exp ω) ^ a + 2) * L ^ (2 * c0 * (a : ℝ))) ≤
      L ^ (((c2 + 1 + (M + 4) * G + 1 : ℕ) : ℝ) + 2 * c0 * a) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  rw [Real.rpow_add hL0, Real.rpow_natCast]
  have h1 : (2 : ℝ) ^ (c2 + 1) ≤ L ^ (c2 + 1) := pow_le_pow_left₀ (by norm_num) hL2 _
  have h3 : cτ * L ^ (M + 3) ≤ L ^ (M + 4) := by
    rw [show L ^ (M + 4) = L * L ^ (M + 3) by ring]
    exact mul_le_mul_of_nonneg_right hcτ (by positivity)
  have h2 : (cτ * L ^ (M + 3)) ^ G ≤ L ^ ((M + 4) * G) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 _
  have hA0 : 0 ≤ ((a : ℝ) * (2 * Real.exp ω) ^ a + 2) := by positivity
  have hLp : 0 ≤ L ^ (2 * c0 * (a : ℝ)) := by positivity
  calc 2 ^ (c2 + 1) * (cτ * L ^ (M + 3)) ^ G *
        (((a : ℝ) * (2 * Real.exp ω) ^ a + 2) * L ^ (2 * c0 * (a : ℝ)))
      ≤ L ^ (c2 + 1) * L ^ ((M + 4) * G) * (L * L ^ (2 * c0 * (a : ℝ))) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hA hLp) (by positivity) (by positivity)
    _ = L ^ (c2 + 1 + (M + 4) * G + 1) * L ^ (2 * c0 * (a : ℝ)) := by
        rw [pow_add, pow_add, pow_one]; ring

/-- `(⌈γ⌉+2) τ_m^a τ_m^b ≤ L^D` for large `L`. -/
lemma s090_paid_factor {cτ L b γ : ℝ} {M a : ℕ} (hcτ0 : 0 ≤ cτ) (hL1 : 1 ≤ L)
    (hcτ : cτ ≤ L) (hγ : (⌈γ⌉₊ : ℝ) + 2 ≤ L) (hb : 0 ≤ b) :
    ((⌈γ⌉₊ : ℝ) + 2) * (cτ * L ^ (M + 3)) ^ a * (cτ * L ^ (M + 3)) ^ b ≤
      L ^ ((1 + (M + 4) * a : ℕ) + ((M : ℝ) + 4) * b) := by
  have hL0 : 0 < L := by linarith
  have hτ : cτ * L ^ (M + 3) ≤ L ^ (M + 4) := by
    rw [show L ^ (M + 4) = L * L ^ (M + 3) by ring]
    exact mul_le_mul_of_nonneg_right hcτ (by positivity)
  rw [Real.rpow_add hL0, Real.rpow_natCast]
  have h3 : (cτ * L ^ (M + 3)) ^ b ≤ L ^ (((M : ℝ) + 4) * b) := by
    rw [Real.rpow_mul hL0.le]
    have : L ^ (((M : ℝ) + 4)) = L ^ (M + 4) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hτ hb
  have h2 : (cτ * L ^ (M + 3)) ^ a ≤ L ^ ((M + 4) * a) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hτ a
  calc ((⌈γ⌉₊ : ℝ) + 2) * (cτ * L ^ (M + 3)) ^ a * (cτ * L ^ (M + 3)) ^ b
      ≤ L * L ^ ((M + 4) * a) * L ^ (((M : ℝ) + 4) * b) :=
        mul_le_mul (mul_le_mul hγ h2 (by positivity) (by positivity)) h3 (by positivity)
          (by positivity)
    _ = _ := by rw [pow_add, pow_one]

/-- `c ≤ n^κ` for large `n`, if `κ > 0`. -/
lemma s090_rpow_large (c : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ κ :=
  ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **A set that is sharply bounded with leaves**: for some `η > 0`, for all large `n` and all
`j ≤ M`, the probability that its clusters form a configuration satisfying (N1)–(N4) is at
most `n^{-η}`. -/
theorem s090_sharp_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {S : Finset V} (hS : ¬ s088Excluded RF S) {d : S090Data V} (hd : d.Valid RF p S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-η) := by
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  -- the weights and `s`
  have hρpos : ∀ t ∈ d.R0, 0 < d.ρc p t := by
    intro t ht
    unfold S090Data.ρc
    split_ifs with h1 h2
    · positivity
    · linarith [(hd.pl_spec h2).2.2.1]
    · norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ t ∈ d.R0, Real.exp (-ω * s) ≤ d.ρc p t := by
    have h : Tendsto (fun s : ℕ => Real.exp (-ω * s)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
        (show -ω < 0 by linarith))
      simpa [Function.comp_def] using this
    exact ((eventually_all_finset d.R0).2 fun t ht =>
      h.eventually (ge_mem_nhds (hρpos t ht))).exists
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℕ, (1 - p) ^ c2 * (4 * Real.exp (ω + 2)) ≤ 1 := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    obtain ⟨c2, hc2⟩ := (h.eventually (ge_mem_nhds (show (0 : ℝ) <
      1 / (4 * Real.exp (ω + 2)) by positivity))).exists
    exact ⟨c2, by rw [le_div_iff₀ (by positivity)] at hc2; exact hc2⟩
  -- the margin
  set γs := ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card with hγs
  set δs := ∑ t ∈ d.R0, d.δ t with hδs
  have hη0 : 0 < γs - δs := by have := hd.req; linarith
  set N := d.R0.card + d.Pd.card with hN
  set ε := (γs - δs) / (4 * ((N : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hNε : (N : ℝ) * ε ≤ (γs - δs) / 4 := by
    rw [hε, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set η := min (γs - δs) 1 / 2 with hη
  have hη0' : 0 < η := by positivity
  have hηle : η ≤ (γs - δs) / 2 := by
    rw [hη]; have := min_le_left (γs - δs) 1; linarith
  have hηle1 : η ≤ 1 / 2 := by
    rw [hη]; have := min_le_right (γs - δs) 1; linarith
  refine ⟨η, hη0', ?_⟩
  set a1 := ⌈2 + 4 / ω⌉₊ + s with ha1
  set Acst : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hAcst
  set γu : V → ℝ := fun u => s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card with hγu
  set bu : V → ℝ := fun u => ((d.pins RF S u).card : ℝ) *
    (Real.log (1 / (1 - (1 - p))) / Real.log (1 / (1 - p))) with hbu
  have hbu0 : ∀ u, 0 ≤ bu u := fun u => by
    have : (1 : ℝ) ≤ 1 / (1 - (1 - p)) := by rw [le_div_iff₀ (by linarith)]; linarith
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.log_nonneg this) hω.le)
  set Dc : ℝ := ((c2 + 1 + (M + 4) * d.Gv.card + 1 : ℕ) : ℝ) + 2 * ((M : ℝ) + 4) * a1 with hDc
  set Du : V → ℝ := fun u => ((1 + (M + 4) * (d.dcnt u * ⌈γu u⌉₊) : ℕ) : ℝ) +
    ((M : ℝ) + 4) * bu u with hDu
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  have hfin1 := s090_rpow_large 2 (show 0 < 1 - η by linarith)
  have hfin2 := s090_rpow_large 4 (show 0 < (γs - δs) - N * ε - η by linarith)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) hq0 hq1 (c0 := (M : ℝ) + 4) (by positivity) s,
    hLt.eventually (s088_poly_le_exp (4 * s088cτ p M ^ 2) (2 * (M + 3)) hω),
    s090_L_ge hq0 hq1 (max 2 (max Acst (Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω)))),
    (eventually_all_finset d.Pd).2 (fun u _ => s090_L_ge hq0 hq1 ((⌈γu u⌉₊ : ℝ) + 2)),
    s090_L_rpow hq0 hq1 Dc hε0,
    (eventually_all_finset d.Pd).2 (fun u _ => s090_L_rpow hq0 hq1 (Du u) hε0),
    hfin1, hfin2, eventually_ge_atTop 1]
    with n hLn hK h4 hLc hLu hDcn hDun hf1 hf2 hn1
  intro j hj
  set L := s087L (1 - p) n with hL
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4 h4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, hbig, -⟩ := hK
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hLc
  have hLA : Acst ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLc
  have hLτ : Real.exp (2 * ω) * p ^ (2 * M) / (12 * M * ω) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLc
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hτL : L * Real.exp (2 * ω) ≤ 12 * M * ω * L ^ 2 / p ^ (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hLτ
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hLτ hL0]
  have h4τ : 4 * (s088cτ p M * L ^ (M + 3)) ^ 2 ≤ n := by
    rw [mul_pow, ← pow_mul, mul_comm (M + 3) 2]; linarith
  have hj' := s090_j_sharp hp0 hp1 hM hj hn1 hL4 hωL hcτL hε2 hτ1' hfac' hτn' hMb' hK1 hμ1 hμ2
    hS hd s c2 hs hbig h4τ hτL hc2
  refine hj'.trans ?_
  -- the factors
  have hcτ0 : 0 ≤ s088cτ p M := by
    have := s088c1_nonneg (M := M) hp0 hp1; rw [s088cτ]; positivity
  have hT : ∀ t ∈ d.R0, 2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L ≤ (n : ℝ) ^ (ε + d.δ t) := by
    intro t _
    rw [Real.rpow_add hnpos]
    have := s090_core_factor (c2 := c2) (G := d.Gv.card) (M := M) (a := a1) (ω := ω) hcτ0
      (by positivity : (0 : ℝ) ≤ (M : ℝ) + 4) hL2 hcτL hLA
    have h' : 2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
        s090C87 ω s ((M : ℝ) + 4) L ≤ (n : ℝ) ^ ε := this.trans hDcn
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (d.δ t) := by positivity
    calc _ = (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
          s090C87 ω s ((M : ℝ) + 4) L) * (n : ℝ) ^ (d.δ t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' h0
  have hP : ∀ u ∈ d.Pd, ((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u) ≤
      (n : ℝ) ^ (ε + -γu u) := by
    intro u hu
    rw [Real.rpow_add hnpos]
    have := s090_paid_factor (M := M) (a := d.dcnt u * ⌈γu u⌉₊) hcτ0 (by linarith) hcτL
      (hLu u hu) (hbu0 u)
    have h' := this.trans (hDun u hu)
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  have hprod1 : ∏ t ∈ d.R0, (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L) ≤ (n : ℝ) ^ (d.R0.card * ε + δs) := by
    refine (Finset.prod_le_prod₀ (fun t _ => ?_) hT).trans (le_of_eq ?_)
    · have : 0 ≤ s090C87 ω s ((M : ℝ) + 4) L := by unfold s090C87; positivity
      positivity
    · rw [← Real.rpow_sum_of_pos hnpos, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hprod2 : ∏ u ∈ d.Pd, (((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u)) ≤
      (n : ℝ) ^ (d.Pd.card * ε - γs) := by
    refine (Finset.prod_le_prod₀ (fun u _ => by positivity) hP).trans (le_of_eq ?_)
    rw [← Real.rpow_sum_of_pos hnpos, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_neg_distrib]
    rfl
  have hprod : (∏ t ∈ d.R0, (2 ^ (c2 + 1) * (s088cτ p M * L ^ (M + 3)) ^ d.Gv.card *
      (n : ℝ) ^ (d.δ t) * s090C87 ω s ((M : ℝ) + 4) L)) *
      ∏ u ∈ d.Pd, (((⌈γu u⌉₊ : ℝ) + 2) * (s088cτ p M * L ^ (M + 3)) ^
      (d.dcnt u * ⌈γu u⌉₊) * (s088cτ p M * L ^ (M + 3)) ^ bu u * (n : ℝ) ^ (-γu u)) ≤
      (n : ℝ) ^ (N * ε - (γs - δs)) := by
    refine (mul_le_mul hprod1 hprod2 (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hnpos, hN]; push_cast; ring_nf
  -- the end
  have hA1 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-η) / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num), one_mul]
    have : (n : ℝ) ^ (-η) * n = (n : ℝ) ^ (1 - η) := by
      rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
    linarith
  have hA2 : 2 * (n : ℝ) ^ (N * ε - (γs - δs)) ≤ (n : ℝ) ^ (-η) / 2 := by
    have : (n : ℝ) ^ (-η) = (n : ℝ) ^ (N * ε - (γs - δs)) *
        (n : ℝ) ^ ((γs - δs) - N * ε - η) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    rw [this]
    have h0 : 0 ≤ (n : ℝ) ^ (N * ε - (γs - δs)) := by positivity
    nlinarith
  calc _ ≤ 1 / (n : ℝ) + 2 * (n : ℝ) ^ (N * ε - (γs - δs)) := by
        gcongr
    _ ≤ _ := by linarith

end sharpev

/-! ## Excluded and crudely bounded sets, for all large `n` (Theorem 88) -/

section crudeev

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

open Classical in
/-- **An excluded or crudely bounded set** (not excluded by (E1)): by `s088_j_bound`, the
probability is at most `(log n)^C / n ≤ n^{-1/2}` for large `n`. -/
theorem s090_crude_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {S : Finset V} (hS : s088Excluded RF S ∨ s088Crude RF S) (hE1 : ¬ s088E1 RF S) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ Fintype.card V,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E ∧ s090N4 RF S P E) ≤
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set a1 : ℕ := ⌈2 + 4 / ω⌉₊ + 0 with ha1
  set d1 : ℕ := 2 * (M + 4) * a1 with hd1
  set cA : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hcA
  set cτ := s088cτ p M with hcτ
  set dd : ℕ := d1 * M + (M + 3) * M ^ 2 with hdd
  set Ctot : ℝ := 4 + 4 * cA ^ M * cτ ^ (M ^ 2) with hCtot
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) (by linarith) (by linarith) (c0 := (M : ℝ) + 4)
      (by positivity) 0,
    hLt.eventually (s088_poly_le_exp Ctot dd (show 0 < ω / 2 by positivity)),
    eventually_ge_atTop 1]
    with n hLn hK hpoly hn1
  intro j hj
  have hn : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, hbig, -⟩ := hK
  have hjb := s088_j_bound RF hp0 hp1 hM hj hn1 hL4 hωL hcτL hε1 hε2 hτ1' hfac' hτn' hMb' hT2
    hT4 hK1 hμ1 hμ2 hbig (Or.elim hS Or.inl (fun h => Or.inr (Or.inl h))) hE1
  set L := s087L (1 - p) n with hL
  have hL1 : 1 ≤ L := by linarith
  have hcτ0 : 0 ≤ cτ := by
    have := s088c1_nonneg (M := M) hp0 hp1
    rw [hcτ, s088cτ]; positivity
  have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
  have hprod : s088C87 p M L ^ M * (cτ * L ^ (M + 3)) ^ (M ^ 2) =
      cA ^ M * cτ ^ (M ^ 2) * L ^ dd := by
    rw [s088C87_eq, hdd, hd1]
    simp only [mul_pow, ← pow_mul]
    rw [pow_add]
    ring
  calc _ ≤ ∑ P ∈ s088Configs n (s088B p M n j) S,
        prob p (fun E : Config n => s088Ev RF S P (s088B p M n (j + 1)) E ∧
          s090N4 RF S P E) := prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ P ∈ s088Configs n (s088B p M n j) S,
        prob p (s088Ev RF S P (s088B p M n (j + 1))) :=
        Finset.sum_le_sum fun P _ => prob_mono hp0.le hp1.le fun E h => h.1
    _ ≤ _ := hjb
    _ = (4 + 4 * (cA ^ M * cτ ^ (M ^ 2) * L ^ dd)) / n := by rw [← hprod]; ring
    _ ≤ (Ctot * L ^ dd) / n := by
        refine div_le_div_of_nonneg_right ?_ hnpos.le
        have : (1 : ℝ) ≤ L ^ dd := one_le_pow₀ hL1
        have h0 : 0 ≤ cA ^ M * cτ ^ (M ^ 2) := by positivity
        rw [hCtot]; nlinarith
    _ ≤ Real.exp (ω / 2 * L) / n := div_le_div_of_nonneg_right hpoly hnpos.le
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hn, ← Real.exp_sub, ← Real.exp_mul]; ring_nf

end crudeev

/-! ## Theorem 90 -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- One exponent for finitely many sets. -/
lemma s090_uniform {ι : Type*} [DecidableEq ι] (I : Finset ι) (J : ℕ)
    (P : ι → (n : ℕ) → ℕ → ℝ)
    (h : ∀ i ∈ I, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ J, P i n j ≤ (n : ℝ) ^ (-η)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ j ≤ J, P i n j ≤ (n : ℝ) ^ (-η) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Eventually.of_forall fun n i hi => absurd hi (by simp)⟩
  | insert a I ha ih =>
    obtain ⟨η1, h1, e1⟩ := h a (Finset.mem_insert_self a I)
    obtain ⟨η2, h2, e2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min η1 η2, lt_min h1 h2, ?_⟩
    filter_upwards [e1, e2, eventually_ge_atTop 1] with n hn1 hn2 hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    intro i hi j hj
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hn1 j hj).trans (Real.rpow_le_rpow_of_exponent_le hn' (by
        have := min_le_left η1 η2; linarith))
    · exact (hn2 i hi j hj).trans (Real.rpow_le_rpow_of_exponent_le hn' (by
        have := min_le_right η1 η2; linarith))

open Classical in
/-- **S90 (Theorem 90, monograph Theorem 5.15).** Let `0 < p < 1` and let `ℱ` be a finite
frame such that every `S ⊊ V` is excluded, crudely bounded, or sharply bounded with leaves for
`p`. Then there are `ε > 0` and `C` with `Pr(𝒢_n ↠ ℱ) ≤ n^{-ε} (log n)^C` for all large `n`
(here with `C = 0`). -/
theorem S090 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s090Criterion RF p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ (n : ℝ) ^ (-ε) * Real.log n ^ C := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · refine ⟨1, one_pos, 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun E _ => ?_
      have : ¬ MapsOnto (rel E) RF := fun ⟨f, _, _⟩ => hE.elim (f ⟨0, hn⟩)
      simp [this]
    rw [this]; positivity
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  have hSev : ∀ S ∈ Ss, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      prob p (fun E : Config n => ∃ P ∈ s088Configs n (s088B p M n j) S,
        s088Ev RF S P (s088B p M n (j + 1)) E ∧ s090N4 RF S P E) ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hcrit S hSne with h | h | ⟨hnex, d, hd⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inl h) hE1⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inr h) hE1⟩
    · exact s090_sharp_ev hp0 hp1 hM hnex hd
  obtain ⟨η0, hη0, hev⟩ := s090_uniform Ss M (fun S n j => prob p (fun E : Config n =>
    ∃ P ∈ s088Configs n (s088B p M n j) S, s088Ev RF S P (s088B p M n (j + 1)) E ∧
      s090N4 RF S P E)) hSev
  set η := min η0 (1 / 2) with hη
  have hη : 0 < η := lt_min hη0 (by norm_num)
  refine ⟨η / 2, by positivity, 0, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  filter_upwards [hev, hLt.eventually (s088_large_L hp0 hp1 hM),
    s090_rpow_large (2 * (1 + ((M : ℝ) + 1) * 2 ^ M)) (show 0 < η / 2 by positivity),
    eventually_ge_atTop 1] with n hn hLn hbig hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  have hnexp : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  rw [← hnexp] at hMb'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set L := s087L (1 - p) n with hL
  set B := s088B p M n with hB
  have hBmono : Monotone B := s088B_mono hp0 hp1 hM (by linarith)
  obtain ⟨hBM3, hBMmax, -⟩ := s088_param_facts hp0 hp1 hM (le_refl M) hL4 hcτL hε2 hτ1'
  have hmaster : M * B M < n := by
    have h1 : (M : ℝ) * B M ≤ M * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hBMmax (by positivity)
    have h2 : ((M * B M : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast h2
  have hA : prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ 1 / n := by
    refine (s088_prob_A hp0.le hp1.le (B 0)).trans ?_
    rw [s088_q_eq hp1]
    exact s088_A_tiny hω hnexp (by linarith) (by simpa [hB, s088B] using Nat.le_ceil (3 * L))
  have hSs : (Ss.card : ℝ) ≤ 2 ^ M := by
    have : Ss.card ≤ 2 ^ M := by
      calc Ss.card ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  have hnη : (n : ℝ) ^ (-η0) ≤ (n : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by have := min_le_left η0 (1 / 2); linarith)
  have hn1η : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-η) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1' (by have := min_le_right η0 (1 / 2); linarith)
  have hsplit : (n : ℝ) ^ (-η) = (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (-(η / 2)) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have hnη2 : (n : ℝ) ^ (-(η / 2)) * (n : ℝ) ^ (η / 2) = 1 := by
    rw [← Real.rpow_add hnpos]; simp
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss,
            ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) :=
        prob_mono hp0.le hp1.le fun E h => s090_master RF B hBmono hmaster E h
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss, prob p (fun E : Config n =>
          ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
        refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact prob_exists_le hp0.le hp1.le _ _
    _ ≤ 1 / n + ∑ _j ∈ range (M + 1), ∑ _S ∈ Ss, (n : ℝ) ^ (-η) := by
        gcongr with j hj S hS
        exact (hn S hS j (by have := Finset.mem_range.1 hj; omega)).trans hnη
    _ = 1 / n + (M + 1) * (Ss.card * (n : ℝ) ^ (-η)) := by simp
    _ ≤ (1 + (M + 1) * 2 ^ M) * (n : ℝ) ^ (-η) := by
        have h0 : 0 ≤ (n : ℝ) ^ (-η) := by positivity
        have : (Ss.card : ℝ) * (n : ℝ) ^ (-η) ≤ 2 ^ M * (n : ℝ) ^ (-η) :=
          mul_le_mul_of_nonneg_right hSs h0
        have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hM1]
    _ ≤ (n : ℝ) ^ (-(η / 2)) * Real.log n ^ 0 := by
        rw [pow_zero, mul_one, hsplit]
        have h0 : 0 ≤ (n : ℝ) ^ (-(η / 2)) := by positivity
        have : (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2)) ≤ 1 := by
          calc (1 + ((M : ℝ) + 1) * 2 ^ M) * (n : ℝ) ^ (-(η / 2))
              ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (-(η / 2)) :=
                mul_le_mul_of_nonneg_right (by
                  have : 0 ≤ ((M : ℝ) + 1) * 2 ^ M := by positivity
                  linarith) h0
            _ = 1 := by rw [mul_comm]; exact hnη2
        nlinarith

/-- **S90, consequence**: the frame is absent for this `p`. -/
theorem S090_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s090Criterion RF p) :
    Absent p RF := by
  obtain ⟨ε, hε, C, hC⟩ := S090 hp0 hp1 hcrit
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε) * Real.log n ^ C) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (C : ℝ) hε).tendsto_div_nhds_zero
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [Real.rpow_neg hn0.le]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) hC

/-- **S90, consequence**: `χ_ℱ ∈ ML^as` for this `p`. -/
theorem S090_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s090Criterion RF p) :
    Modal.chi RF ∈ MLas p V :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S090_absent hp0 hp1 hcrit)

end main

/-! ## Theorem 88's criterion implies Theorem 90's -/

section from88

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

lemma s090_gain_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {e i : ℕ} (he : 1 ≤ e) :
    (e : ℝ) - 1 ≤ s090gain (1 - p) e i := by
  refine le_ciInf fun k => ?_
  have h1 := s090_gain_term_nonneg hp0 hp1 (i := i) he k
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hq : (1 - p) ^ (k + 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hq0 : 0 ≤ (1 - p) ^ (k + 1) := pow_nonneg (by linarith) _
  have h2 : 1 ≤ 1 / (1 - (1 - p) ^ (k + 1)) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h3 := s090_lg_nonneg hp0 hp1 h2
  have : (0 : ℝ) ≤ k * ((e : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  have : (0 : ℝ) ≤ i * s090lg (1 - p) (1 / (1 - (1 - p) ^ (k + 1))) := by positivity
  nlinarith

open Classical in
/-- A sharply bounded set (Theorem 88) is sharply bounded with leaves, with no leaves, for
every `p`. -/
theorem s090_of_sharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (h : s088Sharp RF S) : s090SharpLeaves RF p S := by
  obtain ⟨hnex, R0, hR0, σ, hcyc, U, Pd, hUPd, hUnion, α, own, pp, hU, hinj, hnr, hPd, hPdd,
    hown, hPdne⟩ := h
  set rcv : V × V → V := fun e => if hh : ∃ u ∈ Pd, e ∈ pp u then hh.choose else e.1 with hrcv
  have hrcv_eq : ∀ u ∈ Pd, ∀ e ∈ pp u, rcv e = u := by
    intro u hu e he
    have hh : ∃ u ∈ Pd, e ∈ pp u := ⟨u, hu, he⟩
    simp only [hrcv, hh, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := hh.choose_spec
    by_contra hne
    exact Finset.disjoint_left.1 (hPdd _ h1 u hu hne) h2 he
  have hF : ∀ t ∈ s088Forced RF S, t ∈ S := fun t ht => (Finset.mem_filter.1 ht).1
  have hPdS : ∀ u ∈ Pd, u ∈ S ∧ u ∉ R0 := fun u hu => by
    have : u ∈ S \ R0 := hUnion ▸ Finset.mem_union_right _ hu
    exact Finset.mem_sdiff.1 this
  have hUS : ∀ u ∈ U, u ∈ S ∧ u ∉ R0 := fun u hu => by
    have : u ∈ S \ R0 := hUnion ▸ Finset.mem_union_left _ hu
    exact Finset.mem_sdiff.1 this
  refine ⟨hnex, ⟨R0, σ, ∅, U, Pd, α, own, Pd.biUnion pp, rcv, ∅, id, fun _ => 0⟩,
    ⟨hR0, hcyc, by simpa using hUnion, by simp, by simp, hUPd, by simp, fun u hu =>
      ⟨(hU u hu).1, (hU u hu).2.1, (hU u hu).2.2.1⟩, hinj, hnr,
      fun u hu => (hU u (by simpa using hu)).2.2.2.1,
      fun u hu => (hU u (by simpa using hu)).2.2.2.2, ?_, ?_, ?_, ?_, by simp,
      by simp, ?_, ?_⟩⟩
  · -- given pairs
    dsimp only
    intro e he
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨hab, hcase⟩ := (hPd u hu).2 e he
    refine ⟨?_, ?_, hab, ?_, fun w hw h' => hown u hu w (by simpa using hw) (h' ▸ he)⟩

    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; exact (hPdS u hu).1
      · exact hF _ h2
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hF _ h2
      · rw [h1]; exact (hPdS u hu).1
    · rintro ⟨h1, h2⟩
      rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact (hPdS u hu).2 (h3 ▸ h1)
      · exact (hPdS u hu).2 (h3 ▸ h2)
  · dsimp only
    intro e he
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 he
    rw [hrcv_eq u hu e he]
    rcases ((hPd u hu).2 e he).2 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  · dsimp only
    intro e he
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 he
    right
    rw [hrcv_eq u hu e he]
    refine ⟨hu, ?_⟩
    unfold s090other
    rcases ((hPd u hu).2 e he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1.symm]; exact h2
    · by_cases h' : u = e.1
      · rw [if_pos h', h1, h']; exact h2
      · rw [if_neg h']; exact h2
  · intro u hu
    show 2 ≤ ((Pd.biUnion pp).filter fun e => rcv e = u).card
    refine le_trans (hPd u hu).1 (Finset.card_le_card fun e he => ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨u, hu, he⟩, hrcv_eq u hu e he⟩
  · intro t ht
    right
    refine ⟨by simp, Or.inl ⟨by simp [s090leaves], rfl⟩⟩
  · simp only [Finset.sum_const_zero]
    have hg : ∀ u ∈ Pd, ∀ i : ℕ, (1 : ℝ) ≤
        s090gain (1 - p) ((Pd.biUnion pp).filter fun e => rcv e = u).card i := by
      intro u hu i
      have h2 : 2 ≤ ((Pd.biUnion pp).filter fun e => rcv e = u).card :=
        le_trans (hPd u hu).1 (Finset.card_le_card fun e he =>
          Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨u, hu, he⟩, hrcv_eq u hu e he⟩)
      have := s090_gain_ge hp0 hp1 (i := i) (by omega : 1 ≤
          ((Pd.biUnion pp).filter fun e => rcv e = u).card)
      have h2' : (2 : ℝ) ≤ ((Pd.biUnion pp).filter fun e => rcv e = u).card := by
        exact_mod_cast h2
      linarith
    obtain ⟨u0, hu0⟩ := hPdne
    exact Finset.sum_pos' (fun u hu => le_trans zero_le_one (hg u hu _))
      ⟨u0, hu0, lt_of_lt_of_le one_pos (hg u0 hu0 _)⟩

/-- **Theorem 88's criterion implies Theorem 90's**, for every `p`. -/
theorem s090_of_s088 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : s088Criterion RF) :
    s090Criterion RF p := fun S hS => by
  rcases h S hS with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (s090_of_sharp hp0 hp1 h))

/-- The hypothesis of Theorem 90 is not vacuous: the frame of `s088_example` satisfies it. -/
theorem s090_example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : s090Criterion s088ExRF p :=
  s090_of_s088 hp0 hp1 s088_example

end from88

end Modal.Random
