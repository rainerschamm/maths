import Maths.Random.S093First
import Maths.Statements.S092

/-!
# S93 = Theorem 93 (`thm:mutual-pair-hosted`, monograph ch. 8), and S94 = Corollary 94

Source: `thesis/statements/093-mutual-pair-with-anchor.md`, `094-no-limit-below-one.md`,
`160-upper-limit-lower-bound.md` (the self-contained step 2), monograph chapter 8.

## Theorem 93 — verified

**Hypotheses** (`S093Hyp RF x h y r q t`, `Maths/Random/S093Part.lean`): a frame with a central
point `x` and non-central points `h, y, r, q', t` (and no others), all distinct; (P1) `h` is a
host for `y` (`s017IsHost`); (P2) among `h, r, q', t` the only absent arrows are `r → q'`,
`q' → r`, `t → q'`; (P3) `y → r`, `y → q'`, `y → t`. The loop at `y` and the arrows from
`r, q', t` to `y` are arbitrary.

**Statement** (`S093`): with `𝒩_q` the sizes `n` with
`2q + 2 log₂ q ≤ n 2^{-q} ≤ 2q + 2 log₂ q + √q` (`s093Win q n`), there are `c_* > 0` and `q₀`
such that `Pr(𝒢_n ↠ ℱ) ≥ c_*` for every `q ≥ q₀` and every `n ∈ 𝒩_q`. Explicitly
`c_* = e^{-35}/(12 + 8e^{-35})` and `q₀ = 40000`. Every `𝒩_q` with `q ≥ 40000` is non-empty
(`s093_win_nonempty`), so `ℱ` is not absent (`S093_not_absent`) and
`Pr(𝒢_n ↠ ℱ) ≥ c_*` for infinitely many `n` (`S093_frequently`).

## Corollary 94 — verified

`S094`: if moreover `ℱ` is almost absent (the conclusion of Theorem 92: `π_n → 0` along a set of
sizes of density `1`, `s071AlmostAbsent`), then `π_n` has no limit (`s071Oscillating`), and for
every `ε > 0`, `π_n < ε` for infinitely many `n` (liminf `0`) and `π_n ≥ c_*` for infinitely many
`n` (limsup `≥ c_*`). `S094_six`: this holds unconditionally for the six classes `16096495`,
`16103279`, `16113007`, `20315515`, `20446587`, `20446843` (`s017codeFrame 5`), whose (P1)–(P3)
are checked by `decide` (`S094_hyp93`) and whose almost-absence is `S092_cor`.

## The proof and how it differs from the book's

The configurations, the event `H_ω` (rows `s093Row`), `π_t` (`s093_pr_H_eq`), the determination
by `(v, R)` (`s093_det`), the partition (`s093_partition`, Lemma 38) are the book's. Differences:

* `E_*` is replaced by a per-configuration failure event independent of `H_ω` (as in S73), and
  Paley–Zygmund is applied to `W' = #{ω : H_ω ∧ ¬Fail_ω}` (`s093_prob_ge`).
* Step 1 (`s093_EW_ge`): only `E[W] ≥ e^{-35}` (the book's crude local limit bounds, from
  `k! ≤ e√k (k/e)^k`); `t₀ = q + ⌈log₂ q⌉ + 3`, `I = {t₀, …, t₀ + ⌊√q⌋}` as in the book.
* Step 2 (`s093_second_moment`): `E[W²] ≤ E[W](1 + ε₃ + ε_d) + Φ E[W]²` with `Φ ≤ 2` (not
  `1 + o(1)`): constants are not needed. The far pairs are bounded by Lemma B (row by row,
  `s093_pr_pair_le`), Lemma A and Lemma 80 (`s093_lemma80`, proved here with `V = V' = ∅`), and
  the sum over the far `ω'` by the elementary symmetric bound with weight `y^{|S ∩ S'|}`
  (`s093_sum_pow_inter`) instead of the book's count of cell patterns; the large-overlap case is
  replaced by splitting `(1 + 2δ)^n` at `2σ ≤ q`. The near and swapped pairs use one unified
  device (`s093_dev_sum`, `X ∈ {R, Q}`); the arrows used are those between `M' = R' \ X` and
  `K = Q' ∩ Y` and between `J' = Q' \ Y` and `B₀ = R' ∩ X` (the book also uses those between
  `J' ∩ O` and `M'` in the near case; not needed, since the window term `⌊√q⌋` in `M` makes
  `16^{m} ≤ 2^{q - 3⌊√q⌋}`).
* The asymptotics are explicit for `q ≥ 40000` (`S093Asym.lean`, `S093Size.lean`).

Not formalised: the value of `c_*` (the book does not compute it either), Corollary 160's
sharper constant, and that the six classes are exactly the classes with (P1)–(P3) and the
hypotheses of Theorem 92 (only that these six satisfy them).
Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Real Filter Topology

section Main

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- The constant `c_*`. -/
noncomputable def s093c : ℝ := exp (-35) / (12 + 8 * exp (-35))

lemma s093c_pos : 0 < s093c := by unfold s093c; positivity

/-- `x / (12 + 8x)` is increasing. -/
lemma s093_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a / (12 + 8 * a) ≤ b / (12 + 8 * b) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- **Theorem 93** at one size. -/
theorem S093_at (H : S093Hyp RF cx ch cy cr cq ct) {q n : ℕ} (hq : 40000 ≤ q)
    (hw : s093Win q n) : s093c ≤ s071pi (1 / 2) RF n := by
  classical
  set β : Fin 4 → Bool := ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy),
    decide (RF ct cy)] with hβ
  have F := s093_facts hq
  obtain ⟨hn1, hn2⟩ := s093_win_bounds F hw
  have hEW := s093_EW_ge β hq hw
  have hs := F.s200
  have hq4 : 4 ≤ q := by omega
  have hI : ∀ t ∈ s093Iq q, q ≤ t ∧ t ≤ s093Mq q := fun t ht => by
    simp only [s093Iq, Finset.mem_Icc, s093t0] at ht
    unfold s093Mq s093t0; omega
  have hqM : q + 1 ≤ s093Mq q := by unfold s093Mq s093t0; omega
  have hm₁ : ∀ c : ℕ, 3 * s093Mq q < 4 * c → q + 1 - c ≤ s093m1 q := fun c hc => by
    unfold s093m1
    have h1 := Nat.div_add_mod (3 * s093Mq q + 1) 4
    have h2 := Nat.mod_lt (3 * s093Mq q + 1) (show 4 > 0 by norm_num)
    omega
  have h2 := s093_second_moment (n := n) β hq4 hI hqM hm₁ (s093_R_Bn F hn1)
    (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 100) (s093_R_Wq F hn2) (s093_R_Wr F hn2)
  have he3 := s093_R_eps3 F hn2
  have hed := s093_R_epsd F hn2
  have hΦ := s093_R_Phi F hn1 hn2
  have hP := s093_prob_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (q := q) (by omega) (I := s093Iq q) (fun t ht => by have := (hI t ht).1; omega)
    (φ := 1 / 2) (fun t ht => s093_R_fail F hn1 (hI t ht).2) (by norm_num)
  set E := ex (1 / 2 : ℝ) (s093W (n := n) β q (s093Iq q))
  set E2 := ex (1 / 2 : ℝ) (fun x => s093W (n := n) β q (s093Iq q) x ^ 2)
  set pP := prob (1 / 2 : ℝ) (fun E : Config n => Modal.MapsOnto (rel E) RF)
  have hE0 : 0 < E := lt_of_lt_of_le (exp_pos _) hEW
  have hπ0 : 0 ≤ pP := prob_nonneg (by norm_num) (by norm_num) _
  have hE2 : E2 ≤ 3 * E + 2 * E ^ 2 := by
    refine h2.trans ?_
    have k1 := mul_le_mul_of_nonneg_right hΦ (sq_nonneg E)
    have k2 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) he3) hed)
      hE0.le
    exact (add_le_add k2 k1).trans (le_of_eq (by ring))
  -- `(E/2)² ≤ π E₂ ≤ π (3E + 2E²)`
  have hmain : (E * (1 - 1 / 2)) ^ 2 ≤ pP * (3 * E + 2 * E ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left hE2 hπ0)
  have hπ : E / (12 + 8 * E) ≤ pP := by
    rw [div_le_iff₀ (by positivity)]
    have : E ^ 2 ≤ pP * (12 * E + 8 * E ^ 2) := by nlinarith
    nlinarith
  unfold s071pi
  calc s093c = exp (-35) / (12 + 8 * exp (-35)) := rfl
    _ ≤ E / (12 + 8 * E) := s093_mono (exp_pos _).le hEW
    _ ≤ pP := hπ

/-- **Theorem 93.** -/
theorem S093 (H : S093Hyp RF cx ch cy cr cq ct) :
    ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ n : ℕ,
      2 * (q : ℝ) + 2 * logb 2 q ≤ n / 2 ^ q ∧ (n : ℝ) / 2 ^ q ≤ 2 * q + 2 * logb 2 q + √(q : ℝ) →
        c ≤ s071pi (1 / 2) RF n :=
  ⟨s093c, s093c_pos, 40000, fun _ hq _ hw => S093_at H hq hw⟩

/-- The windows are not empty. -/
lemma s093_win_nonempty {q : ℕ} (hq : 40000 ≤ q) :
    s093Win q ⌈(2 * (q : ℝ) + 2 * logb 2 q) * 2 ^ q⌉₊ := by
  have F := s093_facts hq
  have hl0 := s093_logb_nonneg F
  have hsq := s093_sqrt_ge F
  have hs : (200 : ℝ) ≤ s093sq q := by exact_mod_cast F.s200
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h1 := Nat.le_ceil ((2 * (q : ℝ) + 2 * logb 2 q) * 2 ^ q)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ (2 * (q : ℝ) + 2 * logb 2 q) * 2 ^ q by positivity)
  have hp1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  constructor
  · rw [le_div_iff₀ hp]; exact h1
  · rw [div_le_iff₀ hp]; nlinarith

lemma s093_win_ge {q n : ℕ} (hq : 40000 ≤ q) (hw : s093Win q n) : q ≤ n := by
  have F := s093_facts hq
  obtain ⟨h1, -⟩ := s093_win_bounds F hw
  have : q ≤ 2 * q * 2 ^ q := by
    have := Nat.one_le_two_pow (n := q); nlinarith
  omega

/-- `Pr(𝒢_n ↠ ℱ) ≥ c_*` for infinitely many `n`. -/
theorem S093_frequently (H : S093Hyp RF cx ch cy cr cq ct) :
    ∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) RF n := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨⌈(2 * ((max N 40000 : ℕ) : ℝ) + 2 * logb 2 (max N 40000 : ℕ)) *
    2 ^ (max N 40000)⌉₊, ?_, S093_at H (le_max_right _ _)
      (s093_win_nonempty (le_max_right _ _))⟩
  exact (le_max_left N 40000).trans (s093_win_ge (le_max_right _ _)
    (s093_win_nonempty (le_max_right _ _)))

/-- **Not absent.** -/
theorem S093_not_absent (H : S093Hyp RF cx ch cy cr cq ct) : ¬ Absent (1 / 2) RF := by
  intro h
  have hev : ∀ᶠ n in atTop, s071pi (1 / 2) RF n < s093c := h.eventually (gt_mem_nhds s093c_pos)
  obtain ⟨n, h1, h2⟩ := ((S093_frequently H).and_eventually hev).exists
  linarith

/-- **Corollary 94**, from the conclusion of Theorem 92 (almost absent). -/
theorem S094 (H : S093Hyp RF cx ch cy cr cq ct) (h92 : s071AlmostAbsent (1 / 2) RF) :
    s071Oscillating (1 / 2) RF ∧ (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε) ∧
      ∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) RF n := by
  obtain ⟨B, hB, hT⟩ := h92
  have hne : (atTop ⊓ 𝓟 B).NeBot := by
    have := s071_neBot_of_density hB
    rwa [compl_compl] at this
  have hfreq0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε := by
    intro ε hε
    have hev : ∀ᶠ n in atTop ⊓ 𝓟 B, s071pi (1 / 2) RF n < ε := hT.eventually (gt_mem_nhds hε)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn1, hn2⟩ := (hev.and (inf_le_left (b := 𝓟 B) hU)).exists
    exact ⟨n, hn2, hn1⟩
  refine ⟨?_, hfreq0, S093_frequently H⟩
  rintro ⟨l, hl⟩
  have hl0 : l = 0 := tendsto_nhds_unique (hl.mono_left inf_le_left) hT
  subst hl0
  have hev := hl.eventually (gt_mem_nhds s093c_pos)
  obtain ⟨n, h1, h2⟩ := ((S093_frequently H).and_eventually hev).exists
  linarith

end Main

/-! ## The six classes of Corollary 94 -/

/-- (P1)–(P3) for the six classes (points `y_{i+1} = some i`, from the table of the
monograph: `h, y, r, q', t`). -/
theorem S094_hyp93 :
    S093Hyp (s017codeFrame 5 16096495) none (some 0) (some 4) (some 2) (some 3) (some 1) ∧
    S093Hyp (s017codeFrame 5 16103279) none (some 0) (some 4) (some 1) (some 2) (some 3) ∧
    S093Hyp (s017codeFrame 5 16113007) none (some 0) (some 4) (some 3) (some 2) (some 1) ∧
    S093Hyp (s017codeFrame 5 20315515) none (some 0) (some 2) (some 3) (some 4) (some 1) ∧
    S093Hyp (s017codeFrame 5 20446587) none (some 0) (some 2) (some 3) (some 4) (some 1) ∧
    S093Hyp (s017codeFrame 5 20446843) none (some 0) (some 2) (some 4) (some 3) (some 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide, s017codeFrame_central _ _, by decide, by unfold s017IsHost; decide,
      by decide, by decide⟩

/-- **Corollary 94** for the six classes, unconditionally (with `S092_cor`). -/
theorem S094_six : ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    s071Oscillating (1 / 2) (s017codeFrame 5 code) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 5 code) n < ε) ∧
      ∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) (s017codeFrame 5 code) n := by
  intro code hc
  have h92 := (S092_cor code hc).2.1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S094 a1 h92
  · exact S094 a2 h92
  · exact S094 a3 h92
  · exact S094 a4 h92
  · exact S094 a5 h92
  · exact S094 a6 h92

end Modal.Random
