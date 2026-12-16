import Maths.Statements.S045
import Maths.Statements.S171.Main
import Maths.Random.S179Part
import Maths.Random.S180Lam
import Maths.Random.S059F62

/-!
# S179 (monograph `thm:hosted-middle`): the two-leaf chain with a host for its middle point

Monograph chapter 6, Theorem S179, with Lemma S180 (`Maths/Random/S180Lam.lean`,
`Modal.S180.s180_coinciding`); statement files `179-chain-with-a-hosted-middle-point.md`,
`180-coinciding-arrows-hosted-middle.md`.

**The frame** `ℱ_B` (`frameB = s017codeFrame 6 33817100271`, seven-point class 33817100271):
central `x = none`, and `w, l₂, l₁, b, c, s = y₁, …, y₆` (`some 0, …, some 5`), every arrow
present except `s ↛ s`, `c ↛ s`, `b ↛ c`, `b ↛ l₁`, `b ↛ l₂`, `w ↛ c` (`frameB_absent`,
by `decide`). `w` is a host for `c` (`frameB_host`, `s017IsHost`).

**Theorem 179** (book): at `p = 1/2`, `Pr(𝒢_n ↠ ℱ_B) → 1`.

## What is verified here

* `s179_mapsOnto_of_good` (every `p`; the book's paragraph "A good configuration gives a
  partition"): if the configuration `ω = (S, C, B, P_w, D)` (pairwise disjoint, `S ≠ ∅`) satisfies
  "`S` independent" and (g1)–(g5) (`Good179`, with `L₁` the first `d` points of `D` and
  `L₂ = D \ L₁`), and every point sends an arrow outside `S ∪ C ∪ B ∪ P_w ∪ D` (`Deg`), then
  `𝒢 ↠ ℱ_B` (Lemma 38, via `Modal.S179.s179_mapsOnto_opt`).
* `s179_prob_not_maps_le` (every `p`, any sizes, `k ≥ 1`, `E[W] > 0`): with `W` the book's count
  (`W179`: configurations of sizes `k, c, b, p_w, 2d` with `S` independent and `G_ω`),
  `Pr(no ℱ_B-partition) ≤ E[W²]/E[W]² − 1 + n C(n,t) q^{n−t}` (Chebyshev).
* `s179_present_of_ratio`: hence `ℱ_B` is present at any `p` for which some sizes have `k ≥ 1`,
  `E[W] > 0`, `E[W²]/E[W]² → 1` and `n C(n,t) q^{n−t} → 0`; at `p = 1/2` the last condition
  holds when `t ≤ 8 log₂ n` (`s179_present_half_of_ratio`).
* Lemma 180 (the combinatorial step of range 1) in full: `Modal.S180.s180_coinciding`.

## What is NOT verified

The book's Steps 1–3 (the first moment (2), the eligible seeds (3), the five ranges of the
second moment, the same-seed bound (4) with the Poisson estimates (6)) are **not** formalised.
(Since 15 December 2026 the theorem is proved unconditionally in `Maths/Statements/S179B.lean`.)
So Theorem 179 is **conditional** here, exactly as Theorem 77 (`Maths/Statements/S077.lean`):
`s179_present_of_ratio` assumes `E[W²]/E[W]² → 1` for the book's `W`. This is not the
determined-configuration second moment of S062/S079 (`W_S ≤ C(z, b)`, not `≤ 1`), so that
machinery does not apply.
-/

namespace Modal.S179

open Modal Modal.Random Modal.S045 Finset Filter Topology

/-- The frame `ℱ_B` of Theorem 179: class 33817100271. -/
abbrev frameB : Option (Fin 6) → Option (Fin 6) → Prop := s017codeFrame 6 33817100271

lemma frameB_central (c : Option (Fin 6)) : frameB c none ∧ frameB none c := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- The absent arrows of `ℱ_B` (`w, l₂, l₁, b, c, s = 0, …, 5`): `w ↛ c`, `b ↛ l₂`,
`b ↛ l₁`, `b ↛ c`, `c ↛ s`, `s ↛ s`, and no others. -/
theorem frameB_absent : ∀ a b : Fin 6, ¬ frameB (some a) (some b) ↔
    ((a = 0 ∧ b = 4) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 5)) := by decide

/-- `w` is a host for `c` in `ℱ_B`. -/
theorem frameB_host : s017IsHost frameB none (some 0) (some 4) := by
  unfold s017IsHost; decide

variable {n : ℕ}

/-- The first `d` points of `D` (in the order of `Fin n`). -/
def s179first (d : ℕ) (D : Finset (Fin n)) : Finset (Fin n) :=
  D.filter fun v => (D.filter (· < v)).card < d

lemma s179first_sub (d : ℕ) (D : Finset (Fin n)) : s179first d D ⊆ D := filter_subset _ _

/-- `S` is independent and `ω = (S, C, B, P_w, D)` satisfies (g1)–(g5) of the book
(`Z = B ∪ P_w`, `L₁ = s179first d D`, `L₂ = D \ L₁`). -/
def Good179 (d : ℕ) (S C B Pw D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  -- `S` independent
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  -- (g1)
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u, u ∉ S → u ∉ C → ∃ v ∈ S, x (u, v) = true) ∧
  -- (g2)
  (∀ u ∈ B ∪ Pw, ∀ v ∈ C, x (u, v) = false) ∧ (∀ u, u ∉ B ∪ Pw → ∃ v ∈ C, x (u, v) = true) ∧
  -- (g3)
  (∀ u, ∃ v ∈ B, x (u, v) = true) ∧ (∀ u, ∃ v ∈ Pw, x (u, v) = true) ∧
  -- (g4)
  (∀ u ∈ B, ∀ v ∈ D, x (u, v) = false) ∧
    (∀ v, v ∉ S ∪ C ∪ B ∪ Pw ∪ D → ∃ u ∈ B, x (u, v) = true) ∧
  -- (g5)
  (∀ u, u ∉ B → ∃ v ∈ s179first d D, x (u, v) = true) ∧
    (∀ u, u ∉ B → ∃ v ∈ D \ s179first d D, x (u, v) = true)

/-- **A good configuration gives a partition** (Lemma 38; the book's paragraph before Step 1). -/
theorem s179_mapsOnto_of_good {d : ℕ} {S C B Pw D : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hSC : Disjoint S C) (hSB : Disjoint S B) (hSP : Disjoint S Pw) (hSD : Disjoint S D)
    (hCB : Disjoint C B) (hCP : Disjoint C Pw) (hCD : Disjoint C D) (hBP : Disjoint B Pw)
    (hBD : Disjoint B D) (hPD : Disjoint Pw D) (hS : S.Nonempty)
    (hG : Good179 d S C B Pw D x) (hdeg : Deg (S ∪ C ∪ B ∪ Pw ∪ D).card x) :
    MapsOnto (rel fun u v => x (u, v)) frameB := by
  obtain ⟨hSS, hCS, hS1, hZC, hC1, hB1, hP1, hBD', -, hL1, hL2⟩ := hG
  set L1 := s179first d D with hL1def
  set L2 := D \ L1 with hL2def
  have hL1D : L1 ⊆ D := s179first_sub d D
  have hL2D : L2 ⊆ D := sdiff_subset
  have h12 : Disjoint L1 L2 := disjoint_sdiff
  have dD : ∀ {X : Finset (Fin n)}, Disjoint X D → Disjoint X L1 ∧ Disjoint X L2 :=
    fun h => ⟨h.mono_right hL1D, h.mono_right hL2D⟩
  obtain ⟨hSL1, hSL2⟩ := dD hSD
  obtain ⟨hCL1, hCL2⟩ := dD hCD
  obtain ⟨hBL1, hBL2⟩ := dD hBD
  obtain ⟨hPL1, hPL2⟩ := dD hPD
  set P : Fin 6 → Finset (Fin n) := ![Pw, L2, L1, B, C, S] with hP
  obtain ⟨s0, hs0⟩ := hS
  have s0B : s0 ∉ B := disjoint_left.1 hSB hs0
  have s0Z : s0 ∉ B ∪ Pw := by
    rw [mem_union, not_or]; exact ⟨s0B, disjoint_left.1 hSP hs0⟩
  refine s179_mapsOnto_opt P (by norm_num) ?_ ?_ frameB_central ?_ ?_ ?_
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [P] at hab ⊢ <;>
      first
      | assumption
      | exact Disjoint.symm (by assumption)
  · intro a
    fin_cases a
    · obtain ⟨v, hv, -⟩ := hP1 s0; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hL2 s0 s0B; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hL1 s0 s0B; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hB1 s0; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := hC1 s0 s0Z; exact ⟨v, hv⟩
    · exact ⟨s0, hs0⟩
  · intro a b hab u hu v hv huv
    simp only [rel] at huv
    rcases (frameB_absent a b).1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hZC u (mem_union_right _ hu) v hv] at huv; exact Bool.noConfusion huv
    · rw [hBD' u hu v (hL2D hv)] at huv; exact Bool.noConfusion huv
    · rw [hBD' u hu v (hL1D hv)] at huv; exact Bool.noConfusion huv
    · rw [hZC u (mem_union_left _ hu) v hv] at huv; exact Bool.noConfusion huv
    · rw [hCS u hu v hv] at huv; exact Bool.noConfusion huv
    · rw [hSS u hu v hv] at huv; exact Bool.noConfusion huv
  · intro b u hu
    fin_cases b
    · exact hP1 u
    · exact hL2 u (hu 3 (by decide))
    · exact hL1 u (hu 3 (by decide))
    · exact hB1 u
    · have nB : u ∉ B := hu 3 (by decide)
      have nP : u ∉ Pw := hu 0 (by decide)
      exact hC1 u (by rw [mem_union, not_or]; exact ⟨nB, nP⟩)
    · exact hS1 u (hu 5 (by decide)) (hu 4 (by decide))
  · intro u
    obtain ⟨v, hv, hx⟩ := hdeg u _ (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)
    refine ⟨v, fun a ha => hv ?_, hx⟩
    simp only [mem_union]
    fin_cases a <;> simp [P] at ha
    all_goals first
      | simp [ha]
      | simp [hL1D ha]
      | simp [hL2D ha]

/-! ## The count `W` and the reduction -/

/-- `W`: the number of configurations `(S, C, B, P_w, D)` of sizes `k, c, b, p_w, 2d` with `S`
independent and `G_ω` (the book's `W = ∑_S W_S 1[S independent]`). -/
noncomputable def W179 (k c b pw d : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ C ∈ powersetCard c (univ \ S),
    ∑ B ∈ powersetCard b (univ \ (S ∪ C)), ∑ Pw ∈ powersetCard pw (univ \ (S ∪ C ∪ B)),
      ∑ D ∈ powersetCard (2 * d) (univ \ (S ∪ C ∪ B ∪ Pw)), ind (Good179 d S C B Pw D) x

/-- A configuration counted by `W` exists when `W ≠ 0`. -/
lemma s179_exists_of_ne {k c b pw d : ℕ} {x : Fin n × Fin n → Bool}
    (h : W179 k c b pw d x ≠ 0) :
    ∃ S C B Pw D : Finset (Fin n), S.card = k ∧ C.card = c ∧ B.card = b ∧ Pw.card = pw ∧
      D.card = 2 * d ∧ Disjoint S C ∧ Disjoint S B ∧ Disjoint S Pw ∧ Disjoint S D ∧
      Disjoint C B ∧ Disjoint C Pw ∧ Disjoint C D ∧ Disjoint B Pw ∧ Disjoint B D ∧
      Disjoint Pw D ∧ Good179 d S C B Pw D x := by
  classical
  unfold W179 at h
  obtain ⟨S, hS, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨C, hC, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨B, hB, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨P, hP, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨D, hD, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hG : Good179 d S C B P D x := by
    unfold ind at h; split_ifs at h with hg
    · exact hg
    · exact absurd rfl h
  simp only [mem_powersetCard, subset_sdiff, subset_univ, true_and, disjoint_union_right]
    at hS hC hB hP hD
  exact ⟨S, C, B, P, D, hS, hC.2, hB.2, hP.2, hD.2, hC.1.symm, hB.1.1.symm, hP.1.1.1.symm,
    hD.1.1.1.1.symm, hB.1.2.symm, hP.1.1.2.symm, hD.1.1.1.2.symm, hP.1.2.symm,
    hD.1.1.2.symm, hD.1.2.symm, hG⟩

section Prob

variable {p : ℝ}

/-- **The reduction** (any `p`, any sizes with `k ≥ 1` and `E[W] > 0`):
`Pr(no ℱ_B-partition) ≤ E[W²]/E[W]² − 1 + n C(n,t) q^{n−t}`, `t = k + c + b + p_w + 2d`. -/
theorem s179_prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c b pw d : ℕ} (hk : 1 ≤ k)
    (hμ : 0 < ex p (W179 (n := n) k c b pw d)) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) frameB) ≤
      ex p (fun x => W179 (n := n) k c b pw d x ^ 2) / ex p (W179 (n := n) k c b pw d) ^ 2 -
        1 + n * n.choose (k + c + b + pw + 2 * d) * (1 - p) ^ (n - (k + c + b + pw + 2 * d)) := by
  rw [prob_eq_pr]
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) frameB)
      ≤ pr p (fun x => W179 k c b pw d x = 0 ∨ ¬ Deg (k + c + b + pw + 2 * d) x) := by
        refine pr_mono hp hp1 fun x hx => ?_
        by_contra hc
        push Not at hc
        obtain ⟨S, C, B, P, D, hS, hC, hB, hP, hD, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, hG⟩ :=
          s179_exists_of_ne hc.1
        have hcard : (S ∪ C ∪ B ∪ P ∪ D).card = k + c + b + pw + 2 * d := by
          rw [card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2
              ⟨disjoint_union_left.2 ⟨d4, d7⟩, d9⟩, d10⟩),
            card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d3, d6⟩, d8⟩),
            card_union_of_disjoint (disjoint_union_left.2 ⟨d2, d5⟩),
            card_union_of_disjoint d1, hS, hC, hB, hP, hD]
        have hSne : S.Nonempty := by
          rw [← card_pos, hS]; exact hk
        exact hx (s179_mapsOnto_of_good d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 hSne hG (hcard ▸ hc.2))
    _ ≤ pr p (fun x => W179 k c b pw d x = 0) +
          pr p (fun x => ¬ Deg (k + c + b + pw + 2 * d) x) := pr_or_le hp hp1 _ _
    _ ≤ _ := add_le_add (pr_eq_zero_le hp hp1 _ hμ) (pr_not_deg_le hp hp1 _)

/-- **Presence from the second moment**: if for some sizes `k ≥ 1`, `E[W] > 0`,
`E[W²]/E[W]² → 1` and `n C(n,t) q^{n−t} → 0`, then `ℱ_B` is present. This is Theorem 179
modulo its Steps 1–3, which are not verified. -/
theorem s179_present_of_ratio (hp0 : 0 < p) (hp1 : p < 1) (k c b pw d : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hμ : ∀ᶠ n in atTop, 0 < ex p (W179 (n := n) (k n) (c n) (b n) (pw n) (d n)))
    (hratio : Tendsto (fun n =>
      ex p (fun x => W179 (n := n) (k n) (c n) (b n) (pw n) (d n) x ^ 2) /
        ex p (W179 (n := n) (k n) (c n) (b n) (pw n) (d n)) ^ 2) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (k n + c n + b n + pw n + 2 * d n) *
      (1 - p) ^ (n - (k n + c n + b n + pw n + 2 * d n))) atTop (𝓝 0)) :
    Present p frameB := by
  unfold Present
  set r : ℕ → ℝ := fun n =>
    ex p (fun x => W179 (n := n) (k n) (c n) (b n) (pw n) (d n) x ^ 2) /
      ex p (W179 (n := n) (k n) (c n) (b n) (pw n) (d n)) ^ 2 - 1 +
    (n : ℝ) * n.choose (k n + c n + b n + pw n + 2 * d n) *
      (1 - p) ^ (n - (k n + c n + b n + pw n + 2 * d n)) with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have := (hratio.sub_const 1).add hdeg
    simpa [hr] using this
  have hle : ∀ᶠ n in atTop, 1 - r n ≤ prob p (fun E : Config n => MapsOnto (rel E) frameB) := by
    filter_upwards [hk, hμ] with n hkn hμn
    have h1 := s179_prob_not_maps_le hp0.le hp1.le hkn hμn
    have h2 := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) frameB)
    simp only [hr]; linarith
  have hlim1 : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hle
    (Eventually.of_forall fun n => prob_le_one hp0.le hp1.le _)

end Prob

/-- At `p = 1/2`, with all sizes together at most `8 log₂ n` (the book's sizes are `≤ 7(L+2)`),
the degree condition holds, so only the second moment remains. -/
theorem s179_present_half_of_ratio (k c b pw d : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (ht : ∀ᶠ n : ℕ in atTop, ((k n + c n + b n + pw n + 2 * d n : ℕ) : ℝ) ≤ 8 * s059L n)
    (hμ : ∀ᶠ n in atTop, 0 < ex (1 / 2) (W179 (n := n) (k n) (c n) (b n) (pw n) (d n)))
    (hratio : Tendsto (fun n =>
      ex (1 / 2) (fun x => W179 (n := n) (k n) (c n) (b n) (pw n) (d n) x ^ 2) /
        ex (1 / 2) (W179 (n := n) (k n) (c n) (b n) (pw n) (d n)) ^ 2) atTop (𝓝 1)) :
    Present (1 / 2) frameB :=
  s179_present_of_ratio (by norm_num) (by norm_num) k c b pw d hk hμ hratio
    (s059_deg_tendsto_half (fun n => k n + c n + b n + pw n + 2 * d n) ht)

end Modal.S179
