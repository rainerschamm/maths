import Maths.Statements.S045
import Maths.Random.S077Lam

/-!
# S77 (monograph `thm:frame-30191`): frame 30191, the reduction to the second moment

Monograph chapter 6, section "Frame 30191 and mutual pairs", Theorem S77 (superseded there by
S186), with Lemma S78 (`Maths/Random/S077Lam.lean`, `Modal.S078.s078_coinciding`).

Frame 30191 (`frame30191 = s017codeFrame 4 30191`) has, among `y₁, …, y₄` (`some 0, …, some 3`),
all arrows except `y₂ → y₁`, `y₃ → y₂`, `y₃ → y₄`, `y₄ → y₄`. With `s = y₄`, `c = y₃`, `t = y₂`,
`u = y₁` the clusters `S, C, P, D, A` of `s, c, t, u, x` satisfy
`S` independent, `Z(S) = S ∪ C`, `Z(C) = ∅`, `Z(P) = C`, `Z(D) = P`, `Z(A) = ∅`.

**Theorem 77** (book): at `p = 1/2` the probability that `𝒢_n` has a 30191-partition tends to `1`.

## What is verified here

* `s077_mapsOnto_of_good` (the book's paragraph "A good configuration gives a partition", every
  `p`): if `S` is independent, the configuration `ω = (S, C, P, Q, D)` (pairwise disjoint,
  `S ≠ ∅`) satisfies (g1)–(g6) (`Good77`), and every point has a successor outside
  `S ∪ C ∪ P ∪ D` (`Modal.S045.Deg` with `t = |S|+|C|+|P|+|D|`), then the random frame maps onto
  frame 30191 (with `A = Q ∪ O`).
* `s077_prob_not_maps_le` (every `0 ≤ p ≤ 1`, any sizes `k ≥ 1, c, p, b ≥ p, d`): with `W` the
  number of configurations of these sizes with `S` independent and `G_ω` (`W77`),
  `Pr(no 30191-partition) ≤ E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}` whenever `E[W] > 0`
  (Chebyshev, `pr_eq_zero_le`, and `Modal.S045.pr_not_deg_le`).
* `s077_present_of_ratio`: hence frame 30191 is present at any `p` for which some choice of sizes
  has `E[W] > 0`, `E[W²]/E[W]² → 1` and `n C(n,t) q^{n-t} → 0`.

## What is NOT verified

The book's Steps 1–3 (the first moment (3), the eligible seeds (4), the five ranges of the
second moment, and the same-seed range (6)) are **not** formalised, so Theorem 77 itself is
**conditional** here: `s077_present_of_ratio` assumes `E[W²]/E[W]² → 1`. Of the ingredients,
only Lemma 78 (the coinciding-arrows bound used in range 1) is verified, in full.
(Since 15 December 2026 the theorem is proved unconditionally in `Maths/Statements/S077B.lean`.)
-/

namespace Modal.S077

open Modal Modal.Random Modal.S045 Finset Filter Topology

/-- Frame 30191: among `y₁, …, y₄` all arrows except `y₂ → y₁`, `y₃ → y₂`, `y₃ → y₄`, `y₄ → y₄`.
-/
abbrev frame30191 : Option (Fin 4) → Option (Fin 4) → Prop := s017codeFrame 4 30191

lemma frame30191_none_left (b : Option (Fin 4)) : frame30191 none b := by
  cases b <;> rfl

lemma frame30191_none_right (a : Option (Fin 4)) : frame30191 a none := by
  cases a <;> rfl

/-- The absent arrows are exactly `y₂ ↛ y₁`, `y₃ ↛ y₂`, `y₃ ↛ y₄`, `y₄ ↛ y₄`. -/
lemma frame30191_some (a b : Fin 4) :
    frame30191 (some a) (some b) ↔
      ¬ ((a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 3)) := by
  fin_cases a <;> fin_cases b <;> decide

variable {n : ℕ}

/-- `S` is independent and the configuration `(S, C, P, Q, D)` satisfies (g1)–(g6) of the book
(`B = P ∪ Q`; `O` is the rest). -/
def Good77 (S C P Q D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  -- `S` independent
  (∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) ∧
  -- (g1)
  (∀ u ∈ C, ∀ v ∈ S, x (u, v) = false) ∧ (∀ u, u ∉ S → u ∉ C → ∃ v ∈ S, x (u, v) = true) ∧
  -- (g2)
  (∀ u, ∃ v ∈ C, x (u, v) = true) ∧
  -- (g3)
  (∀ u ∈ C, ∀ v ∈ P ∪ Q, x (u, v) = false) ∧
    (∀ u, u ∉ S → u ∉ C → u ∉ P → u ∉ Q → ∃ v ∈ C, x (v, u) = true) ∧
  -- (g4)
  (∀ u, u ∉ C → ∃ v ∈ P, x (u, v) = true) ∧
  -- (g5)
  (∀ u ∈ P, ∀ v ∈ D, x (u, v) = false) ∧
    (∀ u, u ∉ S → u ∉ C → u ∉ P → u ∉ D → ∃ v ∈ P, x (v, u) = true) ∧
  -- (g6)
  (∀ u, u ∉ P → ∃ v ∈ D, x (u, v) = true)

/-- The map of a configuration onto frame 30191: `S ↦ y₄`, `C ↦ y₃`, `P ↦ y₂`, `D ↦ y₁`, the
rest to `x`. -/
def toF (S C P D : Finset (Fin n)) (v : Fin n) : Option (Fin 4) :=
  if v ∈ S then some 3 else if v ∈ C then some 2 else if v ∈ P then some 1
  else if v ∈ D then some 0 else none

/-- **A good configuration gives a partition** (the book's paragraph before Step 1). -/
theorem s077_mapsOnto_of_good {S C P Q D : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hSC : Disjoint S C) (hSP : Disjoint S P) (hSD : Disjoint S D) (hCP : Disjoint C P)
    (hCD : Disjoint C D) (hPD : Disjoint P D) (hS : S.Nonempty)
    (hG : Good77 S C P Q D x) (hdeg : Deg (S ∪ C ∪ P ∪ D).card x) :
    MapsOnto (rel fun u v => x (u, v)) frame30191 := by
  obtain ⟨hSS, hCS, hS1, hC1, hCB, -, hP1, hPD', -, hD1⟩ := hG
  set f := toF S C P D with hf
  have fS : ∀ v ∈ S, f v = some 3 := fun v hv => by simp [hf, toF, hv]
  have fC : ∀ v ∈ C, f v = some 2 := fun v hv => by
    have : v ∉ S := Finset.disjoint_right.1 hSC hv
    simp [hf, toF, hv, this]
  have fP : ∀ v ∈ P, f v = some 1 := fun v hv => by
    have h1 : v ∉ S := Finset.disjoint_right.1 hSP hv
    have h2 : v ∉ C := Finset.disjoint_right.1 hCP hv
    simp [hf, toF, hv, h1, h2]
  have fD : ∀ v ∈ D, f v = some 0 := fun v hv => by
    have h1 : v ∉ S := Finset.disjoint_right.1 hSD hv
    have h2 : v ∉ C := Finset.disjoint_right.1 hCD hv
    have h3 : v ∉ P := Finset.disjoint_right.1 hPD hv
    simp [hf, toF, hv, h1, h2, h3]
  have fA : ∀ v, v ∉ S ∪ C ∪ P ∪ D → f v = none := fun v hv => by
    simp only [mem_union, not_or] at hv
    simp [hf, toF, hv.1.1.1, hv.1.1.2, hv.1.2, hv.2]
  -- the converse readings
  have f3 : ∀ v, f v = some 3 → v ∈ S := fun v h => by
    by_contra hv; simp [hf, toF, hv] at h; split_ifs at h <;> simp at h
  have f2 : ∀ v, f v = some 2 → v ∈ C := fun v h => by
    by_contra hv; simp only [hf, toF] at h; split_ifs at h <;> simp_all
  have f1 : ∀ v, f v = some 1 → v ∈ P := fun v h => by
    by_contra hv; simp only [hf, toF] at h; split_ifs at h <;> simp_all
  have hdeg' : ∀ u, ∃ v ∉ S ∪ C ∪ P ∪ D, x (u, v) = true := fun u =>
    hdeg u _ (mem_powersetCard.2 ⟨subset_univ _, rfl⟩)
  obtain ⟨s0, hs0⟩ := hS
  refine ⟨f, fun t => ?_, ⟨fun u v huv => ?_, fun u t ht => ?_⟩⟩
  · -- surjective
    rcases t with _ | t
    · obtain ⟨v, hv, _⟩ := hdeg' s0
      exact ⟨v, fA v hv⟩
    · fin_cases t
      · -- `D` is non-empty: a point of `S` is not in `P`
        obtain ⟨v, hv, _⟩ := hD1 s0 (Finset.disjoint_left.1 hSP hs0)
        exact ⟨v, fD v hv⟩
      · obtain ⟨v, hv, _⟩ := hP1 s0 (Finset.disjoint_left.1 hSC hs0)
        exact ⟨v, fP v hv⟩
      · obtain ⟨v, hv, _⟩ := hC1 s0
        exact ⟨v, fC v hv⟩
      · exact ⟨s0, fS s0 hs0⟩
  · -- forth: the four absent arrows of the frame are absent in `𝒢`
    simp only [rel] at huv
    rcases hfu : f u with _ | a
    · exact frame30191_none_left _
    rcases hfv : f v with _ | b
    · exact frame30191_none_right _
    rw [frame30191_some]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · -- `P ↛ D`
      have hu := f1 u hfu
      have hv : v ∈ D := by
        by_contra hv; simp only [hf, toF] at hfv; split_ifs at hfv <;> simp_all
      rw [hPD' u hu v hv] at huv; exact Bool.noConfusion huv
    · -- `C ↛ P`
      rw [hCB u (f2 u hfu) v (mem_union_left _ (f1 v hfv))] at huv; exact Bool.noConfusion huv
    · -- `C ↛ S`
      rw [hCS u (f2 u hfu) v (f3 v hfv)] at huv; exact Bool.noConfusion huv
    · -- `S ↛ S`
      rw [hSS u (f3 u hfu) v (f3 v hfv)] at huv; exact Bool.noConfusion huv
  · -- back
    rcases t with _ | t
    · obtain ⟨v, hv, hx⟩ := hdeg' u
      exact ⟨v, hx, fA v hv⟩
    fin_cases t
    · have huP : u ∉ P := fun h => by rw [fP u h, frame30191_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := hD1 u huP; exact ⟨v, hx, fD v hv⟩
    · have huC : u ∉ C := fun h => by rw [fC u h, frame30191_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := hP1 u huC; exact ⟨v, hx, fP v hv⟩
    · obtain ⟨v, hv, hx⟩ := hC1 u; exact ⟨v, hx, fC v hv⟩
    · have huS : u ∉ S := fun h => by rw [fS u h, frame30191_some] at ht; exact ht (by decide)
      have huC : u ∉ C := fun h => by rw [fC u h, frame30191_some] at ht; exact ht (by decide)
      obtain ⟨v, hv, hx⟩ := hS1 u huS huC; exact ⟨v, hx, fS v hv⟩

/-! ## The count `W` and the reduction -/

/-- `W`: the number of configurations `(S, C, P, Q, D)` of sizes `k, c, m, b - m, d` (the book's
`|P| = p`, written `m` here) with `S` independent and `G_ω`. -/
noncomputable def W77 (k c m b d : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ C ∈ powersetCard c (univ \ S),
    ∑ P ∈ powersetCard m (univ \ (S ∪ C)), ∑ Q ∈ powersetCard (b - m) (univ \ (S ∪ C ∪ P)),
      ∑ D ∈ powersetCard d (univ \ (S ∪ C ∪ P ∪ Q)), ind (Good77 S C P Q D) x

/-- A configuration counted by `W` exists when `W ≠ 0`. -/
lemma s077_exists_of_ne {k c m b d : ℕ} {x : Fin n × Fin n → Bool} (h : W77 k c m b d x ≠ 0) :
    ∃ S C P Q D : Finset (Fin n), S.card = k ∧ C.card = c ∧ P.card = m ∧ D.card = d ∧
      Disjoint S C ∧ Disjoint S P ∧ Disjoint S D ∧ Disjoint C P ∧ Disjoint C D ∧
      Disjoint P D ∧ Good77 S C P Q D x := by
  classical
  unfold W77 at h
  obtain ⟨S, hS, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨C, hC, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨P, hP, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨Q, hQ, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨D, hD, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hG : Good77 S C P Q D x := by
    unfold ind at h; split_ifs at h with hg
    · exact hg
    · exact absurd rfl h
  simp only [mem_powersetCard, subset_sdiff, subset_univ, true_and] at hS hC hP hQ hD
  refine ⟨S, C, P, Q, D, hS, hC.2, hP.2, hD.2, hC.1.symm, ?_, ?_, ?_, ?_, ?_, hG⟩
  · exact (disjoint_union_right.1 hP.1).1.symm
  · exact (disjoint_union_right.1 (disjoint_union_right.1 (disjoint_union_right.1 hD.1).1).1).1.symm
  · exact (disjoint_union_right.1 hP.1).2.symm
  · exact (disjoint_union_right.1 (disjoint_union_right.1 (disjoint_union_right.1 hD.1).1).1).2.symm
  · exact (disjoint_union_right.1 (disjoint_union_right.1 hD.1).1).2.symm

section Prob

variable {p : ℝ}

/-- **The reduction** (any `p`, any sizes with `k ≥ 1` and `E[W] > 0`):
`Pr(no 30191-partition) ≤ E[W²]/E[W]² - 1 + n C(n,t) q^{n-t}`, `t = k + c + m + d`. -/
theorem s077_prob_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c m b d : ℕ} (hk : 1 ≤ k)
    (hμ : 0 < ex p (W77 (n := n) k c m b d)) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) frame30191) ≤
      ex p (fun x => W77 (n := n) k c m b d x ^ 2) / ex p (W77 (n := n) k c m b d) ^ 2 - 1 +
        n * n.choose (k + c + m + d) * (1 - p) ^ (n - (k + c + m + d)) := by
  rw [prob_eq_pr]
  calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) frame30191)
      ≤ pr p (fun x => W77 k c m b d x = 0 ∨ ¬ Deg (k + c + m + d) x) := by
        refine pr_mono hp hp1 fun x hx => ?_
        by_contra hc
        push Not at hc
        obtain ⟨S, C, P, Q, D, hS, hC, hP, hD, d1, d2, d3, d4, d5, d6, hG⟩ :=
          s077_exists_of_ne hc.1
        have hcard : (S ∪ C ∪ P ∪ D).card = k + c + m + d := by
          rw [card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d3, d5⟩, d6⟩),
            card_union_of_disjoint (disjoint_union_left.2 ⟨d2, d4⟩),
            card_union_of_disjoint d1, hS, hC, hP, hD]
        have hSne : S.Nonempty := by
          rw [← card_pos, hS]; exact hk
        exact hx (s077_mapsOnto_of_good d1 d2 d3 d4 d5 d6 hSne hG (hcard ▸ hc.2))
    _ ≤ pr p (fun x => W77 k c m b d x = 0) + pr p (fun x => ¬ Deg (k + c + m + d) x) :=
        pr_or_le hp hp1 _ _
    _ ≤ _ := add_le_add (pr_eq_zero_le hp hp1 _ hμ) (pr_not_deg_le hp hp1 _)

/-- **Presence from the second moment**: if for some sizes `E[W] > 0`, `k ≥ 1`,
`E[W²]/E[W]² → 1` and `n C(n,t) q^{n-t} → 0`, then frame 30191 is present. This is Theorem 77
modulo its Steps 1–3, which are not verified. -/
theorem s077_present_of_ratio (hp0 : 0 < p) (hp1 : p < 1) (k c m b d : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    (hμ : ∀ᶠ n in atTop, 0 < ex p (W77 (n := n) (k n) (c n) (m n) (b n) (d n)))
    (hratio : Tendsto (fun n => ex p (fun x => W77 (n := n) (k n) (c n) (m n) (b n) (d n) x ^ 2) /
      ex p (W77 (n := n) (k n) (c n) (m n) (b n) (d n)) ^ 2) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (k n + c n + m n + d n) *
      (1 - p) ^ (n - (k n + c n + m n + d n))) atTop (𝓝 0)) :
    Present p frame30191 := by
  unfold Present
  set r : ℕ → ℝ := fun n =>
    ex p (fun x => W77 (n := n) (k n) (c n) (m n) (b n) (d n) x ^ 2) /
      ex p (W77 (n := n) (k n) (c n) (m n) (b n) (d n)) ^ 2 - 1 +
    (n : ℝ) * n.choose (k n + c n + m n + d n) * (1 - p) ^ (n - (k n + c n + m n + d n))
    with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have := (hratio.sub_const 1).add hdeg
    simpa [hr] using this
  have hle : ∀ᶠ n in atTop, 1 - r n ≤ prob p (fun E : Config n => MapsOnto (rel E) frame30191) := by
    filter_upwards [hk, hμ] with n hkn hμn
    have h1 := s077_prob_not_maps_le hp0.le hp1.le hkn hμn
    have h2 := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) frame30191)
    simp only [hr]; linarith
  have hlim1 : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 tendsto_const_nhds hle
    (Eventually.of_forall fun n => prob_le_one hp0.le hp1.le _)

end Prob

end Modal.S077
