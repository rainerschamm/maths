import Maths.Statements.S039
import Maths.Statements.S056
import Maths.Random.S057BFirst
import Maths.Random.S057BSecond

/-!
# S57 = Theorem 7.6 of the monograph (in-seeds without the condition `q > 1/e`):
# the range of `p`, part (b), and part (a) along a subsequence, in window form

Source: `thesis/statements/057-in-seeds-every-p.md`; the monograph, chapter 7, label `st:57`.
The presence part under `q > 1/e` or `Φ₁(1/(eq)) > 0` is `S057_present`
(`Maths/Statements/S039.lean`). Notation: `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`), the
lattice `Λ_n = {n q^k / L : k}`, `Φ₁(γ) = 2 + 2 log γ - γ` (`s200Φ`), `γ₊` (`s056γ`, the larger
root of `Φ₁`), `π_n` (`s071pi p RF n`) the probability that the random frame of size `n` has an
`ℱ`-partition. `ℱ` satisfies (A1)–(A4) of Theorem 39, and its seed point without a loop is
`s_{i₀}` with `i₀ ∈ I` (`S057BHyp`; the book's `s_1` with `1 ∈ I`).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `S057B_present`, `S057B_chi_notMem_MLas`: `ℱ` is present for `q > 1/(e γ₊)`, and
  `χ_ℱ ∉ ML^as` there (`S057_present` and the identification `s056_ident`).
* `S057B_b_window` (Theorem 57(b), for the sizes of the oscillation): for `α < 1/e` and
  `β > γ₊`, `π_n → 0` along the sizes `n` whose lattice has no point in `(α, β)`, in the form
  `∃ m, β L ≤ n q^m ∧ n q^{m+1} ≤ α L`. Explicit at each such `n`: `S057B_b_bound_at`, with the
  bound `s056F` of Theorem 55(b). The reduction is `s057b_weak_of_mapsOnto`.
* `S057B_a_window` (Theorem 57(a) along a subsequence): for `1 ≤ Γ < γ₊`, `π_n → 1` along the
  sizes `n` whose lattice has a point in `[3/4, Γ]`, for every `0 < p < 1`.
* `S057B_limsup`, `S057B_limsup_eq`, `S057B_not_absent`: for every `0 < p < 1`,
  `lim sup π_n = 1`, so `ℱ` is never absent.
* `S057B_liminf`, `S057B_liminf_eq`, `S057B_not_present`: for `q < 1/(e γ₊)`,
  `lim inf π_n = 0`.
* `S057B_oscillating`: for `q < 1/(e γ₊)`, `ℱ` is not present, not absent, and `π_n` has no
  limit (`s071Oscillating`). `S057B`: the conclusion of the theorem as one statement.
* `S057B_30651_30655_hyp`, `S057B_30651_30655`, `S057B_30651_30655_not`: the five-point frames
  `30651` and `30655`, with no hypotheses but `0 < p < 1`.

## How the proof differs from the book's

* Part (b) is proved only in the window form (a gap of the lattice around `[1/e, γ₊]` with
  fixed margins), not with the function `ψ`, exactly as Theorem 55(b) in
  `Maths/Statements/S056.lean`. The reduction is the book's: for an `ℱ`-partition, `S` = the
  cluster of `s_{i₀}` is non-empty and independent, and the cluster of a bulk point `b` that
  misses `c_{i₀}` gives a point outside `S ∪ C` (`C = Z(S) \ S`) with no arrow into `C`. This
  is the event whose first moment `Maths/Random/S057BFirst.lean` bounds (the proofs of
  `s056_first_moment` and `s056_bound_at`, which are stated for the event "a `221`-partition
  exists" but use only this weaker event). Of the book's conditions "`Z(C)` is disjoint from
  `S ∪ C`, non-empty, and every point sends an arrow into it" only the non-emptiness outside
  `S ∪ C` is used; that every point sends an arrow into `Z(C)` and the central cluster play no
  role.
* Part (b) uses fewer hypotheses than the book's: a central point, (A2), the seed point
  `s_{i₀}` without a loop, and `i₀ ∈ I`. (A1) (`c_{i₀} ↛ s_{i₀}`), (A3), (A4) are not needed.
* Part (a) is proved along the sizes with a lattice point in `[3/4, Γ]`, `Γ < γ₊` (the case
  `c = ⌊L - K log_{1/q} L⌋` of the choice of the class size), not for all of `(1/e, γ₊)` and
  not with `ψ(n_i) ≥ δ`. As in `S057_present`, the class of `s_{i₀}` has
  `⌊L - K log_{1/q} L⌋` points, `K = 2 + 5a/(2q)`, and the classes of the other seeds with
  index in `I` about `2 log_{1/q} L` points (the book: `L - 3a√L` and about `√L`); the other
  seeds are placed after `S` and its class, not fixed in advance
  (`Maths/Random/S057BSecond.lean`, the proofs of `S039T57Asym.lean` and `S056Second.lean` at
  one size).
* The subsequences are those of `s056_sizes` (a direct construction, not equidistribution).

## Not verified

* Theorem 57(a) and (b) in the book's form with `ψ(n_i) ≥ δ`, `ψ(n_i) ≤ -δ` along an arbitrary
  sequence of sizes; part (a) along a subsequence for lattice points in `(1/e, 3/4)`.
* The case `q = 1/(e γ₊)` (the book says nothing about it either).
-/

namespace Modal.S008

open Modal Modal.Random Finset Filter Topology

set_option linter.unusedSectionVars false

variable {p : ℝ} {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} [DecidableRel RF]

/-! ## The probability of an `ℱ`-partition -/

omit [Fintype F] [DecidableEq F] in
lemma s057b_pi_eq (p : ℝ) (RF : F → F → Prop) (n : ℕ) : s071pi p RF n =
    pr p (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := by
  unfold s071pi
  rw [prob_eq_pr]
  rfl

omit [Fintype F] [DecidableEq F] in
lemma s057b_pi_eq' (p : ℝ) (RF : F → F → Prop) (n : ℕ) : s071pi p RF n =
    1 - pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF) := by
  rw [s057b_pi_eq]
  have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
  linarith

omit [Fintype F] [DecidableEq F] in
lemma s057b_pi_nonneg (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop) (n : ℕ) :
    0 ≤ s071pi p RF n := by
  rw [s057b_pi_eq]; exact pr_nonneg hp0.le hp1.le _

omit [Fintype F] [DecidableEq F] in
lemma s057b_pi_le_one (hp0 : 0 < p) (hp1 : p < 1) (RF : F → F → Prop) (n : ℕ) :
    s071pi p RF n ≤ 1 := by
  rw [s057b_pi_eq']
  have := pr_nonneg hp0.le hp1.le (fun x : Fin n × Fin n → Bool =>
    ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
  linarith

/-! ## Presence for `q > 1/(e γ₊)` -/

/-- **Theorem 57, presence under the book's condition**: under (A1)–(A4) of Theorem 39, `ℱ` is
present for `q = 1 - p > 1/(e γ₊)`. -/
theorem S057B_present (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (hq : 1 / (Real.exp 1 * s056γ) < 1 - p) : Present p RF := by
  refine S057_present hp0 hp1 hx D ha hxD H1 H2 H3 H4 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · push Not at h
    exact Or.inr ((s056_ident (by linarith) h).2 hq)

omit [DecidableEq F] [DecidableRel RF] in
/-- A present frame with a central point has `χ_ℱ ∉ ML^as`. -/
theorem s057b_chi_notMem_of_present (hp0 : 0 < p) (hp1 : p < 1) {x : F} (hx : IsCentral RF x)
    (h : Present p RF) : Modal.chi RF ∉ MLas p F := by
  intro hmem
  have hv := Modal.validOn_of_present hp0.le hp1.le h hmem
  have hself : MapsOnto RF RF :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  have : Nonempty F := ⟨x⟩
  exact (Modal.lemma_2_2 RF hx.twoStepComplete RF).2 hself hv

/-- `χ_ℱ ∉ ML^as` for `q > 1/(e γ₊)`. -/
theorem S057B_chi_notMem_MLas (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F}
    (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    (hq : 1 / (Real.exp 1 * s056γ) < 1 - p) : Modal.chi RF ∉ MLas p F :=
  s057b_chi_notMem_of_present hp0 hp1 hx (S057B_present hp0 hp1 hx D ha hxD H1 H2 H3 H4 hq)

/-! ## Part (b): the reduction to the suitable sets -/

omit [Fintype F] [DecidableEq F] [DecidableRel RF] in
/-- **The reduction of Theorem 57(b)**, for any frame with points `s`, `c`, `b` such that `s`
has no loop, only `s` and `c` can miss `s`, and `b` sees `s` and misses `c`: an `ℱ`-partition
of the frame `x` gives a suitable set (the cluster of `s`). -/
lemma s057b_weak_of_mapsOnto {n : ℕ} {x : Fin n × Fin n → Bool} {s c b : F} (hs : ¬ RF s s)
    (hZ : ∀ t, ¬ RF t s → t = s ∨ t = c) (hbs : RF b s) (hbc : ¬ RF b c)
    (h : MapsOnto (fun u v : Fin n => x (u, v) = true) RF) : ∃ S, s057bWeak x S := by
  classical
  obtain ⟨f, hsurj, hf⟩ := h
  obtain ⟨u, hu⟩ := hsurj b
  obtain ⟨w, hw⟩ := hsurj s
  set S : Finset (Fin n) := univ.filter fun v => f v = s with hS
  have hmem : ∀ v, v ∈ S ↔ f v = s := fun v => by simp [hS]
  have hcls : ∀ v ∈ s055cls x S, f v = c := by
    intro v hv
    obtain ⟨hvZ, hvS⟩ := s055_mem_cls.1 hv
    have hne : f v ≠ s := fun h => hvS ((hmem v).2 h)
    have hmiss : ¬ RF (f v) s := by
      intro hR
      obtain ⟨v', hx, hv'⟩ := hf.back v s hR
      have := s055_mem_Z.1 hvZ v' ((hmem v').2 hv')
      rw [this] at hx
      exact Bool.false_ne_true hx
    exact (hZ _ hmiss).resolve_left hne
  refine ⟨S, ⟨w, (hmem w).2 hw⟩, ?_, u, ?_, ?_⟩
  · intro v hv v' hv'
    by_contra hx
    have := hf.forth v v' (by simpa using hx)
    rw [(hmem v).1 hv, (hmem v').1 hv'] at this
    exact hs this
  · rw [mem_compl, mem_union]
    rintro (h | h)
    · rw [hmem, hu] at h
      rw [h] at hbs
      exact hs hbs
    · obtain ⟨hvZ, -⟩ := s055_mem_cls.1 h
      obtain ⟨v', hx, hv'⟩ := hf.back u s (by rw [hu]; exact hbs)
      have := s055_mem_Z.1 hvZ v' ((hmem v').2 hv')
      rw [this] at hx
      exact Bool.false_ne_true hx
  · rintro ⟨v, hv, hx⟩
    have := hf.forth u v hx
    rw [hu, hcls v hv] at this
    exact hbc this

/-- The points `s = s_{i₀}`, `c = c_{i₀}` and a bulk point `b` that misses `c`, from (A2), a
seed point without a loop and `i₀ ∈ I`. -/
lemma s057b_points {a : ℕ} {x : F} (hx : IsCentral RF x) (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF) :
    (∀ t, ¬ RF t (D.seed i₀) → t = D.seed i₀ ∨ t = D.cls i₀) ∧
      ∃ b, RF b (D.seed i₀) ∧ ¬ RF b (D.cls i₀) := by
  have hsx : D.seed i₀ ≠ x := fun h => h0 (by rw [h]; exact hx.1)
  have hZ : ∀ t, ¬ RF t (D.seed i₀) → t = D.seed i₀ ∨ t = D.cls i₀ := by
    intro t ht
    have htx : t ≠ x := fun h => ht (by rw [h]; exact (hx.2 _).1)
    rcases H2 t _ htx hsx ht with ⟨i, hu, hv⟩ | ⟨i, hu, hv⟩ | ⟨_, j, hv⟩
    · right; rw [hu, D.seed_inj hv]
    · left; rw [hu, hv]
    · exact absurd hv (D.seed_ne_cls i₀ j)
  refine ⟨hZ, ?_⟩
  obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.1 hI).2
  refine ⟨b, ?_, hbc⟩
  by_contra hbs
  rcases hZ b hbs with h | h
  · exact hb.1 i₀ h
  · exact hb.2 i₀ h

/-- **Theorem 57(b) at one size**: at a size `n` where the lattice has the gap
`n q^{m+1} ≤ a L < b L ≤ n q^m` (`a e < 1`, `b ≥ 5`), the probability of an `ℱ`-partition is at
most the bound `s056F a b L` of Theorem 55(b). Hypotheses: a central point, (A2), and a seed
point `s_{i₀}` without a loop with `i₀ ∈ I`. -/
theorem S057B_b_bound_at (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    {α β : ℝ} (hα0 : 0 < α) (hα : α * Real.exp 1 < 1) (hβ : 5 ≤ β) {n m : ℕ} (hn : 1 ≤ n)
    (hg1 : β * coverL p n ≤ (n : ℝ) * (1 - p) ^ m)
    (hg2 : (n : ℝ) * (1 - p) ^ (m + 1) ≤ α * coverL p n)
    (hL : 2 / s056ρ α ≤ coverL p n)
    (hlog : Real.log (coverL p n) ≤ (1 - s056ρ α) * coverL p n) :
    s071pi p RF n ≤ s056F α β (coverL p n) := by
  obtain ⟨hZ, b, hbs, hbc⟩ := s057b_points hx D H2 h0 hI
  rw [s057b_pi_eq]
  exact (pr_mono hp0.le hp1.le fun y hy => s057b_weak_of_mapsOnto h0 hZ hbs hbc hy).trans
    (s057b_weak_bound_at hp0 hp1 hα0 hα hβ hn hg1 hg2 hL hlog)

/-- **Theorem 57(b)** in the window form: if `α < 1/e` and `β > γ₊`, the probability of an
`ℱ`-partition tends to `0` along the sizes `n` at which the lattice `{n q^k / L}` has no point
strictly between `α` and `β` (`n q^{m+1} ≤ α L`, `β L ≤ n q^m` for some `m`). -/
theorem S057B_b_window (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    {α β : ℝ} (hα0 : 0 < α) (hα : α * Real.exp 1 < 1) (hβ : s056γ < β) :
    Tendsto (s071pi p RF)
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, β * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ α * coverL p n}) (𝓝 0) := by
  obtain ⟨hρ0, hρ1, -, -, -⟩ := s056_ρθ hα0 hα
  have hb5 : 5 ≤ β := by have := s056γ_gt; norm_num at this; linarith
  have hΦb : s200Φ β < 0 := (s056_Φ_neg_iff (by linarith)).2 hβ
  have hL := tendsto_coverL hp0 hp1
  have hlim : Tendsto (fun n : ℕ => s056F α β (coverL p n))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, β * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ α * coverL p n}) (𝓝 0) :=
    ((s056_F_tendsto hα0 hα hΦb).comp hL).mono_left inf_le_left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => s057b_pi_nonneg hp0 hp1 RF n) ?_
  rw [eventually_inf_principal]
  filter_upwards [hL.eventually_ge_atTop (2 / s056ρ α),
    hL.eventually (s056_log_le_eventually (c := 1 - s056ρ α) (by linarith)),
    eventually_ge_atTop 1] with n h1 h2 hn hmem
  obtain ⟨m, hg1, hg2⟩ := hmem
  exact S057B_b_bound_at hp0 hp1 hx D H2 h0 hI hα0 hα hb5 hn hg1 hg2 h1 h2

/-- For `q < 1/(e γ₊)` there are `α < 1/e` and `β > γ₊` such that the lattice has the gap
`n q^{m+1} ≤ α L < β L ≤ n q^m` at infinitely many sizes `n` (from the proof of
`S056_liminf`). -/
lemma s057b_gap_frequently (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) :
    ∃ α β : ℝ, 0 < α ∧ α * Real.exp 1 < 1 ∧ s056γ < β ∧
      ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ m : ℕ, β * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ α * coverL p n} := by
  have he := Real.exp_pos 1
  have hγ0 : 0 < s056γ := by linarith [s056γ_two]
  have hq0 : 0 < 1 - p := by linarith
  have hγq : s056γ * (1 - p) < 1 / Real.exp 1 := by
    rw [lt_div_iff₀ (by positivity)] at hq
    rw [lt_div_iff₀ he]
    nlinarith
  set a := (s056γ * (1 - p) + 1 / Real.exp 1) / 2 with ha
  set b := (s056γ + a / (1 - p)) / 2 with hb
  have ha1 : s056γ * (1 - p) < a := by rw [ha]; linarith
  have ha2 : a < 1 / Real.exp 1 := by rw [ha]; linarith
  have ha0 : 0 < a := lt_trans (by positivity) ha1
  have hae : a * Real.exp 1 < 1 := by rwa [lt_div_iff₀ he] at ha2
  have haq : s056γ < a / (1 - p) := by rwa [lt_div_iff₀ hq0]
  have hb1 : s056γ < b := by rw [hb]; linarith
  have hb2 : b < a / (1 - p) := by rw [hb]; linarith
  refine ⟨a, b, ha0, hae, hb1, ?_⟩
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (lt_trans hγ0 hb1) hb2 N
  refine ⟨n, hn, k, h1, ?_⟩
  have := mul_le_mul_of_nonneg_right h2 hq0.le
  have e : a / (1 - p) * coverL p n * (1 - p) = a * coverL p n := by field_simp
  rw [e] at this
  rw [pow_succ, ← mul_assoc]
  exact this

/-- **`lim inf π_n(ℱ) = 0` for `q < 1/(e γ₊)`**: the probability of an `ℱ`-partition is below
`ε` at infinitely many sizes. -/
theorem S057B_liminf (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, s071pi p RF n < ε := by
  obtain ⟨α, β, hα0, hα, hβ, hfr⟩ := s057b_gap_frequently hp0 hp1 hq
  have hev := (S057B_b_window hp0 hp1 hx D H2 h0 hI hα0 hα hβ).eventually (gt_mem_nhds hε)
  rw [eventually_inf_principal] at hev
  exact hfr.mp hev

/-- `lim inf π_n(ℱ) = 0` for `q < 1/(e γ₊)`. -/
theorem S057B_liminf_eq (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) :
    Filter.liminf (s071pi p RF) atTop = 0 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (s071pi p RF) :=
    isBoundedUnder_of ⟨0, fun n => s057b_pi_nonneg hp0 hp1 RF n⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (s071pi p RF) :=
    (isBoundedUnder_of ⟨1, fun n => s057b_pi_le_one hp0 hp1 RF n⟩ :
      IsBoundedUnder (· ≤ ·) atTop (s071pi p RF)).isCoboundedUnder_flip
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := S057B_liminf hp0 hp1 hx D H2 h0 hI hq hε
    have := Filter.liminf_le_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcobdd
      (Eventually.of_forall fun n => s057b_pi_nonneg hp0 hp1 RF n)

/-- For `q < 1/(e γ₊)` the frame is not present. -/
theorem S057B_not_present (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a)
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) : ¬ Present p RF := by
  intro h
  have hlo := S057B_liminf hp0 hp1 hx D H2 h0 hI hq (ε := 1 / 2) (by norm_num)
  have h1 : ∀ᶠ n in atTop, 1 / 2 < s071pi p RF n := h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := (hlo.and_eventually h1).exists
  linarith

/-! ## Part (a) along the sizes of a window -/

lemma s057b_H_tendsto (hp0 : 0 < p) (hp1 : p < 1) (K : ℝ) {gE g : ℝ → ℝ}
    (hgE : Tendsto gE atTop atTop) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => s200G K (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n) (Real.exp (gE (coverL p n))) /
        (1 - g (coverL p n)) ^ 2 - 1) atTop (𝓝 0) := by
  have hL := tendsto_coverL hp0 hp1
  have h2 := s200_tendsto_L_div_sqrt hp0 hp1 2
  have h3 := s200_tendsto_L_div_sqrt hp0 hp1 3
  have hEW : Tendsto (fun n : ℕ => Real.exp (gE (coverL p n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hgE.comp hL)
  have hG : Tendsto (fun n : ℕ => s200G K (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n) (Real.exp (gE (coverL p n)))) atTop (𝓝 1) := by
    unfold s200G
    have a1 : Tendsto (fun n : ℕ => Real.exp ((12 * K ^ 2 + 4 * K) *
        (coverL p n ^ 2 / Real.sqrt n))) atTop (𝓝 1) := by
      have := ((h2.const_mul (12 * K ^ 2 + 4 * K)).rexp)
      simpa using this
    have a2 : Tendsto (fun n : ℕ => 1 - 2 * (coverL p n ^ 2 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h2.const_mul 2).const_sub 1
      simpa using this
    have a3 : Tendsto (fun n : ℕ => Real.exp (2 * K ^ 2 * (coverL p n ^ 2 / Real.sqrt n)))
        atTop (𝓝 1) := by
      have := ((h2.const_mul (2 * K ^ 2)).rexp)
      simpa using this
    have a4' : Tendsto (fun n : ℕ => 1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h3.const_mul (K ^ 2 * Real.exp (2 * K))).const_sub 1
      simpa using this
    have a4 : Tendsto (fun n : ℕ => (1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) * Real.exp (gE (coverL p n))) atTop atTop :=
      a4'.pos_mul_atTop one_pos hEW
    have := (a1.div a2 one_ne_zero).add (a3.div_atTop a4)
    simpa using this
  have hF : Tendsto (fun n : ℕ => (1 - g (coverL p n)) ^ 2) atTop (𝓝 1) := by
    have := (((hg.comp hL).const_sub 1).pow 2)
    simpa using this
  have := (hG.div hF one_ne_zero).sub_const 1
  simpa using this

/-- **Theorem 57(a) along a subsequence**: under (A1)–(A4) of Theorem 39 with a seed point
`s_{i₀}` without a loop and `i₀ ∈ I`, for `1 ≤ Γ < γ₊` the probability of an `ℱ`-partition
tends to `1` along the sizes `n` at which the lattice `{n q^k / L}` has a point in `[3/4, Γ]`.
For every `0 < p < 1`. -/
theorem S057B_a_window (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j)
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J)
    {i₀ : Fin a} (h0 : ¬ RF (D.seed i₀) (D.seed i₀)) (hI : i₀ ∈ D.Iset RF)
    {Γ : ℝ} (hΓ1 : 1 ≤ Γ) (hΓ : Γ < s056γ) :
    Tendsto (s071pi p RF)
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}) (𝓝 1) := by
  have : Nonempty F := ⟨x⟩
  have hH := inSeedHyp_of_book hx D hxD H1 H2 H4
  have hΦ : 0 < s200Φ Γ := (s056_Φ_pos_iff hΓ1).2 hΓ
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hL := tendsto_coverL hp0 hp1
  have hδ0 : 0 < min (1 / 2) (s200Φ Γ) := lt_min (by norm_num) hΦ
  have hK0 : 0 < s057K p a := by
    unfold s057K
    have : 0 ≤ 5 * (a : ℝ) / (2 * (1 - p)) := by positivity
    linarith
  have hgt := s057b_tendsto_g hp0 hp1 (s057bΓ p Γ) a D.nb
  have hH' := s057b_H_tendsto hp0 hp1 (Γ + 2)
    (s057b_gE_tendsto p Γ (s057K p a) hδ0) hgt
  have h2 := s200_tendsto_L_div_sqrt hp0 hp1 2
  have h3 := s200_tendsto_L_div_sqrt hp0 hp1 3
  -- the side conditions hold for all large `n`
  have hKℓ : ∀ᶠ n : ℕ in atTop, s057K p a * s057ℓ p n + 2 ≤ coverL p n / 4 := by
    filter_upwards [hL.eventually (s056_log_le_eventually (c := s055β p / (8 * s057K p a))
      (by positivity)), hL.eventually_ge_atTop 16] with n h h16
    have : s057K p a * s057ℓ p n ≤ coverL p n / 8 := by
      unfold s057ℓ
      rw [← mul_div_assoc, div_le_iff₀ hβ]
      have h' := mul_le_mul_of_nonneg_left h hK0.le
      have e : s057K p a * (s055β p / (8 * s057K p a) * coverL p n) =
          coverL p n / 8 * s055β p := by field_simp
      rw [e] at h'
      exact h'
    linarith
  have hsq : ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 ≤ n := by
    filter_upwards [h2.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left]
      · nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
      · positivity
    rw [div_le_one (Real.sqrt_pos.2 hn0)] at h
    linarith
  have ht1 : ∀ᶠ n : ℕ in atTop, 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2 := by
    filter_upwards [h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n h
    linarith
  have ht2 : ∀ᶠ n : ℕ in atTop,
      (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2 := by
    have hpos : 0 < (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) := by positivity
    have hc : 0 < 1 / (2 * ((Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)))) := by positivity
    filter_upwards [h3.eventually (ge_mem_nhds hc)] with n h
    calc (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n)
        ≤ (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) *
          (1 / (2 * ((Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2))))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 1 / 2 := by field_simp
  have hg1 : ∀ᶠ n : ℕ in atTop, s057bg p (s057bΓ p Γ) a D.nb (coverL p n) < 1 :=
    hL.eventually (hgt.eventually (gt_mem_nhds one_pos))
  have hbig := eventually_coverL_le hp0 hp1 (4 * (1 + (Γ + 2))) 0 1 one_pos
  -- squeeze
  have hlim : Tendsto (fun n : ℕ => 1 - (s200G (Γ + 2) (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n)
      (Real.exp (s057bgE p Γ (s057K p a) (min (1 / 2) (s200Φ Γ)) (coverL p n))) /
        (1 - s057bg p (s057bΓ p Γ) a D.nb (coverL p n)) ^ 2 - 1))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}) (𝓝 1) := by
    have := (hH'.const_sub 1).mono_left (inf_le_left (b := 𝓟 {n : ℕ | ∃ k : ℕ,
      3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun n => s057b_pi_le_one hp0 hp1 RF n)
  rw [eventually_inf_principal]
  filter_upwards [hL.eventually_ge_atTop 300, s057_ℓ_ev hp0 hp1 1, hKℓ, s057_RFs_ev hp0 hp1,
    s039_RF_ev hp0 hp1 (γ := 2) (by norm_num),
    eventually_coverL_le hp0 hp1 ((a : ℝ) * a + 1 + s057bΓ p Γ) a 1 one_pos,
    eventually_coverL_le hp0 hp1 (a : ℝ) 0 (1 / 6) (by norm_num),
    eventually_coverL_le hp0 hp1 ((a : ℝ) + 5 * a * s057bΓ p Γ / 4) 2
      (1 / (2 * ((D.nb : ℝ) + 1))) (by positivity),
    hbig, hsq, ht1, ht2, hg1, eventually_ge_atTop 1]
    with n hL300 hℓ hKl Fs F2 e1 e2 e3 hb hs h1 h2' hg hn hmem
  obtain ⟨k, hU1, hU2⟩ := hmem
  rw [s057b_pi_eq']
  have := s057b_window_at hp0 hp1 hH ha i₀ h0 (fun i hi => H3 i i₀ hi h0) hI hΓ1 (le_refl _) hn
    hU1 hU2 hL300 hℓ.1 hℓ.2 hKl Fs F2 e1 e2 e3 (by linarith) hs h1 h2' hg
  linarith

/-! ## The book's hypotheses in one definition, and the consequences -/

/-- **The hypotheses of Theorem 57**: `x` is a central point of `ℱ`; the other points are
divided into seed points `s_i`, class points `c_i` (`i < a`, `a ≥ 1`) and bulk points (`x`
counted as a bulk point) with (A1) `c_i ↛ s_i`; (A2) every other arrow among the non-central
points is present, except possibly the loop at a seed point and an arrow from a bulk point to a
class point; (A3) at most one seed point has no loop; (A4) for every non-empty `J ⊆ I` a
non-central bulk point misses exactly the `c_i`, `i ∈ J` (`I` = the indices of the class points
missed by some bulk point); and the seed point `s_{i₀}` has no loop, with `i₀ ∈ I`. -/
def S057BHyp (RF : F → F → Prop) [DecidableRel RF] {a : ℕ} (x : F) (D : InSeedData F a)
    (i₀ : Fin a) : Prop :=
  IsCentral RF x ∧ 0 < a ∧ D.bulk x ∧ (∀ i, ¬ RF (D.cls i) (D.seed i)) ∧
    (∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j)) ∧
    (∀ i j, ¬ RF (D.seed i) (D.seed i) → ¬ RF (D.seed j) (D.seed j) → i = j) ∧
    (∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J) ∧
    ¬ RF (D.seed i₀) (D.seed i₀) ∧ i₀ ∈ D.Iset RF

section Consequences

variable {a : ℕ} {x : F} {D : InSeedData F a} {i₀ : Fin a}

/-- **`lim sup π_n(ℱ) = 1`, for every `0 < p < 1`**: the probability of an `ℱ`-partition
exceeds `1 - ε` at infinitely many sizes (those whose lattice has a point in `[1, 2]`). -/
theorem S057B_limsup (hp0 : 0 < p) (hp1 : p < 1) (H : S057BHyp RF x D i₀) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop, 1 - ε < s071pi p RF n := by
  obtain ⟨hx, ha, hxD, H1, H2, H3, H4, h0, hI⟩ := H
  have hγ : (2 : ℝ) < s056γ := by have := s056γ_gt; norm_num at this; linarith
  have hT := S057B_a_window hp0 hp1 hx D ha hxD H1 H2 H3 H4 h0 hI (Γ := 2) (by norm_num) hγ
  have hev := hT.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ k : ℕ,
      3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ 2 * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (c₁ := 1) (c₂ := 2) one_pos (by norm_num)
      (max N 2)
    have hL0 : 0 ≤ coverL p n := by
      have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ (by linarith)]; linarith
      have : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N 2) hn).trans' (by omega)
      exact Real.logb_nonneg hb this
    exact ⟨n, (le_max_left _ _).trans hn, k, by linarith, h2⟩
  exact hfr.mp hev

/-- `ℱ` is never absent. -/
theorem S057B_not_absent (hp0 : 0 < p) (hp1 : p < 1) (H : S057BHyp RF x D i₀) :
    ¬ Absent p RF := by
  intro h
  have h1 : ∀ᶠ n in atTop, s071pi p RF n < 1 / 2 := h.eventually (gt_mem_nhds (by norm_num))
  have h2 := S057B_limsup hp0 hp1 H (ε := 1 / 2) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := (h2.and_eventually h1).exists
  linarith

/-- `lim sup π_n(ℱ) = 1` for every `0 < p < 1`. -/
theorem S057B_limsup_eq (hp0 : 0 < p) (hp1 : p < 1) (H : S057BHyp RF x D i₀) :
    Filter.limsup (s071pi p RF) atTop = 1 := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (s071pi p RF) :=
    isBoundedUnder_of ⟨1, fun n => s057b_pi_le_one hp0 hp1 RF n⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (s071pi p RF) :=
    (isBoundedUnder_of ⟨0, fun n => s057b_pi_nonneg hp0 hp1 RF n⟩ :
      IsBoundedUnder (· ≥ ·) atTop (s071pi p RF)).isCoboundedUnder_flip
  refine le_antisymm ?_ ?_
  · exact Filter.limsup_le_of_le hcobdd
      (Eventually.of_forall fun n => s057b_pi_le_one hp0 hp1 RF n)
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h := S057B_limsup hp0 hp1 H (half_pos hε)
    have := Filter.le_limsup_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith

/-- **Theorem 57, the range below the threshold**: for `q < 1/(e γ₊)` the frame `ℱ` is not
present, not absent, and the probability of an `ℱ`-partition has no limit. -/
theorem S057B_oscillating (hp0 : 0 < p) (hp1 : p < 1) (H : S057BHyp RF x D i₀)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) :
    ¬ Present p RF ∧ ¬ Absent p RF ∧ s071Oscillating p RF := by
  have H' := H
  obtain ⟨hx, ha, hxD, H1, H2, H3, H4, h0, hI⟩ := H'
  have hhi := S057B_limsup hp0 hp1 H (ε := 1 / 2) (by norm_num)
  refine ⟨S057B_not_present hp0 hp1 hx D H2 h0 hI hq, S057B_not_absent hp0 hp1 H, ?_⟩
  rintro ⟨l, hl⟩
  by_cases hl2 : l < 1 / 2
  · have h1 : ∀ᶠ n in atTop, s071pi p RF n < 1 / 2 := hl.eventually (gt_mem_nhds hl2)
    obtain ⟨n, hn1, hn2⟩ := (hhi.and_eventually h1).exists
    norm_num at hn1
    linarith
  · push Not at hl2
    have hlo' := S057B_liminf hp0 hp1 hx D H2 h0 hI hq (ε := 1 / 4) (by norm_num)
    have h1 : ∀ᶠ n in atTop, 1 / 4 < s071pi p RF n := hl.eventually (lt_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (hlo'.and_eventually h1).exists
    linarith

/-- **Theorem 57 (monograph Theorem 7.6), the conclusion on the range of `p`.** Let `ℱ` satisfy
(A1)–(A4) of Theorem 39 with the seed point without a loop `s_{i₀}`, `i₀ ∈ I` (`S057BHyp`), let
`0 < p < 1`, `q = 1 - p`, and let `π_n` be the probability that the random frame of size `n` has
an `ℱ`-partition. If `q > 1/(e γ₊)`, then `π_n → 1` (`ℱ` is present, and `χ_ℱ ∉ ML^as`). If
`q < 1/(e γ₊)`, then `lim inf π_n = 0`, `lim sup π_n = 1` and `π_n` has no limit. For every `p`,
`lim sup π_n = 1`. Here `0.0686 < 1/(e γ₊) < 0.0688`. -/
theorem S057B (hp0 : 0 < p) (hp1 : p < 1) (H : S057BHyp RF x D i₀) :
    (1 / (Real.exp 1 * s056γ) < 1 - p → Present p RF ∧ Modal.chi RF ∉ MLas p F) ∧
    (1 - p < 1 / (Real.exp 1 * s056γ) →
      Filter.liminf (s071pi p RF) atTop = 0 ∧ s071Oscillating p RF) ∧
    Filter.limsup (s071pi p RF) atTop = 1 ∧
    (0.0686 : ℝ) < 1 / (Real.exp 1 * s056γ) ∧ 1 / (Real.exp 1 * s056γ) < (0.0688 : ℝ) := by
  have H' := H
  obtain ⟨hx, ha, hxD, H1, H2, H3, H4, h0, hI⟩ := H'
  exact ⟨fun hq => ⟨S057B_present hp0 hp1 hx D ha hxD H1 H2 H3 H4 hq,
      S057B_chi_notMem_MLas hp0 hp1 hx D ha hxD H1 H2 H3 H4 hq⟩,
    fun hq => ⟨S057B_liminf_eq hp0 hp1 hx D H2 h0 hI hq, (S057B_oscillating hp0 hp1 H hq).2.2⟩,
    S057B_limsup_eq hp0 hp1 H, s056_threshold_bounds⟩

end Consequences

/-! ## The five-point frames `30651` and `30655` -/

/-- Frames `30651` and `30655` satisfy the hypotheses of Theorem 57 (seed `y₄`, class `y₃`). -/
theorem S057B_30651_30655_hyp :
    S057BHyp (s017codeFrame 4 30651) none d3065x 0 ∧
    S057BHyp (s017codeFrame 4 30655) none d3065x 0 := by
  obtain ⟨H1, H2, H3, HI, hx, hb, hm⟩ := S039_30651_hyp
  obtain ⟨H1', H2', H3', HI', hx', hb', hm'⟩ := S039_30655_hyp
  exact ⟨⟨s017codeFrame_central 4 30651, by norm_num, hx, H1, H2,
      fun i j _ _ => Subsingleton.elim i j, s039_H4_single HI hb (by decide) hm, H3 0,
      by rw [HI]; simp⟩,
    ⟨s017codeFrame_central 4 30655, by norm_num, hx', H1', H2',
      fun i j _ _ => Subsingleton.elim i j, s039_H4_single HI' hb' (by decide) hm', H3' 0,
      by rw [HI']; simp⟩⟩

/-- **Frames `30651` and `30655`** (the five-point frames of Theorem 57): present for
`q > 1/(e γ₊)` with `χ ∉ ML^as`; for `q < 1/(e γ₊)`, `lim inf π_n = 0` and no limit; for every
`p`, `lim sup π_n = 1`. -/
theorem S057B_30651_30655 (hp0 : 0 < p) (hp1 : p < 1) :
    ((1 / (Real.exp 1 * s056γ) < 1 - p →
        Present p (s017codeFrame 4 30651) ∧
          Modal.chi (s017codeFrame 4 30651) ∉ MLas p (Option (Fin 4))) ∧
      (1 - p < 1 / (Real.exp 1 * s056γ) →
        Filter.liminf (s071pi p (s017codeFrame 4 30651)) atTop = 0 ∧
          s071Oscillating p (s017codeFrame 4 30651)) ∧
      Filter.limsup (s071pi p (s017codeFrame 4 30651)) atTop = 1) ∧
    ((1 / (Real.exp 1 * s056γ) < 1 - p →
        Present p (s017codeFrame 4 30655) ∧
          Modal.chi (s017codeFrame 4 30655) ∉ MLas p (Option (Fin 4))) ∧
      (1 - p < 1 / (Real.exp 1 * s056γ) →
        Filter.liminf (s071pi p (s017codeFrame 4 30655)) atTop = 0 ∧
          s071Oscillating p (s017codeFrame 4 30655)) ∧
      Filter.limsup (s071pi p (s017codeFrame 4 30655)) atTop = 1) := by
  obtain ⟨h1, h2⟩ := S057B_30651_30655_hyp
  have a1 := S057B hp0 hp1 h1
  have a2 := S057B hp0 hp1 h2
  exact ⟨⟨a1.1, a1.2.1, a1.2.2.1⟩, ⟨a2.1, a2.2.1, a2.2.2.1⟩⟩

/-- Frames `30651` and `30655` are never absent, and for `q < 1/(e γ₊)` they are not present. -/
theorem S057B_30651_30655_not (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Absent p (s017codeFrame 4 30651) ∧ ¬ Absent p (s017codeFrame 4 30655) ∧
    (1 - p < 1 / (Real.exp 1 * s056γ) →
      ¬ Present p (s017codeFrame 4 30651) ∧ ¬ Present p (s017codeFrame 4 30655)) := by
  obtain ⟨h1, h2⟩ := S057B_30651_30655_hyp
  exact ⟨S057B_not_absent hp0 hp1 h1, S057B_not_absent hp0 hp1 h2,
    fun hq => ⟨(S057B_oscillating hp0 hp1 h1 hq).1, (S057B_oscillating hp0 hp1 h2 hq).1⟩⟩

end Modal.S008
