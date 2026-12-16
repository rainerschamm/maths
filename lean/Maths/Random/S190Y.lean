import Maths.Random.S190Asym
import Maths.Statements.S100

/-!
# Proposition 192 (b): out-forests (with hosts) satisfy condition (Y) of Lemma 100

* `fixed_eventually`: the construction of `Maths/Random/S190Fixed.lean` on arbitrary fixed
  blocks of at least `σ n` points fails with probability tending to `0`, uniformly in the
  blocks and in the excluded set `V₀` (here `V₀ = ∅`: no anchor).
* `yeqs_of_not_fail`: for a frame `ℱ_Y` on `Option Y` (central `none`) given by data `D` with
  no free non-central point, if the construction does not fail, the clusters of the non-central
  points are non-empty, disjoint and satisfy the set equations `s100Eqs` of Lemma 38.
* `S192b_data`: condition (Y) (the events `H^β_U` of Lemma 100, `s100H`), for every `s_n = o(n)`
  and `β_n = |Option Y| ⌈σ n⌉` with `σ = p/(8 |Option Y|)` (so `β_n ≤ pn/8 + |Option Y|`): the
  blocks are any `⌈σ n⌉`-subsets of the residue classes outside `U`, so the clusters avoid `U`
  and have at most `β_n` points together.
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Modal.S058 Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The sizes of the thin clusters, as in `S190Asym`. -/
noncomputable def ρs (p σ : ℝ) (D : HData S) (n : ℕ) (t : S) : ℕ :=
  rhoN p (gg σ (1 - p) (lev D t)) n

/-- **The construction on fixed blocks fails with probability `→ 0`, uniformly.** -/
theorem fixed_eventually {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {D : HData S} (hD : HOk D)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (E : Finset S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V0 : Finset (Fin n)) (B : S → Finset (Fin n)),
      (∀ a b, a ≠ b → Disjoint (B a) (B b)) → (∀ a, Disjoint V0 (B a)) →
      (∀ a, σ * n ≤ (B a).card) → pr p (Fail D B V0 (ρs p σ D n) E) ≤ ε := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hm0 : 0 < Fintype.card S + 1 := Nat.succ_pos _
  set m := Fintype.card S + 1 with hmdef
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ := ε / (7 * m) with hδ
  have hδ0 : 0 < δ := by positivity
  set N0 := NL D with hN0
  set M' := ⌈2 / σ⌉₊ with hM'
  have hM'1 : 1 ≤ M' := Nat.one_le_iff_ne_zero.2 (by
    intro h0; have := Nat.le_ceil (2 / σ); rw [← hM', h0] at this
    have : (0 : ℝ) < 2 / σ := by positivity
    linarith)
  have hcovj : ∀ j ∈ range (N0 + 1), ∀ᶠ n : ℕ in atTop, ∀ (a W : Finset (Fin n)) (ρ : ℕ),
      1 ≤ coverL p n →
      2 * (⌈kk σ (1 - p) j * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card →
      gg σ (1 - p) j * coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ gg σ (1 - p) j * coverL p n / (1 - p) →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a W x ∧ Q.card = ρ ∧
        ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) ≤ 2 / coverL p n + δ := by
    intro j _
    obtain ⟨N1, hN1⟩ := stage_cover hp0 hp1 (gg σ (1 - p) j) (kk σ (1 - p) j)
      (gg_pos hσ0 hσ1 hq hq1 j) (exp_lt_kk hσ0 hσ1 hq hq1 j) (one_le_kk hσ0 hσ1 hq hq1 j) δ hδ0
    exact eventually_atTop.2 ⟨N1, fun n hn => hN1 n hn⟩
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [(eventually_all_finset _).2 hcovj,
    (eventually_all_finset (range (N0 + 1))).2 fun j _ =>
      eventually_coverL_le hp0 hp1 (2 * kk σ (1 - p) j) 2 σ hσ0,
    (eventually_all_finset (range (N0 + 1))).2 fun j _ =>
      eventually_coverL_le hp0 hp1 (gg σ (1 - p) j / (1 - p)) 1 1 one_pos,
    hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (2 / δ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ + 2 / σ + 1),
    eventually_nq hp0 hp1 (M' - 1) hδ0]
    with n hcov hκL hγL hL1 hL2 hnbig hnq
  intro V0 B hdisj hv hbig
  set L := coverL p n with hLdef
  have hn0 : 0 < n := pos_of_coverL hL1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlevr : ∀ t, lev D t ∈ range (N0 + 1) := fun t =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (lev_le D t))
  set ρ := ρs p σ D n with hρ
  have br : ∀ t, gg σ (1 - p) (lev D t) * L < n * (1 - p) ^ ρ t ∧
      (n : ℝ) * (1 - p) ^ ρ t ≤ gg σ (1 - p) (lev D t) * L / (1 - p) := by
    intro t
    refine rhoN_spec hp0 hp1 (by have := gg_pos hσ0 hσ1 hq hq1 (lev D t); positivity) ?_
    have := hγL _ (hlevr t)
    have e' : gg σ (1 - p) (lev D t) * L / (1 - p) = gg σ (1 - p) (lev D t) / (1 - p) * L := by
      ring
    rw [e']; linarith
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    have : 1 / δ ≤ n := by
      have : (0 : ℝ) ≤ 2 / σ + 1 := by positivity
      linarith
    rw [div_le_iff₀ hδ0] at this
    linarith
  set k := n / M' with hkdef
  have hk : (k : ℝ) + 1 ≤ σ * n := by
    have h1 : ((n / M' : ℕ) : ℝ) ≤ (n : ℝ) / M' := Nat.cast_div_le
    have hM'R : 2 / σ ≤ (M' : ℝ) := Nat.le_ceil _
    have hM'0 : (0 : ℝ) < M' := by exact_mod_cast hM'1
    have h2 : (n : ℝ) / M' ≤ σ * n / 2 := by
      rw [div_le_iff₀ hM'0]
      have : 2 ≤ σ * M' := by rw [div_le_iff₀ hσ0] at hM'R; linarith
      have h5 : (n : ℝ) * 2 ≤ n * (σ * M') := mul_le_mul_of_nonneg_left this hnR.le
      linarith
    have h3 : 2 / σ ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ 1 / δ + 1 := by positivity
      linarith
    have h4 : 2 ≤ σ * n := by rw [div_le_iff₀ hσ0] at h3; linarith
    linarith
  have hnqk : (n : ℝ) * (1 - p) ^ k ≤ δ := by
    have := hnq
    rwa [Nat.sub_add_cancel hM'1] at this
  have tail : ∀ t u, ∀ T : ℝ, 1 ≤ T → 4 * T ≤ σ * gg σ (1 - p) (lev D u) →
      2 * (⌈T * L⌉₊ : ℝ) ≤ (B t).card * (1 - p) ^ ρ u := by
    intro t u T hT hTγ
    have hXY : σ * (n * (1 - p) ^ ρ u) ≤ (B t).card * (1 - p) ^ ρ u := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbig t) (pow_nonneg hq.le _)
    exact two_ceil_le hT hL1 hσ0 hXY (br u).1 hTγ
  refine (pr_fail_le hp hp1' hD hdisj hv E (εC := 2 / L + δ)
    (εL := 2 / L + 1 / n) (εH := 2 / L + 1 / n) (εF := δ) (by positivity) (by positivity)
    (by positivity) hδ0.le ?_ ?_ ?_ ?_).trans ?_
  · intro t _ a ha
    have hκ1 := one_le_kk hσ0 hσ1 hq hq1 (lev D t)
    refine hcov (lev D t) (hlevr t) a (B t) (ρ t) hL1 ?_ (br t).1 (br t).2
    rcases hpt : D.par t with _ | u
    · rw [ρpar_none hpt] at ha
      rw [Finset.card_eq_zero.1 ha, Finset.card_empty, pow_zero, mul_one]
      have h1 := hκL _ (hlevr t)
      have h2 : (⌈kk σ (1 - p) (lev D t) * L⌉₊ : ℝ) < kk σ (1 - p) (lev D t) * L + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h3 := hbig t
      linarith
    · rw [ρpar_some hpt] at ha
      rw [ha]
      exact tail t u _ hκ1 (four_kk_le hσ0 hσ1 hq hq1 (lev_lt_par D hpt))
  · intro t ht a ha
    obtain ⟨u, hpt⟩ := Option.ne_none_iff_exists'.1 ht.2.1
    rw [ρpar_some hpt] at ha
    refine stage_last hp0 hp1 a (B t) hL1 ?_
    rw [ha]
    exact tail t u 2 (by norm_num) (eight_le hσ0 hσ1 hq hq1 _)
  · intro h g hg a ha hag
    have hne : g ≠ h := (host_ne_guest hD hg).symm
    refine stage_host hp0 hp1 a (B h) ((hdisj g h hne).mono_left hag) hL1 ?_
    rw [ha]
    exact tail h g 2 (by norm_num) (eight_le hσ0 hσ1 hq hq1 _)
  · intro t _ _
    refine (pr_FF_le hp hp1' B V0 t k ?_).trans hnqk
    have := hk.trans (hbig t)
    exact_mod_cast (by linarith : (k : ℝ) ≤ (B t).card)
  · have hsum : 2 / L + δ + (2 / L + 1 / n) + (2 / L + 1 / n) + δ ≤ 7 * δ := by linarith
    have hS : (Fintype.card S : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith
    have e : (m : ℝ) * (7 * δ) = ε := by rw [hδ]; field_simp
    have h0 : 0 ≤ 2 / L + δ + (2 / L + 1 / n) + (2 / L + 1 / n) + δ := by positivity
    calc (Fintype.card S : ℝ) * (2 / L + δ + (2 / L + 1 / n) + (2 / L + 1 / n) + δ)
        ≤ m * (7 * δ) := mul_le_mul hS hsum h0 (by positivity)
      _ = ε := e

/-! ## The set equations for a frame on `Option Y` -/

section Eqs

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {n : ℕ}

open Classical in
/-- The cluster of a non-free point (empty `V₀`). -/
noncomputable def cY (D : HData (Option Y)) (B : Option Y → Finset (Fin n)) (ρ : Option Y → ℕ)
    (x : Fin n × Fin n → Bool) (a : Option Y) : Finset (Fin n) :=
  if Staged D a then clu D B ∅ ρ x a else hostClu D B ∅ ρ x a

/-- The data form of a frame on `Option Y` (central `none`) as an out-forest with hosts. -/
structure YData (RY : Option Y → Option Y → Prop) (D : HData (Option Y)) : Prop where
  central : IsCentral RY none
  arrows : ∀ a b, (¬ RY a b ↔ D.par b = some a ∨ D.gst a = some b)
  ok : HOk D
  nofree : ∀ u : Y, ¬ Free D (some u)

variable {RY : Option Y → Option Y → Prop} {D : HData (Option Y)} (H : YData RY D)
  {B : Option Y → Finset (Fin n)} {ρ : Option Y → ℕ} {x : Fin n × Fin n → Bool}

include H

lemma none_free : Free D none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨g, hg⟩; exact ((H.arrows none g).2 (Or.inr hg)) (H.central.2 g).1
  · rcases hp : D.par none with _ | u
    · rfl
    · exact absurd (H.central.2 u).2 ((H.arrows u none).2 (Or.inl hp))
  · rintro ⟨c, hc⟩; exact ((H.arrows none c).2 (Or.inl hc)) (H.central.2 c).1
  · rintro ⟨h, hh⟩; exact ((H.arrows h none).2 (Or.inr hh)) (H.central.2 h).2

lemma ne_none_of_not_free {a : Option Y} (h : ¬ Free D a) : ∃ u, a = some u := by
  rcases a with _ | u
  · exact absurd (none_free H) h
  · exact ⟨u, rfl⟩

omit H in
lemma cY_staged {a : Option Y} (h : Staged D a) : cY D B ρ x a = clu D B ∅ ρ x a := by
  classical
  unfold cY; rw [if_pos h]

omit H in
lemma cY_host {a : Option Y} (h : IsHostD D a) : cY D B ρ x a = hostClu D B ∅ ρ x a := by
  classical
  unfold cY; rw [if_neg (fun h' => staged_not_host h' h)]

omit H in
lemma cY_sub (a : Option Y) : cY D B ρ x a ⊆ B a := by
  classical
  unfold cY; split_ifs
  · exact clu_subset a
  · exact hostClu_subset a

/-- **The set equations** from a successful construction. -/
theorem yeqs_of_not_fail (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (hne : ∀ a, (B a).Nonempty) (hf : ¬ Fail D B ∅ ρ {none} x) :
    s100Fam (fun u : Y => cY D B ρ x (some u)) ∧
      s100Eqs RY (fun u : Y => cY D B ρ x (some u)) x := by
  classical
  have hD := H.ok
  have hv : ∀ a, Disjoint (∅ : Finset (Fin n)) (B a) := fun a => Finset.disjoint_empty_left _
  have uniq : ∀ a b w, w ∈ cY D B ρ x a → w ∈ cY D B ρ x b → a = b := fun a b w ha hb =>
    disj_mem hD hdisj hv (cY_sub a ha) (cY_sub b hb)
  have hE : ∀ u : Y, (some u : Option Y) ∉ ({none} : Finset (Option Y)) := by simp
  -- kinds of the non-central points
  have kindY : ∀ u : Y, Thin D (some u) ∨ Leaf D (some u) ∨ IsHostD D (some u) := by
    intro u
    rcases kinds (some u) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h (H.nofree u)
  -- the parent's cluster
  have pc_eq : ∀ t u, D.par t = some u → pc D B ∅ ρ x t = cY D B ρ x u := fun t u hp => by
    rw [pc_some hp, cY_staged (Or.inl (parent_thin hD hp))]
  have par_some : ∀ t u, D.par t = some u → ∃ u', u = some u' := fun t u hp =>
    ne_none_of_not_free H fun hf' => hf'.2.2.1 ⟨t, hp⟩
  have host_some : ∀ h g, D.gst h = some g → ∃ h', h = some h' := fun h g hg =>
    ne_none_of_not_free H fun hf' => hf'.1 ⟨g, hg⟩
  -- every cluster of a non-central point is hit by a point of its own block, so non-empty
  have hitown : ∀ u : Y, ∀ s, s ∈ B (some u) → ∃ w ∈ cY D B ρ x (some u), x (s, w) = true := by
    intro u s hs
    have hpc : s ∉ pc D B ∅ ρ x (some u) := by
      intro h
      rcases hpt : D.par (some u) with _ | p0
      · rw [pc_none hpt] at h; simp at h
      · have := disj_mem hD hdisj hv hs (pc_subset_par hpt h)
        exact absurd (this ▸ hpt) (by
          intro e; exact absurd (D.rank_lt _ _ e) (lt_irrefl _))
    rcases kindY u with h | h | h
    · rw [cY_staged (Or.inl h)]
      refine (thin_good hD hf _ h).2.2 s (by simp) hpc fun hH => ?_
      obtain ⟨h', hg, hs'⟩ := mem_Hb.1 hH
      have := disj_mem hD hdisj hv hs hs'
      exact h.1 ⟨some u, this ▸ hg⟩
    · rw [cY_staged (Or.inr h)]
      exact leaf_hit hD hf h s (by simp) hpc
    · obtain ⟨g, hg⟩ := h
      rw [cY_host ⟨g, hg⟩]
      exact host_hit hD hf hg s (by simp)
  refine ⟨⟨fun u => ?_, fun u u' huu => ?_⟩, fun t w => ?_⟩
  · obtain ⟨s, hs⟩ := hne (some u)
    obtain ⟨w, hw, _⟩ := hitown u s hs
    exact ⟨w, hw⟩
  · exact Finset.disjoint_left.2 fun w h1 h2 => huu (Option.some.inj (uniq _ _ w h1 h2))
  -- the equation for `t` at `w`
  set t' : Option Y := some t with ht'
  constructor
  · intro hZ
    by_contra hno
    push Not at hno
    -- `w` would have to hit the cluster of `t`
    have hit : ∃ v ∈ cY D B ρ x t', x (w, v) = true := by
      have notpc : w ∉ pc D B ∅ ρ x t' := by
        intro h
        rcases hpt : D.par t' with _ | p0
        · rw [pc_none hpt] at h; simp at h
        · obtain ⟨p', rfl⟩ := par_some _ _ hpt
          rw [pc_eq _ _ hpt] at h
          exact hno p' ((H.arrows _ _).2 (Or.inl hpt)) h
      rcases kindY t with h | h | h
      · rw [cY_staged (Or.inl h)]
        by_cases hHb : w ∈ Hb D B t'
        · obtain ⟨h', hg, hs⟩ := mem_Hb.1 hHb
          obtain ⟨h'', rfl⟩ := host_some _ _ hg
          have hnot : w ∉ nonSenders (clu D B ∅ ρ x t') (B (some h'')) x := by
            intro hw
            rw [← hostClu_some hg, ← cY_host ⟨_, hg⟩] at hw
            exact hno h'' ((H.arrows _ _).2 (Or.inr hg)) hw
          simp only [nonSenders, Finset.mem_filter, not_and, not_forall,
            Bool.not_eq_false] at hnot
          obtain ⟨q, hq, hx⟩ := hnot hs
          exact ⟨q, hq, hx⟩
        · exact (thin_good hD hf t' h).2.2 w (by simp) notpc hHb
      · rw [cY_staged (Or.inr h)]
        exact leaf_hit hD hf h w (by simp) notpc
      · obtain ⟨g, hg⟩ := h
        rw [cY_host ⟨g, hg⟩]
        exact host_hit hD hf hg w (by simp)
    obtain ⟨v, hv', hx⟩ := hit
    have := hZ v hv'
    rw [this] at hx; exact Bool.false_ne_true hx
  · rintro ⟨c, hc, hw⟩ v hv'
    change w ∈ cY D B ρ x (some c) at hw
    change v ∈ cY D B ρ x t' at hv'
    rcases (H.arrows _ _).1 hc with hp | hg
    · have hst : Staged D t' := by
        rcases kindY t with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hp (by rw [hD.host_par _ h.choose h.choose_spec]; simp)
      rw [cY_staged hst] at hv'
      rw [← pc_eq _ _ hp] at hw
      exact (Finset.mem_filter.1 (clu_missed t' hv')).2 w hw
    · have hch : IsHostD D (some c) := ⟨t', hg⟩
      rw [cY_host hch, hostClu_some hg] at hw
      rw [cY_staged (Or.inl (guest_thin hD hg))] at hv'
      exact (Finset.mem_filter.1 hw).2 v hv'

end Eqs

/-! ## Condition (Y) -/

section CondY

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `σ = p / (8 |Option Y|)`. -/
noncomputable def σY (p : ℝ) (Y : Type*) [Fintype Y] : ℝ := p / (8 * Fintype.card (Option Y))

/-- `β_n = |Option Y| ⌈σ n⌉`. -/
noncomputable def βY (p : ℝ) (Y : Type*) [Fintype Y] (n : ℕ) : ℕ :=
  Fintype.card (Option Y) * ⌈σY p Y * n⌉₊

open Classical in
/-- The worst probability of `¬ H^β_U` over `|U| ≤ s`. -/
noncomputable def δY (p : ℝ) (RY : Option Y → Option Y → Prop) (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((univ : Finset (Finset (Fin n))).filter fun U => U.card ≤ s n).sup' ⟨∅, by simp⟩
    fun U => pr p (fun x => ¬ s100H RY (βY p Y n) U x)

/-- **Proposition 192 (b)**, data form: an out-forest with hosts on `Option Y` without free
non-central points satisfies (Y): for `s_n = o(n)`, `Pr(¬H^{β_n}_U) ≤ δ_n` for all `|U| ≤ s_n`,
with `δ_n → 0`. -/
theorem S192b_data {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {RY : Option Y → Option Y → Prop}
    {D : HData (Option Y)} (H : YData RY D) (s : ℕ → ℕ)
    (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 0)) :
    (∀ n, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H RY (βY p Y n) U x) ≤ δY p RY s n) ∧
    Tendsto (δY p RY s) atTop (𝓝 0) := by
  classical
  refine ⟨fun n U hU => Finset.le_sup' (fun U => pr p (fun x => ¬ s100H RY (βY p Y n) U x))
    (Finset.mem_filter.2 ⟨mem_univ _, hU⟩), ?_⟩
  set m := Fintype.card (Option Y) with hm
  have hm0 : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set σ := σY p Y with hσ
  have hσ0 : 0 < σ := by rw [hσ, σY]; positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ, σY, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
  · refine lt_of_lt_of_le ha ?_
    obtain ⟨U, _, hU⟩ := Finset.exists_mem_eq_sup' (s := (univ : Finset (Finset (Fin n))).filter
      fun U => U.card ≤ s n) ⟨∅, by simp⟩ (fun U => pr p (fun x => ¬ s100H RY (βY p Y n) U x))
    unfold δY; rw [hU]
    exact pr_nonneg hp0.le hp1.le _
  -- eventually every `U` is fine
  have hsm : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ 1 / (4 * m) * n := by
    have := (tendsto_order.1 hs).2 (1 / (4 * m)) (by positivity)
    filter_upwards [this, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hnR] at hn; linarith
  have hfix := fixed_eventually hp0 hp1 H.ok hσ0 hσ1 {none} (half_pos ha)
  filter_upwards [hfix, hsm, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (8 * m * (m + 2))] with n hfx hsn hnbig
  refine lt_of_le_of_lt ?_ (half_lt_self ha)
  refine Finset.sup'_le _ _ fun U hU => ?_
  have hUc : (U.card : ℝ) ≤ s n := by exact_mod_cast (Finset.mem_filter.1 hU).2
  have hnR : (0 : ℝ) < n := by
    have : (0 : ℝ) < 8 * m * (m + 2) := by positivity
    linarith
  -- the blocks: `K = ⌈σ n⌉` points of each residue class outside `U`
  set e := Fintype.equivFin (Option Y)
  set K := ⌈σ * n⌉₊ with hK
  have hKle : (K : ℝ) ≤ σ * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hroom : ∀ a, K ≤ (s058part e n a \ U).card := by
    intro a
    have h1 := s058_card_part_ge e n a
    have h2 := Finset.card_sdiff_add_card_inter (s058part e n a) U
    have h3 : (s058part e n a ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    have h4 : (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := n) hm0
      have h3 : (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast this.le
      rw [div_sub_one hmR.ne', div_le_iff₀ hmR]; linarith
    have h5 : (K : ℝ) + U.card ≤ ((n / m : ℕ) : ℝ) := by
      have hσn : σ * n ≤ n / (8 * m) := by
        rw [hσ, σY, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) hp1.le
      have hn2 : (2 : ℝ) ≤ 5 * (n : ℝ) / (8 * m) := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith
      have e1 : (n : ℝ) / m = n / (8 * m) + 1 / (4 * m) * n + 5 * (n : ℝ) / (8 * m) := by
        field_simp; ring
      linarith
    have : (K : ℝ) ≤ ((s058part e n a \ U).card : ℝ) := by
      have h6 : ((n / m : ℕ) : ℝ) ≤ (s058part e n a).card := by exact_mod_cast h1
      have h7 : ((s058part e n a).card : ℝ) = (s058part e n a \ U).card +
          (s058part e n a ∩ U).card := by exact_mod_cast h2.symm
      have h8 : ((s058part e n a ∩ U).card : ℝ) ≤ U.card := by exact_mod_cast h3
      linarith
    exact_mod_cast this
  let B : Option Y → Finset (Fin n) := fun a => (Finset.exists_subset_card_eq (hroom a)).choose
  have hBsub : ∀ a, B a ⊆ s058part e n a \ U := fun a =>
    (Finset.exists_subset_card_eq (hroom a)).choose_spec.1
  have hBcard : ∀ a, (B a).card = K := fun a =>
    (Finset.exists_subset_card_eq (hroom a)).choose_spec.2
  have hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b) := fun a b hab =>
    Finset.disjoint_left.2 fun w ha hb => s058part_disj e hab (Finset.mem_sdiff.1 (hBsub a ha)).1
      (Finset.mem_sdiff.1 (hBsub b hb)).1
  have hbig : ∀ a, σ * n ≤ (B a).card := fun a => by rw [hBcard]; exact Nat.le_ceil _
  have hBne : ∀ a, (B a).Nonempty := fun a => by
    rw [← Finset.card_pos, hBcard]
    exact Nat.ceil_pos.2 (by positivity)
  have hF := hfx ∅ B hdisj (fun a => Finset.disjoint_empty_left _) hbig
  refine le_trans (pr_mono hp0.le hp1.le fun x hx => ?_) hF
  by_contra hf
  apply hx
  obtain ⟨hfam, heqs⟩ := yeqs_of_not_fail H (ρ := ρs p σ D n) hdisj hBne hf
  refine ⟨fun u => cY D B (ρs p σ D n) x (some u), hfam, fun u => ?_, ?_, heqs⟩
  · exact Finset.disjoint_left.2 fun w hw hwU =>
      (Finset.mem_sdiff.1 (hBsub _ (cY_sub _ hw))).2 hwU
  · calc (univ.biUnion fun u : Y => cY D B (ρs p σ D n) x (some u)).card
        ≤ ∑ u : Y, (cY D B (ρs p σ D n) x (some u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Y, K := Finset.sum_le_sum fun u _ => (Finset.card_le_card (cY_sub _)).trans
          (hBcard _).le
      _ ≤ βY p Y n := by
          rw [Finset.sum_const, card_univ, smul_eq_mul, βY]
          exact Nat.mul_le_mul_right _ (by simp)

end CondY

end Modal.S190
