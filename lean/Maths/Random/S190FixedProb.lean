import Maths.Random.S190Fixed

/-!
# S190 (Theorem 190): the probability of failure on fixed blocks

* `stage_host`: for a fixed set `a` and a block `W` disjoint from it, with
  `2⌈2L⌉ ≤ |W| q^{|a|}`, with probability at least `1 - 2/L - 1/n` every point sends an arrow into
  `nonSenders a W x` (the points of `W` that send no arrow into `a`). The size of
  `nonSenders a W x` has the law of `|missed a W x|` (transposition of the arrows, `pr_comp`).
* `pr_thin_le`, `pr_leaf_le`, `pr_host_le`: each stage, conditioned on the arrows examined
  before it (`pr_condition` with `Kle`), fails with probability at most the bound for a fixed
  previous set.
* `pr_fail_le`: the union bound over the points.
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ} {p : ℝ}

/-! ## The host stage for fixed sets -/

lemma nonSenders_swap (a W : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    nonSenders a W x = missed a W (fun c => x c.swap) := rfl

/-- `|nonSenders a W x|` has the lower tail of `|missed a W x|`. -/
theorem pr_card_nonSenders_lt (hp : 0 ≤ p) (hp1 : p ≤ 1) (a W : Finset (Fin n)) {m : ℕ}
    (hm : 0 < m) (hμ : 2 * (m : ℝ) ≤ W.card * (1 - p) ^ a.card) :
    pr p (fun x => (nonSenders a W x).card < m) ≤ 2 / m := by
  have h := pr_comp (p := p) (e := (Prod.swap : Fin n × Fin n → Fin n × Fin n))
    Prod.swap_injective (fun x => (missed a W x).card < m)
  have e : (fun x : Fin n × Fin n → Bool => (nonSenders a W x).card < m) =
      (fun x => (missed a W (fun j => x j.swap)).card < m) := rfl
  rw [e, h]
  exact pr_card_missed_lt hp hp1 a W hm hμ

/-- **The host stage**: every point sends an arrow into `nonSenders a W x`, with probability at
least `1 - 2/L - 1/n`. -/
theorem stage_host (hp0 : 0 < p) (hp1 : p < 1) (a W : Finset (Fin n)) (had : Disjoint a W)
    (hL : 1 ≤ coverL p n) (hμ : 2 * (⌈2 * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card) :
    pr p (fun x => ¬ ∀ s, ∃ w ∈ nonSenders a W x, x (s, w) = true) ≤
      2 / coverL p n + 1 / n := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hn : 0 < n := pos_of_coverL hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hqL := qpow_coverL hp0 hp1 hn
  set L := coverL p n with hLdef
  set m := ⌈2 * L⌉₊ with hmdef
  have hmκ : 2 * L ≤ m := Nat.le_ceil _
  have hmL : L ≤ m := by linarith
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hqm : (1 - p) ^ m ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← hqL, ← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (by linarith)
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun d x =>
    ¬ ∀ s, ∃ w ∈ d.filter (· ∉ a), x (s, w) = true
  have h1 : pr p (fun x => ¬ ∀ s, ∃ w ∈ nonSenders a W x, x (s, w) = true) ≤
      pr p (fun x => (nonSenders a W x).card < m) +
        pr p (fun x => (m ≤ (nonSenders a W x).card ∧ nonSenders a W x ⊆ W) ∧
          F (nonSenders a W x) x) := by
    refine le_trans (pr_mono hp hp1' fun x h => ?_) (pr_or_le hp hp1' _ _)
    by_cases hc : (nonSenders a W x).card < m
    · exact Or.inl hc
    · refine Or.inr ⟨⟨not_lt.1 hc, nonSenders_subset _ _ _⟩, fun hall => h fun s => ?_⟩
      obtain ⟨w, hw, hx⟩ := hall s
      exact ⟨w, (Finset.mem_filter.1 hw).1, hx⟩
  have h2 := pr_card_nonSenders_lt hp hp1' a W hm0 hμ
  have h3 : pr p (fun x => (m ≤ (nonSenders a W x).card ∧ nonSenders a W x ⊆ W) ∧
      F (nonSenders a W x) x) ≤ 1 / n := by
    refine pr_condition hp hp1' (K := {c | c.2 ∈ a}) (nonSenders a W)
      (fun x y h => by
        unfold nonSenders
        exact Finset.filter_congr fun w _ => forall₂_congr fun q hq => by rw [h (w, q) hq])
      (fun d => m ≤ d.card ∧ d ⊆ W) F (fun d x y h => ?_) (by positivity) (fun d hd => ?_)
    · refine not_congr (forall_congr' fun s => exists_congr fun w => and_congr_right fun hw => ?_)
      rw [h (s, w) (Finset.mem_filter.1 hw).2]
    · have hfd : d.filter (· ∉ a) = d := Finset.filter_true_of_mem fun w hw hwa =>
        Finset.disjoint_left.1 had hwa (hd.2 hw)
      calc pr p (F d) ≤ pr p (fun x : Fin n × Fin n → Bool =>
            ∃ s ∈ (univ : Finset (Fin n)), ∀ w ∈ d, x (s, w) = false) :=
            pr_mono hp hp1' fun x h => by
              simp only [F, hfd, not_forall, not_exists, not_and, Bool.not_eq_true] at h
              obtain ⟨s, h⟩ := h
              exact ⟨s, mem_univ _, h⟩
        _ ≤ ∑ s ∈ (univ : Finset (Fin n)), pr p (fun x : Fin n × Fin n → Bool =>
            ∀ w ∈ d, x (s, w) = false) := pr_exists_le hp hp1' _ _
        _ = ∑ s ∈ (univ : Finset (Fin n)), (1 - p) ^ d.card := Finset.sum_congr rfl fun s _ => by
            have hinj : Function.Injective (fun w : Fin n => (s, w)) := fun w w' h => by
              simpa using congrArg Prod.snd h
            rw [← Finset.card_image_of_injective d hinj, ← pr_allFalse]
            exact pr_congr fun x => by simp
        _ ≤ n * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
            refine mul_le_mul le_rfl ?_ (by positivity) (by positivity)
            exact (pow_le_pow_of_le_one hq0.le (by linarith) hd.1).trans hqm
        _ = 1 / n := by field_simp
  have h4 : (2 : ℝ) / m ≤ 2 / L := div_le_div_of_nonneg_left (by norm_num) (by linarith) hmL
  linarith

/-! ## The stages, conditioned on the past -/

variable {D : HData S} {B : S → Finset (Fin n)} {v : Finset (Fin n)} {ρ : S → ℕ}

lemma goodQ_congr_full {x x' : Fin n × Fin n → Bool} (a : Finset (Fin n)) (t : S)
    (h : ∀ s, ∀ w ∈ B t, x (s, w) = x' (s, w)) (Q : Finset (Fin n)) :
    GoodQ D B v ρ x a t Q ↔ GoodQ D B v ρ x' a t Q := by
  have hm : missed a (B t) x = missed a (B t) x' :=
    missed_congr _ _ fun s _ w hw => h s w hw
  unfold GoodQ
  rw [hm]
  refine and_congr_right fun hQ => and_congr_right fun _ => forall_congr' fun s =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun w => and_congr_right fun hw => ?_
  rw [h s w (missed_subset _ _ _ (hQ hw))]

/-- A good set in the strong sense (hit by every point outside `a`) is good. -/
lemma good_of_strong {x : Fin n × Fin n → Bool} {a : Finset (Fin n)} {t : S}
    (h : ¬ ∃ Q, GoodQ D B v ρ x a t Q) :
    ¬ ∃ Q, Q ⊆ missed a (B t) x ∧ Q.card = ρ t ∧ ∀ s ∉ a, ∃ w ∈ Q, x (s, w) = true :=
  fun ⟨Q, h1, h2, h3⟩ => h ⟨Q, h1, h2, fun s _ hs _ => h3 s hs⟩

section Stages

variable (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : HOk D)
  (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (hv : ∀ a, Disjoint v (B a))
include hp hp1 hD hdisj hv

/-- Arrows into the block of `t` are not examined before rank `rank t`. -/
lemma not_Kle {t : S} {r : ℕ} (hr : r < D.rank t) {s w : Fin n} (hw : w ∈ B t) :
    (s, w) ∉ Kle D B v r := by
  rintro ⟨_, a, _, ha, hwa, _⟩
  have := disj_mem hD hdisj hv hw hwa
  subst this; omega

theorem pr_thin_le {t : S} (ht : Thin D t) {ε : ℝ} (hε : 0 ≤ ε)
    (hC : ∀ a : Finset (Fin n), a.card = ρpar D ρ t →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a (B t) x ∧ Q.card = ρ t ∧
        ∀ s ∉ a, ∃ w ∈ Q, x (s, w) = true) ≤ ε) :
    pr p (FC D B v ρ t) ≤ ε := by
  classical
  rcases hpt : D.par t with _ | u
  · refine le_trans (pr_mono hp hp1 fun x hx => ?_) (hC ∅ (by rw [ρpar_none hpt]; rfl))
    have := hx.2
    rw [pc_none hpt] at this
    exact good_of_strong this
  · have hut : D.rank u < D.rank t := D.rank_lt t u hpt
    have hstep : pr p (fun x => (fun a => a.card = ρ u) (clu D B v ρ x u) ∧
        (fun a x => ¬ ∃ Q, GoodQ D B v ρ x a t Q) (clu D B v ρ x u) x) ≤ ε := by
      refine pr_condition hp hp1 (K := Kle D B v (D.rank u)) (fun x => clu D B v ρ x u)
        (fun x x' h => clu_congr hD hdisj hv u (Or.inl (parent_thin hD hpt)) x x' h)
        (fun a => a.card = ρ u) (fun a x => ¬ ∃ Q, GoodQ D B v ρ x a t Q)
        (fun a x x' h => ?_) hε (fun a ha => ?_)
      · exact not_congr (exists_congr fun Q => goodQ_congr_full a t (fun s w hw =>
          h (s, w) (not_Kle hp hp1 hD hdisj hv hut hw)) Q)
      · refine le_trans (pr_mono hp hp1 fun x hx => good_of_strong hx) (hC a ?_)
        rw [ρpar_some hpt]; exact ha
    refine le_trans (pr_mono hp hp1 fun x hx => ?_) hstep
    obtain ⟨h1, h2⟩ := hx
    rw [pc_some hpt] at h1 h2
    rw [ρpar_some hpt] at h1
    exact ⟨h1, h2⟩

theorem pr_leaf_le {t : S} (ht : Leaf D t) {ε : ℝ} (hε : 0 ≤ ε)
    (hL : ∀ a : Finset (Fin n), a.card = ρpar D ρ t →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ w ∈ missed a (B t) x, x (s, w) = true) ≤ ε) :
    pr p (FL D B v ρ t) ≤ ε := by
  classical
  obtain ⟨u, hpt⟩ := Option.ne_none_iff_exists'.1 ht.2.1
  have hut : D.rank u < D.rank t := D.rank_lt t u hpt
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ¬ ∀ s, s ∉ v → s ∉ a → ∃ w ∈ missed a (B t) x, x (s, w) = true
  have hstep : pr p (fun x => (fun a => a.card = ρ u) (clu D B v ρ x u) ∧
      F (clu D B v ρ x u) x) ≤ ε := by
    refine pr_condition hp hp1 (K := Kle D B v (D.rank u)) (fun x => clu D B v ρ x u)
      (fun x x' h => clu_congr hD hdisj hv u (Or.inl (parent_thin hD hpt)) x x' h)
      (fun a => a.card = ρ u) F (fun a x x' h => ?_) hε (fun a ha => ?_)
    · have hr : ∀ s, ∀ w ∈ B t, x (s, w) = x' (s, w) := fun s w hw =>
        h (s, w) (not_Kle hp hp1 hD hdisj hv hut hw)
      have hm : missed a (B t) x = missed a (B t) x' :=
        missed_congr _ _ fun s _ w hw => hr s w hw
      simp only [F]
      rw [hm]
      exact not_congr (forall_congr' fun s => forall_congr' fun _ => forall_congr' fun _ =>
        exists_congr fun w => and_congr_right fun hw => by
          rw [hr s w (missed_subset _ _ _ hw)])
    · refine le_trans (pr_mono hp hp1 fun x (hx : F a x)
        (hall : ∀ s ∉ a, ∃ w ∈ missed a (B t) x, x (s, w) = true) =>
          hx fun s _ hs => hall s hs) (hL a ?_)
      rw [ρpar_some hpt]; exact ha
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) hstep
  obtain ⟨h1, h2⟩ := hx
  rw [pc_some hpt] at h1 h2
  rw [ρpar_some hpt] at h1
  exact ⟨h1, h2⟩

theorem pr_host_le {h g : S} (hg : D.gst h = some g) {ε : ℝ} (hε : 0 ≤ ε)
    (hH : ∀ a : Finset (Fin n), a.card = ρ g → a ⊆ B g →
      pr p (fun x => ¬ ∀ s, ∃ w ∈ nonSenders a (B h) x, x (s, w) = true) ≤ ε) :
    pr p (FH D B v ρ h) ≤ ε := by
  classical
  have hgt : Thin D g := guest_thin hD hg
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ¬ ∀ s, s ∉ v → ∃ w ∈ nonSenders (a.filter (· ∈ B g)) (B h) x, x (s, w) = true
  have hnotK1 : ∀ w q, w ∈ B h → q ∈ B g → (w, q) ∉ Kle D B v (D.rank g) := by
    rintro w q hw hq ⟨_, a, _, _, hqa, hH'⟩
    have := disj_mem hD hdisj hv hq hqa
    subst this
    exact hH' (mem_Hb.2 ⟨h, hg, hw⟩)
  have hnotK2 : ∀ s w, w ∈ B h → (s, w) ∉ Kle D B v (D.rank g) := by
    rintro s w hw ⟨_, a, ha, _, hwa, _⟩
    have := disj_mem hD hdisj hv hw hwa
    subst this
    exact staged_not_host ha ⟨g, hg⟩
  have hstep : pr p (fun x => (fun a => a.card = ρ g ∧ a ⊆ B g) (clu D B v ρ x g) ∧
      F (clu D B v ρ x g) x) ≤ ε := by
    refine pr_condition hp hp1 (K := Kle D B v (D.rank g)) (fun x => clu D B v ρ x g)
      (fun x x' h => clu_congr hD hdisj hv g (Or.inl hgt) x x' h)
      (fun a => a.card = ρ g ∧ a ⊆ B g) F (fun a x x' hxx => ?_) hε (fun a ha => ?_)
    · have hN : nonSenders (a.filter (· ∈ B g)) (B h) x =
          nonSenders (a.filter (· ∈ B g)) (B h) x' := by
        unfold nonSenders
        refine Finset.filter_congr fun w hw => forall₂_congr fun q hq => ?_
        rw [hxx (w, q) (hnotK1 w q hw (Finset.mem_filter.1 hq).2)]
      simp only [F]
      rw [hN]
      exact not_congr (forall_congr' fun s => forall_congr' fun _ => exists_congr fun w =>
        and_congr_right fun hw => by rw [hxx (s, w) (hnotK2 s w (nonSenders_subset _ _ _ hw))])
    · have hfa : a.filter (· ∈ B g) = a := Finset.filter_true_of_mem fun q hq => ha.2 hq
      refine le_trans (pr_mono hp hp1 fun x hx hall => ?_) (hH a ha.1 ha.2)
      simp only [F, hfa] at hx
      exact hx fun s _ => hall s
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) hstep
  obtain ⟨g', hg', h1, h2⟩ := hx
  rw [hg] at hg'
  cases hg'
  have hfa : (clu D B v ρ x g).filter (· ∈ B g) = clu D B v ρ x g :=
    Finset.filter_true_of_mem fun q hq => clu_subset g hq
  exact ⟨⟨h1, clu_subset g⟩, by simp only [F, hfa]; exact h2⟩

lemma pr_and_le {A : Prop} [Decidable A] {Ev : (Fin n × Fin n → Bool) → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (h : A → pr p Ev ≤ ε) : pr p (fun x => A ∧ Ev x) ≤ ε := by
  by_cases hA : A
  · exact le_trans (pr_mono hp hp1 fun x hx => hx.2) (h hA)
  · rw [pr_congr (B := fun _ => False) fun x => by simp [hA], pr_false]; exact hε

/-- **The union bound on fixed blocks.** -/
theorem pr_fail_le (E : Finset S) {εC εL εH εF : ℝ} (h0C : 0 ≤ εC) (h0L : 0 ≤ εL)
    (h0H : 0 ≤ εH) (h0F : 0 ≤ εF)
    (hC : ∀ t, Thin D t → ∀ a : Finset (Fin n), a.card = ρpar D ρ t →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a (B t) x ∧ Q.card = ρ t ∧
        ∀ s ∉ a, ∃ w ∈ Q, x (s, w) = true) ≤ εC)
    (hL : ∀ t, Leaf D t → ∀ a : Finset (Fin n), a.card = ρpar D ρ t →
      pr p (fun x => ¬ ∀ s ∉ a, ∃ w ∈ missed a (B t) x, x (s, w) = true) ≤ εL)
    (hH : ∀ h g, D.gst h = some g → ∀ a : Finset (Fin n), a.card = ρ g → a ⊆ B g →
      pr p (fun x => ¬ ∀ s, ∃ w ∈ nonSenders a (B h) x, x (s, w) = true) ≤ εH)
    (hF : ∀ t, Free D t → t ∉ E → pr p (FF B v t) ≤ εF) :
    pr p (Fail D B v ρ E) ≤ Fintype.card S * (εC + εL + εH + εF) := by
  classical
  have hone : ∀ t, pr p (fun x => (Thin D t ∧ FC D B v ρ t x) ∨ (Leaf D t ∧ FL D B v ρ t x) ∨
      FH D B v ρ t x ∨ (Free D t ∧ t ∉ E ∧ FF B v t x)) ≤ εC + εL + εH + εF := by
    intro t
    have a1 := pr_and_le hp hp1 hD hdisj hv h0C fun ht => pr_thin_le hp hp1 hD hdisj hv ht h0C
      (hC t ht)
    have a2 := pr_and_le hp hp1 hD hdisj hv h0L fun ht => pr_leaf_le hp hp1 hD hdisj hv ht h0L
      (hL t ht)
    have a3 : pr p (FH D B v ρ t) ≤ εH := by
      rcases hgt : D.gst t with _ | g
      · rw [pr_congr (B := fun _ => False) fun x => by simp [FH, hgt], pr_false]; exact h0H
      · exact pr_host_le hp hp1 hD hdisj hv hgt h0H (hH t g hgt)
    have a4 : pr p (fun x => Free D t ∧ t ∉ E ∧ FF B v t x) ≤ εF := by
      by_cases hA : Free D t ∧ t ∉ E
      · exact le_trans (pr_mono hp hp1 fun x hx => hx.2.2) (hF t hA.1 hA.2)
      · rw [pr_congr (B := fun _ => False) fun x => by tauto, pr_false]; exact h0F
    refine (pr_or_le hp hp1 _ _).trans ?_
    refine (add_le_add a1 ((pr_or_le hp hp1 _ _).trans (add_le_add a2
      ((pr_or_le hp hp1 _ _).trans (add_le_add a3 a4))))).trans ?_
    linarith
  calc pr p (Fail D B v ρ E) ≤ pr p (fun x => ∃ t ∈ (univ : Finset S),
        (Thin D t ∧ FC D B v ρ t x) ∨ (Leaf D t ∧ FL D B v ρ t x) ∨
          FH D B v ρ t x ∨ (Free D t ∧ t ∉ E ∧ FF B v t x)) :=
        pr_mono hp hp1 fun x ⟨t, ht⟩ => ⟨t, mem_univ _, ht⟩
    _ ≤ ∑ t ∈ (univ : Finset S), (εC + εL + εH + εF) :=
        (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun t _ => hone t)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_univ]

end Stages

end Modal.S190
