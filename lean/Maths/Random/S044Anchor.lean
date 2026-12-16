import Maths.Random.S044AnchorProb

/-!
# S58 (Theorem 58, an anchor with an out-seed): assembly

* `s058_maps_of_not_fail`: for an anchor `v` whose loop is as that of `y`, if none of the
  failure events of `Maths/Random/S044AnchorProb.lean` happens, the random frame maps onto `ℱ`.
* `s058_pr_fail_le`: the union bound for a fixed anchor.
* The anchor is the first point of `W_y` whose loop is as that of `y` (`anchorSet`); it depends
  only on the loops of the points of `W_y`, and the failure events do not
  (`pr_condition`). No such point: probability `q'^{|W_y|}`, `q' = max`-type constant `< 1`.
* `s058_eventually`: the asymptotics with `σ = π₀/(4|S|)`, `π₀ = min(p, q)²`, `s₀ = σ n`,
  `γ = 8/σ`, `κ = e^{(γ+2)/q}`, `ρ` with `γL < n q^ρ ≤ γL/q`.
-/

namespace Modal.S058

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
variable {RF : S → S → Prop} {x0 y h t : S} {e : S ≃ Fin (Fintype.card S)}

/-- The points with a cell: `t`, `Γ`, `B`. -/
noncomputable def celled (RF : S → S → Prop) (x0 y h t : S) : Finset S :=
  insert t (s058G RF x0 y t ∪ s058B RF x0 y h t)

/-- All failure events for the anchor `v`. -/
def FailAll (RF : S → S → Prop) (x0 y h t : S) (e : S ≃ Fin (Fintype.card S)) (ρ : ℕ)
    (s₀ : ℝ) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ a ∈ celled RF x0 y h t, PS (s058cell RF y e v a x) s₀) ∨
  PS (s058io v (s058part e n x0) true true x) s₀ ∨
  PS (s058io v (s058part e n x0) false true x) s₀ ∨
  PT RF y t e ρ s₀ v x ∨
  (∃ g ∈ s058G RF x0 y t, PG RF y t e ρ s₀ g v x) ∨
  (∃ b ∈ s058B RF x0 y h t, PB (s058cell RF y e v b x) s₀ v x) ∨
  PB (s058io v (s058part e n x0) true true x) s₀ v x ∨
  PB (s058io v (s058part e n x0) false true x) s₀ v x

lemma hits_of_not_PB {D : Finset (Fin n)} {s₀ : ℝ} {v : Fin n} {x : Fin n × Fin n → Bool}
    (hD : s₀ ≤ D.card) (hn : ¬ PB D s₀ v x) : ∀ s, s ≠ v → ∃ w ∈ D, x (s, w) = true := by
  intro s hs
  by_contra hc
  push Not at hc
  exact hn ⟨hD, s, hs, fun w hw => by simpa using hc w hw⟩

/-- **The deterministic step for an anchor.** -/
theorem s058_maps_of_not_fail (H : s058Hyp RF x0 y h t) (ρ : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (v : Fin n) (x : Fin n × Fin n → Bool) (hloop : x (v, v) = true ↔ RF y y)
    (hf : ¬ FailAll RF x0 y h t e ρ s₀ v x) :
    MapsOnto (fun u w : Fin n => x (u, w) = true) RF := by
  classical
  simp only [FailAll, not_or, not_exists, not_and] at hf
  obtain ⟨hS, hX1, hX2, hT, hG, hB, hB1, hB2⟩ := hf
  have big : ∀ a ∈ celled RF x0 y h t, s₀ ≤ (s058cell RF y e v a x).card := fun a ha =>
    not_lt.1 (hS a ha)
  have hX1' : s₀ ≤ (s058io v (s058part e n x0) true true x).card := not_lt.1 hX1
  have hX2' : s₀ ≤ (s058io v (s058part e n x0) false true x).card := not_lt.1 hX2
  have htc : t ∈ celled RF x0 y h t := Finset.mem_insert_self _ _
  have hex : ∃ Q, tGood RF y t e ρ v x Q := by
    by_contra hc; exact hT ⟨big t htc, hc⟩
  have hTg := pick_spec hex
  change tGood RF y t e ρ v x (tSet RF y t e ρ v x) at hTg
  refine s058_mapsOnto H e v (tSet RF y t e ρ v x) x hTg.1 hloop hTg.2.2 ?_ ?_
    (hits_of_not_PB hX1' hB1) (hits_of_not_PB hX2' hB2) ?_
  · intro g hg s hs hsT
    have hgc : g ∈ celled RF x0 y h t :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
    by_contra hc
    exact hG g hg ⟨hTg.2.1, big g hgc, fun hall => hc (hall s hs hsT)⟩
  · intro b hb
    have hbc : b ∈ celled RF x0 y h t :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)
    exact hits_of_not_PB (big b hbc) (hB b hb)
  · refine Finset.card_pos.1 ?_
    have : (0 : ℝ) < (s058io v (s058part e n x0) true true x).card := lt_of_lt_of_le hs₀ hX1'
    exact_mod_cast this

variable {p : ℝ}

lemma pr_or3 (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → Bool) → Prop) {a b : ℝ} (ha : pr p A ≤ a) (hb : pr p B ≤ b) :
    pr p (fun x => A x ∨ B x) ≤ a + b :=
  (pr_or_le hp hp1 A B).trans (add_le_add ha hb)

lemma pr_exists_le' (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (A : κ → (ι → Bool) → Prop) {a : ℝ} (ha : ∀ j ∈ s, pr p (A j) ≤ a) :
    pr p (fun x => ∃ j ∈ s, A j x) ≤ s.card * a :=
  (pr_exists_le hp hp1 s A).trans ((Finset.sum_le_sum ha).trans (by simp))

/-- **The union bound for a fixed anchor.** -/
theorem s058_pr_fail_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (H : s058Hyp RF x0 y h t) (ρ : ℕ) (s₀ : ℝ)
    (v : Fin n) {εS εT εG εB : ℝ}
    (hS : ∀ a, a ≠ y → ∀ i o : Bool, pr p (fun x => PS (s058io v (s058part e n a) i o x) s₀) ≤ εS)
    (hT : pr p (PT RF y t e ρ s₀ v) ≤ εT)
    (hG : ∀ g ∈ s058G RF x0 y t, pr p (PG RF y t e ρ s₀ g v) ≤ εG)
    (hB : ∀ a, a ≠ y → ∀ i o : Bool,
      pr p (fun x => PB (s058io v (s058part e n a) i o x) s₀ v x) ≤ εB) :
    pr p (FailAll RF x0 y h t e ρ s₀ v) ≤
      (celled RF x0 y h t).card * εS + (εS + (εS + (εT + ((s058G RF x0 y t).card * εG +
        ((s058B RF x0 y h t).card * εB + (εB + εB)))))) := by
  have hcy : ∀ a ∈ celled RF x0 y h t, a ≠ y := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact H.t_ne_y
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ((mem_G H).1 ha).2.1
    · exact ((mem_B H).1 ha).2.1
  have hxy : x0 ≠ y := (y_ne_x H).symm
  unfold FailAll
  refine pr_or3 hp hp1 _ _ (pr_exists_le' hp hp1 _ _ fun a ha => hS a (hcy a ha) _ _) ?_
  refine pr_or3 hp hp1 _ _ (hS x0 hxy _ _) (pr_or3 hp hp1 _ _ (hS x0 hxy _ _) ?_)
  refine pr_or3 hp hp1 _ _ hT (pr_or3 hp hp1 _ _ (pr_exists_le' hp hp1 _ _ hG) ?_)
  refine pr_or3 hp hp1 _ _ ?_ (pr_or3 hp hp1 _ _ (hB x0 hxy _ _) (hB x0 hxy _ _))
  exact pr_exists_le' hp hp1 _ _ fun b hb => hB b ((mem_B H).1 hb).2.1 _ _

/-! ## Dependence of the failure events -/

lemma DependsOn.or' {ι : Type*} {A B : (ι → Bool) → Prop} {K : Set ι} (hA : Random.DependsOn A K)
    (hB : Random.DependsOn B K) : Random.DependsOn (fun x => A x ∨ B x) K := fun x y hxy =>
  or_congr (hA x y hxy) (hB x y hxy)

lemma DependsOn.exists' {ι κ : Type*} (s : Finset κ) {A : κ → (ι → Bool) → Prop} {K : Set ι}
    (hA : ∀ j ∈ s, Random.DependsOn (A j) K) : Random.DependsOn (fun x => ∃ j ∈ s, A j x) K :=
  fun x y hxy => exists_congr fun j => and_congr_right fun hj => hA j hj x y hxy

lemma dep_FailAll (H : s058Hyp RF x0 y h t) (ρ : ℕ) (s₀ : ℝ) (v : Fin n) :
    Random.DependsOn (FailAll RF x0 y h t e ρ s₀ v) (Kgood e y) := by
  have hcy : ∀ a ∈ celled RF x0 y h t, a ≠ y := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact H.t_ne_y
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ((mem_G H).1 ha).2.1
    · exact ((mem_B H).1 ha).2.1
  have hxy : x0 ≠ y := (y_ne_x H).symm
  unfold FailAll
  refine DependsOn.or' (DependsOn.exists' _ fun a ha => dep_PS (hcy a ha) v _ _ s₀) ?_
  refine DependsOn.or' (dep_PS hxy v _ _ s₀) (DependsOn.or' (dep_PS hxy v _ _ s₀) ?_)
  refine DependsOn.or' (dep_PT H ρ s₀ v) (DependsOn.or' (DependsOn.exists' _ fun g hg =>
    dep_PG H ρ s₀ ((mem_G H).1 hg).2.1 v) ?_)
  refine DependsOn.or' (DependsOn.exists' _ fun b hb => dep_PB ((mem_B H).1 hb).2.1 _ _ s₀ v) ?_
  exact DependsOn.or' (dep_PB hxy _ _ s₀ v) (dep_PB hxy _ _ s₀ v)

/-! ## The anchor -/

open Classical in
/-- The points of `W_y` whose loop is as that of `y`. -/
noncomputable def anchorSet (RF : S → S → Prop) (y : S) (e : S ≃ Fin (Fintype.card S)) (n : ℕ)
    (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s058part e n y).filter fun w => x (w, w) = decide (RF y y)

open Classical in
/-- **The anchor step**: `Pr(no surjective p-morphism) ≤ Pr(no anchor) + sup_v Pr(FailAll v)`. -/
theorem s058_pr_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (H : s058Hyp RF x0 y h t) (ρ : ℕ)
    {s₀ : ℝ} (hs₀ : 0 < s₀) {ε : ℝ} (hε : 0 ≤ ε)
    (hv : ∀ v : Fin n, pr p (FailAll RF x0 y h t e ρ s₀ v) ≤ ε) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      af p (!decide (RF y y)) ^ (s058part e n y).card + ε := by
  classical
  rw [prob_eq_pr]
  let Kl : Set (Fin n × Fin n) := {c | c.1 = c.2 ∧ c.1 ∈ s058part e n y}
  let anc : Finset (Fin n) → Option (Fin n) := fun s =>
    if hs : s.Nonempty then some (s.min' hs) else none
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun s x =>
    ∃ v, anc s = some v ∧ FailAll RF x0 y h t e ρ s₀ v x
  have hcov : ∀ x : Fin n × Fin n → Bool, ¬ MapsOnto (rel fun u v => x (u, v)) RF →
      (∀ w ∈ s058part e n y, x (w, w) = !decide (RF y y)) ∨
      ((anchorSet RF y e n x).Nonempty ∧ F (anchorSet RF y e n x) x) := by
    intro x hx
    by_cases hne : (anchorSet RF y e n x).Nonempty
    · right
      refine ⟨hne, (anchorSet RF y e n x).min' hne, by simp [anc, hne], ?_⟩
      by_contra hf
      have hmem : x ((anchorSet RF y e n x).min' hne, (anchorSet RF y e n x).min' hne) =
          decide (RF y y) := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      exact hx (s058_maps_of_not_fail H ρ hs₀ _ x (by rw [hmem]; simp) hf)
    · left
      intro w hw
      have : w ∉ anchorSet RF y e n x := fun h' => hne ⟨w, h'⟩
      simp only [anchorSet, Finset.mem_filter, not_and] at this
      have := this hw
      cases hb : decide (RF y y) <;> cases hx' : x (w, w) <;> simp_all
  have h1 : pr p (fun x : Fin n × Fin n → Bool =>
      ∀ w ∈ s058part e n y, x (w, w) = !decide (RF y y)) =
      af p (!decide (RF y y)) ^ (s058part e n y).card := by
    have hinj : Function.Injective (fun w : Fin n => (w, w)) := fun w w' h' => by
      simpa using congrArg Prod.fst h'
    rw [← Finset.card_image_of_injective _ hinj]
    rw [show af p (!decide (RF y y)) ^ ((s058part e n y).image fun w => (w, w)).card =
      ∏ c ∈ (s058part e n y).image (fun w => (w, w)), af p ((fun _ => !decide (RF y y)) c)
      by simp, ← pr_allEq]
    exact pr_congr fun x => by simp
  have h2 : pr p (fun x => (anchorSet RF y e n x).Nonempty ∧ F (anchorSet RF y e n x) x) ≤ ε :=
    pr_condition hp hp1 (K := Kl) (anchorSet RF y e n)
      (fun x x' hxx => by
        unfold anchorSet
        exact Finset.filter_congr fun w hw => by rw [hxx (w, w) ⟨rfl, hw⟩])
      (fun s => s.Nonempty) F (fun s x x' hxx => ?_) hε (fun s hs => ?_)
  · calc pr p (fun x : Fin n × Fin n → Bool => ¬ MapsOnto (rel fun u v => x (u, v)) RF)
        ≤ pr p (fun x => (∀ w ∈ s058part e n y, x (w, w) = !decide (RF y y)) ∨
            ((anchorSet RF y e n x).Nonempty ∧ F (anchorSet RF y e n x) x)) :=
          pr_mono hp hp1 hcov
      _ ≤ _ := by rw [← h1]; exact pr_or_le hp hp1 _ _ |>.trans (add_le_add le_rfl h2)
  · refine exists_congr fun v => and_congr_right fun _ => dep_FailAll H ρ s₀ v x x' ?_
    intro c hc
    refine hxx c fun hK => ?_
    rcases hc with hc | hc
    · exact hc (hK.1 ▸ hK.2)
    · exact hc (hK.1 ▸ hK.2) |>.elim
  · refine le_trans (pr_mono hp hp1 fun x hx => ?_) (hv (s.min' hs))
    obtain ⟨v, hv', hf⟩ := hx
    simp only [anc, hs, ↓reduceDIte, Option.some.injEq] at hv'
    rw [hv']; exact hf

end Modal.S058
