import Maths.Random.S190Det

/-!
# S190 (Theorem 190 (b)): the failure events for a fixed anchor, and the anchor

* `FA`: all failure events for an anchor `v` (a cell of a constructed point is small; a cell
  of `W_{x₀}` is small or missed by a point other than `v`; the cells are large but a stage of
  the construction fails).
* `maps_of_not_FA`: no failure and the right loop at `v` give a surjective p-morphism.
* `dep_FA`: `FA v` depends only on the arrows with an end outside `W_y` (so not on the loops of
  `W_y`, which choose the anchor).
* `pr_bigFail_le`: conditioning on the arrows at `v` (which fix the cells), the construction on
  fixed blocks (`pr_fail_le`).
* `anchor_step`: `Pr(no surjective p-morphism) ≤ Pr(no anchor) + sup_v Pr(FA v)` (as in S58).
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Modal.S058 Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ} {p : ℝ}

instance Cn.dec (x0 y hy : S) : DecidablePred (Cn x0 y hy) := fun a => by
  unfold Cn; infer_instance

/-- All failure events for the anchor `v`. -/
def FA (RF : S → S → Prop) (x0 y hy : S) (D : HData S) (e : S ≃ Fin (Fintype.card S))
    (ρ : S → ℕ) (s₀ : ℝ) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ a ∈ (univ.filter (Cn x0 y hy) : Finset S), PS (s058cell RF y e v a x) s₀) ∨
  PS (s058io v (s058part e n x0) true true x) s₀ ∨
  PS (s058io v (s058part e n x0) false true x) s₀ ∨
  PB (s058io v (s058part e n x0) true true x) s₀ v x ∨
  PB (s058io v (s058part e n x0) false true x) s₀ v x ∨
  ((∀ a, Cn x0 y hy a → s₀ ≤ (cells RF y e v x a).card) ∧
    Fail D (cells RF y e v x) {v} ρ {x0, y, hy} x)

variable {RF : S → S → Prop} {x0 y hy : S} {D : HData S} {e : S ≃ Fin (Fintype.card S)}
  {ρ : S → ℕ}

/-- **The deterministic step for an anchor.** -/
theorem maps_of_not_FA (H : S190Hyp RF x0 y hy D) {s₀ : ℝ} (hs₀ : 0 < s₀) (v : Fin n)
    (x : Fin n × Fin n → Bool) (hloop : x (v, v) = true ↔ RF y y)
    (hf : ¬ FA RF x0 y hy D e ρ s₀ v x) :
    MapsOnto (fun u w : Fin n => x (u, w) = true) RF := by
  classical
  simp only [FA, not_or, not_exists, not_and] at hf
  obtain ⟨hS, hX1, hX2, hB1, hB2, hF⟩ := hf
  have big : ∀ a, Cn x0 y hy a → s₀ ≤ (cells RF y e v x a).card := fun a ha => by
    rw [cells_of_ne ha.1]
    exact not_lt.1 (hS a (Finset.mem_filter.2 ⟨mem_univ _, ha⟩))
  have hX1' : s₀ ≤ (s058io v (s058part e n x0) true true x).card := not_lt.1 hX1
  have hX2' : s₀ ≤ (s058io v (s058part e n x0) false true x).card := not_lt.1 hX2
  refine fmap_pmorphism H (ρ := ρ) hloop (hF big) (hits_of_not_PB hX1' hB1)
    (hits_of_not_PB hX2' hB2) (Finset.card_pos.1 ?_)
  have : (0 : ℝ) < (s058io v (s058part e n x0) true true x).card := lt_of_lt_of_le hs₀ hX1'
  exact_mod_cast this

/-! ## Dependence -/

lemma cells_congr_K {v : Fin n} {x x' : Fin n × Fin n → Bool}
    (h : ∀ c ∈ (Kgood e y : Set (Fin n × Fin n)), x c = x' c) :
    cells RF y e v x = cells RF y e v x' := by
  funext a
  by_cases ha : a = y
  · unfold cells; rw [if_pos ha, if_pos ha]
  · rw [cells_of_ne ha, cells_of_ne ha]; exact cell_congr_K ha h

lemma dep_FA (H : S190Hyp RF x0 y hy D) (s₀ : ℝ) (v : Fin n) :
    Random.DependsOn (FA RF x0 y hy D e ρ s₀ v) (Kgood e y) := by
  have hxy : x0 ≠ y := (y_ne_x H).symm
  unfold FA
  refine DependsOn.or' (DependsOn.exists' _ fun a ha =>
    dep_PS (Finset.mem_filter.1 ha).2.1 v _ _ s₀) ?_
  refine DependsOn.or' (dep_PS hxy v _ _ s₀) (DependsOn.or' (dep_PS hxy v _ _ s₀) ?_)
  refine DependsOn.or' (dep_PB hxy _ _ s₀ v) (DependsOn.or' (dep_PB hxy _ _ s₀ v) ?_)
  intro x x' hxx
  have hc := cells_congr_K (RF := RF) (v := v) hxx
  simp only
  rw [hc]
  refine and_congr_right fun _ => ?_
  refine fail_congr H.ok (cells_disj)
    (fun a => Finset.disjoint_singleton_left.2 (cells_v a)) _ fun c hc' => hxx c ?_
  obtain ⟨_, a, ha⟩ := hc'
  have hay : a ≠ y := fun e' => by subst e'; unfold cells at ha; simp at ha
  exact Or.inr (part_ne hay (cell_part e v x' (cells_sub a ha)))

/-! ## The construction, conditioned on the arrows at `v` -/

open Classical in
/-- Blocks cut down to their parts, without `v` (so that the events never read arrows at `v`). -/
noncomputable def san (y : S) (e : S ≃ Fin (Fintype.card S)) (v : Fin n)
    (Bk : S → Finset (Fin n)) (a : S) : Finset (Fin n) :=
  if a = y then ∅ else (Bk a).filter fun w => w ≠ v ∧ w ∈ s058part e n a

lemma san_disj (v : Fin n) (Bk : S → Finset (Fin n)) :
    ∀ a b, a ≠ b → Disjoint (san y e v Bk a) (san y e v Bk b) := by
  intro a b hab
  refine Finset.disjoint_left.2 fun w ha hb => ?_
  unfold san at ha hb
  split_ifs at ha hb <;> simp at ha hb
  exact s058part_disj e hab ha.2.2 hb.2.2

lemma san_v (v : Fin n) (Bk : S → Finset (Fin n)) : ∀ a, v ∉ san y e v Bk a := by
  intro a h
  unfold san at h
  split_ifs at h <;> simp at h

/-- **The construction on the cells**, for a fixed anchor: if the bound `ε` holds for every
family of fixed blocks of size at least `s₀` (inside the parts, without `v`), it holds for the
cells. -/
theorem pr_bigFail_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (H : S190Hyp RF x0 y hy D) (s₀ : ℝ)
    (v : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hfix : ∀ Bk : S → Finset (Fin n), (∀ a b, a ≠ b → Disjoint (Bk a) (Bk b)) →
      (∀ a, Disjoint ({v} : Finset (Fin n)) (Bk a)) → (∀ a, Cn x0 y hy a → s₀ ≤ (Bk a).card) →
      pr p (Fail D Bk {v} ρ {x0, y, hy}) ≤ ε) :
    pr p (fun x => (∀ a, Cn x0 y hy a → s₀ ≤ (cells RF y e v x a).card) ∧
      Fail D (cells RF y e v x) {v} ρ {x0, y, hy} x) ≤ ε := by
  classical
  let K1 : Set (Fin n × Fin n) := {c | c.1 = v ∨ c.2 = v}
  let G : (S → Finset (Fin n)) → Prop := fun Bk =>
    (∀ a, Cn x0 y hy a → s₀ ≤ (Bk a).card) ∧ san y e v Bk = Bk
  let F : (S → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop := fun Bk x =>
    Fail D (san y e v Bk) {v} ρ {x0, y, hy} x
  have hsan : ∀ x : Fin n × Fin n → Bool, san y e v (cells RF y e v x) = cells RF y e v x := by
    intro x
    funext a
    unfold san
    split_ifs with ha
    · unfold cells; rw [if_pos ha]
    · refine Finset.filter_true_of_mem fun w hw => ⟨fun h => cells_v a (h ▸ hw), ?_⟩
      exact cell_part e v x (cells_sub a hw)
  have hstep : pr p (fun x => G (cells RF y e v x) ∧ F (cells RF y e v x) x) ≤ ε := by
    refine pr_condition hp hp1 (K := K1) (fun x => cells RF y e v x) (fun x x' hxx => ?_) G F
      (fun Bk x x' hxx => ?_) hε (fun Bk hBk => ?_)
    · funext a
      unfold cells
      split_ifs
      · rfl
      · exact io_congr fun u _ _ => ⟨hxx _ (Or.inr rfl), hxx _ (Or.inl rfl)⟩
    · refine fail_congr H.ok (san_disj v Bk)
        (fun a => Finset.disjoint_singleton_left.2 (san_v v Bk a)) _ fun c hc => hxx c ?_
      obtain ⟨h1, a, ha⟩ := hc
      have : c.2 ≠ v := fun h => san_v v Bk a (h ▸ ha)
      simp only [K1, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
      exact ⟨by simpa using h1, this⟩
    · show pr p (Fail D (san y e v Bk) {v} ρ {x0, y, hy}) ≤ ε
      rw [hBk.2]
      refine hfix Bk ?_ ?_ hBk.1
      · rw [← hBk.2]; exact san_disj v Bk
      · rw [← hBk.2]; exact fun a => Finset.disjoint_singleton_left.2 (san_v v Bk a)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) hstep
  exact ⟨⟨hx.1, hsan x⟩, by simp only [F, hsan x]; exact hx.2⟩

/-- A large fixed block is missed by some point other than `v` with probability at most
`n q^k`. -/
theorem pr_FF_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (B : S → Finset (Fin n)) (v : Finset (Fin n))
    (t : S)
    (k : ℕ) (hk : k ≤ (B t).card) : pr p (FF B v t) ≤ n * (1 - p) ^ k := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  calc pr p (FF B v t) ≤ pr p (fun x : Fin n × Fin n → Bool =>
        ∃ s ∈ (univ : Finset (Fin n)), ∀ w ∈ B t, x (s, w) = false) :=
        pr_mono hp hp1 fun x hx => by
          simp only [FF, not_forall, not_exists, not_and, Bool.not_eq_true] at hx
          obtain ⟨s, _, hs⟩ := hx
          exact ⟨s, mem_univ _, hs⟩
    _ ≤ ∑ s ∈ (univ : Finset (Fin n)), pr p (fun x : Fin n × Fin n → Bool =>
        ∀ w ∈ B t, x (s, w) = false) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _s ∈ (univ : Finset (Fin n)), (1 - p) ^ k := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hinj : Function.Injective (fun w : Fin n => (s, w)) := fun w w' h' => by
          simpa using congrArg Prod.snd h'
        rw [show pr p (fun x : Fin n × Fin n → Bool => ∀ w ∈ B t, x (s, w) = false)
            = (1 - p) ^ (B t).card from by
          rw [← Finset.card_image_of_injective _ hinj, ← pr_allFalse]
          exact pr_congr fun x => by simp]
        exact pow_le_pow_of_le_one hq0 (by linarith) hk
    _ = n * (1 - p) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

/-- **The union bound for a fixed anchor.** -/
theorem pr_FA_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (H : S190Hyp RF x0 y hy D) (s₀ : ℝ) (v : Fin n)
    {εS εB εX : ℝ} (hεX : 0 ≤ εX)
    (hS : ∀ a, a ≠ y → ∀ i o : Bool, pr p (fun x => PS (s058io v (s058part e n a) i o x) s₀) ≤ εS)
    (hB : ∀ i o : Bool, pr p (fun x => PB (s058io v (s058part e n x0) i o x) s₀ v x) ≤ εB)
    (hfix : ∀ Bk : S → Finset (Fin n), (∀ a b, a ≠ b → Disjoint (Bk a) (Bk b)) →
      (∀ a, Disjoint ({v} : Finset (Fin n)) (Bk a)) → (∀ a, Cn x0 y hy a → s₀ ≤ (Bk a).card) →
      pr p (Fail D Bk {v} ρ {x0, y, hy}) ≤ εX) :
    pr p (FA RF x0 y hy D e ρ s₀ v) ≤
      (univ.filter (Cn x0 y hy)).card * εS + (εS + (εS + (εB + (εB + εX)))) := by
  have hxy : x0 ≠ y := (y_ne_x H).symm
  unfold FA
  refine pr_or3 hp hp1 _ _ (pr_exists_le' hp hp1 _ _ fun a ha =>
    hS a (Finset.mem_filter.1 ha).2.1 _ _) ?_
  refine pr_or3 hp hp1 _ _ (hS x0 hxy _ _) (pr_or3 hp hp1 _ _ (hS x0 hxy _ _) ?_)
  refine pr_or3 hp hp1 _ _ (hB _ _) (pr_or3 hp hp1 _ _ (hB _ _) ?_)
  exact pr_bigFail_le hp hp1 H s₀ v hεX hfix

/-! ## The anchor -/

open Classical in
/-- **The anchor step**: `Pr(no surjective p-morphism) ≤ Pr(no anchor) + sup_v Pr(FA v)`. -/
theorem pr_not_maps_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (H : S190Hyp RF x0 y hy D) {s₀ : ℝ}
    (hs₀ : 0 < s₀) {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ v : Fin n, pr p (FA RF x0 y hy D e ρ s₀ v) ≤ ε) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      af p (!decide (RF y y)) ^ (s058part e n y).card + ε := by
  classical
  rw [prob_eq_pr]
  let Kl : Set (Fin n × Fin n) := {c | c.1 = c.2 ∧ c.1 ∈ s058part e n y}
  let anc : Finset (Fin n) → Option (Fin n) := fun s =>
    if hs : s.Nonempty then some (s.min' hs) else none
  let F : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun s x =>
    ∃ v, anc s = some v ∧ FA RF x0 y hy D e ρ s₀ v x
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
      exact hx (maps_of_not_FA H hs₀ _ x (by rw [hmem]; simp) hf)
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
  · refine exists_congr fun v => and_congr_right fun _ => dep_FA H s₀ v x x' ?_
    intro c hc
    refine hxx c fun hK => ?_
    rcases hc with hc | hc
    · exact hc (hK.1 ▸ hK.2)
    · exact hc (hK.1 ▸ hK.2) |>.elim
  · refine le_trans (pr_mono hp hp1 fun x hx => ?_) (hv (s.min' hs))
    obtain ⟨v, hv', hf⟩ := hx
    simp only [anc, hs, ↓reduceDIte, Option.some.injEq] at hv'
    rw [hv']; exact hf

end Modal.S190
