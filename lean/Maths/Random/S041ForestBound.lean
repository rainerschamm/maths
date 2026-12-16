import Maths.Random.S041ForestProb

/-!
# S43 (Lemma 7.9): the bounds for the bad events of the forest construction

See `S041ForestProb.lean`. `pr_bad_le` is the union bound; `pr_indep_not_maps_le` is Lemma 43
in the book's conditional form: `Pr(seeds without loops independent, no ℱ-partition) ≤
Pr(seeds without loops independent) · ε`.
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
  {RF : F → F → Prop} {D : ForestData RF} {n h : ℕ} {S : F → Finset (Fin n)} {p : ℝ}

/-! ## Chebyshev for the rows -/

lemma s041_cheb_lower (hp : 0 ≤ p) (hp1 : p ≤ 1) {R T : Finset (Fin n)} {m : ℕ} (hm : 0 < m)
    (hμ : 2 * (m : ℝ) ≤ R.card * (1 - p) ^ T.card) :
    pr p (fun x => (R.filter fun u => ∀ w ∈ T, x (u, w) = false).card < m) ≤ 2 / m := by
  set μ : ℝ := R.card * (1 - p) ^ T.card with hμd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hμ0 : 0 < μ := by linarith
  have h1 := s055_cheb_rows hp hp1 R T (s := μ / 2) (by positivity)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (h1.trans ?_)
  · have hX : ((R.filter fun u => ∀ w ∈ T, x (u, w) = false).card : ℝ) < m := by
      exact_mod_cast hx
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) hm0]
    nlinarith

lemma s041_cheb_upper (hp : 0 ≤ p) (hp1 : p ≤ 1) {R T : Finset (Fin n)} {M : ℕ} (hM : 0 < M)
    {μ' : ℝ} (hμ' : R.card * (1 - p) ^ T.card ≤ μ') (h2 : 2 * μ' ≤ M) :
    pr p (fun x => M ≤ (R.filter fun u => ∀ w ∈ T, x (u, w) = false).card) ≤
      4 * μ' / (M : ℝ) ^ 2 := by
  set μ : ℝ := R.card * (1 - p) ^ T.card with hμd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have h1 := s055_cheb_rows hp hp1 R T (s := M / 2) (by positivity)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (h1.trans ?_)
  · have hX : (M : ℝ) ≤ (R.filter fun u => ∀ w ∈ T, x (u, w) = false).card := by
      exact_mod_cast hx
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ## Conditioning sets -/

variable (D n S)

/-- The arrows ending in the homes of the strict ancestors of `y`. -/
def KA (y : F) : Set (Fin n × Fin n) := {e | ∃ a, D.Anc a y ∧ e.2 ∈ home D n S a}

/-- The arrows ending in the homes of the points with children. -/
def Kall : Set (Fin n × Fin n) := {e | ∃ a, D.HasCh a ∧ e.2 ∈ home D n S a}

variable {D n S}

lemma ForestData.hasCh_of_anc {a y : F} (h : D.Anc a y) : D.HasCh a := by
  induction h with
  | single hb => exact ⟨_, hb⟩
  | tail _ _ ih => exact ih

lemma Cl_congr_KA {y : F} {x x' : Fin n × Fin n → Bool} (hx : ∀ e ∈ KA D n S y, x e = x' e) :
    Cl D n h S x y = Cl D n h S x' y :=
  Cl_congr fun v w _ hw => hx (v, w) hw

lemma Zs_congr_Kall {y : F} (hy : D.HasCh y) {x x' : Fin n × Fin n → Bool}
    (hx : ∀ e ∈ Kall D n S, x e = x' e) : Zs D n h S x y = Zs D n h S x' y := by
  refine Zs_congr fun v w _ ⟨a, ha, hw⟩ => hx (v, w) ⟨a, ?_, hw⟩
  rcases ha with ha | rfl
  · exact D.hasCh_of_anc ha
  · exact hy

/-- Arrows ending in `home y` are not in `KA y`. -/
lemma not_mem_KA (hS : SeedsDisj D S) {y : F} {v w : Fin n} (hw : w ∈ home D n S y) :
    (v, w) ∉ KA D n S y := by
  rintro ⟨a, ha, hwa⟩
  have hne : a ≠ y := fun e => D.not_anc_self y (e ▸ ha)
  exact Finset.disjoint_left.1 (home_disj hS hne) hwa hw

lemma Cl_card_le {k : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k) (hhk : h ≤ k)
    (x : Fin n × Fin n → Bool) (y : F) : (Cl D n h S x y).card ≤ k := by
  rcases hpy : D.par y with _ | t
  · rw [Cl_root hpy]
    split_ifs with hs
    · exact (hk y hs).le
    · simp
  · exact (Cl_inner_card_le hpy).trans hhk

/-- An event about the arrows from a point into a set `a ∩ home y`. -/
lemma dep_home (hS : SeedsDisj D S) (y : F) (a : Finset (Fin n))
    (P : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop)
    (hP : ∀ x x', (∀ u, ∀ w ∈ a ∩ home D n S y, x (u, w) = x' (u, w)) → (P a x ↔ P a x')) :
    Random.DependsOn (P a) (KA D n S y)ᶜ := fun x x' hxx => hP x x' fun u w hw =>
  hxx (u, w) (not_mem_KA hS (Finset.mem_inter.1 hw).2)

/-! ## The bounds, one event at a time -/

variable (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : SeedsDisj D S)
include hp hp1 hS

theorem pr_LT_one {k m : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k) (hhk : h ≤ k) (hm : 0 < m)
    (t c : F) (hsz : 2 * (m : ℝ) ≤ (Wr D n S c).card * (1 - p) ^ k) :
    pr p (fun x => (Zs D n h S x t ∩ Wr D n S c).card < m) ≤ 2 / m := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S t ∧ a.card ≤ k
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ((Wr D n S c).filter fun u => ∀ w ∈ a ∩ home D n S t, x (u, w) = false).card < m
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Cl D n h S x t) ∧ Fv (Cl D n h S x t) x)
    fun x hx => ?_) (pr_condition hp hp1 (K := KA D n S t) (fun x => Cl D n h S x t)
      (fun x y hxy => Cl_congr_KA hxy) G Fv (fun a => dep_home hS t a _ fun x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · refine ⟨⟨Cl_subset_home t, Cl_card_le hk hhk x t⟩, ?_⟩
    show _ < m
    rw [Finset.inter_eq_left.2 (Cl_subset_home t), ← Zs_inter_Wr]
    exact hx
  · show _ < m ↔ _ < m
    rw [Finset.filter_congr fun u _ => forall₂_congr fun w hw => by rw [hxx u w hw]]
  · show pr p (fun x => ((Wr D n S c).filter
      fun u => ∀ w ∈ a ∩ home D n S t, x (u, w) = false).card < m) ≤ _
    rw [Finset.inter_eq_left.2 ha.1]
    refine s041_cheb_lower hp hp1 hm (hsz.trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 (by linarith) ha.2)
      (Nat.cast_nonneg _)

theorem pr_hit_one (y : F) :
    pr p (fun x => D.HasCh y ∧ h ≤ (Cl D n h S x y).card ∧ ∃ s ∈ SS D n S,
      (¬ RF y y → s ∉ S y) ∧ ∀ w ∈ Cl D n h S x y, x (s, w) = false) ≤
      (SS D n S).card * (1 - p) ^ h := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S y ∧ h ≤ a.card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∃ s ∈ SS D n S, ∀ w ∈ a ∩ home D n S y, x (s, w) = false
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Cl D n h S x y) ∧ Fv (Cl D n h S x y) x)
    fun x hx => ?_) (pr_condition hp hp1 (K := KA D n S y) (fun x => Cl D n h S x y)
      (fun x y hxy => Cl_congr_KA hxy) G Fv (fun a => dep_home hS y a _ fun x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · obtain ⟨-, hc, s, hs, -, hw⟩ := hx
    refine ⟨⟨Cl_subset_home y, hc⟩, s, hs, ?_⟩
    rw [Finset.inter_eq_left.2 (Cl_subset_home y)]
    exact hw
  · show (∃ s ∈ SS D n S, ∀ w ∈ a ∩ home D n S y, x (s, w) = false) ↔
      (∃ s ∈ SS D n S, ∀ w ∈ a ∩ home D n S y, x' (s, w) = false)
    exact exists_congr fun s => and_congr_right fun _ => forall₂_congr fun w hw => by
      rw [hxx s w hw]
  · show pr p (fun x => ∃ s ∈ SS D n S, ∀ w ∈ a ∩ home D n S y, x (s, w) = false) ≤ _
    refine (pr_exists_le hp hp1 _ _).trans ?_
    rw [Finset.inter_eq_left.2 ha.1]
    calc ∑ s ∈ SS D n S, pr p (fun x => ∀ w ∈ a, x (s, w) = false)
        = ∑ _s ∈ SS D n S, (1 - p) ^ a.card := Finset.sum_congr rfl fun s _ => s055_pr_noSee s a
      _ ≤ ∑ _s ∈ SS D n S, (1 - p) ^ h :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_of_le_one hq0 (by linarith) ha.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `Pr(v ∈ Z y, |C y| ≥ h) ≤ q^h`. -/
theorem pr_inZ_le (y : F) (v : Fin n) :
    pr p (fun x => v ∈ Zs D n h S x y ∧ h ≤ (Cl D n h S x y).card) ≤ (1 - p) ^ h := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S y ∧ h ≤ a.card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∀ w ∈ a ∩ home D n S y, x (v, w) = false
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Cl D n h S x y) ∧ Fv (Cl D n h S x y) x)
    fun x hx => ?_) (pr_condition hp hp1 (K := KA D n S y) (fun x => Cl D n h S x y)
      (fun x y hxy => Cl_congr_KA hxy) G Fv (fun a => dep_home hS y a _ fun x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · refine ⟨⟨Cl_subset_home y, hx.2⟩, ?_⟩
    show ∀ w ∈ _, _
    rw [Finset.inter_eq_left.2 (Cl_subset_home y)]
    exact (mem_Zof.1 hx.1).2
  · exact forall₂_congr fun w hw => by rw [hxx v w hw]
  · show pr p (fun x => ∀ w ∈ a ∩ home D n S y, x (v, w) = false) ≤ _
    rw [Finset.inter_eq_left.2 ha.1, s055_pr_noSee]
    exact pow_le_pow_of_le_one hq0 (by linarith) ha.2

theorem pr_disj_one {y y' : F} (hne : y ≠ y') (hna : ¬ D.Anc y' y) (v : Fin n) :
    pr p (fun x => v ∈ Zs D n h S x y ∧ v ∈ Zs D n h S x y' ∧ h ≤ (Cl D n h S x y).card ∧
      h ≤ (Cl D n h S x y').card) ≤ (1 - p) ^ h * (1 - p) ^ h := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let K : Set (Fin n × Fin n) :=
    {e | ∃ a, (D.Anc a y ∨ a = y ∨ D.Anc a y') ∧ e.2 ∈ home D n S a}
  let H : (Fin n × Fin n → Bool) → Prop := fun x =>
    v ∈ Zs D n h S x y ∧ h ≤ (Cl D n h S x y).card
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S y' ∧ h ≤ a.card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∀ w ∈ a ∩ home D n S y', x (v, w) = false
  have hH : Random.DependsOn H K := by
    intro x x' hxx
    have e1 : Cl D n h S x y = Cl D n h S x' y :=
      Cl_congr fun u w _ ⟨a, ha, hw⟩ => hxx (u, w) ⟨a, Or.inl ha, hw⟩
    have e2 : Zs D n h S x y = Zs D n h S x' y :=
      Zs_congr fun u w _ ⟨a, ha, hw⟩ => hxx (u, w) ⟨a, by tauto, hw⟩
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [e1, e2]
  have hF : ∀ a, G a → Random.DependsOn (Fv a) Kᶜ := by
    intro a _ x x' hxx
    refine forall₂_congr fun w hw => ?_
    have hw' := (Finset.mem_inter.1 hw).2
    have : (v, w) ∉ K := by
      rintro ⟨a', ha', hwa⟩
      have e : a' = y' := by
        by_contra hne'
        exact Finset.disjoint_left.1 (home_disj hS hne') hwa hw'
      subst e
      rcases ha' with h1 | h1 | h1
      · exact hna h1
      · exact hne h1.symm
      · exact D.not_anc_self _ h1
    rw [hxx (v, w) this]
  have h1 := s055_pr_condition_mul hp hp1 (K := K) H hH (fun x => Cl D n h S x y')
    (fun x x' hxx => Cl_congr fun u w _ ⟨a, ha, hw⟩ => hxx (u, w) ⟨a, Or.inr (Or.inr ha), hw⟩)
    G Fv hF (by positivity) (ε := (1 - p) ^ h) fun a ha => by
      show pr p (fun x => ∀ w ∈ a ∩ home D n S y', x (v, w) = false) ≤ _
      rw [Finset.inter_eq_left.2 ha.1, s055_pr_noSee]
      exact pow_le_pow_of_le_one hq0 (by linarith) ha.2
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) (h1.trans (mul_le_mul_of_nonneg_right
    (pr_inZ_le hp hp1 hS y v) (pow_nonneg hq0 _)))
  obtain ⟨hv, hv', hc, hc'⟩ := hx
  refine ⟨⟨hv, hc⟩, ⟨Cl_subset_home y', hc'⟩, ?_⟩
  show ∀ w ∈ _, _
  rw [Finset.inter_eq_left.2 (Cl_subset_home y')]
  exact (mem_Zof.1 hv').2

theorem pr_leaf_one {m : ℕ} (l t : F) :
    pr p (fun x => D.par l = some t ∧ ¬ D.HasCh l ∧
      m ≤ (Zs D n h S x t ∩ Wr D n S l).card ∧
      ∃ s, ∀ v ∈ Zs D n h S x t ∩ Wr D n S l, x (s, v) = false) ≤ n * (1 - p) ^ m := by
  have hq0 : 0 ≤ 1 - p := by linarith
  by_cases hl : D.par l = some t ∧ ¬ D.HasCh l
  swap
  · exact le_trans (le_of_eq_of_le (pr_congr fun x => by tauto) (le_of_eq pr_false))
      (by positivity)
  have ht : D.HasCh t := ⟨l, hl.1⟩
  let G : Finset (Fin n) → Prop := fun a => m ≤ (a ∩ Wr D n S l).card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∃ s, ∀ v ∈ a ∩ Wr D n S l, x (s, v) = false
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Zs D n h S x t ∩ Wr D n S l) ∧
    Fv (Zs D n h S x t ∩ Wr D n S l) x) fun x hx => ?_)
    (pr_condition hp hp1 (K := Kall D n S) (fun x => Zs D n h S x t ∩ Wr D n S l)
      (fun x y hxy => by rw [Zs_congr_Kall ht hxy]) G Fv (fun a x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · obtain ⟨-, -, hc, s, hs⟩ := hx
    refine ⟨?_, s, fun v hv => hs v (Finset.mem_inter.1 hv).1⟩
    show m ≤ (Zs D n h S x t ∩ Wr D n S l ∩ Wr D n S l).card
    rw [Finset.inter_assoc, Finset.inter_self]
    exact hc
  · refine exists_congr fun s => forall₂_congr fun v hv => ?_
    have hv' := (Finset.mem_inter.1 hv).2
    have : (s, v) ∉ Kall D n S := by
      rintro ⟨a', ha', hva⟩
      have hne : a' ≠ l := fun e => hl.2 (e ▸ ha')
      exact Finset.disjoint_left.1 (Wr_disj_home hne) hv' hva
    rw [hxx (s, v) this]
  · refine le_trans (pr_mono hp hp1 (B := fun x => ∃ s ∈ (univ : Finset (Fin n)),
      ∀ v ∈ a ∩ Wr D n S l, x (s, v) = false) fun x ⟨s, hs⟩ => ⟨s, mem_univ _, hs⟩) ?_
    refine (pr_exists_le hp hp1 _ _).trans ?_
    calc ∑ s : Fin n, pr p (fun x => ∀ v ∈ a ∩ Wr D n S l, x (s, v) = false)
        = ∑ _s : Fin n, (1 - p) ^ (a ∩ Wr D n S l).card :=
          Finset.sum_congr rfl fun s _ => s055_pr_noSee s _
      _ ≤ ∑ _s : Fin n, (1 - p) ^ m :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_of_le_one hq0 (by linarith) ha
      _ = _ := by simp

theorem pr_up_one {M : ℕ} (hM : 0 < M) (h2 : 2 * ((n : ℝ) * (1 - p) ^ h) ≤ M) (y r : F) :
    pr p (fun x => D.HasCh y ∧ h ≤ (Cl D n h S x y).card ∧
      M ≤ (Zs D n h S x y ∩ Wr D n S r).card) ≤ 4 * (n * (1 - p) ^ h) / (M : ℝ) ^ 2 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S y ∧ h ≤ a.card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    M ≤ ((Wr D n S r).filter fun u => ∀ w ∈ a ∩ home D n S y, x (u, w) = false).card
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Cl D n h S x y) ∧ Fv (Cl D n h S x y) x)
    fun x hx => ?_) (pr_condition hp hp1 (K := KA D n S y) (fun x => Cl D n h S x y)
      (fun x y hxy => Cl_congr_KA hxy) G Fv (fun a => dep_home hS y a _ fun x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · refine ⟨⟨Cl_subset_home y, hx.2.1⟩, ?_⟩
    show M ≤ _
    rw [Finset.inter_eq_left.2 (Cl_subset_home y), ← Zs_inter_Wr]
    exact hx.2.2
  · show M ≤ _ ↔ M ≤ _
    rw [Finset.filter_congr fun u _ => forall₂_congr fun w hw => by rw [hxx u w hw]]
  · show pr p (fun x => M ≤ ((Wr D n S r).filter
      fun u => ∀ w ∈ a ∩ home D n S y, x (u, w) = false).card) ≤ _
    rw [Finset.inter_eq_left.2 ha.1]
    refine s041_cheb_upper hp hp1 hM ?_ h2
    refine mul_le_mul (by exact_mod_cast (Finset.card_le_univ _).trans (by simp))
      (pow_le_pow_of_le_one hq0 (by linarith) ha.2) (pow_nonneg hq0 _) (Nat.cast_nonneg _)

theorem pr_root_one {B : ℕ} (r : F) :
    pr p (fun x => D.par r = none ∧ ¬ D.HasCh r ∧ B ≤ (Rest D n h S x r).card ∧
      ∃ s, ∀ v ∈ Rest D n h S x r, x (s, v) = false) ≤ n * (1 - p) ^ B := by
  have hq0 : 0 ≤ 1 - p := by linarith
  by_cases hr : D.par r = none ∧ ¬ D.HasCh r
  swap
  · exact le_trans (le_of_eq_of_le (pr_congr fun x => by tauto) (le_of_eq pr_false))
      (by positivity)
  let G : Finset (Fin n) → Prop := fun a => B ≤ (a ∩ Wr D n S r).card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∃ s, ∀ v ∈ a ∩ Wr D n S r, x (s, v) = false
  have hsub : ∀ x, Rest D n h S x r ∩ Wr D n S r = Rest D n h S x r := fun x =>
    Finset.inter_eq_left.2 (Finset.filter_subset _ _)
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Rest D n h S x r) ∧
    Fv (Rest D n h S x r) x) fun x hx => ?_)
    (pr_condition hp hp1 (K := Kall D n S) (fun x => Rest D n h S x r)
      (fun x y hxy => ?_) G Fv (fun a x x' hxx => ?_) (by positivity) fun a ha => ?_)
  · obtain ⟨-, -, hc, s, hs⟩ := hx
    refine ⟨by show B ≤ _; rw [hsub]; exact hc, s, ?_⟩
    show ∀ v ∈ _, _
    rw [hsub]; exact hs
  · unfold Rest
    exact Finset.filter_congr fun v _ => forall₂_congr fun y' hy' => by
      rw [Zs_congr_Kall hy' hxy]
  · refine exists_congr fun s => forall₂_congr fun v hv => ?_
    have hv' := (Finset.mem_inter.1 hv).2
    have : (s, v) ∉ Kall D n S := by
      rintro ⟨a', ha', hva⟩
      have hne : a' ≠ r := fun e => hr.2 (e ▸ ha')
      exact Finset.disjoint_left.1 (Wr_disj_home hne) hv' hva
    rw [hxx (s, v) this]
  · refine le_trans (pr_mono hp hp1 (B := fun x => ∃ s ∈ (univ : Finset (Fin n)),
      ∀ v ∈ a ∩ Wr D n S r, x (s, v) = false) fun x ⟨s, hs⟩ => ⟨s, mem_univ _, hs⟩) ?_
    refine (pr_exists_le hp hp1 _ _).trans ?_
    calc ∑ s : Fin n, pr p (fun x => ∀ v ∈ a ∩ Wr D n S r, x (s, v) = false)
        = ∑ _s : Fin n, (1 - p) ^ (a ∩ Wr D n S r).card :=
          Finset.sum_congr rfl fun s _ => s055_pr_noSee s _
      _ ≤ ∑ _s : Fin n, (1 - p) ^ B :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_of_le_one hq0 (by linarith) ha
      _ = _ := by simp

omit hS in
lemma pr_ex1_le {A : F → (Fin n × Fin n → Bool) → Prop} {ε : ℝ} (hA : ∀ a, pr p (A a) ≤ ε) :
    pr p (fun x => ∃ a, A a x) ≤ Fintype.card F * ε := by
  refine le_trans (pr_mono hp hp1 (B := fun x => ∃ a ∈ (univ : Finset F), A a x)
    fun x ⟨a, ha⟩ => ⟨a, mem_univ _, ha⟩) ((pr_exists_le hp hp1 _ _).trans ?_)
  refine (Finset.sum_le_sum fun a _ => hA a).trans (le_of_eq ?_)
  simp

omit hS in
lemma pr_ex2_le {A : F → F → (Fin n × Fin n → Bool) → Prop} {ε : ℝ}
    (hA : ∀ a b, pr p (A a b) ≤ ε) :
    pr p (fun x => ∃ a b, A a b x) ≤ (Fintype.card F : ℝ) ^ 2 * ε := by
  refine (pr_ex1_le hp hp1 fun a => pr_ex1_le hp hp1 (hA a)).trans (le_of_eq ?_)
  ring

/-- **The union bound** over the bad events. -/
theorem pr_bad_le {k m M B : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k) (hhk : h ≤ k)
    (hm : 0 < m) (hsz : ∀ c, 2 * (m : ℝ) ≤ (Wr D n S c).card * (1 - p) ^ k) (hM : 0 < M)
    (h2 : 2 * ((n : ℝ) * (1 - p) ^ h) ≤ M) :
    pr p (Bad D n h S m M B) ≤
      (Fintype.card F : ℝ) ^ 2 * (2 / m) + Fintype.card F * ((SS D n S).card * (1 - p) ^ h) +
      (Fintype.card F : ℝ) ^ 2 * (n * ((1 - p) ^ h * (1 - p) ^ h)) +
      (Fintype.card F : ℝ) ^ 2 * (n * (1 - p) ^ m) +
      (Fintype.card F : ℝ) ^ 2 * (4 * (n * (1 - p) ^ h) / (M : ℝ) ^ 2) +
      Fintype.card F * (n * (1 - p) ^ B) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have e1 : pr p (BadLT D n h S m) ≤ (Fintype.card F : ℝ) ^ 2 * (2 / m) :=
    pr_ex2_le hp hp1 fun t c => le_trans (pr_mono hp hp1 fun x hx => hx.2)
      (pr_LT_one hp hp1 hS hk hhk hm t c (hsz c))
  have e2 : pr p (BadHit D n h S) ≤ Fintype.card F * ((SS D n S).card * (1 - p) ^ h) :=
    pr_ex1_le hp hp1 fun y => pr_hit_one hp hp1 hS y
  have e3 : pr p (BadDisj D n h S) ≤
      (Fintype.card F : ℝ) ^ 2 * (n * ((1 - p) ^ h * (1 - p) ^ h)) := by
    refine pr_ex2_le hp hp1 fun y y' => ?_
    by_cases hc : y ≠ y' ∧ ¬ D.Anc y' y
    · refine le_trans (pr_mono hp hp1 (B := fun x => ∃ v ∈ (univ : Finset (Fin n)),
        v ∈ Zs D n h S x y ∧ v ∈ Zs D n h S x y' ∧ h ≤ (Cl D n h S x y).card ∧
          h ≤ (Cl D n h S x y').card) fun x ⟨_, _, v, hv⟩ => ⟨v, mem_univ _, hv⟩)
        ((pr_exists_le hp hp1 _ _).trans ?_)
      refine (Finset.sum_le_sum fun v _ => pr_disj_one hp hp1 hS hc.1 hc.2 v).trans
        (le_of_eq ?_)
      simp
    · refine le_trans (le_of_eq_of_le (pr_congr fun x => ?_) (le_of_eq pr_false))
        (by positivity)
      constructor
      · rintro ⟨h1, h2, -⟩; exact hc ⟨h1, h2⟩
      · exact False.elim
  have e4 : pr p (BadLeaf D n h S m) ≤ (Fintype.card F : ℝ) ^ 2 * (n * (1 - p) ^ m) :=
    pr_ex2_le hp hp1 fun l t => pr_leaf_one hp hp1 hS l t
  have e5 : pr p (BadUp D n h S M) ≤
      (Fintype.card F : ℝ) ^ 2 * (4 * (n * (1 - p) ^ h) / (M : ℝ) ^ 2) :=
    pr_ex2_le hp hp1 fun y r => pr_up_one hp hp1 hS hM h2 y r
  have e6 : pr p (BadRoot D n h S B) ≤ Fintype.card F * (n * (1 - p) ^ B) :=
    pr_ex1_le hp hp1 fun r => pr_root_one hp hp1 hS r
  unfold Bad
  have o1 := pr_or_le hp hp1 (BadLT D n h S m) fun x => BadHit D n h S x ∨ BadDisj D n h S x ∨
    BadLeaf D n h S m x ∨ BadUp D n h S M x ∨ BadRoot D n h S B x
  have o2 := pr_or_le hp hp1 (BadHit D n h S) fun x => BadDisj D n h S x ∨
    BadLeaf D n h S m x ∨ BadUp D n h S M x ∨ BadRoot D n h S B x
  have o3 := pr_or_le hp hp1 (BadDisj D n h S) fun x =>
    BadLeaf D n h S m x ∨ BadUp D n h S M x ∨ BadRoot D n h S B x
  have o4 := pr_or_le hp hp1 (BadLeaf D n h S m) fun x => BadUp D n h S M x ∨
    BadRoot D n h S B x
  have o5 := pr_or_le hp hp1 (BadUp D n h S M) (BadRoot D n h S B)
  linarith

omit hp hp1 in
/-- `Bad` does not look at the arrows inside the seeds without loops. -/
theorem bad_dependsOn (m M B : ℕ) :
    Random.DependsOn (Bad D n h S m M B)
      {e | ∃ y, D.IsSeed y ∧ ¬ RF y y ∧ e.1 ∈ S y ∧ e.2 ∈ S y}ᶜ := by
  intro x x' hxx
  have hag : ∀ v w, v ∉ SS D n S → x (v, w) = x' (v, w) := fun v w hv =>
    hxx (v, w) fun ⟨y, hy, _, hvy, _⟩ => hv (mem_SS.2 ⟨y, hy, hvy⟩)
  have eC : ∀ y, Cl D n h S x y = Cl D n h S x' y := fun y =>
    Cl_congr fun v w hv _ => hag v w hv
  have eZ : ∀ y, Zs D n h S x y = Zs D n h S x' y := fun y =>
    Zs_congr fun v w hv _ => hag v w hv
  have eR : ∀ r, Rest D n h S x r = Rest D n h S x' r := fun r => by
    unfold Rest; simp only [eZ]
  have hW : ∀ s v r, v ∈ Wr D n S r → x (s, v) = x' (s, v) := fun s v r hv =>
    hxx (s, v) fun ⟨y, hy, _, _, hvy⟩ => (mem_Wr.1 hv).2 (mem_SS.2 ⟨y, hy, hvy⟩)
  unfold Bad BadLT BadHit BadDisj BadLeaf BadUp BadRoot
  simp only [eC, eZ, eR]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl ?_))))
  · refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun s => and_congr_right fun hs => and_congr_right fun hcond =>
        forall₂_congr fun w hw => ?_
    rw [hxx (s, w) ?_]
    rintro ⟨y'', hy'', hl'', hs'', hw''⟩
    have hwh : w ∈ home D n S y := Cl_subset_home y hw
    have hwh'' : w ∈ home D n S y'' := by
      simp only [home, hy''.1, s041_if_pos hy'']; exact hw''
    have e : y = y'' := by
      by_contra hne
      exact Finset.disjoint_left.1 (home_disj hS hne) hwh hwh''
    subst e
    exact hcond hl'' hs''
  · refine exists_congr fun l => exists_congr fun t => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => exists_congr fun s =>
        forall₂_congr fun v hv => by rw [hW s v l (Finset.mem_inter.1 hv).2]
  · refine exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun s => forall₂_congr fun v hv => by
        rw [hW s v r (Finset.mem_filter.1 hv).1]

/-- **S43 = Lemma 7.9, in the book's conditional form**: for given disjoint seeds of size `k`,
`Pr(the seeds without loops are independent, and no ℱ-partition) ≤
Pr(the seeds without loops are independent) · Pr(Bad)`. -/
theorem pr_indep_not_maps_le {k m M B : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k)
    (h1 : 1 ≤ h) (hhk : h ≤ k) (hhm : h ≤ m)
    (hB : ∀ r, B ≤ (Wr D n S r).card - Fintype.card F * M) (hn : 0 < n) :
    pr p (fun x => Indep D n S x ∧ ¬ MapsOnto (rel fun u v => x (u, v)) RF) ≤
      pr p (Indep D n S) * pr p (Bad D n h S m M B) := by
  have hI : Random.DependsOn (Indep D n S)
      {e | ∃ y, D.IsSeed y ∧ ¬ RF y y ∧ e.1 ∈ S y ∧ e.2 ∈ S y} := by
    intro x x' hxx
    exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hl =>
      forall₂_congr fun s hs => forall₂_congr fun w hw => by
        rw [hxx (s, w) ⟨y, hy, hl, hs, hw⟩]
  rw [← pr_and hI (bad_dependsOn hS m M B) disjoint_compl_right]
  refine pr_mono hp hp1 fun x ⟨hind, hnm⟩ => ⟨hind, ?_⟩
  by_contra hnb
  exact hnm (mapsOnto_of_good (good_of_not_bad hk hS h1 hhk hhm hB hind hnb) hn)

end Modal.S041
