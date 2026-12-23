import Maths.Random.S044CBack

/-!
# S44 (monograph Theorem 7.10) in general: the bounds for the construction with one seed of
another size

* `s044c_pr_bad_le`: `pr_bad_le` of Lemma 43 when every seed has size `≤ k` (not `= k`); the
  only change is in the Chebyshev bound for `|Z t ∩ W_c|`, which needs `|C t| ≤ k`.
* `s044c_pr_badC_le`: the extra bad events of the special seed point `c`:
  `|SS| q^{|S c|} + |ℱ| n q^{|S c|} q^h + |ℱ| · 4 n q^{|S c|} / M²`.
* `s044c_badC_dependsOn`: they do not look at the arrows inside the seeds without loops.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
  {RF : F → F → Prop} {D : ForestData RF} {n h : ℕ} {S : F → Finset (Fin n)} {p : ℝ}

lemma s044c_Cl_card_le {k : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card ≤ k) (hhk : h ≤ k)
    (x : Fin n × Fin n → Bool) (y : F) : (Cl D n h S x y).card ≤ k := by
  rcases hpy : D.par y with _ | t
  · rw [Cl_root hpy]
    split_ifs with hs
    · exact hk y hs
    · simp
  · exact (Cl_inner_card_le hpy).trans hhk

variable (hp : 0 ≤ p) (hp1 : p ≤ 1) (hS : SeedsDisj D S)
include hp hp1 hS

theorem s044c_pr_LT_one {k m : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card ≤ k) (hhk : h ≤ k)
    (hm : 0 < m) (t c : F) (hsz : 2 * (m : ℝ) ≤ (Wr D n S c).card * (1 - p) ^ k) :
    pr p (fun x => (Zs D n h S x t ∩ Wr D n S c).card < m) ≤ 2 / m := by
  have hq0 : 0 ≤ 1 - p := by linarith
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S t ∧ a.card ≤ k
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ((Wr D n S c).filter fun u => ∀ w ∈ a ∩ home D n S t, x (u, w) = false).card < m
  refine le_trans (pr_mono hp hp1 (B := fun x => G (Cl D n h S x t) ∧ Fv (Cl D n h S x t) x)
    fun x hx => ?_) (pr_condition hp hp1 (K := KA D n S t) (fun x => Cl D n h S x t)
      (fun x y hxy => Cl_congr_KA hxy) G Fv (fun a => dep_home hS t a _ fun x x' hxx => ?_)
      (by positivity) fun a ha => ?_)
  · refine ⟨⟨Cl_subset_home t, s044c_Cl_card_le hk hhk x t⟩, ?_⟩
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

/-- **The union bound** over the bad events, for seeds of size at most `k`. -/
theorem s044c_pr_bad_le {k m M B : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card ≤ k) (hhk : h ≤ k)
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
      (s044c_pr_LT_one hp hp1 hS hk hhk hm t c (hsz c))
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

/-- `Pr(v ∈ Z c, v ∈ Z y', |C y'| ≥ h) ≤ q^{|S c|} q^h` for the seed point `c` and `y' ≠ c`. -/
theorem s044c_pr_disjC_one {c y' : F} (hc : D.IsSeed c) (hne : y' ≠ c) (v : Fin n) :
    pr p (fun x => v ∈ Zs D n h S x c ∧ v ∈ Zs D n h S x y' ∧ h ≤ (Cl D n h S x y').card) ≤
      (1 - p) ^ (S c).card * (1 - p) ^ h := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hhc : home D n S c = S c := by simp only [home, hc.1, s041_if_pos hc]
  let K : Set (Fin n × Fin n) := {e | ∃ a, (a = c ∨ D.Anc a y') ∧ e.2 ∈ home D n S a}
  let H : (Fin n × Fin n → Bool) → Prop := fun x => ∀ w ∈ S c, x (v, w) = false
  let G : Finset (Fin n) → Prop := fun a => a ⊆ home D n S y' ∧ h ≤ a.card
  let Fv : Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    ∀ w ∈ a ∩ home D n S y', x (v, w) = false
  have hH : Random.DependsOn H K := fun x x' hxx =>
    forall₂_congr fun w hw => by rw [hxx (v, w) ⟨c, Or.inl rfl, hhc ▸ hw⟩]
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
      rcases ha' with h1 | h1
      · exact hne h1
      · exact D.not_anc_self _ h1
    rw [hxx (v, w) this]
  have h1 := s055_pr_condition_mul hp hp1 (K := K) H hH (fun x => Cl D n h S x y')
    (fun x x' hxx => Cl_congr fun u w _ ⟨a, ha, hw⟩ => hxx (u, w) ⟨a, Or.inr ha, hw⟩)
    G Fv hF (by positivity) (ε := (1 - p) ^ h) fun a ha => by
      show pr p (fun x => ∀ w ∈ a ∩ home D n S y', x (v, w) = false) ≤ _
      rw [Finset.inter_eq_left.2 ha.1, s055_pr_noSee]
      exact pow_le_pow_of_le_one hq0 (by linarith) ha.2
  have hHp : pr p H = (1 - p) ^ (S c).card := s055_pr_noSee v (S c)
  rw [hHp] at h1
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) h1
  obtain ⟨hv, hv', hc'⟩ := hx
  refine ⟨?_, ⟨Cl_subset_home y', hc'⟩, ?_⟩
  · have := (mem_Zof.1 hv).2
    rw [Cl_seed hc] at this
    exact this
  · show ∀ w ∈ _, _
    rw [Finset.inter_eq_left.2 (Cl_subset_home y')]
    exact (mem_Zof.1 hv').2

/-- **The extra bad events of `c`.** -/
theorem s044c_pr_badC_le {c : F} (hc : D.IsSeed c) {M : ℕ} (hM : 0 < M)
    (h2 : 2 * ((n : ℝ) * (1 - p) ^ (S c).card) ≤ M) :
    pr p (s044c_BadC D n h S c M) ≤
      (SS D n S).card * (1 - p) ^ (S c).card +
      Fintype.card F * (n * ((1 - p) ^ (S c).card * (1 - p) ^ h)) +
      Fintype.card F * (4 * (n * (1 - p) ^ (S c).card) / (M : ℝ) ^ 2) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have e1 : pr p (fun x => ∃ s ∈ SS D n S, ∀ w ∈ S c, x (s, w) = false) ≤
      (SS D n S).card * (1 - p) ^ (S c).card := by
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun s _ => s055_pr_noSee s (S c), Finset.sum_const, nsmul_eq_mul]
  have e2 : pr p (fun x => ∃ y', y' ≠ c ∧ ∃ v, v ∈ Zs D n h S x c ∧ v ∈ Zs D n h S x y' ∧
      h ≤ (Cl D n h S x y').card) ≤
      Fintype.card F * (n * ((1 - p) ^ (S c).card * (1 - p) ^ h)) := by
    refine pr_ex1_le hp hp1 fun y' => ?_
    by_cases hne : y' = c
    · refine le_trans (le_of_eq_of_le (pr_congr fun x => ?_) (le_of_eq pr_false))
        (by positivity)
      exact ⟨fun h' => h'.1 hne, False.elim⟩
    refine le_trans (pr_mono hp hp1 (B := fun x => ∃ v ∈ (univ : Finset (Fin n)),
      v ∈ Zs D n h S x c ∧ v ∈ Zs D n h S x y' ∧ h ≤ (Cl D n h S x y').card)
      fun x ⟨_, v, hv⟩ => ⟨v, mem_univ _, hv⟩) ((pr_exists_le hp hp1 _ _).trans ?_)
    refine (Finset.sum_le_sum fun v _ => s044c_pr_disjC_one hp hp1 hS hc hne v).trans
      (le_of_eq ?_)
    simp
  have e3 : pr p (fun x => ∃ r, M ≤ (Zs D n h S x c ∩ Wr D n S r).card) ≤
      Fintype.card F * (4 * (n * (1 - p) ^ (S c).card) / (M : ℝ) ^ 2) := by
    refine pr_ex1_le hp hp1 fun r => ?_
    have e : ∀ x, Zs D n h S x c ∩ Wr D n S r =
        (Wr D n S r).filter fun u => ∀ w ∈ S c, x (u, w) = false := fun x => by
      rw [Zs_inter_Wr, Cl_seed hc]
    rw [pr_congr fun x => by rw [e x]]
    refine s041_cheb_upper hp hp1 hM ?_ h2
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  unfold s044c_BadC
  have o1 := pr_or_le hp hp1 (fun x => ∃ s ∈ SS D n S, ∀ w ∈ S c, x (s, w) = false)
    fun x => (∃ y', y' ≠ c ∧ ∃ v, v ∈ Zs D n h S x c ∧ v ∈ Zs D n h S x y' ∧
      h ≤ (Cl D n h S x y').card) ∨ (∃ r, M ≤ (Zs D n h S x c ∩ Wr D n S r).card)
  have o2 := pr_or_le hp hp1 (fun x => ∃ y', y' ≠ c ∧ ∃ v, v ∈ Zs D n h S x c ∧
      v ∈ Zs D n h S x y' ∧ h ≤ (Cl D n h S x y').card)
    fun x => ∃ r, M ≤ (Zs D n h S x c ∩ Wr D n S r).card
  linarith

omit hp hp1 in
/-- The extra bad events do not look at the arrows inside the seeds without loops (`c` has a
loop). -/
theorem s044c_badC_dependsOn {c : F} (hc : D.IsSeed c) (hcl : RF c c) (M : ℕ) :
    Random.DependsOn (s044c_BadC D n h S c M)
      {e | ∃ y, D.IsSeed y ∧ ¬ RF y y ∧ e.1 ∈ S y ∧ e.2 ∈ S y}ᶜ := by
  intro x x' hxx
  have hag : ∀ v w, v ∉ SS D n S → x (v, w) = x' (v, w) := fun v w hv =>
    hxx (v, w) fun ⟨y, hy, _, hvy, _⟩ => hv (mem_SS.2 ⟨y, hy, hvy⟩)
  have eC : ∀ y, Cl D n h S x y = Cl D n h S x' y := fun y =>
    Cl_congr fun v w hv _ => hag v w hv
  have eZ : ∀ y, Zs D n h S x y = Zs D n h S x' y := fun y =>
    Zs_congr fun v w hv _ => hag v w hv
  unfold s044c_BadC
  simp only [eC, eZ]
  refine or_congr ?_ Iff.rfl
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun w hw => ?_
  rw [hxx (s, w) ?_]
  rintro ⟨y'', hy'', hl'', -, hw''⟩
  have e : c = y'' := by
    by_contra hne
    exact Finset.disjoint_left.1 (hS c y'' hc hy'' hne) hw hw''
  subst e
  exact hl'' hcl

end Modal.S044C
