import Maths.Random.S008Seeds

/-!
# S40 (monograph Lemma 7.5): the probabilities, for given seeds

For fixed disjoint seeds `S_i` of sizes `k_i` with `μ_i = |(⋃S)ᶜ| q^{k_i}`:
* `pr_not_stageA_le`: (A0) fails, two classes meet, or some `| |C_i| - μ_i | ≥ μ_i/4`, with
  probability at most `ε_A = ∑_{i,j} k_i q^{k_j} + ∑_{i,j} n q^{k_i + k_j} + ∑_i 16/μ_i`
  (union bounds and Chebyshev, `s055_cheb_rows`);
* `pr_not_Bev_le`: for a fixed family `C` of good classes, (B2), (B3) or (B5) fails with
  probability at most `ε_B` (union bounds, and independence over the candidates of (B5));
* `pr_seeds_fail_le`: conditioning on the arrows that end in `⋃S` (`pr_condition`), the
  construction fails with probability at most `ε_A + ε_B`.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : ℝ} {n : ℕ}

/-- **No candidate has its pattern**, with the coordinates of each candidate given as a finite
set. -/
theorem s008_pr_none_fin (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {κ : Type*} (Z : Finset κ)
    (K : κ → Finset (Fin n × Fin n)) (b : κ → Fin n × Fin n → Bool)
    (hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (K z) (K z')) {δ : ℝ}
    (hδ : ∀ z ∈ Z, δ ≤ ∏ i ∈ K z, af p (b z i)) :
    pr p (fun x => ∀ z ∈ Z, ¬ ∀ i ∈ K z, x i = b z i) ≤ (1 - δ) ^ Z.card := by
  classical
  have hdep : ∀ z ∈ Z, Modal.Random.DependsOn
      (fun x : Fin n × Fin n → Bool => ¬ ∀ i ∈ K z, x i = b z i) (↑(K z) : Set _) :=
    fun z _ x y hxy => not_congr (forall₂_congr fun i hi => by rw [hxy i hi])
  have hd : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
      Disjoint (↑(K z) : Set (Fin n × Fin n)) (↑(K z') : Set _) := fun z hz z' hz' h =>
    Finset.disjoint_coe.2 (hdisj z hz z' hz' h)
  rw [pr_forall_finset Z _ _ hdep hd]
  calc ∏ z ∈ Z, pr p (fun x => ¬ ∀ i ∈ K z, x i = b z i) ≤ ∏ _z ∈ Z, (1 - δ) := by
        refine Finset.prod_le_prod₀ (fun z _ => pr_nonneg hp0 hp1 _) fun z hz => ?_
        have h1 := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool => ∀ i ∈ K z, x i = b z i)
        rw [pr_allEq] at h1
        have := hδ z hz
        linarith
    _ = _ := Finset.prod_const _

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ} {RF : F → F → Prop} [DecidableRel RF]
  {D : InSeedData F a}

/-- The mean size of `C_i`. -/
noncomputable def mu (p : ℝ) (Ss : Fin a → Finset (Fin n)) (i : Fin a) : ℝ :=
  ((SU Ss)ᶜ.card : ℝ) * (1 - p) ^ (Ss i).card

/-- Stage A succeeds: (A0), the classes are disjoint, and their sizes are within `μ_i/4`. -/
def StageA (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (p : ℝ)
    (Ss : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  A0 D RF Ss x ∧ (∀ i j, i ≠ j → Disjoint (Cl Ss x i) (Cl Ss x j)) ∧
    ∀ i, |((Cl Ss x i).card : ℝ) - mu p Ss i| < mu p Ss i / 4

/-- The bound of stage A. -/
noncomputable def epsA (p : ℝ) (Ss : Fin a → Finset (Fin n)) : ℝ :=
  ∑ i, ∑ j, ((Ss i).card : ℝ) * (1 - p) ^ (Ss j).card +
  ∑ i, ∑ j, (n : ℝ) * (1 - p) ^ ((Ss i).card + (Ss j).card) + ∑ i, 16 / mu p Ss i

lemma not_sees_iff {x : Fin n × Fin n → Bool} {u : Fin n} {T : Finset (Fin n)} :
    (¬ ∃ v ∈ T, x (u, v) = true) ↔ ∀ v ∈ T, x (u, v) = false := by simp

/-- **Stage A.** -/
theorem pr_not_stageA_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Ss : Fin a → Finset (Fin n))
    (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j)) (hμ : ∀ i, 0 < mu p Ss i) :
    pr p (fun x => ¬ StageA D RF p Ss x) ≤ epsA p Ss := by
  classical
  have hsplit : ∀ x, ¬ StageA D RF p Ss x →
      (∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)),
        ∃ u ∈ Ss i, ¬ ∃ v ∈ Ss j, x (u, v) = true) ∨
      ((∃ i ∈ (univ : Finset (Fin a)), ∃ j ∈ (univ : Finset (Fin a)).erase i,
        ∃ u ∈ (univ : Finset (Fin n)), ∀ v ∈ Ss i ∪ Ss j, x (u, v) = false) ∨
      ∃ i ∈ (univ : Finset (Fin a)), mu p Ss i / 4 ≤ |((Cl Ss x i).card : ℝ) - mu p Ss i|) := by
    intro x hx
    simp only [StageA, not_and_or, not_forall, not_lt] at hx
    rcases hx with h | h | h
    · left
      simp only [A0, not_forall] at h
      obtain ⟨i, j, -, u, hu, hn⟩ := h
      exact ⟨i, mem_univ _, j, mem_univ _, u, hu, hn⟩
    · right; left
      obtain ⟨i, j, hij, hd⟩ := h
      obtain ⟨u, hui, huj⟩ := Finset.not_disjoint_iff.1 hd
      refine ⟨i, mem_univ _, j, Finset.mem_erase.2 ⟨hij.symm, mem_univ _⟩, u, mem_univ _,
        fun v hv => ?_⟩
      rcases Finset.mem_union.1 hv with hv | hv
      · exact (mem_Cl.1 hui).2 v hv
      · exact (mem_Cl.1 huj).2 v hv
    · right; right
      obtain ⟨i, hi⟩ := h
      exact ⟨i, mem_univ _, hi⟩
  refine (pr_mono hp0 hp1 hsplit).trans ((pr_or_le hp0 hp1 _ _).trans ?_)
  refine (add_le_add le_rfl (pr_or_le hp0 hp1 _ _)).trans ?_
  unfold epsA
  rw [← add_assoc]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact s055_pr_exists_noSee hp0 hp1 (Ss i) (Ss j)
  · refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (pr_exists_le hp0 hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset i univ) fun j _ _ => by positivity)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    refine (pr_exists_le hp0 hp1 _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun u _ => s055_pr_noSee u (Ss i ∪ Ss j),
      Finset.card_union_of_disjoint (hdS i j hij)]
    simp
  · refine (pr_exists_le hp0 hp1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h := s055_cheb_rows (p := p) hp0 hp1 (SU Ss)ᶜ (Ss i) (s := mu p Ss i / 4)
      (by have := hμ i; positivity)
    have e : mu p Ss i / (mu p Ss i / 4) ^ 2 = 16 / mu p Ss i := by
      have := (hμ i).ne'; field_simp; ring
    unfold mu at h e ⊢
    refine (le_of_eq_of_le ?_ h).trans (le_of_eq e)
    rfl

/-! ## Stage B, for given classes -/

/-- The classes are good: outside `⋃S`, pairwise disjoint, sizes within `μ_i/4`. -/
def GoodC (p : ℝ) (Ss : Fin a → Finset (Fin n)) (C : Fin a → Finset (Fin n)) : Prop :=
  (∀ i, C i ⊆ (SU Ss)ᶜ) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ i, |((C i).card : ℝ) - mu p Ss i| < mu p Ss i / 4

/-- The bound of stage B. -/
noncomputable def epsB (D : InSeedData F a) (p : ℝ) (Ss : Fin a → Finset (Fin n))
    (l2 l3 l5 l6 : ℝ) : ℝ :=
  a * ((SU Ss).card + ∑ i, 5 / 4 * mu p Ss i) * (1 - p) ^ l2 + n * a * (1 - p) ^ l3 +
    n * D.nb * Real.exp (-((1 - p) ^ l5 * p ^ (a + 1)) * l6)

lemma qpow_le_rpow (hp0 : 0 ≤ p) (hp1 : p < 1) {m : ℕ} {l : ℝ} (h : l ≤ m) :
    (1 - p) ^ m ≤ (1 - p) ^ l := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) h

lemma mem_Zs' {C : Fin a → Finset (Fin n)} {x : Fin n × Fin n → Bool} {u : Fin n} {i : Fin a} :
    i ∈ Zs C x u ↔ ∀ c ∈ C i, x (u, c) = false := by simp [Zs]

lemma Zs_congr {C : Fin a → Finset (Fin n)} {x y : Fin n × Fin n → Bool} {z : Fin n}
    (h : ∀ i, ∀ c ∈ C i, x (z, c) = y (z, c)) : Zs C x z = Zs C y z := by
  ext i
  simp only [mem_Zs']
  exact forall₂_congr fun c hc => by rw [h i c hc]

/-- Stage B depends only on the arrows that do not end in `⋃S`. -/
lemma Bev_dependsOn (Ss : Fin a → Finset (Fin n)) (C : Fin a → Finset (Fin n))
    (hC : ∀ i, C i ⊆ (SU Ss)ᶜ) :
    Modal.Random.DependsOn (Bev D RF Ss C) {i | i.2 ∈ SU Ss}ᶜ := by
  intro x y hxy
  have hout : ∀ u v, v ∉ SU Ss → x (u, v) = y (u, v) := fun u v hv => hxy (u, v) hv
  have hC' : ∀ u i, ∀ c ∈ C i, x (u, c) = y (u, c) := fun u i c hc =>
    hout u c (Finset.mem_compl.1 (hC i hc))
  unfold Bev
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact forall₂_congr fun u _ => forall_congr' fun i =>
      exists_congr fun v => and_congr_right fun hv => by rw [hC' u i v hv]
  · exact forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ =>
      forall₂_congr fun i _ => exists_congr fun v => and_congr_right fun hv => by
        rw [hC' u i v hv]
  · refine forall_congr' fun u => forall_congr' fun b => exists_congr fun z =>
      and_congr_right fun _ => and_congr_right fun hz => and_congr_right fun _ =>
        and_congr_right fun _ => ?_
    rw [hout u z hz, Zs_congr (fun i c hc => hC' z i c hc)]

open Classical in
/-- A point of `C_i` (when non-empty). -/
noncomputable def cstar (C : Fin a → Finset (Fin n)) (u : Fin n) (i : Fin a) : Fin n :=
  if h : (C i).Nonempty then h.choose else u

/-- The coordinates of a candidate `z` of (B5) for `u` and `b`. -/
noncomputable def Kz (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (C : Fin a → Finset (Fin n)) (u : Fin n) (b : D.Bk) (z : Fin n) : Finset (Fin n × Fin n) :=
  ((((D.missed RF b.1).biUnion C) ∪
    (univ.filter fun i => i ∉ D.missed RF b.1).image (cstar C u)).image fun c => (z, c)) ∪
    {(u, z)}

/-- The prescribed values: no arrow into the missed classes, the other arrows present. -/
noncomputable def bvz (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (C : Fin a → Finset (Fin n)) (b : D.Bk) (i : Fin n × Fin n) : Bool :=
  !decide (i.2 ∈ (D.missed RF b.1).biUnion C)

lemma prod_af_split (K : Finset (Fin n × Fin n)) (bv : Fin n × Fin n → Bool) :
    ∏ i ∈ K, af p (bv i) =
      p ^ (K.filter fun i => bv i = true).card * (1 - p) ^ (K.filter fun i => ¬ bv i = true).card
      := by
  rw [← Finset.prod_filter_mul_prod_filter_not K (fun i => bv i = true)]
  congr 1
  · rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
    simp [af]
  · rw [Finset.prod_congr rfl fun i hi => by
      rw [Bool.eq_false_iff.2 (Finset.mem_filter.1 hi).2]]
    simp [af]

/-- **Stage B** for good classes. -/
theorem pr_not_Bev_le (hp0 : 0 < p) (hp1 : p < 1) (Ss : Fin a → Finset (Fin n))
    (C : Fin a → Finset (Fin n)) (hC : GoodC p Ss C) {l2 l3 l5 l6 : ℝ}
    (h2 : ∀ i, l2 ≤ 3 / 4 * mu p Ss i) (h3 : ∀ i ∉ D.Iset RF, l3 ≤ 3 / 4 * mu p Ss i)
    (h5 : ∑ i ∈ D.Iset RF, 5 / 4 * mu p Ss i ≤ l5) (h5' : 0 ≤ l5)
    (h6 : l6 ≤ ((n / (D.nb + 1) : ℕ) : ℝ) - (SU Ss).card - ∑ i, 5 / 4 * mu p Ss i - 1) :
    pr p (fun x => ¬ Bev D RF Ss C x) ≤ epsB D p Ss l2 l3 l5 l6 := by
  classical
  obtain ⟨hCS, hCd, hCs⟩ := hC
  have hq0 : 0 < 1 - p := by linarith
  have hlo : ∀ i, 3 / 4 * mu p Ss i ≤ (C i).card := fun i => by
    have := (abs_lt.1 (hCs i)).1; linarith
  have hhi : ∀ i, ((C i).card : ℝ) ≤ 5 / 4 * mu p Ss i := fun i => by
    have := (abs_lt.1 (hCs i)).2; linarith
  have hCU : ((CU C).card : ℝ) ≤ ∑ i, 5 / 4 * mu p Ss i := by
    have : (CU C).card ≤ ∑ i, (C i).card := Finset.card_biUnion_le
    calc ((CU C).card : ℝ) ≤ ∑ i, ((C i).card : ℝ) := by exact_mod_cast this
      _ ≤ _ := Finset.sum_le_sum fun i _ => hhi i
  have hsplit : ∀ x, ¬ Bev D RF Ss C x →
      ((∃ i ∈ (univ : Finset (Fin a)), ∃ u ∈ SU Ss ∪ CU C, ¬ ∃ v ∈ C i, x (u, v) = true) ∨
      (∃ i ∈ (univ.filter fun i => i ∉ D.Iset RF), ∃ u ∈ (univ : Finset (Fin n)),
        ¬ ∃ v ∈ C i, x (u, v) = true)) ∨
      ∃ u ∈ (univ : Finset (Fin n)), ∃ b ∈ (univ : Finset D.Bk),
        ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
          ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i := by
    intro x hx
    simp only [Bev, not_and_or] at hx
    rcases hx with h | h | h
    · left; left
      push Not at h
      obtain ⟨u, hu, i, hi⟩ := h
      exact ⟨i, mem_univ _, u, hu, by simpa using hi⟩
    · left; right
      push Not at h
      obtain ⟨u, -, -, i, hi, hn⟩ := h
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, u, mem_univ _, by simpa using hn⟩
    · right
      push Not at h
      obtain ⟨u, b, hb⟩ := h
      refine ⟨u, mem_univ _, b, mem_univ _, fun z hz hpat => ?_⟩
      have hzu := Finset.ne_of_mem_erase hz
      have hz' := Finset.mem_of_mem_erase hz
      simp only [Finset.mem_sdiff] at hz'
      obtain ⟨⟨hzW, hzS⟩, hzC⟩ := hz'
      have hzCJ : z ∉ (D.missed RF b.1).biUnion C := fun h =>
        hzC (by
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
          exact Finset.mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
      refine hb z hzW hzS hzC hzu ?_ ?_
      · have := hpat (u, z) (by simp [Kz])
        simpa [bvz, hzCJ] using this
      · ext i
        rw [mem_Zs']
        constructor
        · intro hi
          by_contra him
          have hne : (C i).Nonempty := by
            have := hlo i
            have hμ : 0 < (C i).card := by
              have hm := hCs i
              have : (0 : ℝ) < (C i).card := by
                have h0 := abs_nonneg (((C i).card : ℝ) - mu p Ss i)
                linarith [(abs_lt.1 hm).1]
              exact_mod_cast this
            exact Finset.card_pos.1 hμ
          have hcs : cstar C u i ∈ C i := by
            simp only [cstar, dite_eq_left_of_eq_true (eq_true hne)]; exact hne.choose_spec
          have hnot : cstar C u i ∉ (D.missed RF b.1).biUnion C := by
            intro h
            obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.1 h
            have hij : i ≠ j := fun e => him (e ▸ hj)
            exact Finset.disjoint_left.1 (hCd i j hij) hcs hcj
          have := hpat (z, cstar C u i) (by
            simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
            left
            exact ⟨cstar C u i, Or.inr ⟨i, Finset.mem_filter.2 ⟨mem_univ _, him⟩, rfl⟩, rfl⟩)
          rw [hi _ hcs] at this
          simp [bvz, hnot] at this
        · intro hi c hc
          have hcJ : c ∈ (D.missed RF b.1).biUnion C := Finset.mem_biUnion.2 ⟨i, hi, hc⟩
          have := hpat (z, c) (by
            simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
            exact Or.inl ⟨c, Or.inl hcJ, rfl⟩)
          simpa [bvz, hcJ] using this
  have hp := hp0.le
  have hp1' := hp1.le
  refine (pr_mono hp hp1' hsplit).trans ((pr_or_le hp hp1' _ _).trans ?_)
  refine (add_le_add (pr_or_le hp hp1' _ _) le_rfl).trans ?_
  unfold epsB
  have hql2 : ∀ i, (1 - p) ^ (C i).card ≤ (1 - p) ^ l2 := fun i =>
    qpow_le_rpow hp hp1 ((h2 i).trans (hlo i))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- (B2)
    refine (pr_exists_le hp hp1' _ _).trans ?_
    calc ∑ i, pr p (fun x => ∃ u ∈ SU Ss ∪ CU C, ¬ ∃ v ∈ C i, x (u, v) = true)
        ≤ ∑ _i : Fin a, (((SU Ss).card : ℝ) + ∑ i, 5 / 4 * mu p Ss i) * (1 - p) ^ l2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (s055_pr_exists_noSee hp hp1' (SU Ss ∪ CU C) (C i)).trans ?_
          have hc : ((SU Ss ∪ CU C).card : ℝ) ≤ (SU Ss).card + ∑ i, 5 / 4 * mu p Ss i := by
            have : (SU Ss ∪ CU C).card ≤ (SU Ss).card + (CU C).card := Finset.card_union_le _ _
            have : ((SU Ss ∪ CU C).card : ℝ) ≤ (SU Ss).card + (CU C).card := by
              exact_mod_cast this
            linarith
          exact mul_le_mul hc (hql2 i) (pow_nonneg hq0.le _) (by
            have := Nat.cast_nonneg (α := ℝ) (SU Ss ∪ CU C).card; linarith)
      _ = _ := by simp; ring
  · -- (B3)
    refine (pr_exists_le hp hp1' _ _).trans ?_
    calc ∑ i ∈ univ.filter (fun i => i ∉ D.Iset RF),
          pr p (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ ∃ v ∈ C i, x (u, v) = true)
        ≤ ∑ _i ∈ univ.filter (fun i => i ∉ D.Iset RF), (n : ℝ) * (1 - p) ^ l3 := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (s055_pr_exists_noSee hp hp1' univ (C i)).trans ?_
          rw [Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (qpow_le_rpow hp hp1
            ((h3 i (Finset.mem_filter.1 hi).2).trans (hlo i))) (Nat.cast_nonneg _)
      _ ≤ ∑ _i : Fin a, (n : ℝ) * (1 - p) ^ l3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ = _ := by simp; ring
  · -- (B5)
    set δ := (1 - p) ^ l5 * p ^ (a + 1) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    refine (pr_exists_le hp hp1' _ _).trans ?_
    have hterm : ∀ (u : Fin n) (b : D.Bk), pr p (fun x =>
        ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
        ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i) ≤ Real.exp (-δ * l6) := by
      intro u b
      set Z := ((Wb D n b \ SU Ss) \ CU C).erase u
      refine (s008_pr_none_fin hp hp1' Z (Kz D RF C u b) (fun _ => bvz D RF C b) ?_
        (δ := δ) ?_).trans ?_
      · intro z hz z' hz' hzz
        have hzu := Finset.ne_of_mem_erase hz
        refine Finset.disjoint_left.2 fun i hi hi' => ?_
        simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi hi'
        have hzu' := Finset.ne_of_mem_erase hz'
        rcases hi with ⟨c, -, rfl⟩ | rfl <;> rcases hi' with ⟨c', -, h⟩ | h <;>
          simp only [Prod.mk.injEq] at h <;> first
          | exact hzz h.1 | exact hzz h.1.symm | exact hzz h.2 | exact hzz h.2.symm
          | exact hzu h.1 | exact hzu h.1.symm | exact hzu' h.1 | exact hzu' h.1.symm
      · intro z hz
        have hzu := Finset.ne_of_mem_erase hz
        rw [prod_af_split]
        set CJ := (D.missed RF b.1).biUnion C
        set Ds := (univ.filter fun i => i ∉ D.missed RF b.1).image (cstar C u)
        have ht : ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true).card ≤ a + 1 := by
          have hsub : ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true) ⊆
              (Ds.image fun c => (z, c)) ∪ {(u, z)} := by
            intro i hi
            simp only [Finset.mem_filter, Kz, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hi
            obtain ⟨hi, hv⟩ := hi
            rcases hi with ⟨c, hc, rfl⟩ | rfl
            · rcases hc with hc | hc
              · simp [bvz, hc] at hv
              · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, by
                  simp only [Ds, Finset.mem_image, Finset.mem_filter]; exact hc, rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          rw [Finset.card_singleton]
          have h1 : (Ds.image fun c => (z, c)).card ≤ Ds.card := Finset.card_image_le
          have h2 : Ds.card ≤ a := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
            (by simp))
          omega
        have hf : ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card ≤ CJ.card := by
          have hsub : ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true) ⊆
              CJ.image fun c => (z, c) := by
            intro i hi
            simp only [Finset.mem_filter, Kz, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hi
            obtain ⟨hi, hv⟩ := hi
            rcases hi with ⟨c, -, rfl⟩ | rfl
            · exact Finset.mem_image.2 ⟨c, by simpa [bvz, CJ] using hv, rfl⟩
            · exfalso
              have hzC := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hz)).2
              have hzJ : z ∈ CJ := by simpa [bvz, CJ] using hv
              obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hzJ
              exact hzC (Finset.mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hCJ : (CJ.card : ℝ) ≤ l5 := by
          have h1 : CJ.card ≤ ∑ i ∈ D.missed RF b.1, (C i).card := Finset.card_biUnion_le
          have h3 : D.missed RF b.1 ⊆ D.Iset RF := by
            intro i hi
            simp only [InSeedData.missed, InSeedData.Iset, Finset.mem_filter, mem_univ,
              true_and] at hi ⊢
            exact ⟨b.1, b.2, hi⟩
          calc (CJ.card : ℝ) ≤ ∑ i ∈ D.missed RF b.1, ((C i).card : ℝ) := by exact_mod_cast h1
            _ ≤ ∑ i ∈ D.missed RF b.1, 5 / 4 * mu p Ss i := Finset.sum_le_sum fun i _ => hhi i
            _ ≤ ∑ i ∈ D.Iset RF, 5 / 4 * mu p Ss i :=
                Finset.sum_le_sum_of_subset_of_nonneg h3 fun i _ _ => by
                  have := Nat.cast_nonneg (α := ℝ) (C i).card; linarith [hhi i]
            _ ≤ l5 := h5
        have e1 : p ^ (a + 1) ≤
            p ^ ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true).card :=
          pow_le_pow_of_le_one hp hp1' ht
        have e2 : (1 - p) ^ l5 ≤
            (1 - p) ^ ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card :=
          by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith)
              ((show ((((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card : ℕ) : ℝ)
                ≤ CJ.card by exact_mod_cast hf).trans hCJ)
        rw [hδ, mul_comm ((1 - p) ^ l5)]
        exact mul_le_mul e1 e2 (Real.rpow_nonneg hq0.le _) (pow_nonneg hp _)
      · -- `|Z| ≥ l6`
        have hZ : l6 ≤ Z.card := by
          have h1 : (Wb D n b).card ≤
              ((Wb D n b \ SU Ss) \ CU C).card + (CU C).card + (SU Ss).card := by
            have := Finset.card_le_card_sdiff_add_card (s := Wb D n b) (t := SU Ss)
            have := Finset.card_le_card_sdiff_add_card (s := Wb D n b \ SU Ss) (t := CU C)
            omega
          have h2 : ((Wb D n b \ SU Ss) \ CU C).card - 1 ≤ Z.card := Finset.pred_card_le_card_erase
          have h3 := Wb_card (D := D) (n := n) b
          have h4 : ((n / (D.nb + 1) : ℕ) : ℝ) ≤ Z.card + (CU C).card + (SU Ss).card + 1 := by
            have : n / (D.nb + 1) ≤ Z.card + (CU C).card + (SU Ss).card + 1 := by omega
            exact_mod_cast this
          linarith
        have hb1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have hδ1 : δ ≤ 1 := by
          have : (1 - p) ^ l5 ≤ 1 := Real.rpow_le_one hq0.le (by linarith) h5'
          have : p ^ (a + 1) ≤ 1 := pow_le_one₀ hp hp1'
          nlinarith [Real.rpow_nonneg hq0.le l5]
        calc (1 - δ) ^ Z.card ≤ Real.exp (-δ) ^ Z.card := pow_le_pow_left₀ (by linarith) hb1 _
          _ = Real.exp (-δ * Z.card) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (-δ * l6) := Real.exp_le_exp.2 (by nlinarith)
    calc ∑ u, pr p (fun x => ∃ b ∈ (univ : Finset D.Bk),
          ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
          ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i)
        ≤ ∑ _u : Fin n, ∑ _b : D.Bk, Real.exp (-δ * l6) := Finset.sum_le_sum fun u _ =>
          (pr_exists_le hp hp1' _ _).trans (Finset.sum_le_sum fun b _ => hterm u b)
      _ = _ := by simp [hδ]; ring

/-! ## The construction for given seeds -/

/-- The arrows inside the seed of a seed point without a loop. -/
def Kin (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (Ss : Fin a → Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | ∃ j, ¬ RF (D.seed j) (D.seed j) ∧ i.1 ∈ Ss j ∧ i.2 ∈ Ss j}

lemma indep_dependsOn (Ss : Fin a → Finset (Fin n)) :
    Modal.Random.DependsOn (Indep D RF Ss) (Kin D RF Ss) := by
  intro x y hxy
  unfold Indep
  exact forall_congr' fun j => forall_congr' fun hj => forall₂_congr fun u hu =>
    forall₂_congr fun v hv => by rw [hxy (u, v) ⟨j, hj, hu, hv⟩]

lemma indep_dependsOn' (Ss : Fin a → Finset (Fin n)) :
    Modal.Random.DependsOn (Indep D RF Ss) {i | i.2 ∈ SU Ss} :=
  (indep_dependsOn Ss).mono fun i ⟨j, _, _, hv⟩ => mem_SU.2 ⟨j, hv⟩

lemma Cl_congr {Ss : Fin a → Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ u v, u ∉ SU Ss → v ∈ SU Ss → x (u, v) = y (u, v)) : Cl Ss x = Cl Ss y := by
  funext i
  ext u
  simp only [mem_Cl]
  exact and_congr_right fun hu => forall₂_congr fun v hv => by
    rw [h u v hu (mem_SU.2 ⟨i, hv⟩)]

lemma stageA_dependsOn (Ss : Fin a → Finset (Fin n))
    (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j)) :
    Modal.Random.DependsOn (StageA D RF p Ss) (Kin D RF Ss)ᶜ := by
  intro x y hxy
  have hC : Cl Ss x = Cl Ss y := Cl_congr fun u v hu _ => hxy (u, v) fun ⟨j, _, hu', _⟩ =>
    hu (mem_SU.2 ⟨j, hu'⟩)
  unfold StageA
  rw [hC]
  refine and_congr ?_ Iff.rfl
  unfold A0
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij =>
    forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
  rw [hxy (u, v) fun ⟨j', hj', hu', hv'⟩ => ?_]
  have h1 : i = j' := by
    by_contra h; exact Finset.disjoint_left.1 (hdS i j' h) hu hu'
  have h2 : j = j' := by
    by_contra h; exact Finset.disjoint_left.1 (hdS j j' h) hv hv'
  subst h1; subst h2
  rcases hij with h | h
  · exact h rfl
  · exact hj' h

/-- **Lemma 40, for given seeds** (the probabilistic part, with explicit bounds): if the seeds
are disjoint and the parameters `l₂, l₃, l₅, l₆` satisfy the hypotheses of `pr_not_Bev_le`, then
`Pr(the seeds of the points without a loop are independent, and no ℱ-partition)
≤ Pr(independent) (ε_A + ε_B)`. -/
theorem pr_seeds_fail_le (hp0 : 0 < p) (hp1 : p < 1) [Nonempty F] (hH : InSeedHyp RF D)
    (ha : 0 < a) (Ss : Fin a → Finset (Fin n)) (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j))
    (hne : ∀ i, (Ss i).Nonempty) (hμ : ∀ i, 0 < mu p Ss i) {l2 l3 l5 l6 : ℝ}
    (h2 : ∀ i, l2 ≤ 3 / 4 * mu p Ss i) (h3 : ∀ i ∉ D.Iset RF, l3 ≤ 3 / 4 * mu p Ss i)
    (h5 : ∑ i ∈ D.Iset RF, 5 / 4 * mu p Ss i ≤ l5) (h5' : 0 ≤ l5)
    (h6 : l6 ≤ ((n / (D.nb + 1) : ℕ) : ℝ) - (SU Ss).card - ∑ i, 5 / 4 * mu p Ss i - 1) :
    pr p (fun x => Indep D RF Ss x ∧ ¬ MapsOnto (rel fun u v => x (u, v)) RF) ≤
      pr p (Indep D RF Ss) * (epsA p Ss + epsB D p Ss l2 l3 l5 l6) := by
  classical
  have hp := hp0.le
  have hp1' := hp1.le
  have himp : ∀ x, (Indep D RF Ss x ∧ ¬ MapsOnto (rel fun u v => x (u, v)) RF) →
      (Indep D RF Ss x ∧ ¬ StageA D RF p Ss x) ∨
      (Indep D RF Ss x ∧ GoodC p Ss (Cl Ss x) ∧ ¬ Bev D RF Ss (Cl Ss x) x) := by
    intro x ⟨hI, hM⟩
    by_cases hA : StageA D RF p Ss x
    · right
      obtain ⟨hA0, hdC, hsz⟩ := hA
      have hG : GoodC p Ss (Cl Ss x) :=
        ⟨fun i u hu => Finset.mem_compl.2 (mem_Cl.1 hu).1, hdC, hsz⟩
      refine ⟨hI, hG, fun hB => hM ?_⟩
      refine mapsOnto_of_seeds hH ha hdS hne hA0 hI hdC (fun i => ?_) hB
      have h := (abs_lt.1 (hsz i)).1
      have : (0 : ℝ) < (Cl Ss x i).card := by have := hμ i; linarith
      exact Finset.card_pos.1 (by exact_mod_cast this)
    · exact Or.inl ⟨hI, hA⟩
  refine (pr_mono hp hp1' himp).trans ((pr_or_le hp hp1' _ _).trans ?_)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [pr_and (indep_dependsOn Ss) (stageA_dependsOn (p := p) Ss hdS).not disjoint_compl_right]
    exact mul_le_mul_of_nonneg_left (pr_not_stageA_le hp hp1' Ss hdS hμ) (pr_nonneg hp hp1' _)
  · refine s055_pr_condition_mul hp hp1' (K := {i | i.2 ∈ SU Ss}) (Indep D RF Ss)
      (indep_dependsOn' Ss) (Cl Ss) (fun x y h => Cl_congr fun u v _ hv => h (u, v) hv)
      (GoodC p Ss) (fun C x => ¬ Bev D RF Ss C x) (fun C hC => (Bev_dependsOn Ss C hC.1).not)
      ?_ fun C hC => pr_not_Bev_le hp0 hp1 Ss C hC h2 h3 h5 h5' h6
    unfold epsB
    have hq0 : 0 < 1 - p := by linarith
    have : 0 ≤ ∑ i, 5 / 4 * mu p Ss i := Finset.sum_nonneg fun i _ => by
      have := hμ i; positivity
    positivity

end Modal.S008
