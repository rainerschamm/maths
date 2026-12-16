import Maths.Random.S191BLam
import Maths.Random.S191BFirst

/-!
# S191B, part 4: pairs of configurations whose roots are not far apart

For a configuration `ω` with root `R = (S₁, S₂)` and the configurations `ω'` whose root
`R' = (T₁, T₂)` has some root cell `|S_a ∩ T_b|` larger than `i₁` ("not far"):

* `s191b_close_roots`: by Lemma A(a) at most one good configuration has a given root, so
  `∑_{ω' not far} Pr(G_ω ∧ G_ω') ≤ ∑_{R' not far} Pr(G_ω ∧ R' closed)`;
* `s191b_pr_closed_le`: `Pr(G_ω ∧ R' closed) ≤ 2^{-|A|} 2^{-2k₁k₂} 2^{|Ar(R') ∩ A|} e₀^{n-t-k₁-k₂}`
  (the device of the close pairs, `s079_pr_close_le`);
* `s191b_count`: grouping the roots `R'` by the matrix `I = (a₁, b₁, a₂, b₂)`
  (`a_j = |S₁ ∩ T_j|`, `b_j = |S₂ ∩ T_j|`), with weights `w` on the points outside `R`:
  `∑_{R'} 2^{e(I)} ∏_{T₁ \ R} w ∏_{T₂ \ R} w ≤ ∑_I 2^{e(I)} M(k₁; a₁, b₁) M(k₂; a₂, b₂)`, where
  `M(k; a, b) = C(k₁, a) C(k₂, b) W^{k-a-b}/(k-a-b)!` and `W ≥ ∑_{u ∉ R} w u` (`s191b_meet2`: the
  two-set version of `s062_sum_meet_le`);
* **`s191b_close`**: `∑_{ω' not far} Pr(G_ω ∧ G_ω') ≤ Pr(G_ω) e₀^{-(k₁+k₂)} ι⁻¹ ∑_{I} T(I)` with
  `T(I) = 2^{-2k₁k₂} 2^{e(I)} M M` and `W = n + t 2^K` (the weight `2^K` on the derived clusters
  pays for the forbidden arrows inside `Ar(R')`, `s191b_card_Ar_A`; this is the book's Lemma D
  count, used here for one `ω` at a time).

These are the book's Lemmas P(c), D and the middle range of section 8, in the form needed by
`s079_present_half` (a bound for the pairs that are not far, relative to `Pr(G_ω)`).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- The roots `R` and `R'` are far apart: every root cell has at most `i₁` points. -/
def s191bFar0 (i₁ : ℕ) (R R' : Finset (Fin n) × Finset (Fin n)) : Prop :=
  (R.1 ∩ R'.1).card ≤ i₁ ∧ (R.1 ∩ R'.2).card ≤ i₁ ∧ (R.2 ∩ R'.1).card ≤ i₁ ∧
    (R.2 ∩ R'.2).card ≤ i₁

instance (i₁ : ℕ) (R R' : Finset (Fin n) × Finset (Fin n)) : Decidable (s191bFar0 i₁ R R') := by
  unfold s191bFar0; infer_instance

/-- Two configurations are far apart. -/
def s191bFar (S : S191Scheme m) (i₁ : ℕ) (ω ω' : Fin m → Finset (Fin n)) : Prop :=
  s191bFar0 i₁ (ω S.s1, ω S.s2) (ω' S.s1, ω' S.s2)

instance (S : S191Scheme m) (i₁ : ℕ) : DecidableRel (s191bFar (n := n) S i₁) :=
  fun _ _ => by unfold s191bFar; infer_instance

/-- The roots with sizes `k₁, k₂`. -/
def s191bRoots (n k₁ k₂ : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (powersetCard k₁ (univ : Finset (Fin n)) ×ˢ powersetCard k₂ (univ : Finset (Fin n))).filter
    fun R => Disjoint R.1 R.2

/-- The root `R` is closed. -/
def s191bClosedR (R : Finset (Fin n) × Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ s191Ar R.1 R.2, x i = false

lemma s191b_mem_roots {k₁ k₂ : ℕ} {R : Finset (Fin n) × Finset (Fin n)} :
    R ∈ s191bRoots n k₁ k₂ ↔ R.1.card = k₁ ∧ R.2.card = k₂ ∧ Disjoint R.1 R.2 := by
  simp [s191bRoots, mem_powersetCard, and_assoc]

lemma s191b_card_Ar {T₁ T₂ : Finset (Fin n)} (h : Disjoint T₁ T₂) :
    (s191Ar T₁ T₂).card = 2 * (T₁.card * T₂.card) := by
  classical
  rw [s191Ar, card_union_of_disjoint, card_product, card_product]
  · ring
  · exact Finset.disjoint_left.2 fun x h1 h2 =>
      Finset.disjoint_left.1 h (mem_product.1 h1).1 (mem_product.1 h2).1

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- **At most one good configuration per root.** -/
theorem s191b_close_roots (hV : s191Valid RF S) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (i₁ : ℕ) :
    ∑ ω' ∈ (s062Cfg n k).filter (fun ω' => ¬ s191bFar S i₁ ω ω'),
        pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s184Good RF (s191bSc S) ω' x) ≤
      ∑ R' ∈ (s191bRoots n (k S.s1) (k S.s2)).filter
          (fun R' => ¬ s191bFar0 i₁ (ω S.s1, ω S.s2) R'),
        pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s191bClosedR R' x) := by
  classical
  have hmaps : ∀ ω' ∈ (s062Cfg n k).filter (fun ω' => ¬ s191bFar S i₁ ω ω'),
      (ω' S.s1, ω' S.s2) ∈ (s191bRoots n (k S.s1) (k S.s2)).filter
        (fun R' => ¬ s191bFar0 i₁ (ω S.s1, ω S.s2) R') := by
    intro ω' h
    obtain ⟨hc, hf⟩ := mem_filter.1 h
    obtain ⟨hcard, hd⟩ := s062_mem_cfg.1 hc
    refine mem_filter.2 ⟨s191b_mem_roots.2 ⟨hcard _, hcard _, hd _ _ (s191b_ne hV)⟩, hf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun R' _ => ?_
  refine s062_sum_uniq (by norm_num) (by norm_num) _ _ _ _ ?_ ?_
  · intro x ω1 h1 ω2 h2 g1 g2
    obtain ⟨h1c, h1R⟩ := mem_filter.1 h1
    obtain ⟨h2c, h2R⟩ := mem_filter.1 h2
    have c1 := (mem_filter.1 h1c).1
    have c2 := (mem_filter.1 h2c).1
    rw [← h2R] at h1R
    exact s191b_uniq hV c1 c2 g1 g2 (Prod.mk.inj h1R).1 (Prod.mk.inj h1R).2
  · intro x ω' h g i hi
    obtain ⟨-, hR⟩ := mem_filter.1 h
    have hC := s191b_good_closed hV g
    subst hR
    simp only [s191Ar, mem_union, mem_product] at hi
    obtain ⟨u, v⟩ := i
    rcases hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (hC u hu v hv).1
    · exact (hC v hv u hu).2

/-- **One configuration and a closed second root.** -/
theorem s191b_pr_closed_le {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {R' : Finset (Fin n) × Finset (Fin n)}
    (hR' : R' ∈ s191bRoots n (k S.s1) (k S.s2)) :
    pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s191bClosedR R' x) ≤
      (1 / 2 : ℝ) ^ (s184A RF ω).card * (1 / 2 : ℝ) ^ (2 * (k S.s1 * k S.s2)) *
        2 ^ (s191Ar R'.1 R'.2 ∩ s184A RF ω).card *
        s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)) ^ (n - ∑ a, k a - (k S.s1 + k S.s2)) := by
  classical
  obtain ⟨hc1, hc2, hd⟩ := s191b_mem_roots.1 hR'
  set A := s184A RF ω
  set K := s191Ar R'.1 R'.2
  set e0 := s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)) with he0def
  have he0 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he1 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hval := s191b_valid (RF := RF) S n k
  have hK : K ⊆ (R'.1 ∪ R'.2) ×ˢ (R'.1 ∪ R'.2) := by
    intro i hi
    simp only [K, s191Ar, mem_union, mem_product] at hi ⊢
    tauto
  have h := s079_pr_close_le (p := 1 / 2) (by norm_num) (by norm_num) hω (s184_rq_inj _)
    (hval.A_sub ω) (fun x hG => hG.1) (fun x hG => hval.good_E ω hω x hG)
    (R'.1 ∪ R'.2) K hK
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq] at h
  refine h.trans ?_
  show (1 / 2 : ℝ) ^ (A ∪ K).card * _ ≤ _
  -- the arrows
  have hKc : K.card = 2 * (k S.s1 * k S.s2) := by rw [s191b_card_Ar hd, hc1, hc2]
  have hu := card_union_add_card_inter A K
  rw [inter_comm] at hu
  have hpow : (1 / 2 : ℝ) ^ (A ∪ K).card =
      (1 / 2 : ℝ) ^ A.card * (1 / 2 : ℝ) ^ (2 * (k S.s1 * k S.s2)) * 2 ^ (K ∩ A).card := by
    have e1 : (1 / 2 : ℝ) ^ (A ∪ K).card =
        (1 / 2 : ℝ) ^ ((A ∪ K).card + (K ∩ A).card) * 2 ^ (K ∩ A).card := by
      rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [e1, show (A ∪ K).card + (K ∩ A).card = A.card + 2 * (k S.s1 * k S.s2) by omega,
      pow_add]
  rw [hpow]
  -- the outside points
  have hcard : n - ∑ a, k a - (k S.s1 + k S.s2) ≤ (univ \ (s062U ω ∪ (R'.1 ∪ R'.2))).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h1 := card_union_le (s062U ω) (R'.1 ∪ R'.2)
    have h2 := card_union_le R'.1 R'.2
    rw [s062_card_U hω] at h1
    have h3 : (s062U ω ∪ (R'.1 ∪ R'.2)).card ≤ n := by
      have := card_le_card (subset_univ (s062U ω ∪ (R'.1 ∪ R'.2)))
      rwa [card_univ, Fintype.card_fin] at this
    omega
  have hle := pow_le_pow_of_le_one he0 he1 hcard
  rw [he0def, hq] at hle ⊢
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-! ## The two-set meet bound -/

/-- **`k`-sets meeting `S₁`, `S₂` in `a`, `b` points, with weights on the other points.** -/
theorem s191b_meet2 {k₁ k₂ k a b : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂)
    (h₁ : S₁.card = k₁) (h₂ : S₂.card = k₂) (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ T ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun T => (S₁ ∩ T).card = a ∧ (S₂ ∩ T).card = b),
        ∏ v ∈ T \ (S₁ ∪ S₂), w v ≤
      (k₁.choose a : ℝ) * (k₂.choose b : ℝ) *
        ((∑ v ∈ univ \ (S₁ ∪ S₂), w v) ^ (k - a - b) / (k - a - b).factorial) := by
  classical
  set Tt := (powersetCard k (univ : Finset (Fin n))).filter
    (fun T => (S₁ ∩ T).card = a ∧ (S₂ ∩ T).card = b)
  set g : Finset (Fin n) → (Finset (Fin n) × Finset (Fin n)) × Finset (Fin n) :=
    fun T => ((S₁ ∩ T, S₂ ∩ T), T \ (S₁ ∪ S₂))
  have hmaps : ∀ T ∈ Tt, g T ∈ (powersetCard a S₁ ×ˢ powersetCard b S₂) ×ˢ
      powersetCard (k - a - b) (univ \ (S₁ ∪ S₂)) := by
    intro T hT
    simp only [Tt, mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, hTk⟩, ha, hb⟩ := hT
    simp only [g, mem_product, mem_powersetCard]
    refine ⟨⟨⟨inter_subset_left, ha⟩, ⟨inter_subset_left, hb⟩⟩,
      ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩⟩
    have e1 := card_sdiff_add_card_inter T (S₁ ∪ S₂)
    have e2 : (T ∩ (S₁ ∪ S₂)).card = a + b := by
      rw [inter_union_distrib_left, card_union_of_disjoint
        (hS.mono inter_subset_right inter_subset_right), inter_comm, ha, inter_comm, hb]
    omega
  have hinj : Set.InjOn g ↑Tt := by
    intro A _ B _ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have eA : A = (A \ (S₁ ∪ S₂)) ∪ ((S₁ ∩ A) ∪ (S₂ ∩ A)) := by
      ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have eB : B = (B \ (S₁ ∪ S₂)) ∪ ((S₁ ∩ B) ∪ (S₂ ∩ B)) := by
      ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    rw [eA, eB, h1, h2, h3]
  have hw0 : ∀ X : Finset (Fin n), 0 ≤ ∏ v ∈ X, w v := fun X => Finset.prod_nonneg fun v _ => hw v
  calc ∑ T ∈ Tt, ∏ v ∈ T \ (S₁ ∪ S₂), w v
      = ∑ x ∈ Tt.image g, ∏ v ∈ x.2, w v := by rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ (powersetCard a S₁ ×ˢ powersetCard b S₂) ×ˢ
          powersetCard (k - a - b) (univ \ (S₁ ∪ S₂)), ∏ v ∈ x.2, w v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hw0 _
        intro x hx
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hx
        exact hmaps T hT
    _ = (k₁.choose a : ℝ) * (k₂.choose b : ℝ) *
          ∑ X ∈ powersetCard (k - a - b) (univ \ (S₁ ∪ S₂)), ∏ v ∈ X, w v := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, card_product, card_powersetCard, h₁, h₂, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Modal.S045.esymm_le w hw _ _) (by positivity)

/-! ## Grouping the roots by their matrix -/

/-- `M(k; a, b) = C(k₁, a) C(k₂, b) W^{k-a-b}/(k-a-b)!`. -/
noncomputable def s191bM (k₁ k₂ k a b : ℕ) (W : ℝ) : ℝ :=
  (k₁.choose a : ℝ) * (k₂.choose b : ℝ) * (W ^ (k - a - b) / (k - a - b).factorial)

/-- The matrices `I = ((a₁, b₁), (a₂, b₂))` with some entry above `i₁`. -/
def s191bIdx (k₁ k₂ i₁ : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((range (k₁ + 1) ×ˢ range (k₁ + 1)) ×ˢ (range (k₂ + 1) ×ˢ range (k₂ + 1))).filter fun I =>
    I.1.1 + I.1.2 ≤ k₁ ∧ I.2.1 + I.2.2 ≤ k₂ ∧ I.1.1 + I.2.1 ≤ k₁ ∧ I.1.2 + I.2.2 ≤ k₂ ∧
      ¬ (I.1.1 ≤ i₁ ∧ I.2.1 ≤ i₁ ∧ I.1.2 ≤ i₁ ∧ I.2.2 ≤ i₁)

/-- The term of a matrix. -/
noncomputable def s191bT (k₁ k₂ : ℕ) (W : ℝ) (I : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * 2 ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
    s191bM k₁ k₂ k₁ I.1.1 I.1.2 W * s191bM k₁ k₂ k₂ I.2.1 I.2.2 W

/-- The matrix of two roots. -/
def s191bMat (R R' : Finset (Fin n) × Finset (Fin n)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (((R.1 ∩ R'.1).card, (R.2 ∩ R'.1).card), ((R.1 ∩ R'.2).card, (R.2 ∩ R'.2).card))

lemma s191bM_nonneg (k₁ k₂ k a b : ℕ) {W : ℝ} (hW : 0 ≤ W) : 0 ≤ s191bM k₁ k₂ k a b W := by
  unfold s191bM; positivity

/-- **Grouping by the matrix.** -/
theorem s191b_count {k₁ k₂ : ℕ} {R : Finset (Fin n) × Finset (Fin n)}
    (hR : R ∈ s191bRoots n k₁ k₂) (i₁ : ℕ) (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) {W : ℝ}
    (hW : ∑ v ∈ univ \ (R.1 ∪ R.2), w v ≤ W) :
    ∑ R' ∈ (s191bRoots n k₁ k₂).filter (fun R' => ¬ s191bFar0 i₁ R R'),
        (2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
          (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
        ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v) ≤
      ∑ I ∈ s191bIdx k₁ k₂ i₁, (2 : ℝ) ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
        (s191bM k₁ k₂ k₁ I.1.1 I.1.2 W * s191bM k₁ k₂ k₂ I.2.1 I.2.2 W) := by
  classical
  obtain ⟨hc1, hc2, hd⟩ := s191b_mem_roots.1 hR
  have hW0 : 0 ≤ W := le_trans (Finset.sum_nonneg fun v _ => hw v) hW
  have hP0 : ∀ X : Finset (Fin n), 0 ≤ ∏ v ∈ X \ (R.1 ∪ R.2), w v := fun X =>
    Finset.prod_nonneg fun v _ => hw v
  set NF := (s191bRoots n k₁ k₂).filter (fun R' => ¬ s191bFar0 i₁ R R')
  have hmaps : ∀ R' ∈ NF, s191bMat R R' ∈ s191bIdx k₁ k₂ i₁ := by
    intro R' h
    obtain ⟨hR', hf⟩ := mem_filter.1 h
    obtain ⟨d1, d2, dd⟩ := s191b_mem_roots.1 hR'
    have a1 := card_le_card (inter_subset_right (s₁ := R.1) (s₂ := R'.1))
    have b1 := card_le_card (inter_subset_right (s₁ := R.2) (s₂ := R'.1))
    have a2 := card_le_card (inter_subset_right (s₁ := R.1) (s₂ := R'.2))
    have b2 := card_le_card (inter_subset_right (s₁ := R.2) (s₂ := R'.2))
    -- columns: `T_j` meets the two disjoint sets
    have col : ∀ T : Finset (Fin n), (R.1 ∩ T).card + (R.2 ∩ T).card ≤ T.card := by
      intro T
      rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right]
      exact card_le_card inter_subset_right
    -- rows: `S_i` meets the two disjoint sets `T₁, T₂`
    have row : ∀ X : Finset (Fin n), (X ∩ R'.1).card + (X ∩ R'.2).card ≤ X.card := by
      intro X
      rw [← card_union_of_disjoint (dd.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left]
      exact card_le_card inter_subset_left
    have c1 := col R'.1
    have c2 := col R'.2
    have r1 := row R.1
    have r2 := row R.2
    rw [d1] at c1; rw [d2] at c2; rw [hc1] at r1; rw [hc2] at r2
    simp only [s191bIdx, s191bMat, mem_filter, mem_product, mem_range]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, by omega, by omega, ?_⟩
    intro h'
    exact hf ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun I _ => ?_
  -- one matrix: the fiber lies in a product
  set A1 := (powersetCard k₁ (univ : Finset (Fin n))).filter
    (fun T => (R.1 ∩ T).card = I.1.1 ∧ (R.2 ∩ T).card = I.1.2)
  set A2 := (powersetCard k₂ (univ : Finset (Fin n))).filter
    (fun T => (R.1 ∩ T).card = I.2.1 ∧ (R.2 ∩ T).card = I.2.2)
  have hsub : NF.filter (fun R' => s191bMat R R' = I) ⊆ A1 ×ˢ A2 := by
    intro R' h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨d1, d2, -⟩ := s191b_mem_roots.1 (mem_filter.1 h1).1
    subst h2
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, d1⟩, rfl, rfl⟩,
      mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, d2⟩, rfl, rfl⟩⟩
  calc ∑ R' ∈ NF.filter (fun R' => s191bMat R R' = I),
        (2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
          (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
        ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v)
      = ∑ R' ∈ NF.filter (fun R' => s191bMat R R' = I),
          (2 : ℝ) ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
          ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v) := by
        refine Finset.sum_congr rfl fun R' h => ?_
        have h2 := (mem_filter.1 h).2
        subst h2
        simp [s191bMat]
    _ ≤ ∑ R' ∈ A1 ×ˢ A2, (2 : ℝ) ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
          ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun R' _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (hP0 _) (hP0 _))
    _ = (2 : ℝ) ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
          ((∑ T ∈ A1, ∏ v ∈ T \ (R.1 ∪ R.2), w v) * ∑ T ∈ A2, ∏ v ∈ T \ (R.1 ∪ R.2), w v) := by
        rw [← Finset.mul_sum, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun T _ => hP0 T)
          (s191bM_nonneg _ _ _ _ _ hW0)) (by positivity)
        · refine (s191b_meet2 hd hc1 hc2 w hw).trans ?_
          unfold s191bM
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun v _ => hw v) hW _) (by positivity)) (by positivity)
        · refine (s191b_meet2 hd hc1 hc2 w hw).trans ?_
          unfold s191bM
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun v _ => hw v) hW _) (by positivity)) (by positivity)

/-! ## The close pairs -/

/-- The weights: `2^K` on the configuration, `1` elsewhere. -/
noncomputable def s191bw (ω : Fin m → Finset (Fin n)) (K : ℕ) (u : Fin n) : ℝ :=
  if u ∈ s062U ω then (2 : ℝ) ^ K else 1

lemma s191bw_one_le (ω : Fin m → Finset (Fin n)) (K : ℕ) (u : Fin n) : 1 ≤ s191bw ω K u := by
  unfold s191bw; split_ifs
  · exact one_le_pow₀ (by norm_num)
  · exact le_refl _

lemma s191b_sum_w {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (K : ℕ)
    (X : Finset (Fin n)) :
    ∑ u ∈ X, s191bw ω K u ≤ n + (∑ a, k a : ℕ) * (2 : ℝ) ^ K := by
  classical
  have h1 : ∀ u, s191bw ω K u ≤ 1 + (if u ∈ s062U ω then (2 : ℝ) ^ K else 0) := by
    intro u; unfold s191bw; split_ifs
    · linarith
    · linarith
  calc ∑ u ∈ X, s191bw ω K u ≤ ∑ u, s191bw ω K u :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
          le_trans zero_le_one (s191bw_one_le ω K u)
    _ ≤ ∑ u, (1 + (if u ∈ s062U ω then (2 : ℝ) ^ K else 0)) := Finset.sum_le_sum fun u _ => h1 u
    _ = n + (∑ a, k a : ℕ) * (2 : ℝ) ^ K := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, s062_card_U hω, card_univ, Fintype.card_fin]
        simp

/-- `2^{K y} ≤ ∏_{T₁ \ R} w ∏_{T₂ \ R} w`. -/
lemma s191b_pow_le_w {ω : Fin m → Finset (Fin n)} (K : ℕ)
    {T₁ T₂ : Finset (Fin n)} (hT : Disjoint T₁ T₂) :
    (2 : ℝ) ^ (K * ((T₁ ∪ T₂) ∩ s191bDer S ω).card) ≤
      (∏ u ∈ T₁ \ (ω S.s1 ∪ ω S.s2), s191bw ω K u) *
        ∏ u ∈ T₂ \ (ω S.s1 ∪ ω S.s2), s191bw ω K u := by
  classical
  set R := ω S.s1 ∪ ω S.s2
  set X := (T₁ ∪ T₂) ∩ s191bDer S ω
  have hd : Disjoint (T₁ \ R) (T₂ \ R) := hT.mono sdiff_subset sdiff_subset
  rw [← Finset.prod_union hd, ← union_sdiff_distrib]
  have hsub : X ⊆ (T₁ ∪ T₂) \ R := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_inter.1 hu
    exact mem_sdiff.2 ⟨h1, (mem_sdiff.1 h2).2⟩
  rw [← Finset.prod_sdiff hsub]
  have hX : ∏ u ∈ X, s191bw ω K u = (2 : ℝ) ^ (K * X.card) := by
    rw [Finset.prod_congr rfl fun u hu => (show s191bw ω K u = (2 : ℝ) ^ K by
      unfold s191bw; simp only [(mem_sdiff.1 (mem_inter.1 hu).2).1, ↓reduceIte]),
      Finset.prod_const,
      ← pow_mul, mul_comm]
  rw [hX]
  have h1 : 1 ≤ ∏ u ∈ ((T₁ ∪ T₂) \ R) \ X, s191bw ω K u := by
    exact Finset.one_le_prod₀ fun u _ => s191bw_one_le ω K u
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (K * X.card) := by positivity
  nlinarith

/-- **The close pairs of one configuration.** -/
theorem s191b_close (hV : s191Valid RF S) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (i₁ : ℕ) {K : ℕ} (hK₁ : k S.s1 ≤ K) (hK₂ : k S.s2 ≤ K) {ι : ℝ}
    (hι : 0 < ι) (he0 : 0 < s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)))
    (hπ : (1 - 1 / 2 : ℝ) ^ (s184A RF ω).card * ι *
      s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)) ^ (n - ∑ a, k a) ≤
        pr (1 / 2) (s184Good RF (s191bSc S) ω))
    (hnt : ∑ a, k a + (k S.s1 + k S.s2) ≤ n) :
    ∑ ω' ∈ (s062Cfg n k).filter (fun ω' => ¬ s191bFar S i₁ ω ω'),
        pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s184Good RF (s191bSc S) ω' x) ≤
      pr (1 / 2) (s184Good RF (s191bSc S) ω) *
        ((s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)))⁻¹ ^ (k S.s1 + k S.s2) / ι *
          ∑ I ∈ s191bIdx (k S.s1) (k S.s2) i₁,
            s191bT (k S.s1) (k S.s2) (n + (∑ a, k a : ℕ) * (2 : ℝ) ^ K) I) := by
  classical
  set e0 := s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)) with he0def
  set k₁ := k S.s1
  set k₂ := k S.s2
  set t := ∑ a, k a
  set j := k₁ + k₂
  set P := pr (1 / 2) (s184Good RF (s191bSc S) ω)
  set A := s184A RF ω
  set R := (ω S.s1, ω S.s2) with hRdef
  set W := (n : ℝ) + (t : ℕ) * (2 : ℝ) ^ K
  set w := s191bw ω K
  have hw0 : ∀ u, 0 ≤ w u := fun u => le_trans zero_le_one (s191bw_one_le ω K u)
  have hR : R ∈ s191bRoots n k₁ k₂ := by
    obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
    exact s191b_mem_roots.2 ⟨hc _, hc _, hd _ _ (s191b_ne hV)⟩
  set NF := (s191bRoots n k₁ k₂).filter (fun R' => ¬ s191bFar0 i₁ R R')
  -- each root
  have hterm : ∀ R' ∈ NF, pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s191bClosedR R' x)
      ≤ P * (e0⁻¹ ^ j / ι) * ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
        ((2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
          (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
        ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v))) := by
    intro R' hR'
    have hR'r := (mem_filter.1 hR').1
    obtain ⟨d1, d2, dd⟩ := s191b_mem_roots.1 hR'r
    have h1 := s191b_pr_closed_le (RF := RF) (S := S) hω hR'r
    -- the forbidden arrows inside `Ar(R')`
    have hc := s191b_card_Ar_A hV hω dd (K := K) (d1 ▸ hK₁) (d2 ▸ hK₂)
    have he := s191_card_Ar_inter (S₁ := R'.1) (S₂ := R'.2) (T₁ := ω S.s1) (T₂ := ω S.s2) dd
      ((s062_mem_cfg.1 hω).2 _ _ (s191b_ne hV))
    rw [he] at hc
    have e2 : 2 * ((R'.1 ∩ ω S.s1).card * (R'.2 ∩ ω S.s2).card +
        (R'.1 ∩ ω S.s2).card * (R'.2 ∩ ω S.s1).card) =
        2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card + (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card) := by
      simp only [hRdef, inter_comm]; ring
    rw [e2] at hc
    have h2 : (2 : ℝ) ^ (s191Ar R'.1 R'.2 ∩ A).card ≤
        (2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
          (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
        ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v) := by
      calc (2 : ℝ) ^ (s191Ar R'.1 R'.2 ∩ A).card
          ≤ (2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
              (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card) +
              K * ((R'.1 ∪ R'.2) ∩ s191bDer S ω).card) :=
            pow_le_pow_right₀ (by norm_num) hc
        _ = _ := by rw [pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left (s191b_pow_le_w (S := S) K dd) (by positivity)
    -- `2^{-|A|} e₀^{n-t-j} ≤ P e₀^{-j}/ι`
    have h3 : (1 / 2 : ℝ) ^ A.card * e0 ^ (n - t - j) ≤ P * (e0⁻¹ ^ j / ι) := by
      have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hq] at hπ
      have e : e0 ^ (n - t - j) = e0 ^ (n - t) * e0⁻¹ ^ j := by
        rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
        congr 1; omega
      rw [e]
      have hP : (1 / 2 : ℝ) ^ A.card * e0 ^ (n - t) ≤ P / ι := by
        rw [le_div_iff₀ hι]; linarith
      calc (1 / 2 : ℝ) ^ A.card * (e0 ^ (n - t) * e0⁻¹ ^ j)
          = (1 / 2 : ℝ) ^ A.card * e0 ^ (n - t) * e0⁻¹ ^ j := by ring
        _ ≤ P / ι * e0⁻¹ ^ j := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = P * (e0⁻¹ ^ j / ι) := by ring
    refine h1.trans ?_
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) := by positivity
    have h5 : (0 : ℝ) ≤ e0 ^ (n - t - j) := by positivity
    calc (1 / 2 : ℝ) ^ A.card * (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
          (2 : ℝ) ^ (s191Ar R'.1 R'.2 ∩ A).card * e0 ^ (n - t - j)
        = ((1 / 2 : ℝ) ^ A.card * e0 ^ (n - t - j)) *
            ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * (2 : ℝ) ^ (s191Ar R'.1 R'.2 ∩ A).card) := by ring
      _ ≤ (P * (e0⁻¹ ^ j / ι)) * ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
            ((2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
              (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
            ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v))) := by
          refine mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 h4) (by positivity)
            (mul_nonneg (pr_nonneg (by norm_num) (by norm_num) _) (by positivity))
      _ = _ := by ring
  have hW : ∑ v ∈ univ \ (R.1 ∪ R.2), w v ≤ W := s191b_sum_w hω K _
  have hcount := s191b_count hR i₁ w hw0 hW
  have hC0 : 0 ≤ P * (e0⁻¹ ^ j / ι) :=
    mul_nonneg (pr_nonneg (by norm_num) (by norm_num) _) (by positivity)
  calc ∑ ω' ∈ (s062Cfg n k).filter (fun ω' => ¬ s191bFar S i₁ ω ω'),
        pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s184Good RF (s191bSc S) ω' x)
      ≤ ∑ R' ∈ NF, pr (1 / 2) (fun x => s184Good RF (s191bSc S) ω x ∧ s191bClosedR R' x) :=
        s191b_close_roots hV i₁
    _ ≤ ∑ R' ∈ NF, P * (e0⁻¹ ^ j / ι) * ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
          ((2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
            (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
          ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v))) :=
        Finset.sum_le_sum hterm
    _ = P * (e0⁻¹ ^ j / ι) * ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * ∑ R' ∈ NF,
          ((2 : ℝ) ^ (2 * ((R.1 ∩ R'.1).card * (R.2 ∩ R'.2).card +
            (R.1 ∩ R'.2).card * (R.2 ∩ R'.1).card)) *
          ((∏ v ∈ R'.1 \ (R.1 ∪ R.2), w v) * ∏ v ∈ R'.2 \ (R.1 ∪ R.2), w v))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ P * (e0⁻¹ ^ j / ι) * ((1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
          ∑ I ∈ s191bIdx k₁ k₂ i₁, (2 : ℝ) ^ (2 * (I.1.1 * I.2.2 + I.2.1 * I.1.2)) *
            (s191bM k₁ k₂ k₁ I.1.1 I.1.2 W * s191bM k₁ k₂ k₂ I.2.1 I.2.2 W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount (by positivity)) hC0
    _ = _ := by
        rw [mul_assoc P, Finset.mul_sum]
        congr 2
        refine Finset.sum_congr rfl fun I _ => ?_
        unfold s191bT; ring

end Modal.Random
