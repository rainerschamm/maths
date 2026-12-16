import Maths.Statements.S237.Defs
import Maths.Random.Indep
import Maths.Random.AlmostSure

/-!
# S237(a) for the witness `τ‡`: the events

Let `r` have the type `τ‡` and let `G`, `D`, `E` be the sets of the points of the 1-types `g₁`, `d₁`, `e₀`.
* (structure) Every successor of `r` sees a point of each of `G`, `D`, `E`; the three sets are pairwise
  disjoint; and no arrow goes inside `D`, from `D` to `G`, from `E` to `G` or from `E` to `D`.
* (`B1`, small sets) With high probability, for every `r` and every set `X` of at most `k₀` points some
  `v ∉ X ∪ {r}` has `r → v` and no arrow into `X`. Then none of `G`, `D`, `E` has at most `k₀` points.
* (`B2`, large sets) Three disjoint sets of `k = k₀ + 1` points with the `4k²` absent arrows.

So `p_n(τ‡) ≤ Pr(B1) + Pr(B2) ≤ n·(∑_{j ≤ k₀} C(n,j))·(1 - p q^{k₀})^{n-k₀-1} + C(n,k)³ q^{4k²}`.
-/

namespace Modal.S237

open Formula Modal.Random Finset

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma sat_X (u : W) : Sat R V X u ↔ u ∈ V 0 := Iff.rfl

lemma sat_gG1 (u : W) : Sat R V gG1 u ↔
    u ∈ V 0 ∧ (∃ v, R u v ∧ v ∈ V 0) ∧ ∃ v, R u v ∧ v ∉ V 0 := by
  simp [gG1, sat_X]

lemma sat_gD1 (u : W) : Sat R V gD1 u ↔ u ∈ V 0 ∧ (∃ v, R u v) ∧ ∀ v, R u v → v ∉ V 0 := by
  simp [gD1, sat_X]

lemma sat_gE0 (u : W) : Sat R V gE0 u ↔ u ∉ V 0 ∧ (∃ v, R u v) ∧ ∀ v, R u v → v ∉ V 0 := by
  simp [gE0, sat_X]

/-- **The structure** forced by `τ‡`. -/
theorem structure_tau {r : W} (hr : Sat R V tauHat r) :
    (∀ v, R r v → (∃ u, R v u ∧ Sat R V gG1 u) ∧ (∃ u, R v u ∧ Sat R V gD1 u) ∧
      (∃ u, R v u ∧ Sat R V gE0 u)) ∧
    (∀ u, Sat R V gG1 u → ¬ Sat R V gD1 u) ∧ (∀ u, Sat R V gG1 u → ¬ Sat R V gE0 u) ∧
    (∀ u, Sat R V gD1 u → ¬ Sat R V gE0 u) ∧
    (∀ a b, Sat R V gD1 a → Sat R V gD1 b → ¬ R a b) ∧
    (∀ a b, Sat R V gD1 a → Sat R V gG1 b → ¬ R a b) ∧
    (∀ a b, Sat R V gE0 a → Sat R V gG1 b → ¬ R a b) ∧
    (∀ a b, Sat R V gE0 a → Sat R V gD1 b → ¬ R a b) := by
  have hcolG : ∀ u, Sat R V gG1 u → u ∈ V 0 := fun u h => ((sat_gG1 u).1 h).1
  have hcolD : ∀ u, Sat R V gD1 u → u ∈ V 0 := fun u h => ((sat_gD1 u).1 h).1
  have hsuccD : ∀ u, Sat R V gD1 u → ∀ v, R u v → v ∉ V 0 := fun u h => ((sat_gD1 u).1 h).2.2
  have hsuccE : ∀ u, Sat R V gE0 u → ∀ v, R u v → v ∉ V 0 := fun u h => ((sat_gE0 u).1 h).2.2
  refine ⟨fun v hv => ?_, fun u hG hD => ?_, fun u hG hE => ((sat_gE0 u).1 hE).1 (hcolG u hG),
    fun u hD hE => ((sat_gE0 u).1 hE).1 (hcolD u hD),
    fun a b ha hb h => hsuccD a ha b h (hcolD b hb), fun a b ha hb h => hsuccD a ha b h (hcolG b hb),
    fun a b ha hb h => hsuccE a ha b h (hcolG b hb), fun a b ha hb h => hsuccE a ha b h (hcolD b hb)⟩
  · have hα : Sat R V alpha v := by
      have := hr
      simp only [tauHat, sat_bigAnd, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, sat_box] at this
      exact this.2.2 v hv
    simp only [alpha, sat_bigAnd, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, sat_dia] at hα
    exact ⟨hα.2.2.1, hα.2.2.2.1, hα.2.2.2.2.1⟩
  · obtain ⟨v, huv, hv⟩ := ((sat_gG1 u).1 hG).2.1
    exact hsuccD u hD v huv hv

/-! ## The two events -/

variable {n : ℕ}

/-- `B1`: some `r` and some set `X` of at most `k₀` points such that no `v ∉ X ∪ {r}` has `r → v` and
no arrow into `X`. -/
def B1 (k₀ : ℕ) (E : Config n) : Prop :=
  ∃ r : Fin n, ∃ X : Finset (Fin n), X.card ≤ k₀ ∧
    ∀ v, v ∉ X → v ≠ r → ¬ (E r v = true ∧ ∀ x ∈ X, E v x = false)

/-- `B2`: three pairwise disjoint sets of `k` points with the `4k²` absent arrows. -/
def B2 (k : ℕ) (E : Config n) : Prop :=
  ∃ G D F : Finset (Fin n), G.card = k ∧ D.card = k ∧ F.card = k ∧
    Disjoint G D ∧ Disjoint G F ∧ Disjoint D F ∧
    (∀ a ∈ D, ∀ b ∈ D, E a b = false) ∧ (∀ a ∈ D, ∀ b ∈ G, E a b = false) ∧
    (∀ a ∈ F, ∀ b ∈ G, E a b = false) ∧ (∀ a ∈ F, ∀ b ∈ D, E a b = false)

/-- A realisation of `τ‡` gives `B1` or `B2`. -/
theorem realise_imp (k₀ : ℕ) (E : Config n)
    (h : ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) : B1 k₀ E ∨ B2 (k₀ + 1) E := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hsee, hGD, hGE, hDE, hDD, hDG, hEG, hED⟩ := structure_tau (R := rel E) hr
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hB1, hB2⟩ := hno
  simp only [B1, not_exists, not_and, not_forall, not_not] at hB1
  -- a set with at most `k₀` points that every successor of `r` sees is impossible
  have big : ∀ P : Fin n → Prop, (∀ v, rel E r v → ∃ u, rel E v u ∧ P u) →
      k₀ + 1 ≤ (univ.filter P).card := by
    intro P hP
    by_contra hsmall
    obtain ⟨v, hvX, _, hrv, hvno⟩ := hB1 r (univ.filter P) (by omega)
    obtain ⟨u, hvu, hu⟩ := hP v hrv
    have := hvno u (by simp [hu])
    simp [rel, this] at hvu
  have hG := big _ fun v hv => (hsee v hv).1
  have hD := big _ fun v hv => (hsee v hv).2.1
  have hF := big _ fun v hv => (hsee v hv).2.2
  obtain ⟨G, hGs, hGc⟩ := Finset.exists_subset_card_eq hG
  obtain ⟨D, hDs, hDc⟩ := Finset.exists_subset_card_eq hD
  obtain ⟨F, hFs, hFc⟩ := Finset.exists_subset_card_eq hF
  have mG : ∀ u ∈ G, Sat (rel E) V gG1 u := fun u hu => by simpa using hGs hu
  have mD : ∀ u ∈ D, Sat (rel E) V gD1 u := fun u hu => by simpa using hDs hu
  have mF : ∀ u ∈ F, Sat (rel E) V gE0 u := fun u hu => by simpa using hFs hu
  have hf : ∀ {a b : Fin n}, ¬ rel E a b → E a b = false := fun h => by simpa [rel] using h
  apply hB2
  refine ⟨G, D, F, hGc, hDc, hFc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.2 fun u hu hu' => hGD u (mG u hu) (mD u hu')
  · exact Finset.disjoint_left.2 fun u hu hu' => hGE u (mG u hu) (mF u hu')
  · exact Finset.disjoint_left.2 fun u hu hu' => hDE u (mD u hu) (mF u hu')
  · exact fun a ha b hb => hf (hDD a b (mD a ha) (mD b hb))
  · exact fun a ha b hb => hf (hDG a b (mD a ha) (mG b hb))
  · exact fun a ha b hb => hf (hEG a b (mF a ha) (mG b hb))
  · exact fun a ha b hb => hf (hED a b (mF a ha) (mD b hb))

/-! ## The probabilities -/

variable {p : ℝ}

private lemma dep_all {ι : Type*} (K : Finset ι) (c : Bool) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = c) ↑K := fun x y h => by
  constructor
  · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
  · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi

/-- For fixed `r` and `X`, no witness `v`: at most `(1 - p q^{|X|})^{n - |X| - 1}`. -/
lemma prob_noWitness (hp0 : 0 < p) (hp1 : p < 1) (r : Fin n) (X : Finset (Fin n)) :
    prob p (fun E : Config n => ∀ v, v ∉ X → v ≠ r → ¬ (E r v = true ∧ ∀ x ∈ X, E v x = false)) ≤
      (1 - p * (1 - p) ^ X.card) ^ (n - X.card - 1) := by
  classical
  set Rest : Finset (Fin n) := univ \ (X ∪ {r})
  let Bv : Fin n → (Fin n × Fin n → Bool) → Prop := fun v x =>
    (∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧ (∀ i ∈ {v} ×ˢ X, x i = false)
  let Kv : Fin n → Set (Fin n × Fin n) := fun v => ↑(({(r, v)} : Finset _) ∪ {v} ×ˢ X)
  rw [prob_eq_pr]
  have hcongr : ∀ x : Fin n × Fin n → Bool,
      (∀ v, v ∉ X → v ≠ r → ¬ (x (r, v) = true ∧ ∀ y ∈ X, x (v, y) = false)) ↔
        ∀ v ∈ Rest, ¬ Bv v x := by
    intro x
    constructor
    · rintro h v hv ⟨h1, h2⟩
      simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv
      exact h v hv.1 hv.2 ⟨h1 _ (Finset.mem_singleton_self _),
        fun y hy => h2 _ (Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hy⟩)⟩
    · rintro h v hvX hvr ⟨h1, h2⟩
      refine h v (by simp [Rest, hvX, hvr]) ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [Finset.mem_singleton.1 hi]; exact h1
      · obtain ⟨a, b⟩ := i
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 hi
        simp only [Finset.mem_singleton] at ha
        subst ha
        exact h2 b hb
  rw [pr_congr hcongr]
  rw [pr_forall_finset Rest (fun v x => ¬ Bv v x) Kv
    (fun v _ => ((dep_all _ _).and (dep_all _ _)).not.mono (by
      intro i hi; simp only [Kv, Finset.coe_union, Set.mem_union] at hi ⊢; exact hi))
    (fun v hv v' hv' hvv' => by
      simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, not_or] at hv hv'
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
        Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ <;> rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact hvv' h'
      · exact hv'.2 h.symm
      · exact hv.2 h
      · exact hvv' h)]
  have hterm : ∀ v ∈ Rest, pr p (fun x => ¬ Bv v x) = 1 - p * (1 - p) ^ X.card := by
    intro v hv
    simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, not_or] at hv
    have hB : pr p (Bv v) = p * (1 - p) ^ X.card := by
      simp only [Bv]
      rw [pr_and (dep_all _ _) (dep_all _ _) (by
        rw [Finset.disjoint_coe, Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
        exact hv.2 (h2.1.symm.trans h1.1)), pr_allTrue, pr_allFalse]
      simp
    have := pr_add_not (p := p) (Bv v)
    linarith
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hb0 : 0 ≤ 1 - p * (1 - p) ^ X.card := by
    have : (1 - p) ^ X.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hb1 : 1 - p * (1 - p) ^ X.card ≤ 1 := by
    have : 0 ≤ (1 - p) ^ X.card := pow_nonneg (by linarith) _
    nlinarith
  apply pow_le_pow_of_le_one hb0 hb1
  have : (X ∪ {r}).card ≤ X.card + 1 := (Finset.card_union_le _ _).trans (by simp)
  rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
  omega

/-- **`Pr(B1)`.** -/
theorem prob_B1_le (hp0 : 0 < p) (hp1 : p < 1) (k₀ : ℕ) :
    prob p (B1 (n := n) k₀) ≤
      n * (∑ j ∈ Finset.range (k₀ + 1), (n.choose j : ℝ)) *
        (1 - p * (1 - p) ^ k₀) ^ (n - k₀ - 1) := by
  classical
  set T : Finset (Fin n × Finset (Fin n)) := univ ×ˢ (univ.filter fun X => X.card ≤ k₀)
  have hb0 : 0 ≤ 1 - p * (1 - p) ^ k₀ := by
    have : (1 - p) ^ k₀ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  calc prob p (B1 (n := n) k₀)
      ≤ prob p (fun E : Config n => ∃ t ∈ T, ∀ v, v ∉ t.2 → v ≠ t.1 →
          ¬ (E t.1 v = true ∧ ∀ x ∈ t.2, E v x = false)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨r, X, hX, h⟩ => ⟨(r, X), ?_, h⟩
        simp [T, hX]
    _ ≤ ∑ t ∈ T, prob p (fun E : Config n => ∀ v, v ∉ t.2 → v ≠ t.1 →
          ¬ (E t.1 v = true ∧ ∀ x ∈ t.2, E v x = false)) := prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ t ∈ T, (1 - p * (1 - p) ^ k₀) ^ (n - k₀ - 1) := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [T, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at ht
        refine (prob_noWitness hp0 hp1 t.1 t.2).trans ?_
        have h0 : 0 ≤ 1 - p * (1 - p) ^ t.2.card := by
          have : (1 - p) ^ t.2.card ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          nlinarith
        have hmono : (1 - p) ^ k₀ ≤ (1 - p) ^ t.2.card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) ht
        calc (1 - p * (1 - p) ^ t.2.card) ^ (n - t.2.card - 1)
            ≤ (1 - p * (1 - p) ^ k₀) ^ (n - t.2.card - 1) :=
              pow_le_pow_left₀ h0 (by nlinarith) _
          _ ≤ _ := pow_le_pow_of_le_one hb0 (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 - p) k₀])
              (by omega)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        push_cast
        congr 1
        rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k₀ + 1))
          (fun X hX => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hX).2; omega))]
        push_cast
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show (univ.filter fun X : Finset (Fin n) => X.card ≤ k₀).filter (fun X => X.card = j)
            = powersetCard j univ from by
          ext X
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          simp only [Finset.mem_range] at hj
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨by omega, h⟩]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The four blocks of absent arrows, for fixed disjoint `G`, `D`, `F`. -/
lemma prob_fourBlocks (hp0 : 0 < p) (hp1 : p < 1) (G D F : Finset (Fin n))
    (hGD : Disjoint G D) (hGF : Disjoint G F) (hDF : Disjoint D F) :
    prob p (fun E : Config n => (∀ a ∈ D, ∀ b ∈ D, E a b = false) ∧
      (∀ a ∈ D, ∀ b ∈ G, E a b = false) ∧ (∀ a ∈ F, ∀ b ∈ G, E a b = false) ∧
      (∀ a ∈ F, ∀ b ∈ D, E a b = false)) =
      (1 - p) ^ (D.card * D.card + D.card * G.card + F.card * G.card + F.card * D.card) := by
  classical
  rw [prob_eq_pr]
  have hc : ∀ x : Fin n × Fin n → Bool,
      ((∀ a ∈ D, ∀ b ∈ D, x (a, b) = false) ∧ (∀ a ∈ D, ∀ b ∈ G, x (a, b) = false) ∧
        (∀ a ∈ F, ∀ b ∈ G, x (a, b) = false) ∧ (∀ a ∈ F, ∀ b ∈ D, x (a, b) = false)) ↔
      ((∀ i ∈ D ×ˢ D, x i = false) ∧ (∀ i ∈ D ×ˢ G, x i = false) ∧
        (∀ i ∈ F ×ˢ G, x i = false) ∧ (∀ i ∈ F ×ˢ D, x i = false)) := by
    intro x
    simp only [Finset.mem_product, and_imp, Prod.forall]
    aesop
  rw [pr_congr hc]
  have dj : ∀ {A B A' B' : Finset (Fin n)}, (Disjoint A A' ∨ Disjoint B B') →
      Disjoint (↑(A ×ˢ B) : Set (Fin n × Fin n)) ↑(A' ×ˢ B') := by
    intro A B A' B' h
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    rw [Finset.mem_product] at h1 h2
    rcases h with h | h
    · exact Finset.disjoint_left.1 h h1.1 h2.1
    · exact Finset.disjoint_left.1 h h1.2 h2.2
  rw [pr_and (dep_all _ _) ((dep_all _ _).and ((dep_all _ _).and (dep_all _ _)))
    (Set.disjoint_union_right.2 ⟨dj (Or.inr hGD.symm), Set.disjoint_union_right.2
      ⟨dj (Or.inl hDF), dj (Or.inl hDF)⟩⟩)]
  rw [pr_and (dep_all _ _) ((dep_all _ _).and (dep_all _ _))
    (Set.disjoint_union_right.2 ⟨dj (Or.inl hDF), dj (Or.inl hDF)⟩)]
  rw [pr_and (dep_all _ _) (dep_all _ _) (dj (Or.inr hGD))]
  rw [pr_allFalse, pr_allFalse, pr_allFalse, pr_allFalse]
  simp only [Finset.card_product]
  ring

/-- **`Pr(B2)`.** -/
theorem prob_B2_le (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    prob p (B2 (n := n) k) ≤ (n.choose k : ℝ) ^ 3 * (1 - p) ^ (4 * k ^ 2) := by
  classical
  set P := powersetCard k (univ : Finset (Fin n))
  set T := (P ×ˢ P ×ˢ P).filter fun t => Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧
    Disjoint t.2.1 t.2.2
  calc prob p (B2 (n := n) k)
      ≤ prob p (fun E : Config n => ∃ t ∈ T,
          (∀ a ∈ t.2.1, ∀ b ∈ t.2.1, E a b = false) ∧ (∀ a ∈ t.2.1, ∀ b ∈ t.1, E a b = false) ∧
          (∀ a ∈ t.2.2, ∀ b ∈ t.1, E a b = false) ∧ (∀ a ∈ t.2.2, ∀ b ∈ t.2.1, E a b = false)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨G, D, F, hG, hD, hF, h1, h2, h3, h4⟩ => ?_
        exact ⟨(G, D, F), by simp [T, P, hG, hD, hF, h1, h2, h3], h4⟩
    _ ≤ ∑ t ∈ T, prob p (fun E : Config n =>
          (∀ a ∈ t.2.1, ∀ b ∈ t.2.1, E a b = false) ∧ (∀ a ∈ t.2.1, ∀ b ∈ t.1, E a b = false) ∧
          (∀ a ∈ t.2.2, ∀ b ∈ t.1, E a b = false) ∧ (∀ a ∈ t.2.2, ∀ b ∈ t.2.1, E a b = false)) :=
        prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ t ∈ P ×ˢ P ×ˢ P, (1 - p) ^ (4 * k ^ 2) := by
        refine (Finset.sum_le_sum fun t ht => le_of_eq ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg (by linarith) _)
        simp only [T, P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at ht
        rw [prob_fourBlocks hp0 hp1 _ _ _ ht.2.1 ht.2.2.1 ht.2.2.2, ht.1.1, ht.1.2.1, ht.1.2.2]
        ring_nf
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_product]
        simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring

end Modal.S237
