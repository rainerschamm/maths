import Maths.Random.Indep
import Mathlib.Order.Interval.Finset.Nat

/-!
# The probability `Φ` of a prescribed partition, and the expected number of partitions

Monograph, chapter 4, equation `eq:Phi` (used by S6 and S13). For a map `f : Fin n → S` onto the
points of a finite frame `(S, RF)` with clusters `P_t = f⁻¹(t)`, the arrows between different
ordered pairs of clusters are independent, and

  `Pr(f is a p-morphism) = ∏_{c → t} (1 - q^{|P_t|})^{|P_c|} ∏_{c ↛ t} q^{|P_c| |P_t|}`

(`s006_prob_pmorphism`; the product runs over all ordered pairs `(c, t)`, equal or not).

The expected number of `ℱ`-partitions of `𝒢_n` is the expected number of surjective p-morphisms
`𝒢_n ↠ ℱ` (an `ℱ`-partition with prescribed clusters is the same as such a map),

  `s006Count p RF n = ∑_f Pr(f is surjective and a p-morphism)`

(`s006Count`, by linearity of expectation a true expectation; `s006_count_eq` writes it with
`Φ`), and `Pr(𝒢_n ↠ ℱ) ≤ s006Count p RF n` (`s006_prob_mapsOnto_le`, the first moment).
-/

namespace Modal.Random

open Finset

variable {p : ℝ} {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The size `|P_t|` of the cluster of `t`. -/
def s006cnt (f : Fin n → S) (t : S) : ℕ := (univ.filter fun u => f u = t).card

/-- The factor of `eq:Phi` for the ordered pair `(c, t)`:
`(1 - q^{|P_t|})^{|P_c|}` if `c → t`, and `(q^{|P_t|})^{|P_c|}` if not. -/
noncomputable def s006fac (p : ℝ) (RF : S → S → Prop) [DecidableRel RF] (f : Fin n → S)
    (c t : S) : ℝ :=
  (if RF c t then 1 - (1 - p) ^ s006cnt f t else (1 - p) ^ s006cnt f t) ^ s006cnt f c

/-- The expected number of `ℱ`-partitions of `𝒢_n`: the sum over all maps `f` of the
probability that `f` is a surjective p-morphism. -/
noncomputable def s006Count (p : ℝ) (RF : S → S → Prop) (n : ℕ) : ℝ :=
  ∑ f : Fin n → S, prob p (fun E : Config n => Function.Surjective f ∧ IsPMorphism (rel E) RF f)

omit [Fintype S] [DecidableEq S] in
lemma s006_dep_allFalse {ι : Type*} (K : Finset ι) :
    DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = false) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i (mem_coe.2 hi)]

omit [Fintype S] [DecidableEq S] in
lemma s006_dep_someTrue {ι : Type*} (K : Finset ι) :
    DependsOn (fun x : ι → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h =>
  exists_congr fun i => and_congr_right fun hi => by rw [h i (mem_coe.2 hi)]

/-- The row condition of a point sent to `c`. -/
def s006Row (RF : S → S → Prop) [DecidableRel RF] (f : Fin n → S) (c : S) (r : Fin n → Bool) :
    Prop :=
  ∀ t ∈ (univ : Finset S), if RF c t then ∃ v ∈ univ.filter (fun u => f u = t), r v = true
    else ∀ v ∈ univ.filter (fun u => f u = t), r v = false

omit [Fintype S] in
lemma s006_fiber_disjoint (f : Fin n → S) {t t' : S} (h : t ≠ t') :
    Disjoint (↑(univ.filter fun u => f u = t) : Set (Fin n))
      ↑(univ.filter fun u => f u = t') := by
  rw [disjoint_coe, disjoint_left]
  intro u h1 h2
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  exact h (h1 ▸ h2)

lemma s006_row_prob (RF : S → S → Prop) [DecidableRel RF] (f : Fin n → S) (c : S) :
    rowProb p (s006Row RF f c) =
      ∏ t, (if RF c t then 1 - (1 - p) ^ s006cnt f t else (1 - p) ^ s006cnt f t) := by
  classical
  have h : rowProb p (s006Row RF f c) = pr p (s006Row RF f c) := rfl
  rw [h]
  unfold s006Row
  rw [pr_forall_finset univ _ (fun t => ↑(univ.filter fun u => f u = t)) ?_ ?_]
  · refine prod_congr rfl fun t _ => ?_
    by_cases hc : RF c t
    · simp only [hc, ↓reduceIte]; exact pr_someTrue _
    · simp only [hc, ↓reduceIte]; exact pr_allFalse _
  · intro t _
    by_cases hc : RF c t
    · simp only [hc, ↓reduceIte]; exact s006_dep_someTrue _
    · simp only [hc, ↓reduceIte]; exact s006_dep_allFalse _
  · intro t _ t' _ htt
    exact s006_fiber_disjoint f htt

/-- **`eq:Phi`**: the probability that `f` is a p-morphism. -/
theorem s006_prob_pmorphism (RF : S → S → Prop) [DecidableRel RF] (f : Fin n → S) :
    prob p (fun E : Config n => IsPMorphism (rel E) RF f) = ∏ c, ∏ t, s006fac p RF f c t := by
  classical
  have hev : (fun E : Config n => IsPMorphism (rel E) RF f) =
      fun E => ∀ u, s006Row RF f (f u) (E u) := by
    funext E
    apply propext
    constructor
    · intro hf u t _
      by_cases hc : RF (f u) t
      · simp only [hc, ↓reduceIte]
        obtain ⟨v, huv, hv⟩ := hf.back u t hc
        exact ⟨v, by simp [hv], huv⟩
      · simp only [hc, ↓reduceIte]
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        by_contra hE
        have := hf.forth u v (by simpa [rel] using hE)
        rw [hv] at this
        exact hc this
    · intro h
      refine ⟨fun u v huv => ?_, fun u t ht => ?_⟩
      · by_contra hc
        have := h u (f v) (mem_univ _)
        simp only [hc, ↓reduceIte] at this
        have := this v (by simp)
        simp [rel, this] at huv
      · have := h u t (mem_univ _)
        simp only [ht, ↓reduceIte] at this
        obtain ⟨v, hv, huv⟩ := this
        exact ⟨v, huv, by simpa using hv⟩
  rw [hev, prob_rows (fun u => s006Row RF f (f u))]
  simp only [s006_row_prob]
  rw [← prod_fiberwise univ f (fun u => ∏ t, (if RF (f u) t then 1 - (1 - p) ^ s006cnt f t
    else (1 - p) ^ s006cnt f t))]
  refine prod_congr rfl fun c _ => ?_
  rw [prod_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], prod_const, ← prod_pow]
  rfl

omit [Fintype S] in
lemma s006_fac_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (RF : S → S → Prop) [DecidableRel RF]
    (f : Fin n → S) (c t : S) : 0 ≤ s006fac p RF f c t := by
  have h0 : 0 ≤ (1 - p) ^ s006cnt f t := pow_nonneg (by linarith) _
  have h1 : (1 - p) ^ s006cnt f t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold s006fac
  split_ifs
  · exact pow_nonneg (by linarith) _
  · exact pow_nonneg h0 _

omit [Fintype S] in
lemma s006_fac_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (RF : S → S → Prop) [DecidableRel RF]
    (f : Fin n → S) (c t : S) : s006fac p RF f c t ≤ 1 := by
  have h0 : 0 ≤ (1 - p) ^ s006cnt f t := pow_nonneg (by linarith) _
  have h1 : (1 - p) ^ s006cnt f t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold s006fac
  split_ifs
  · exact pow_le_one₀ (by linarith) (by linarith)
  · exact pow_le_one₀ h0 h1

omit [Fintype S] [DecidableEq S] in
/-- Dropping factors in `[0, 1]` from a product. -/
lemma s006_prod_le_sub {α : Type*} [Fintype α] (g : α → ℝ)
    (h0 : ∀ a, 0 ≤ g a) (h1 : ∀ a, g a ≤ 1) (T : Finset α) : ∏ a, g a ≤ ∏ a ∈ T, g a := by
  classical
  rw [← prod_sdiff (subset_univ T)]
  have hA : ∏ a ∈ univ \ T, g a ≤ 1 := prod_le_one₀ (fun a _ => h0 a) fun a _ => h1 a
  have hB : 0 ≤ ∏ a ∈ T, g a := prod_nonneg fun a _ => h0 a
  nlinarith

/-- `Φ` as one product over the ordered pairs, bounded by the product over any set `T` of
pairs. -/
lemma s006_phi_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (RF : S → S → Prop) [DecidableRel RF]
    (f : Fin n → S) (T : Finset (S × S)) :
    ∏ c, ∏ t, s006fac p RF f c t ≤ ∏ ct ∈ T, s006fac p RF f ct.1 ct.2 := by
  rw [← Fintype.prod_prod_type']
  exact s006_prod_le_sub (fun ct => s006fac p RF f ct.1 ct.2)
    (fun ct => s006_fac_nonneg hp hp1 RF f _ _) (fun ct => s006_fac_le_one hp hp1 RF f _ _) T

/-- The expected number of partitions in terms of `Φ`. -/
lemma s006_count_eq (RF : S → S → Prop) [DecidableRel RF] :
    s006Count p RF n =
      ∑ f : Fin n → S, if Function.Surjective f then ∏ c, ∏ t, s006fac p RF f c t else 0 := by
  classical
  unfold s006Count
  refine sum_congr rfl fun f _ => ?_
  by_cases hs : Function.Surjective f
  · simp only [hs, true_and, ↓reduceIte]
    exact s006_prob_pmorphism RF f
  · simp only [hs, false_and, ↓reduceIte]
    unfold prob
    simp

omit [DecidableEq S] in
/-- **The first moment**: `Pr(𝒢_n ↠ ℱ) ≤ E X_ℱ`. -/
lemma s006_prob_mapsOnto_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (RF : S → S → Prop) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ s006Count p RF n := by
  classical
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => ∃ f ∈ (univ : Finset (Fin n → S)),
          Function.Surjective f ∧ IsPMorphism (rel E) RF f) :=
        prob_mono hp hp1 fun E ⟨f, hs, hf⟩ => ⟨f, mem_univ _, hs, hf⟩
    _ ≤ s006Count p RF n := prob_exists_le hp hp1 _ _

/-- The cluster sizes add up to `n`. -/
lemma s006_sum_cnt (f : Fin n → S) : ∑ t, s006cnt f t = n := by
  unfold s006cnt
  rw [← card_eq_sum_card_fiberwise (fun u _ => mem_univ (f u)), card_univ, Fintype.card_fin]

/-- Sums over non-empty sets grouped by size. -/
lemma s006_sum_nonempty (G : ℕ → ℝ) :
    ∑ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A => A.Nonempty), G A.card =
      ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * G k := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 n) (fun A hA => by
    have hne : A.Nonempty := (mem_filter.1 hA).2
    have : A.card ≤ n := by simpa using card_le_univ A
    simp only [mem_Icc]
    exact ⟨card_pos.2 hne, this⟩)]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
  congr 1
  have : ((univ : Finset (Finset (Fin n))).filter (fun A => A.Nonempty)).filter
      (fun t => t.card = k) = powersetCard k (univ : Finset (Fin n)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨card_pos.1 (by omega), h⟩⟩
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

end Modal.Random
