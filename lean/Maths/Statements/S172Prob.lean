import Maths.Statements.S172Det
import Maths.Statements.S172Tools

/-!
# S172, the probabilities for one set `T` (monograph Theorem 10.21, `thm:almost-no-axiom-frames`,
Steps 1 to 3 of the proof of (a))

Uniform labelled frames `e : Fin k × Fin k → Bool` (probability `pr (1/2)`, all `k²` arrows among
the non-central points, loops included, fair coins). Notation of `S172Det.lean`; `t = |T|`,
`q = 2^{-t}`, `β = q (1 - q)`, `n = k - t`.

* `s172_pr_bad`: a point `w ∉ T` is bad with probability `β`; `s172_pr_G1`:
  `Pr(G1(T)) = (1 - β)^n` (Step 1).
* `s172_pr_G1_pair`: for two sets, `Pr(G1(T) ∧ G1(T')) ≤ (1 - 2β + 2^{-|T ∪ T'|})^{k - |T ∪ T'|}`
  (Step 1; the points of `T ∪ T'` are dropped).
* `s172_pr_notG2`: `Pr(G1 ∧ ¬G2) ≤ Pr(G1) ζ` with
  `ζ = 2^t t 2^{2jg} (1 - q/4)^n + 2^t C(n, j+1) (2 q 2^{-j})^{j+1}` (Step 2: the lower tail of
  `|C_a ∩ Ξ_s|` by `s172_low`, the upper tail of `|U_a|` by `s172_high`; `j ≤ t`).
* `s172_pr_notG3`: `Pr(G1 ∧ G2 ∧ ¬G3) ≤ Pr(G1) ε₃`, `ε₃ = k 2^t t 2^{-(g-1)}` (Step 3, by
  conditioning on the arrows with one end in `T`, `s055_pr_condition_mul`; each reserved set has
  at least `g` points, at least `g - 1` of them other than `w`).
* `s172_pr_fail`: `Pr(G1 ∧ ¬(G2 ∧ G3)) ≤ (ζ + ε₃) Pr(G1)`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k : ℕ}

/-! ## Coordinates -/

/-- The arrows between `w` and `T`. -/
def s172Kw (T : Finset (Fin k)) (w : Fin k) : Set (Fin k × Fin k) :=
  {i | (i.1 = w ∧ i.2 ∈ T) ∨ (i.1 ∈ T ∧ i.2 = w)}

/-- The arrows with exactly one end in `T`. -/
def s172KT (T : Finset (Fin k)) : Set (Fin k × Fin k) :=
  {i | (i.1 ∈ T ∧ i.2 ∉ T) ∨ (i.1 ∉ T ∧ i.2 ∈ T)}

lemma s172Kw_disj {T : Finset (Fin k)} {w w' : Fin k} (hw : w ∉ T) (hw' : w' ∉ T)
    (hne : w ≠ w') : Disjoint (s172Kw T w) (s172Kw T w') := by
  refine Set.disjoint_left.2 fun i h1 h2 => ?_
  simp only [s172Kw, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact hne (a1.symm.trans a2)
  · exact hw' (by rw [← b2]; exact b1)
  · exact hw (by rw [← b1]; exact b2)
  · exact hne (b1.symm.trans b2)

lemma s172Kw_mono {T T' : Finset (Fin k)} (h : T ⊆ T') (w : Fin k) :
    s172Kw T w ⊆ s172Kw T' w := by
  intro i hi
  simp only [s172Kw, Set.mem_ofPred_eq] at hi ⊢
  rcases hi with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, h b⟩
  · exact Or.inr ⟨h a, b⟩

lemma s172_data_dep {T : Finset (Fin k)} {w : Fin k} (hw : w ∉ T) {e e' : Fin k × Fin k → Bool}
    (h : ∀ i ∈ s172Kw T w, e i = e' i) : s172Data T e w = s172Data T e' w := by
  rw [s172Data_out hw, s172Data_out hw]
  congr 1
  · exact filter_congr fun s hs => by rw [h (w, s) (Or.inl ⟨rfl, hs⟩)]
  · exact filter_congr fun s hs => by rw [h (s, w) (Or.inr ⟨hs, rfl⟩)]

lemma s172_dep_data {T : Finset (Fin k)} {w : Fin k} (hw : w ∉ T)
    (P : Finset (Fin k) × Finset (Fin k) → Prop) :
    Random.DependsOn (fun e => P (s172Data T e w)) (s172Kw T w) := fun e e' h => by
  show P _ ↔ P _
  rw [s172_data_dep hw h]

lemma s172_dep_bad {T : Finset (Fin k)} {w : Fin k} (hw : w ∉ T) :
    Random.DependsOn (fun e => s172Bad T (s172Data T e) w) (s172Kw T w) := fun e e' h => by
  simp only [s172Bad, s172_data_dep hw h]

lemma s172_data_depT {T : Finset (Fin k)} {e e' : Fin k × Fin k → Bool}
    (h : ∀ i ∈ s172KT T, e i = e' i) : s172Data T e = s172Data T e' := by
  funext w
  by_cases hw : w ∈ T
  · simp [s172Data, hw]
  · refine s172_data_dep hw fun i hi => h i ?_
    simp only [s172Kw, Set.mem_ofPred_eq] at hi
    simp only [s172KT, Set.mem_ofPred_eq]
    rcases hi with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨a ▸ hw, b⟩
    · exact Or.inl ⟨a, b ▸ hw⟩

/-! ## Prescribed arrows -/

lemma s172_af_half (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by cases b <;> norm_num [af]

lemma s172_pr_row (w : Fin k) (F : Finset (Fin k)) (c : Fin k → Bool) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ∀ s ∈ F, e (w, s) = c s) =
      (1 / 2 : ℝ) ^ F.card := by
  have h := pr_allEq (p := (1 / 2 : ℝ)) (F.image fun s => (w, s)) (fun i => c i.2)
  rw [prod_congr rfl fun i _ => s172_af_half _, prod_const,
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2] at h
  rw [← h]
  exact pr_congr fun e => by simp

lemma s172_pr_col (w : Fin k) (F : Finset (Fin k)) (c : Fin k → Bool) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ∀ s ∈ F, e (s, w) = c s) =
      (1 / 2 : ℝ) ^ F.card := by
  have h := pr_allEq (p := (1 / 2 : ℝ)) (F.image fun s => (s, w)) (fun i => c i.1)
  rw [prod_congr rfl fun i _ => s172_af_half _, prod_const,
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1] at h
  rw [← h]
  exact pr_congr fun e => by simp

lemma s172_dep_rowP (w : Fin k) (F : Finset (Fin k)) (c : Fin k → Bool) :
    Random.DependsOn (fun e : Fin k × Fin k → Bool => ∀ s ∈ F, e (w, s) = c s)
      {i | i.1 = w ∧ i.2 ∈ F} := fun e e' h =>
  forall₂_congr fun s hs => by rw [h (w, s) ⟨rfl, hs⟩]

lemma s172_dep_colP (w : Fin k) (F : Finset (Fin k)) (c : Fin k → Bool) :
    Random.DependsOn (fun e : Fin k × Fin k → Bool => ∀ s ∈ F, e (s, w) = c s)
      {i | i.1 ∈ F ∧ i.2 = w} := fun e e' h =>
  forall₂_congr fun s hs => by rw [h (s, w) ⟨hs, rfl⟩]

lemma s172_rc_disj {G : Finset (Fin k)} {w : Fin k} (hw : w ∉ G) (F : Finset (Fin k)) :
    Disjoint ({i | i.1 = w ∧ i.2 ∈ F} : Set (Fin k × Fin k)) {i | i.1 ∈ G ∧ i.2 = w} :=
  Set.disjoint_left.2 fun _ h1 h2 => hw (h1.1 ▸ h2.1)

/-- Two independent prescriptions, a row part on `F` and a column part on `G ∌ w`. -/
lemma s172_pr_rc {w : Fin k} (F G : Finset (Fin k)) (hw : w ∉ G) (c d : Fin k → Bool) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool =>
      (∀ s ∈ F, e (w, s) = c s) ∧ ∀ s ∈ G, e (s, w) = d s) =
      (1 / 2 : ℝ) ^ F.card * (1 / 2 : ℝ) ^ G.card := by
  rw [pr_and (s172_dep_rowP w F c) (s172_dep_colP w G d) (s172_rc_disj hw F), s172_pr_row,
    s172_pr_col]

/-! ## Bad points and (G1) -/

variable {T : Finset (Fin k)}

lemma s172_bad_iff {w : Fin k} (hw : w ∉ T) (e : Fin k × Fin k → Bool) :
    s172Bad T (s172Data T e) w ↔
      (∀ s ∈ T, e (s, w) = (fun _ => true) s) ∧ ¬ ∀ s ∈ T, e (w, s) = (fun _ => true) s := by
  rw [s172Bad, s172Data_out hw]
  simp only [s172Miss, s172Pat, filter_eq_empty_iff, Bool.not_eq_false, ne_eq,
    filter_eq_self]

lemma s172_pr_bad {w : Fin k} (hw : w ∉ T) :
    pr (1 / 2 : ℝ) (fun e => s172Bad T (s172Data T e) w) =
      (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card) := by
  rw [pr_congr (s172_bad_iff hw)]
  have hdA := s172_dep_colP w T (fun _ => true)
  have hdB := (s172_dep_rowP w T (fun _ => true)).not
  rw [pr_and hdA hdB (s172_rc_disj hw T).symm, s172_pr_col]
  congr 1
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun e : Fin k × Fin k → Bool =>
    ∀ s ∈ T, e (w, s) = (fun _ => true) s)
  rw [s172_pr_row] at h
  linarith

lemma s172_card_out (T : Finset (Fin k)) : (univ \ T).card = k - T.card := by
  rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]

lemma s172_G1_iff (e : Fin k × Fin k → Bool) :
    s172G1 T (s172Data T e) ↔ ∀ w ∈ univ \ T, ¬ s172Bad T (s172Data T e) w := by
  simp [s172G1, mem_sdiff]

lemma s172_pr_notbad {w : Fin k} (hw : w ∉ T) :
    pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w) =
      1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card) := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun e => s172Bad T (s172Data T e) w)
  rw [s172_pr_bad hw] at h
  linarith

/-- **Step 1**: `Pr(G1(T)) = (1 - β)^{k - t}`. -/
theorem s172_pr_G1 (T : Finset (Fin k)) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) =
      (1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card)) ^ (k - T.card) := by
  rw [pr_congr s172_G1_iff]
  rw [pr_forall_finset (univ \ T) (fun w e => ¬ s172Bad T (s172Data T e) w) (s172Kw T)
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)]
  rw [prod_congr rfl fun w hw => s172_pr_notbad (mem_sdiff.1 hw).2, prod_const, s172_card_out]

/-- **Step 1, pairs**: `Pr(G1(T) ∧ G1(T')) ≤ (1 - 2β + 2^{-|T ∪ T'|})^{k - |T ∪ T'|}` for
`|T| = |T'| = t`. -/
theorem s172_pr_G1_pair {T' : Finset (Fin k)} {t : ℕ} (hT : T.card = t) (hT' : T'.card = t) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e)) ≤
      (1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + (1 / 2 : ℝ) ^ (T ∪ T').card) ^
        (k - (T ∪ T').card) := by
  set U := T ∪ T'
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsub : ∀ e : Fin k × Fin k → Bool,
      (s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e)) →
      ∀ w ∈ univ \ U, ¬ (s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w) := by
    rintro e ⟨h1, h2⟩ w hw
    have hw' := (mem_sdiff.1 hw).2
    rintro (h | h)
    · exact h1 w (fun h' => hw' (mem_union_left _ h')) h
    · exact h2 w (fun h' => hw' (mem_union_right _ h')) h
  have hdep : ∀ w ∈ univ \ U, Random.DependsOn
      (fun e => ¬ (s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w)) (s172Kw U w) := by
    intro w hw
    have hw' := (mem_sdiff.1 hw).2
    have hT1 : w ∉ T := fun h => hw' (mem_union_left _ h)
    have hT2 : w ∉ T' := fun h => hw' (mem_union_right _ h)
    have h1 := (s172_dep_bad hT1).mono (s172Kw_mono (show T ⊆ U from subset_union_left) w)
    have h2 := (s172_dep_bad hT2).mono (s172Kw_mono (show T' ⊆ U from subset_union_right) w)
    intro e e' h
    exact not_congr (or_congr (h1 e e' h) (h2 e e' h))
  refine (pr_mono hhalf hhalf1 hsub).trans ?_
  rw [pr_forall_finset (univ \ U) _ (s172Kw U) hdep
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)]
  rw [← s172_card_out U, ← prod_const]
  refine Finset.prod_le_prod₀ (fun w _ => pr_nonneg hhalf hhalf1 _) fun w hw => ?_
  have hw' := (mem_sdiff.1 hw).2
  have hT1 : w ∉ T := fun h => hw' (mem_union_left _ h)
  have hT2 : w ∉ T' := fun h => hw' (mem_union_right _ h)
  have hA := s172_pr_bad (T := T) hT1
  have hB := s172_pr_bad (T := T') hT2
  rw [hT] at hA
  rw [hT'] at hB
  have hor := pr_and_add_or (p := (1 / 2 : ℝ)) (fun e => s172Bad T (s172Data T e) w)
    (fun e => s172Bad T' (s172Data T' e) w)
  have hnot := pr_add_not (p := (1 / 2 : ℝ))
    (fun e => s172Bad T (s172Data T e) w ∨ s172Bad T' (s172Data T' e) w)
  have hboth : pr (1 / 2 : ℝ) (fun e => s172Bad T (s172Data T e) w ∧
      s172Bad T' (s172Data T' e) w) ≤ (1 / 2 : ℝ) ^ U.card := by
    rw [← s172_pr_col w U (fun _ => true)]
    refine pr_mono hhalf hhalf1 fun e ⟨h1, h2⟩ s hs => ?_
    rcases mem_union.1 hs with hs | hs
    · exact ((s172_bad_iff hT1 e).1 h1).1 s hs
    · exact ((s172_bad_iff hT2 e).1 h2).1 s hs
  linarith

/-! ## (G2) -/

lemma s172_pat_eq_iff {w : Fin k} (hw : w ∉ T) {a : Finset (Fin k)} (ha : a ⊆ T)
    (e : Fin k × Fin k → Bool) :
    (s172Data T e w).1 = a ↔ ∀ s ∈ T, e (w, s) = decide (s ∈ a) := by
  rw [s172Data_out hw]
  constructor
  · intro h s hs
    have := congrArg (s ∈ ·) h
    simp only [s172Pat, mem_filter, hs, true_and, eq_iff_iff] at this
    by_cases hsa : s ∈ a
    · simp [hsa, this.2 hsa]
    · simp only [hsa, decide_false]
      cases hc : e (w, s)
      · rfl
      · exact absurd (this.1 hc) hsa
  · intro h
    ext s
    simp only [s172Pat, mem_filter]
    constructor
    · rintro ⟨hs, he⟩
      rw [h s hs] at he
      simpa using he
    · intro hs
      exact ⟨ha hs, by rw [h s (ha hs)]; simpa using hs⟩

lemma s172_miss_mem_iff {w s : Fin k} (hw : w ∉ T) (hs : s ∈ T) (e : Fin k × Fin k → Bool) :
    s ∈ (s172Data T e w).2 ↔ ∀ s' ∈ ({s} : Finset (Fin k)), e (s', w) = (fun _ => false) s' := by
  rw [s172_mem_miss hw]
  simp [hs]

lemma s172_miss_disj_iff {w : Fin k} (hw : w ∉ T) {S : Finset (Fin k)} (hS : S ⊆ T)
    (e : Fin k × Fin k → Bool) :
    Disjoint (s172Data T e w).2 S ↔ ∀ s ∈ S, e (s, w) = (fun _ => true) s := by
  rw [disjoint_right]
  constructor
  · intro h s hs
    have := h hs
    rw [s172_mem_miss hw] at this
    simp only [not_and, Bool.not_eq_false] at this
    exact this (hS hs)
  · intro h s hs hm
    rw [s172_mem_miss hw] at hm
    rw [h s hs] at hm
    simp at hm

/-- The probability that `w` lies in `C_a ∩ Ξ_s`. -/
lemma s172_pr_B1 {w s : Fin k} (hw : w ∉ T) {a : Finset (Fin k)} (ha : a ⊆ T) (hs : s ∈ T) :
    pr (1 / 2 : ℝ) (fun e => (s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2) =
      (1 / 2 : ℝ) ^ T.card * (1 / 2) := by
  have hws : w ∉ ({s} : Finset (Fin k)) := by
    simp only [mem_singleton]; rintro rfl; exact hw hs
  calc _ = pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool =>
        (∀ s' ∈ T, e (w, s') = decide (s' ∈ a)) ∧
          ∀ s' ∈ ({s} : Finset (Fin k)), e (s', w) = (fun _ => false) s') :=
        pr_congr fun e => and_congr (s172_pat_eq_iff hw ha e) (s172_miss_mem_iff hw hs e)
    _ = _ := by rw [s172_pr_rc T {s} hws, card_singleton, pow_one]

/-- The probability that `w` lies in `U_a`. -/
lemma s172_pr_B2 {w : Fin k} (hw : w ∉ T) {a : Finset (Fin k)} (ha : a ⊆ T) {S : Finset (Fin k)}
    (hS : S ⊆ T) :
    pr (1 / 2 : ℝ) (fun e => (s172Data T e w).1 = a ∧ Disjoint (s172Data T e w).2 S) =
      (1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ S.card := by
  have hws : w ∉ S := fun h => hw (hS h)
  rw [← s172_pr_rc T S hws (fun s => decide (s ∈ a)) (fun _ => true)]
  exact pr_congr fun e => and_congr (s172_pat_eq_iff hw ha e) (s172_miss_disj_iff hw hS e)

lemma s172_B1_notbad {w s : Fin k} {e : Fin k × Fin k → Bool} {a : Finset (Fin k)}
    (h : (s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2) : ¬ s172Bad T (s172Data T e) w := by
  rintro ⟨h1, -⟩
  rw [h1] at h
  simp at h

/-- The lower tail of `|C_a ∩ Ξ_s|`. -/
theorem s172_pr_CX_low {a : Finset (Fin k)} (ha : a ⊆ T) {s : Fin k} (hs : s ∈ T) (m : ℕ) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧
        (s172CX T (s172Data T e) a s).card < m) ≤
      2 ^ m * (1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card)) ^ (k - T.card) *
        (1 - (1 / 2 : ℝ) ^ T.card / 4) ^ (k - T.card) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set q := (1 / 2 : ℝ) ^ T.card
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hhalf hhalf1
  have h := s172_low hhalf hhalf1 (univ \ T) (s172Kw T)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)
    (fun w e => ¬ s172Bad T (s172Data T e) w)
    (fun w e => (s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2)
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw => s172_dep_data (mem_sdiff.1 hw).2 (fun d => d.1 = a ∧ s ∈ d.2))
    (fun w _ e h => s172_B1_notbad h) m
  have hev : (fun e => s172G1 T (s172Data T e) ∧ (s172CX T (s172Data T e) a s).card < m) =
      (fun e => (∀ w ∈ univ \ T, ¬ s172Bad T (s172Data T e) w) ∧
        ((univ \ T).filter fun w => (s172Data T e w).1 = a ∧ s ∈ (s172Data T e w).2).card < m) :=
    funext fun e => by rw [s172_G1_iff]; rfl
  rw [hev]
  refine h.trans ?_
  rw [prod_congr rfl fun w hw => by
    rw [s172_pr_notbad (mem_sdiff.1 hw).2, s172_pr_B1 (mem_sdiff.1 hw).2 ha hs], prod_const,
    s172_card_out, mul_assoc, ← mul_pow]
  have hq : (1 / 2 : ℝ) ^ T.card = q := rfl
  rw [hq]
  have h3 : 0 ≤ q ^ 2 * (1 - q) := mul_nonneg (sq_nonneg q) (by linarith)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity)
  · nlinarith
  · nlinarith

/-- The upper tail of `|U_a|`. -/
theorem s172_pr_U_high {j : ℕ} (hj : j ≤ T.card) {a : Finset (Fin k)} (ha : a ⊆ T) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧
        j + 1 ≤ (s172U T j (s172Data T e) a).card) ≤
      ((k - T.card).choose (j + 1) : ℝ) * ((1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ j) ^ (j + 1) *
        (1 - (1 / 2 : ℝ) ^ T.card * (1 - (1 / 2 : ℝ) ^ T.card)) ^ (k - T.card - (j + 1)) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hS := s172Sig0_sub T j
  have hSc := s172Sig0_card hj
  have h := s172_high hhalf hhalf1 (univ \ T) (s172Kw T)
    (fun w hw w' hw' hne => s172Kw_disj (mem_sdiff.1 hw).2 (mem_sdiff.1 hw').2 hne)
    (fun w e => ¬ s172Bad T (s172Data T e) w)
    (fun w e => (s172Data T e w).1 = a ∧ Disjoint (s172Data T e w).2 (s172Sig0 T j))
    (fun w hw => (s172_dep_bad (mem_sdiff.1 hw).2).not)
    (fun w hw => s172_dep_data (mem_sdiff.1 hw).2
      (fun d => d.1 = a ∧ Disjoint d.2 (s172Sig0 T j))) (j + 1)
  have hev : (fun e => s172G1 T (s172Data T e) ∧ j + 1 ≤ (s172U T j (s172Data T e) a).card) =
      (fun e => (∀ w ∈ univ \ T, ¬ s172Bad T (s172Data T e) w) ∧
        j + 1 ≤ ((univ \ T).filter fun w => (s172Data T e w).1 = a ∧
          Disjoint (s172Data T e w).2 (s172Sig0 T j)).card) :=
    funext fun e => by rw [s172_G1_iff]; rfl
  rw [hev]
  refine h.trans (le_of_eq ?_)
  rw [sum_congr rfl fun S hS' => by
    have hSW : S ⊆ univ \ T := (mem_powersetCard.1 hS').1
    rw [prod_congr rfl fun w hw => s172_pr_B2 (mem_sdiff.1 (hSW hw)).2 ha hS,
      prod_congr rfl fun w hw => s172_pr_notbad (mem_sdiff.1 (mem_sdiff.1 hw).1).2, prod_const,
      prod_const, card_sdiff_of_subset hSW, (mem_powersetCard.1 hS').2, s172_card_out, hSc]]
  rw [sum_const, card_powersetCard, s172_card_out, nsmul_eq_mul]
  ring

/-- **Step 2**: `Pr(G1 ∧ ¬G2) ≤ Pr(G1) ζ`. -/
theorem s172_pr_notG2 {j g : ℕ} (hj : j ≤ T.card) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ ¬ s172G2 T j g (s172Data T e)) ≤
      pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) *
        (2 ^ T.card * (T.card * 2 ^ (2 * j * g) * (1 - (1 / 2 : ℝ) ^ T.card / 4) ^ (k - T.card) +
          ((k - T.card).choose (j + 1) : ℝ) *
            (2 * (1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ j) ^ (j + 1))) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set t := T.card
  set n := k - t
  set q := (1 / 2 : ℝ) ^ t
  set α := 1 - q * (1 - q)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hhalf hhalf1
  have hα : 1 / 2 ≤ α := by nlinarith
  have hα1 : α ≤ 1 := by nlinarith
  rw [s172_pr_G1]
  set P := (T.powerset.erase T)
  have hsub : ∀ e : Fin k × Fin k → Bool,
      (s172G1 T (s172Data T e) ∧ ¬ s172G2 T j g (s172Data T e)) →
      ∃ a ∈ P, (∃ s ∈ T, s172G1 T (s172Data T e) ∧
          (s172CX T (s172Data T e) a s).card < 2 * j * g) ∨
        (s172G1 T (s172Data T e) ∧ j + 1 ≤ (s172U T j (s172Data T e) a).card) := by
    rintro e ⟨h1, h2⟩
    simp only [s172G2, not_forall, not_and_or, not_le] at h2
    obtain ⟨a, haT, hne, h⟩ := h2
    refine ⟨a, mem_erase.2 ⟨hne, haT⟩, ?_⟩
    rcases h with ⟨s, hs, hlt⟩ | hlt
    · exact Or.inl ⟨s, hs, h1, hlt⟩
    · exact Or.inr ⟨h1, hlt⟩
  have hterm : ∀ a ∈ P, pr (1 / 2 : ℝ) (fun e => (∃ s ∈ T, s172G1 T (s172Data T e) ∧
          (s172CX T (s172Data T e) a s).card < 2 * j * g) ∨
        (s172G1 T (s172Data T e) ∧ j + 1 ≤ (s172U T j (s172Data T e) a).card)) ≤
      α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n +
        (n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1)) := by
    intro a haP
    have ha : a ⊆ T := mem_powerset.1 (mem_of_mem_erase haP)
    refine (pr_or_le hhalf hhalf1 _ _).trans ?_
    have h1 : pr (1 / 2 : ℝ) (fun e => ∃ s ∈ T, s172G1 T (s172Data T e) ∧
        (s172CX T (s172Data T e) a s).card < 2 * j * g) ≤
        α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n) := by
      refine (pr_exists_le hhalf hhalf1 _ _).trans ?_
      refine (sum_le_sum fun s hs => s172_pr_CX_low ha hs (2 * j * g)).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul]
      ring
    have h2 : pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧
        j + 1 ≤ (s172U T j (s172Data T e) a).card) ≤
        α ^ n * ((n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1)) := by
      refine (s172_pr_U_high hj ha).trans ?_
      by_cases hjn : j + 1 ≤ n
      · have hpow : α ^ (n - (j + 1)) ≤ α ^ n * 2 ^ (j + 1) := by
          have : α ^ n = α ^ (n - (j + 1)) * α ^ (j + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this, mul_assoc]
          have h2a : 1 ≤ α ^ (j + 1) * 2 ^ (j + 1) := by
            rw [← mul_pow]; exact one_le_pow₀ (by linarith)
          have : 0 ≤ α ^ (n - (j + 1)) := pow_nonneg (by linarith) _
          nlinarith
        have hc : (0 : ℝ) ≤ (n.choose (j + 1) : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ (j + 1) := by
          positivity
        calc (n.choose (j + 1) : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ (j + 1) * α ^ (n - (j + 1))
            ≤ (n.choose (j + 1) : ℝ) * (q * (1 / 2 : ℝ) ^ j) ^ (j + 1) *
                (α ^ n * 2 ^ (j + 1)) := mul_le_mul_of_nonneg_left hpow hc
          _ = _ := by ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    nlinarith
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ a ∈ P, (∃ s ∈ T, s172G1 T (s172Data T e) ∧
          (s172CX T (s172Data T e) a s).card < 2 * j * g) ∨
        (s172G1 T (s172Data T e) ∧ j + 1 ≤ (s172U T j (s172Data T e) a).card)) :=
        pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ a ∈ P, pr (1 / 2 : ℝ) (fun e => (∃ s ∈ T, s172G1 T (s172Data T e) ∧
          (s172CX T (s172Data T e) a s).card < 2 * j * g) ∨
        (s172G1 T (s172Data T e) ∧ j + 1 ≤ (s172U T j (s172Data T e) a).card)) :=
        pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ a ∈ P, α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n +
        (n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1)) := sum_le_sum hterm
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hP : (P.card : ℝ) ≤ 2 ^ t := by
          have : P.card ≤ 2 ^ t := (card_erase_le).trans (card_powerset T).le
          exact_mod_cast this
        have h0 : 0 ≤ α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n +
            (n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1)) := by
          have : 0 ≤ 1 - q / 4 := by linarith
          positivity
        calc (P.card : ℝ) * (α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n +
            (n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1)))
            ≤ 2 ^ t * (α ^ n * (t * 2 ^ (2 * j * g) * (1 - q / 4) ^ n +
              (n.choose (j + 1) : ℝ) * (2 * q * (1 / 2 : ℝ) ^ j) ^ (j + 1))) :=
              mul_le_mul_of_nonneg_right hP h0
          _ = _ := by ring

/-! ## (G3) -/

lemma s172_res_out {j g : ℕ} {D : s172D k} {a : Finset (Fin k)} {s : Fin k}
    (hs : s ∈ s172SigA T j D a) : s172Res T j g D a s ⊆ univ \ T := by
  classical
  unfold s172Res
  split_ifs with h
  · exact ((Classical.choose_spec h).1 s hs).1.trans (filter_subset _ _)
  · exact empty_subset _

lemma s172_dep_G3 {j g : ℕ} (D : s172D k) :
    Random.DependsOn (fun e => ¬ s172G3 T j g D e) (s172KT T)ᶜ := fun e e' h => by
  refine not_congr (forall₂_congr fun w hw => forall₂_congr fun a _ => imp_congr_right
    fun _ => forall₂_congr fun s hs => exists_congr fun v => and_congr_right fun hv => ?_)
  have hvT : v ∉ T := (mem_sdiff.1 (s172_res_out hs hv)).2
  have hK : (w, v) ∈ (s172KT T)ᶜ := by
    simp only [s172KT, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_and, not_not]
    exact ⟨fun h' => absurd h' hw, fun _ => hvT⟩
  rw [h (w, v) hK]

/-- The failure of (G3) for fixed groups. -/
lemma s172_pr_notG3_fixed {j g : ℕ} {D : s172D k} (hD : ∀ w, (D w).2 ⊆ T) (h1 : s172G1 T D)
    (h2 : s172G2 T j g D) :
    pr (1 / 2 : ℝ) (fun e => ¬ s172G3 T j g D e) ≤
      k * (2 ^ T.card * (T.card * (1 / 2 : ℝ) ^ (g - 1))) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set P := T.powerset.erase T
  have hsub : ∀ e : Fin k × Fin k → Bool, ¬ s172G3 T j g D e →
      ∃ w ∈ (univ : Finset (Fin k)), ∃ a ∈ P, ∃ s ∈ s172SigA T j D a,
        ∀ v ∈ (s172Res T j g D a s).erase w, e (w, v) = (fun _ => false) v := by
    intro e h
    simp only [s172G3, not_forall, not_exists, not_and] at h
    obtain ⟨w, -, a, haT, hne, s, hs, h⟩ := h
    refine ⟨w, mem_univ _, a, mem_erase.2 ⟨hne, haT⟩, s, hs, fun v hv => ?_⟩
    obtain ⟨hvw, hv⟩ := mem_erase.1 hv
    simpa using h v hv hvw
  have hterm : ∀ a ∈ P, ∀ s ∈ s172SigA T j D a, ∀ w : Fin k,
      pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool =>
        ∀ v ∈ (s172Res T j g D a s).erase w, e (w, v) = (fun _ => false) v) ≤
        (1 / 2 : ℝ) ^ (g - 1) := by
    intro a ha s hs w
    rw [s172_pr_row]
    have hok := s172_res_spec hD h1 h2 (mem_of_mem_erase ha) (ne_of_mem_erase ha)
    have hc := (hok.1 s hs).2
    have : g - 1 ≤ ((s172Res T j g D a s).erase w).card := by
      have := pred_card_le_card_erase (s := s172Res T j g D a s) (a := w)
      omega
    exact pow_le_pow_of_le_one hhalf hhalf1 this
  have hsig : ∀ a ∈ P, (s172SigA T j D a).card ≤ T.card := fun a ha =>
    card_le_card (s172SigA_sub hD h1 (ne_of_mem_erase ha))
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ w ∈ (univ : Finset (Fin k)), ∃ a ∈ P,
        ∃ s ∈ s172SigA T j D a,
          ∀ v ∈ (s172Res T j g D a s).erase w, e (w, v) = (fun _ => false) v) :=
        pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ w : Fin k, ∑ a ∈ P, ∑ s ∈ s172SigA T j D a, (1 / 2 : ℝ) ^ (g - 1) := by
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun w _ => ?_)
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun a ha => ?_)
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun s hs => ?_)
        exact hterm a ha s hs w
    _ ≤ ∑ w : Fin k, ∑ a ∈ P, (T.card * (1 / 2 : ℝ) ^ (g - 1)) := by
        refine sum_le_sum fun w _ => sum_le_sum fun a ha => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsig a ha) (by positivity)
    _ ≤ _ := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        have hP : (P.card : ℝ) ≤ 2 ^ T.card := by
          have : P.card ≤ 2 ^ T.card := (card_erase_le).trans (card_powerset T).le
          exact_mod_cast this
        have : (0 : ℝ) ≤ T.card * (1 / 2 : ℝ) ^ (g - 1) := by positivity
        have hk : (0 : ℝ) ≤ k := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP this) hk

/-- **Step 3**: `Pr(G1 ∧ G2 ∧ ¬G3) ≤ Pr(G1) ε₃`, `ε₃ = k 2^t t 2^{-(g-1)}`. -/
theorem s172_pr_notG3 (j g : ℕ) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G2 T j g (s172Data T e) ∧
        ¬ s172G3 T j g (s172Data T e) e) ≤
      pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) *
        (k * (2 ^ T.card * (T.card * (1 / 2 : ℝ) ^ (g - 1)))) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hH : Random.DependsOn (fun e => s172G1 T (s172Data T e)) (s172KT T) := fun e e' h => by
    show s172G1 T _ ↔ s172G1 T _
    rw [s172_data_depT h]
  have := s055_pr_condition_mul hhalf hhalf1 (fun e => s172G1 T (s172Data T e)) hH
    (s172Data T) (fun x y h => s172_data_depT h)
    (fun D => (∀ w, (D w).2 ⊆ T) ∧ s172G1 T D ∧ s172G2 T j g D)
    (fun D e => ¬ s172G3 T j g D e) (fun D _ => s172_dep_G3 D) (by positivity)
    (fun D hD => s172_pr_notG3_fixed hD.1 hD.2.1 hD.2.2)
  refine le_trans (pr_mono hhalf hhalf1 fun e h => ?_) this
  exact ⟨h.1, ⟨fun w => (s172Data_sub e w).2, h.1, h.2.1⟩, h.2.2⟩

/-- **Steps 2 and 3 together**: `Pr(G1 ∧ ¬(G2 ∧ G3)) ≤ Pr(G1) (ζ + ε₃)`. -/
theorem s172_pr_fail {j g : ℕ} (hj : j ≤ T.card) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧
        ¬ (s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e)) ≤
      (2 ^ T.card * (T.card * 2 ^ (2 * j * g) * (1 - (1 / 2 : ℝ) ^ T.card / 4) ^ (k - T.card) +
          ((k - T.card).choose (j + 1) : ℝ) *
            (2 * (1 / 2 : ℝ) ^ T.card * (1 / 2 : ℝ) ^ j) ^ (j + 1)) +
        k * (2 ^ T.card * (T.card * (1 / 2 : ℝ) ^ (g - 1)))) *
      pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h2 := s172_pr_notG2 (T := T) (k := k) (g := g) hj
  have h3 := s172_pr_notG3 (T := T) j g
  have hsplit := pr_or_le (p := (1 / 2 : ℝ)) hhalf hhalf1
    (fun e => s172G1 T (s172Data T e) ∧ ¬ s172G2 T j g (s172Data T e))
    (fun e => s172G1 T (s172Data T e) ∧ s172G2 T j g (s172Data T e) ∧
        ¬ s172G3 T j g (s172Data T e) e)
  have hmono := pr_mono (p := (1 / 2 : ℝ)) hhalf hhalf1
    (A := fun e => s172G1 T (s172Data T e) ∧
        ¬ (s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e))
    (B := fun e => (s172G1 T (s172Data T e) ∧ ¬ s172G2 T j g (s172Data T e)) ∨
      (s172G1 T (s172Data T e) ∧ s172G2 T j g (s172Data T e) ∧
        ¬ s172G3 T j g (s172Data T e) e)) fun e h => by
      by_cases h2' : s172G2 T j g (s172Data T e)
      · exact Or.inr ⟨h.1, h2', fun h3 => h.2 ⟨h2', h3⟩⟩
      · exact Or.inl ⟨h.1, h2'⟩
  linarith


end Modal
