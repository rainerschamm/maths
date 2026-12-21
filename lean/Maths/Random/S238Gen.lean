import Maths.Random.S238Frame
import Maths.Random.S234BFail

/-!
# S238, part 2: the bulk classes for fixed classes `π` on `Q` (general form)

For fixed classes `π : Fin n → s238_C` on a set `Q` and a set `B` of bulk points disjoint from
`Q`, under fair coins: the label of `v ∈ B` is `s234_miss Q π x v`, `s(M)` (`s238_sG`) is the
number of the points of `Q` in the classes of `M`, and a bulk point is conditioned on having an
admissible label (`s238_admL`: it has an arrow into a `D`-class and into an `E`-class).

If all classes are non-empty and every admissible `M` has `s(M) ≤ s₀` or `s(M) ≥ s₁`
(`s238_KG`), then with conditional probability near `1`

* `s238_N3`: every label that occurs has `s(M) ≤ s₀`;
* `s238_N4`: for every admissible `M` with `s(M) ≤ s₀`, every point has an arrow to a bulk
  point with the label `M`

(`s238_pr_fail3`): a label with `s(M) ≥ s₁` occurs with probability at most `|B| 2^{-s₁}/g`
(first moment), and a given point misses the class of a label with `s(M) ≤ s₀` with probability
at most `(1 - 2^{-s₀-16}/g)^{|B|}` (a product over the bulk). This is the method of
`Maths/Random/S234BCond.lean`, with the labels of all fifteen classes.

Also `s238_pr_miss`: one point misses one class with probability `2^{-|class|}`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (Q B : Finset (Fin n)) (π : Fin n → s238_C)

/-- The book's `s(M)`: the number of points in the classes of `M`. -/
def s238_sG (M : s238_Lab) : ℕ := (Q.filter fun d => M (π d) = true).card

/-- The label of `v` is admissible. -/
def s238_Gd (v : Fin n) (x : s234_St n) : Prop := s238_admL (s234_miss Q π x v)

/-- N3: every label of a point of `B` has `s(M) ≤ s₀`. -/
def s238_N3 (s0 : ℕ) (x : s234_St n) : Prop :=
  ∀ v ∈ B, s238_sG Q π (s234_miss Q π x v) ≤ s0

/-- N4: every point has an arrow into the class of every admissible label with `s(M) ≤ s₀`. -/
def s238_N4 (s0 : ℕ) (x : s234_St n) : Prop :=
  ∀ M, s238_admL M → s238_sG Q π M ≤ s0 →
    ∀ u, ∃ v ∈ B, s234_miss Q π x v = M ∧ x (u, v) = true

/-- The classes are good for `s₀`, `s₁`. -/
def s238_KG (s0 s1 : ℕ) : Prop :=
  (∀ i, ∃ d ∈ Q, π d = i) ∧ ∀ M, s238_admL M → s238_sG Q π M ≤ s0 ∨ s1 ≤ s238_sG Q π M

/-- The arrows from `v` into `Q`. -/
def s238_Row (v : Fin n) : Set (Fin n × Fin n) := {c | c.1 = v ∧ c.2 ∈ Q}

/-- The arrows from `v` into `Q` and the arrow `u → v`. -/
def s238_Blk (u v : Fin n) : Set (Fin n × Fin n) := {c | (c.1 = v ∧ c.2 ∈ Q) ∨ c = (u, v)}

variable {Q B π}

lemma s238_lab_congr {v : Fin n} {x x' : s234_St n} (h : ∀ c ∈ s238_Row Q v, x c = x' c) :
    s234_miss Q π x v = s234_miss Q π x' v :=
  s234_miss_congr (fun _ _ => rfl) fun d hd => h (v, d) ⟨rfl, hd⟩

lemma s238_dep_lab (v : Fin n) (P : s238_Lab → Prop) :
    Dep (fun x : s234_St n => P (s234_miss Q π x v)) (s238_Row Q v) := fun x x' h => by
  change P _ ↔ P _
  rw [s238_lab_congr h]

lemma s238_row_sub (u v : Fin n) : s238_Row Q v ⊆ s238_Blk Q u v := fun _ h => Or.inl h

lemma s238_row_disj {v v' : Fin n} (h : v ≠ v') : Disjoint (s238_Row Q v) (s238_Row Q v') := by
  rw [Set.disjoint_left]
  rintro c ⟨h1, -⟩ ⟨h2, -⟩
  exact h (h1.symm.trans h2)

lemma s238_blk_disj (hB : Disjoint B Q) {v v' : Fin n} (hv : v ∈ B) (hv' : v' ∈ B)
    (h : v ≠ v') (u u' : Fin n) : Disjoint (s238_Blk Q u v) (s238_Blk Q u' v') := by
  rw [Set.disjoint_left]
  rintro c (⟨h1, h2⟩ | rfl) (⟨h3, h4⟩ | h3)
  · exact h (h1.symm.trans h3)
  · rw [h3] at h2; exact Finset.disjoint_left.1 hB hv' h2
  · exact Finset.disjoint_left.1 hB hv h4
  · exact h (Prod.mk.inj h3).2

/-- One point misses one class with probability `2^{-|class|}`. -/
lemma s238_pr_miss (Q : Finset (Fin n)) (π : Fin n → s238_C) (u : Fin n) (i : s238_C)
    {s : ℕ} (hs : s ≤ (Q.filter fun e => π e = i).card) :
    pr (1 / 2) (fun x : s234_St n => ¬ ∃ e ∈ Q, π e = i ∧ x (u, e) = true) ≤
      (1 / 2 : ℝ) ^ s := by
  classical
  have h := pr_allFalse (p := (1 / 2 : ℝ))
    ((Q.filter fun e => π e = i).image fun e => ((u, e) : Fin n × Fin n))
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  refine le_trans (le_of_eq ?_) (h.le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs))
  refine pr_congr fun x => ?_
  simp only [mem_image, mem_filter, forall_exists_index, and_imp, not_exists, not_and]
  constructor
  · rintro h c e he hi rfl
    simpa using h e he hi
  · intro h e he hi
    simpa using h (u, e) e he hi rfl

/-! ## The probability of a label -/

/-- **The upper bound**: `P(lab v = M) ≤ 2^{-s(M)}`. -/
lemma s238_pr_lab_le (v : Fin n) (M : s238_Lab) :
    pr (1 / 2) (fun x : s234_St n => s234_miss Q π x v = M) ≤ (1 / 2 : ℝ) ^ s238_sG Q π M := by
  classical
  set W := Q.filter fun d => M (π d) = true with hW
  have hcard : (W.image fun d => ((v, d) : Fin n × Fin n)).card = s238_sG Q π M := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (W.image fun d => ((v, d) : Fin n × Fin n))
  rw [hcard, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  refine pr_mono (by norm_num) (by norm_num) ?_
  rintro x hl c hc'
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc'
  obtain ⟨hdQ, hm⟩ := mem_filter.1 hd
  rw [← hl] at hm
  exact s234_miss_true.1 hm d hdQ rfl

lemma s238_card_C : (univ : Finset s238_C).card = 15 := by rfl

/-- **The lower bound**: `P(lab v = M) ≥ 2^{-s(M) - 15}` when all classes are non-empty. -/
lemma s238_pr_lab_ge (hQ : ∀ i, ∃ d ∈ Q, π d = i) (v : Fin n) (M : s238_Lab) :
    (1 / 2 : ℝ) ^ (s238_sG Q π M + 15) ≤
      pr (1 / 2) (fun x : s234_St n => s234_miss Q π x v = M) := by
  classical
  choose rQ hrQ hrQ' using hQ
  set Qm := Q.filter fun d => M (π d) = true with hQm
  set W := Qm ∪ (univ : Finset s238_C).image rQ with hW
  set K := W.image (fun d => ((v, d) : Fin n × Fin n)) with hK
  set cs : Fin n × Fin n → Bool := fun c => !M (π c.2) with hcs
  have hKcard : K.card ≤ s238_sG Q π M + 15 := by
    have a1 : W.card ≤ Qm.card + ((univ : Finset s238_C).image rQ).card := card_union_le _ _
    have a2 : ((univ : Finset s238_C).image rQ).card ≤ 15 := card_image_le.trans s238_card_C.le
    have a3 : K.card ≤ W.card := card_image_le
    have e : s238_sG Q π M = Qm.card := rfl
    omega
  have hpr := pr_allEq (p := (1 / 2 : ℝ)) K cs
  have hprod : ∏ i ∈ K, af (1 / 2) (cs i) = (1 / 2 : ℝ) ^ K.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num
  calc (1 / 2 : ℝ) ^ (s238_sG Q π M + 15) ≤ (1 / 2 : ℝ) ^ K.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKcard
    _ = pr (1 / 2) (fun x : s234_St n => ∀ i ∈ K, x i = cs i) := by rw [hpr, hprod]
    _ ≤ _ := pr_mono (by norm_num) (by norm_num) fun x hx => ?_
  have h5 : ∀ d ∈ W, x (v, d) = !M (π d) := fun d hdW =>
    hx (v, d) (mem_image_of_mem _ hdW)
  have hrW : ∀ i, rQ i ∈ W := fun i => mem_union_right _ (mem_image_of_mem rQ (mem_univ i))
  funext i
  cases hi : M i with
  | false =>
    exact s234_miss_false.2 ⟨rQ i, hrQ i, hrQ' i, by rw [h5 _ (hrW i), hrQ' i, hi]; rfl⟩
  | true =>
    refine s234_miss_true.2 fun d hd hπ => ?_
    rw [h5 d (mem_union_left _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩)), hπ, hi]
    rfl

/-! ## Products over the bulk -/

/-- **A class with large `s(M)` is empty**: first moment. -/
lemma s238_pr_small {g : ℝ} (hg : ∀ v ∈ B, pr (1 / 2) (s238_Gd Q π v) = g) (hg0 : 0 ≤ g)
    (M : s238_Lab) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s238_Gd Q π v x) ∧
      ∃ v ∈ B, s234_miss Q π x v = M) ≤
      B.card * ((1 / 2 : ℝ) ^ s238_sG Q π M * g ^ (B.card - 1)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s238_Gd Q π v x) ∧
      ∃ v ∈ B, s234_miss Q π x v = M) →
      ∃ v ∈ B, s234_miss Q π x v = M ∧ ∀ v' ∈ B.erase v, s238_Gd Q π v' x := by
    rintro x ⟨hG, v, hv, hl⟩
    exact ⟨v, hv, hl, fun v' hv' => hG v' (mem_of_mem_erase hv')⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ v ∈ B,
      pr (1 / 2) (fun x : s234_St n => s234_miss Q π x v = M ∧
        ∀ v' ∈ B.erase v, s238_Gd Q π v' x) ≤
      (1 / 2 : ℝ) ^ s238_sG Q π M * g ^ (B.card - 1) := by
    intro v hv
    have hdepv : ∀ v' ∈ B.erase v, Dep (s238_Gd Q π v') (s238_Row Q v') :=
      fun v' _ => s238_dep_lab v' s238_admL
    rw [pr_and (s238_dep_lab v (fun l => l = M))
      (DependsOn.forall_finset _ _ (fun v' => s238_Row Q v') hdepv)
      (Set.disjoint_iUnion₂_right.2 fun v' hv' => s238_row_disj (ne_of_mem_erase hv').symm),
      pr_forall_finset _ _ (fun v' => s238_Row Q v') hdepv
        (fun a _ b _ hab => s238_row_disj hab),
      Finset.prod_congr rfl fun v' hv' => hg v' (mem_of_mem_erase hv'), Finset.prod_const,
      card_erase_of_mem hv]
    exact mul_le_mul_of_nonneg_right (s238_pr_lab_le v M) (pow_nonneg hg0 _)
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **A class with small `s(M)` is hit by `u`**: a product over the bulk. -/
lemma s238_pr_large (hB : Disjoint B Q) (hQ : ∀ i, ∃ d ∈ Q, π d = i) {g : ℝ}
    (hg : ∀ v ∈ B, pr (1 / 2) (s238_Gd Q π v) = g) (M : s238_Lab) (hM : s238_admL M)
    {s0 : ℕ} (hs : s238_sG Q π M ≤ s0) (u : Fin n) :
    pr (1 / 2) (fun x : s234_St n => ∀ v ∈ B,
      s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true)) ≤
      (g - (1 / 2 : ℝ) ^ (s0 + 16)) ^ B.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ v ∈ B, Dep (fun x : s234_St n =>
      s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true)) (s238_Blk Q u v) := by
    intro v _ x x' h
    have hr : ∀ c ∈ s238_Row Q v, x c = x' c := fun c hc => h c (s238_row_sub u v hc)
    change (s238_admL _ ∧ ¬ (_ ∧ _)) ↔ (s238_admL _ ∧ ¬ (_ ∧ _))
    rw [s238_lab_congr hr, h (u, v) (Or.inr rfl)]
  rw [pr_forall_finset _ _ (fun v => s238_Blk Q u v) hdep
    (fun a ha b hb hab => s238_blk_disj hB ha hb hab u u), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => s230_pr_nonneg _) (fun v hv => ?_)
  have hvQ : v ∉ Q := Finset.disjoint_left.1 hB hv
  have hA : pr (1 / 2) (fun x : s234_St n => s234_miss Q π x v = M ∧ x (u, v) = true) =
      pr (1 / 2) (fun x : s234_St n => s234_miss Q π x v = M) * (1 / 2) := by
    rw [pr_and (s238_dep_lab v (fun l => l = M)) (s230_dep_eq ((u, v) : Fin n × Fin n) true),
      s230_pr_eq]
    rw [Set.disjoint_singleton_right]
    rintro ⟨-, h2⟩
    exact hvQ h2
  have hsum := s230_pr_or_disj (A := fun x : s234_St n =>
      s234_miss Q π x v = M ∧ x (u, v) = true)
    (B := fun x : s234_St n =>
      s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true))
    (fun x ⟨h1, ⟨_, h3⟩⟩ => h3 h1)
  rw [pr_congr (fun x : s234_St n => (by
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · unfold s238_Gd; rw [h1]; exact hM
      · exact h1
    · intro h
      by_cases h2 : s234_miss Q π x v = M ∧ x (u, v) = true
      · exact Or.inl h2
      · exact Or.inr ⟨h, h2⟩ :
    ((s234_miss Q π x v = M ∧ x (u, v) = true) ∨
      (s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true))) ↔
      s238_Gd Q π v x)), hg v hv, hA] at hsum
  have hge := s238_pr_lab_ge hQ v M
  have hpow : (1 / 2 : ℝ) ^ (s0 + 15) ≤ (1 / 2 : ℝ) ^ (s238_sG Q π M + 15) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  have e : (1 / 2 : ℝ) ^ (s0 + 16) = (1 / 2 : ℝ) ^ (s0 + 15) * (1 / 2) := by
    rw [← pow_succ]
  rw [e]
  linarith

/-- The bound of `s238_pr_fail3`, for a bulk of `b` points. -/
noncomputable def s238_eps3 (n b s0 s1 : ℕ) (g : ℝ) : ℝ :=
  32768 * (b * ((1 / 2 : ℝ) ^ s1 * g ^ (b - 1)) + n * (g - (1 / 2 : ℝ) ^ (s0 + 16)) ^ b)

lemma s238_eps3_nonneg {g : ℝ} (hg : 1 / 2 ≤ g) (n b s0 s1 : ℕ) :
    0 ≤ s238_eps3 n b s0 s1 g := by
  unfold s238_eps3
  have h2 : (1 / 2 : ℝ) ^ (s0 + 16) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_one] at h2
  have h3 : 0 ≤ g - (1 / 2 : ℝ) ^ (s0 + 16) := by linarith
  have h4 : 0 ≤ g := by linarith
  positivity

lemma s238_card_lab : (univ : Finset s238_Lab).card = 32768 := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    show Fintype.card s238_C = 15 from s238_card_C]
  norm_num

/-- **For good classes**, the conditions N3 and N4 fail with small probability. -/
theorem s238_pr_fail3 (hB : Disjoint B Q) {g : ℝ}
    (hg : ∀ v ∈ B, pr (1 / 2) (s238_Gd Q π v) = g) (hg1 : 1 / 2 ≤ g) {s0 s1 : ℕ}
    (hKG : s238_KG Q π s0 s1) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s238_Gd Q π v x) ∧
      ¬ (s238_N3 Q B π s0 x ∧ s238_N4 Q B π s0 x)) ≤ s238_eps3 n B.card s0 s1 g := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hQ, hW⟩ := hKG
  have hg0 : 0 ≤ g := by linarith
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s238_Gd Q π v x) ∧
      ¬ (s238_N3 Q B π s0 x ∧ s238_N4 Q B π s0 x)) →
      ∃ M ∈ (univ : Finset s238_Lab),
        (s1 ≤ s238_sG Q π M ∧
          ((∀ v ∈ B, s238_Gd Q π v x) ∧ ∃ v ∈ B, s234_miss Q π x v = M)) ∨
        ((s238_admL M ∧ s238_sG Q π M ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)), ∀ v ∈ B,
            s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s238_N3 Q B π s0 x
    · have h4 : ¬ s238_N4 Q B π s0 x := fun h4 => hno ⟨h3, h4⟩
      unfold s238_N4 at h4
      push Not at h4
      obtain ⟨M, hM, hs, u, hmiss⟩ := h4
      refine ⟨M, mem_univ _, Or.inr ⟨⟨hM, hs⟩, u, mem_univ _,
        fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
      exact absurd h.2 (by simpa using hmiss v hv h.1)
    · unfold s238_N3 at h3
      push Not at h3
      obtain ⟨v, hv, hvS⟩ := h3
      refine ⟨_, mem_univ _, Or.inl ⟨?_, hG, v, hv, rfl⟩⟩
      rcases hW _ (hG v hv) with h | h
      · omega
      · exact h
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hb0' : 0 ≤ g - (1 / 2 : ℝ) ^ (s0 + 16) := by
    have h2 : (1 / 2 : ℝ) ^ (s0 + 16) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h2
    linarith
  have hone : ∀ M ∈ (univ : Finset s238_Lab), pr (1 / 2) (fun x : s234_St n =>
        (s1 ≤ s238_sG Q π M ∧
          ((∀ v ∈ B, s238_Gd Q π v x) ∧ ∃ v ∈ B, s234_miss Q π x v = M)) ∨
        ((s238_admL M ∧ s238_sG Q π M ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)), ∀ v ∈ B,
            s238_Gd Q π v x ∧ ¬ (s234_miss Q π x v = M ∧ x (u, v) = true))) ≤
      B.card * ((1 / 2 : ℝ) ^ s1 * g ^ (B.card - 1)) +
        n * (g - (1 / 2 : ℝ) ^ (s0 + 16)) ^ B.card := by
    intro M _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : s1 ≤ s238_sG Q π M
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s238_pr_small hg hg0 M).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : s238_admL M ∧ s238_sG Q π M ≤ s0
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u _ =>
          s238_pr_large hB hQ hg M hcond.1 hcond.2 u).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, s238_card_lab]
  unfold s238_eps3
  push_cast; ring

end Modal.S238
