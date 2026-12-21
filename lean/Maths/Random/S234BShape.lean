import Maths.Random.S234BK

/-!
# S234, part 15: the shape conditions for `ψ₂` hold with conditional probability near `1`

For an event `A` on the arrows inside `U = D⁻ ∪ E ∪ {r, y}` that does not use the arrows of the
key, and `B = A ∧ (R → D)`:

* `s234b_pr_notN2f`: for fixed classes, some point of `K` misses a class `E_α`, or some point of
  `D⁻ ∪ E ∪ K ∪ {y}` misses a class `K_l`, with probability at most
  `(2 |K| + 4 (|Q| + 1)) 2^{-s}` if these classes have at least `s` points;
* `s234b_cond_a`: for a fixed assignment `a` of `K` with good sizes, conditioning on the arrows
  inside `U` and on the rows of the points of `K` (`cond_restrict`): given them, the classes are
  fixed and the rows of the bulk points are independent (`s234b_pr_fail3`);
* `s234b_sum_cond`: summing over the assignments (they partition the event);
* `s234b_shape_fail`: `P(B ∧ ¬ Shape) ≤ P(B) (ε_key + ε_K + ε)` for the book's set of labels.

This is the book's Step 3 for `ψ₂`: "after (S2), condition also on the classes and on `K`; then a
bulk point's pattern is uniform on the patterns that hit `D⁻`".
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ}

/-- For fixed classes: every point of `K0` has an arrow into every `E`-class, and every point of
`Q ∪ {y}` into every `K`-class. -/
def s234b_N2f (Q K0 : Finset (Fin n)) (π : Fin n → s234b_X) (y : Fin n) (x : s234_St n) :
    Prop :=
  (∀ u ∈ K0, ∀ j : Bool, ∃ e ∈ Q, π e = .inr (.inl j) ∧ x (u, e) = true) ∧
  ∀ u ∈ insert y Q, ∀ l : Bool × Bool, ∃ v ∈ Q, π v = .inr (.inr l) ∧ x (u, v) = true

/-- One point misses one class with probability `2^{-|class|}`. -/
lemma s234b_pr_miss (Q : Finset (Fin n)) (π : Fin n → s234b_X) (u : Fin n) (i : s234b_X)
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

/-- **Arrows into the classes of `E` and `K`**, for fixed classes. -/
theorem s234b_pr_notN2f (Q K0 : Finset (Fin n)) (π : Fin n → s234b_X) (y : Fin n) {s : ℕ}
    (hs : ∀ i : Bool ⊕ (Bool × Bool), s ≤ (Q.filter fun e => π e = .inr i).card) :
    pr (1 / 2) (fun x : s234_St n => ¬ s234b_N2f Q K0 π y x) ≤
      (2 * (K0.card : ℝ) + 4 * ((Q.card : ℝ) + 1)) * (1 / 2 : ℝ) ^ s := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ¬ s234b_N2f Q K0 π y x →
      (∃ u ∈ K0, ∃ j ∈ (univ : Finset Bool), ¬ ∃ e ∈ Q, π e = .inr (.inl j) ∧ x (u, e) = true) ∨
      (∃ u ∈ insert y Q, ∃ l ∈ (univ : Finset (Bool × Bool)),
        ¬ ∃ v ∈ Q, π v = .inr (.inr l) ∧ x (u, v) = true) := by
    intro x hx
    unfold s234b_N2f at hx
    rw [not_and_or] at hx
    rcases hx with hx | hx
    · push Not at hx
      obtain ⟨u, hu, j, hj⟩ := hx
      exact Or.inl ⟨u, hu, j, mem_univ _, fun ⟨e, he, h1, h2⟩ => hj e he h1 h2⟩
    · push Not at hx
      obtain ⟨u, hu, l, hl⟩ := hx
      exact Or.inr ⟨u, hu, l, mem_univ _, fun ⟨e, he, h1, h2⟩ => hl e he h1 h2⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have h1 : pr (1 / 2) (fun x : s234_St n => ∃ u ∈ K0, ∃ j ∈ (univ : Finset Bool),
      ¬ ∃ e ∈ Q, π e = .inr (.inl j) ∧ x (u, e) = true) ≤
      K0.card * (2 * (1 / 2 : ℝ) ^ s) := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => (pr_exists_le hp hp1 _ _).trans
      (Finset.sum_le_sum fun j _ => s234b_pr_miss Q π u _ (hs (.inl j)))).trans (le_of_eq ?_)
    simp [Finset.sum_const]
  have h2 : pr (1 / 2) (fun x : s234_St n => ∃ u ∈ insert y Q,
      ∃ l ∈ (univ : Finset (Bool × Bool)),
        ¬ ∃ v ∈ Q, π v = .inr (.inr l) ∧ x (u, v) = true) ≤
      ((Q.card : ℝ) + 1) * (4 * (1 / 2 : ℝ) ^ s) := by
    refine (pr_exists_le hp hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => (pr_exists_le hp hp1 _ _).trans
      (Finset.sum_le_sum fun l _ => s234b_pr_miss Q π u _ (hs (.inr l)))).trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc : ((insert y Q).card : ℝ) ≤ (Q.card : ℝ) + 1 := by
      exact_mod_cast card_insert_le y Q
    have h4 : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
    rw [h4]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- Summing over the values of `g`. -/
lemma s234b_sum_cond {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (g : (ι → Bool) → α) (H : (ι → Bool) → Prop) (F : α → (ι → Bool) → Prop) {ε : ℝ}
    (h : ∀ a, pr (1 / 2) (fun x => g x = a ∧ (H x ∧ F a x)) ≤
      pr (1 / 2) (fun x => g x = a ∧ H x) * ε) :
    pr (1 / 2) (fun x => H x ∧ F (g x) x) ≤ pr (1 / 2) H * ε := by
  rw [pr_eq_sum_value g (fun a x => H x ∧ F a x)]
  refine (Finset.sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← pr_eq_sum_value (p := (1 / 2 : ℝ)) g (fun _ x => H x)]

variable {Dm E : Finset (Fin n)} {r y : Fin n}

/-- The good event for the assignment `a`. -/
def s234b_GoodA (Dm E : Finset (Fin n)) (r y : Fin n) (a : Fin n → Option (Bool × Bool))
    (x : s234_St n) : Prop :=
  s234b_N2f (s234b_Qa Dm E r y a) (s234b_K0 Dm E r y a) (s234b_pa Dm E r x a) y x ∧
  s234b_N3 (s234b_Qa Dm E r y a) (s234b_Ba Dm E r y a) (s234b_pa Dm E r x a) r y s234b_S2 x ∧
  s234b_N4 (s234b_Qa Dm E r y a) (s234b_Ba Dm E r y a) (s234b_pa Dm E r x a) r y s234b_S2 x

/-- The rows of the points of `K` for the assignment `a`. -/
def s234b_KQall (Dm E : Finset (Fin n)) (r y : Fin n) (a : Fin n → Option (Bool × Bool))
    (x : s234_St n) : Prop :=
  ∀ v ∈ s234b_R Dm E r y, ∀ l, a v = some l → s234b_KQ Dm r y l v x

/-- The coordinates conditioned on: the arrows inside `U` and the rows of the points of `K`. -/
def s234b_Kc (Dm E : Finset (Fin n)) (r y : Fin n) (a : Fin n → Option (Bool × Bool)) :
    Set (Fin n × Fin n) :=
  {c | c ∈ (↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) : Set (Fin n × Fin n)) ∨
    ∃ v ∈ s234b_K0 Dm E r y a, c ∈ s234b_BlkK Dm r y v}

section offK

variable {a : Fin n → Option (Bool × Bool)}

/-- An arrow into a point of `R` from a point other than `r` is not conditioned on. -/
lemma s234b_off_col {u v : Fin n} (hv : v ∈ s234b_R Dm E r y) (hu : u ≠ r) :
    (u, v) ∉ s234b_Kc Dm E r y a := by
  obtain ⟨h1, h2, h3, h4⟩ := s234b_mem_R.1 hv
  rintro (h | ⟨v', -, ⟨-, h⟩ | h⟩)
  · exact s234b_R_notMem_U hv (mem_product.1 (mem_coe.1 h)).2
  · rcases h with h | h
    · rcases mem_insert.1 h with h | h
      · exact h4 h
      · exact h1 h
    · exact h3 h
  · exact hu (Prod.mk.inj h).1

/-- An arrow from a bulk point, or from `r` to a bulk point, is not conditioned on. -/
lemma s234b_off_row {v w : Fin n} (hv : v ∈ s234b_Ba Dm E r y a) :
    (v, w) ∉ s234b_Kc Dm E r y a ∧ (r, v) ∉ s234b_Kc Dm E r y a := by
  obtain ⟨hR, hn⟩ := s234b_mem_Ba.1 hv
  have hK : ∀ v', v' ∈ s234b_K0 Dm E r y a → v' ≠ v := fun v' h e => by
    have := (s234b_mem_K0.1 h).2
    rw [e, hn] at this; exact Bool.false_ne_true this
  have hr := (s234b_mem_R.1 hR).2.2.1
  constructor
  · rintro (h | ⟨v', hv', ⟨h, -⟩ | h⟩)
    · exact s234b_R_notMem_U hR (mem_product.1 (mem_coe.1 h)).1
    · exact hK v' hv' h.symm
    · exact hr (Prod.mk.inj h).1
  · rintro (h | ⟨v', hv', ⟨h, h'⟩ | h⟩)
    · exact s234b_R_notMem_U hR (mem_product.1 (mem_coe.1 h)).2
    · exact (s234b_mem_R.1 (s234b_mem_K0.1 hv').1).2.2.1 h.symm
    · exact hK v' hv' (Prod.mk.inj h).2.symm

/-- An arrow from a point of `K` into `E` is not conditioned on. -/
lemma s234b_off_KE (hc : s234b_Cf Dm E r y) {u e : Fin n} (hu : u ∈ s234b_K0 Dm E r y a)
    (he : e ∈ E) : (u, e) ∉ s234b_Kc Dm E r y a := by
  have hR := (s234b_mem_K0.1 hu).1
  rintro (h | ⟨v', -, ⟨-, h⟩ | h⟩)
  · exact s234b_R_notMem_U hR (mem_product.1 (mem_coe.1 h)).1
  · rcases h with h | h
    · rcases mem_insert.1 h with h | h
      · exact hc.hyE (h ▸ he)
      · exact Finset.disjoint_left.1 hc.hDE h he
    · exact hc.hrE (h ▸ he)
  · exact (s234b_mem_R.1 hR).2.2.1 (Prod.mk.inj h).1

lemma s234b_pa_merge (a' x : s234_St n) :
    s234b_pa Dm E r (Modal.S212.merge (s234b_Kc Dm E r y a) a' x) a = s234b_pa Dm E r a' a := by
  have hU : ∀ u w, u ∈ s234b_U Dm E r y → w ∈ s234b_U Dm E r y →
      (u, w) ∈ s234b_Kc Dm E r y a := fun u w hu hw =>
    Or.inl (mem_coe.2 (mem_product.2 ⟨hu, hw⟩))
  have hrU : r ∈ s234b_U Dm E r y := s234b_mem_U.2 (by simp)
  funext u
  unfold s234b_pa s234b_patD
  by_cases h1 : u ∈ Dm
  · have huU : u ∈ s234b_U Dm E r y := s234b_mem_U.2 (Or.inl h1)
    simp only [h1, ite_true]
    rw [Modal.S212.merge_on (hU r u hrU huU), Modal.S212.merge_on (hU u r huU hrU)]
  · by_cases h2 : u ∈ E
    · have huU : u ∈ s234b_U Dm E r y := s234b_mem_U.2 (Or.inr (Or.inl h2))
      simp only [h1, h2, ite_true, ite_false]
      rw [Modal.S212.merge_on (hU u r huU hrU)]
    · simp only [h1, h2, ite_false]

end offK

/-- **Conditioning for a fixed assignment of `K`**: given the arrows inside `U` and the rows of
the points of `K`, the bulk fails with small probability. -/
theorem s234b_cond_a (hc : s234b_Cf Dm E r y) (A : s234_St n → Prop)
    (hA : Dep A ↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y)) {h q k smin : ℕ}
    (a : Fin n → Option (Bool × Bool)) (hCK : s234b_ConcK Dm E r y h k a)
    (hD : Dm.card + 1 = k) (hk2 : 2 ≤ k) (hE1 : 9 * k ≤ 8 * E.card)
    (hE2 : 8 * E.card ≤ 9 * k + 7) (hq : 80 * q + 204 * h + 70 ≤ 5 * k)
    (hm1 : 2 * smin + h ≤ E.card) (hm2 : 5 * smin + h ≤ 3 * k) :
    pr (1 / 2) (fun x => (A x ∧ s234b_KQall Dm E r y a x) ∧ s234b_Conc1 Dm E r h x ∧
      ((∀ v ∈ s234b_Ba Dm E r y a, s234_Gd Dm v x) ∧ ¬ s234b_GoodA Dm E r y a x)) ≤
      pr (1 / 2) (fun x => A x ∧ s234b_KQall Dm E r y a x) *
        (s234_g Dm ^ (s234b_Ba Dm E r y a).card *
          ((2 * ((s234b_K0 Dm E r y a).card : ℝ) + 4 * (((s234b_Qa Dm E r y a).card : ℝ) + 1)) *
            (1 / 2 : ℝ) ^ smin) +
          s234b_eps3 n Dm.card (s234b_Ba Dm E r y a).card (k - q) (k + q)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD1 : 1 ≤ Dm.card := by omega
  set Kc := s234b_Kc Dm E r y a with hKc
  set Q := s234b_Qa Dm E r y a with hQ
  set B := s234b_Ba Dm E r y a with hB
  set K0 := s234b_K0 Dm E r y a with hK0
  have hUK : (↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) : Set (Fin n × Fin n)) ⊆ Kc :=
    fun c h => Or.inl h
  have hKQd : Dep (s234b_KQall Dm E r y a) Kc := by
    intro x x' hx
    refine forall₂_congr fun v hv => forall₂_congr fun l hl => ?_
    refine s234b_dep_KQ l v x x' fun c hc' => hx c (Or.inr ⟨v, ?_, hc'⟩)
    exact s234b_mem_K0.2 ⟨hv, by rw [hl]; rfl⟩
  have hH : Dep (fun x => A x ∧ s234b_KQall Dm E r y a x) Kc :=
    ((hA.mono hUK).and hKQd).mono (Set.union_subset le_rfl le_rfl)
  have hG : Dep (s234b_Conc1 Dm E r h) Kc := fun x x' hx =>
    s234b_conc1_congr (fun c hc' => hx c (hUK (by
      have hrU : r ∈ s234b_U Dm E r y := s234b_mem_U.2 (by simp)
      rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine mem_coe.2 (mem_product.2 ⟨?_, ?_⟩)
        · rcases mem_union.1 h1 with h | h
          · exact s234b_mem_U.2 (Or.inl h)
          · exact s234b_mem_U.2 (Or.inr (Or.inl h))
        · rcases h2 with h | h
          · exact s234b_mem_U.2 (Or.inr (Or.inl h))
          · rw [h]; exact hrU
      · exact mem_coe.2 (mem_product.2 ⟨h1 ▸ hrU, s234b_mem_U.2 (Or.inl h2)⟩)))) h
  have hgB : 0 ≤ s234_g Dm ^ B.card := pow_nonneg s234_g_nonneg _
  have hε0 : 0 ≤ s234_g Dm ^ B.card * ((2 * (K0.card : ℝ) + 4 * ((Q.card : ℝ) + 1)) *
      (1 / 2 : ℝ) ^ smin) + s234b_eps3 n Dm.card B.card (k - q) (k + q) :=
    add_nonneg (by positivity) (s234b_eps3_nonneg hD1 _ _ _ _)
  refine Modal.S212.cond_restrict Kc _ _ _ hH hG hε0 fun a' ha' => ?_
  -- the fixed classes
  set π := s234b_pa Dm E r a' a with hπ
  have hqok : s234b_QOk Q Dm B π r y := s234b_qok hc
  have hKG := s234b_conc_KG hc ha' hCK hD hE1 hE2 hq
  have hS : ∀ l ∈ s234b_S2, ∃ i, l.2.2 (.inl i) = false := fun l hl => (s234b_S2_adm.2 l hl).1
  have hBR : ∀ {v}, v ∈ B → v ∈ s234b_R Dm E r y := fun h => (s234b_mem_Ba.1 h).1
  have hQU : ∀ {u}, u ∈ Q → u ≠ r := fun h e => hqok.hrQ (e ▸ h)
  -- the sizes of the classes of `E` and `K`
  have hmin : ∀ i : Bool ⊕ (Bool × Bool), smin ≤ (Q.filter fun e => π e = .inr i).card := by
    rintro (j | l)
    · have h1 := (ha'.2 j).1
      have hsub : (E.filter fun e => a' (e, r) = j) ⊆ Q.filter fun e => π e = .inr (.inl j) :=
        fun e he => mem_filter.2 ⟨s234b_mem_Qa.2 (Or.inr (Or.inl (mem_filter.1 he).1)), by
          rw [hπ, s234b_pa_E hc (mem_filter.1 he).1, (mem_filter.1 he).2]⟩
      have := card_le_card hsub
      omega
    · have h1 := (hCK l).1
      have hsub : ((s234b_R Dm E r y).filter fun v => a v = some l) ⊆
          Q.filter fun e => π e = .inr (.inr l) := fun v hv => by
        obtain ⟨hR, hl⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨s234b_mem_Qa.2 (Or.inr (Or.inr (s234b_mem_K0.2 ⟨hR, by
          rw [hl]; rfl⟩))), ?_⟩
        rw [hπ, s234b_pa_K hR, hl]; rfl
      have := card_le_card hsub
      omega
  -- the event after merging
  have hoff : ∀ x : s234_St n, ∀ c, c ∉ Kc → Modal.S212.merge Kc a' x c = x c :=
    fun x c hc' => Modal.S212.merge_off hc'
  have hGd : ∀ x : s234_St n, ∀ v ∈ B,
      (s234_Gd Dm v (Modal.S212.merge Kc a' x) ↔ s234_Gd Dm v x) := by
    intro x v hv
    unfold s234_Gd
    refine exists_congr fun d => and_congr Iff.rfl ?_
    rw [hoff x _ (s234b_off_row hv).1]
  have hlab : ∀ x : s234_St n, ∀ v ∈ B,
      s234b_labP r y Q π (Modal.S212.merge Kc a' x) v = s234b_labP r y Q π x v := by
    intro x v hv
    refine s234b_labP_congr (u := r) fun c hc' => ?_
    rcases hc' with ⟨h1, -⟩ | h1 | h1
    · obtain ⟨c1, c2⟩ := c
      simp only at h1; subst h1
      exact hoff x _ (s234b_off_row hv).1
    · rw [h1]; exact hoff x _ (s234b_off_row (w := v) hv).2
    · rw [h1]; exact hoff x _ (s234b_off_row (w := v) hv).2
  have hEq : ∀ {e : Fin n} {j : Bool}, e ∈ Q → π e = .inr (.inl j) → e ∈ E := by
    intro e j he hi
    rcases s234b_mem_Qa.1 he with h1 | h1 | h1
    · rw [hπ, s234b_pa_D h1] at hi; cases hi
    · exact h1
    · rw [hπ, s234b_pa_K (s234b_mem_K0.1 h1).1] at hi; cases hi
  have hKq : ∀ {e : Fin n} {l : Bool × Bool}, e ∈ Q → π e = .inr (.inr l) →
      e ∈ s234b_R Dm E r y := by
    intro e l he hi
    rcases s234b_mem_Qa.1 he with h1 | h1 | h1
    · rw [hπ, s234b_pa_D h1] at hi; cases hi
    · rw [hπ, s234b_pa_E hc h1] at hi; cases hi
    · exact (s234b_mem_K0.1 h1).1
  have hN2 : ∀ x : s234_St n, (s234b_N2f Q K0 π y (Modal.S212.merge Kc a' x) ↔
      s234b_N2f Q K0 π y x) := by
    intro x
    unfold s234b_N2f
    refine and_congr (forall₂_congr fun u hu => forall_congr' fun j => exists_congr fun e =>
      and_congr_right fun he => and_congr_right fun hi => ?_)
      (forall₂_congr fun u hu => forall_congr' fun l => exists_congr fun e =>
      and_congr_right fun he => and_congr_right fun hi => ?_)
    · rw [hoff x _ (s234b_off_KE hc hu (hEq he hi))]
    · have hur : u ≠ r := by
        rcases mem_insert.1 hu with h | h
        · rw [h]; exact hc.hry.symm
        · exact hQU h
      rw [hoff x _ (s234b_off_col (hKq he hi) hur)]
  have hN3 : ∀ x : s234_St n, (s234b_N3 Q B π r y s234b_S2 (Modal.S212.merge Kc a' x) ↔
      s234b_N3 Q B π r y s234b_S2 x) := by
    intro x
    unfold s234b_N3
    exact forall₂_congr fun v hv => by rw [hlab x v hv]
  have hN4 : ∀ x : s234_St n, (s234b_N4 Q B π r y s234b_S2 (Modal.S212.merge Kc a' x) ↔
      s234b_N4 Q B π r y s234b_S2 x) := by
    intro x
    unfold s234b_N4
    refine forall₂_congr fun l _ => forall₂_congr fun u hu => exists_congr fun v =>
      and_congr_right fun hv => ?_
    rw [hlab x v hv, hoff x _ (s234b_off_col (hBR hv) hu)]
  have hcongr : ∀ x : s234_St n,
      ((∀ v ∈ B, s234_Gd Dm v (Modal.S212.merge Kc a' x)) ∧
        ¬ s234b_GoodA Dm E r y a (Modal.S212.merge Kc a' x)) ↔
      ((∀ v ∈ B, s234_Gd Dm v x) ∧
        ¬ (s234b_N2f Q K0 π y x ∧ s234b_N3 Q B π r y s234b_S2 x ∧
          s234b_N4 Q B π r y s234b_S2 x)) := by
    intro x
    unfold s234b_GoodA
    rw [s234b_pa_merge, ← hπ, hN2, hN3, hN4]
    exact and_congr (forall₂_congr fun v hv => hGd x v hv) Iff.rfl
  rw [pr_congr hcongr]
  -- split
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s234_Gd Dm v x) ∧
      ¬ (s234b_N2f Q K0 π y x ∧ s234b_N3 Q B π r y s234b_S2 x ∧
        s234b_N4 Q B π r y s234b_S2 x)) →
      ((∀ v ∈ B, s234_Gd Dm v x) ∧ ¬ s234b_N2f Q K0 π y x) ∨
      ((∀ v ∈ B, s234_Gd Dm v x) ∧
        ¬ (s234b_N3 Q B π r y s234b_S2 x ∧ s234b_N4 Q B π r y s234b_S2 x)) := by
    rintro x ⟨hGx, hno⟩
    by_cases h2 : s234b_N2f Q K0 π y x
    · exact Or.inr ⟨hGx, fun h => hno ⟨h2, h⟩⟩
    · exact Or.inl ⟨hGx, h2⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_
    (s234b_pr_fail3 hqok hD1 hS hKG)))
  -- the rows of the bulk are independent of the arrows from `Q ∪ {y}`
  have hdepG : ∀ v ∈ B, Dep (s234_Gd Dm v) {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm} :=
    fun v _ => s230_dep_hit v Dm
  have hdepN : Dep (fun x : s234_St n => ¬ s234b_N2f Q K0 π y x)
      {c : Fin n × Fin n | c.1 ∈ insert y Q} := by
    have hK0Q : ∀ u ∈ K0, u ∈ insert y Q := fun u hu =>
      mem_insert_of_mem (s234b_mem_Qa.2 (Or.inr (Or.inr hu)))
    intro x x' hx
    unfold s234b_N2f
    refine not_congr (and_congr (forall₂_congr fun u hu => forall_congr' fun j =>
      exists_congr fun e => ?_) (forall₂_congr fun u hu => forall_congr' fun l =>
      exists_congr fun e => ?_))
    · rw [hx (u, e) (hK0Q u hu)]
    · rw [hx (u, e) hu]
  rw [pr_and (DependsOn.forall_finset B _ (fun v => {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm})
    hdepG) hdepN, pr_forall_finset _ _ (fun v => {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm}) hdepG,
    Finset.prod_congr rfl fun v _ => s234_pr_Gd v, Finset.prod_const]
  · exact mul_le_mul_of_nonneg_left (s234b_pr_notN2f Q K0 π y hmin) hgB
  · intro v _ v' _ hvv'
    rw [Set.disjoint_left]
    rintro c ⟨h1, -⟩ ⟨h2, -⟩
    exact hvv' (h1.symm.trans h2)
  · rw [Set.disjoint_left]
    intro c hc1 hc2
    simp only [Set.mem_iUnion] at hc1
    obtain ⟨v, hv, hcv, -⟩ := hc1
    obtain ⟨b1, b2, b3⟩ := hqok.hB v hv
    have hc2' : c.1 ∈ insert y Q := hc2
    rw [hcv] at hc2'
    rcases mem_insert.1 hc2' with h | h
    · exact b3 h
    · exact b1 h

end Modal.S234
