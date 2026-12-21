import Maths.Random.S234BPart
import Maths.Random.S234Cond

/-!
# S234, part 12: the labels of the bulk for fixed classes (`ψ₂`)

Here the classes are *fixed*: a set `Q` with a pattern `π : Fin n → s234b_X`, a subset `Dm ⊆ Q`
of the points with a `D`-pattern, and a set `B` of bulk points outside `Q ∪ {r, y}`. For
`v ∈ B` the event `s234_Gd Dm v` (`v` has an arrow into `Dm`) and the label
`s234b_labP r y Q π x v` depend only on the row of `v` on `Q ∪ {r, y}` and on the arrow `r → v`,
so they are independent for different `v`. `s234b_sG Q π M` is the book's `s(M)`.

* `s234b_pr_lab_le`, `s234b_pr_lab_ge`: `2^{-s(M) - 13} ≤ P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}` for a
  label with `M_D` proper, when all classes are non-empty;
* `s234b_KG S s₀ s₁`: all ten classes are non-empty, `s(M) ≤ s₀` for the labels in `S`, and
  `s(M) ≥ s₁` for the labels outside `S` with `M_D` proper;
* `s234b_pr_fail3`: for good classes, `P(all Gd ∧ ¬ (N3 ∧ N4)) ≤ 8192 (|B| 2^{-s₁} g^{|B| - 1} +
  n (g - 2^{-s₀ - 14})^{|B|})`, `g = 1 - 2^{-|Dm|}`, where N3: every label of a point of `B` is
  in `S`, N4: for every `ℓ ∈ S` every point but `r` has an arrow to a point of `B` with the
  label `ℓ`.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (Q Dm B : Finset (Fin n)) (π : Fin n → s234b_X) (r y : Fin n)

/-- The arrows from `v` into `Q ∪ {r, y}`, the arrow `r → v` and the arrow `u → v`. -/
def s234b_Blk (u v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ (c.2 ∈ Q ∨ c.2 = r ∨ c.2 = y)) ∨ c = (r, v) ∨ c = (u, v)}

/-- The book's `s(M)`: the number of points in the classes of `M`. -/
def s234b_sG (M : s234b_X → Bool) : ℕ := (Q.filter fun d => M (π d) = true).card

/-- N3: every label of a point of `B` is in `S`. -/
def s234b_N3 (S : Finset s234b_Lab) (x : s234_St n) : Prop :=
  ∀ v ∈ B, s234b_labP r y Q π x v ∈ S

/-- N4: every point but `r` has an arrow into every class of `S`. -/
def s234b_N4 (S : Finset s234b_Lab) (x : s234_St n) : Prop :=
  ∀ l ∈ S, ∀ u, u ≠ r → ∃ v ∈ B, s234b_labP r y Q π x v = l ∧ x (u, v) = true

/-- The classes are good for `S`, `s₀`, `s₁`. -/
def s234b_KG (S : Finset s234b_Lab) (s0 s1 : ℕ) : Prop :=
  (∀ i, ∃ d ∈ Q, π d = i) ∧ (∀ l ∈ S, s234b_sG Q π l.2.2 ≤ s0) ∧
    ∀ l, l ∉ S → (∃ i, l.2.2 (.inl i) = false) → s1 ≤ s234b_sG Q π l.2.2

/-- The fixed classes are well formed. -/
structure s234b_QOk : Prop where
  hry : r ≠ y
  hrQ : r ∉ Q
  hyQ : y ∉ Q
  hDm : ∀ d ∈ Q, d ∈ Dm ↔ ∃ i, π d = .inl i
  hDQ : Dm ⊆ Q
  hB : ∀ v ∈ B, v ∉ Q ∧ v ≠ r ∧ v ≠ y

variable {Q Dm B π r y}

/-! ## Dependence -/

lemma s234b_Gd_congr (hq : s234b_QOk Q Dm B π r y) {u v : Fin n} {x x' : s234_St n}
    (h : ∀ c ∈ s234b_Blk Q r y u v, x c = x' c) :
    s234_Gd Dm v x ↔ s234_Gd Dm v x' := by
  have hD : ∀ d ∈ Dm, x (v, d) = x' (v, d) := fun d hd =>
    h (v, d) (Or.inl ⟨rfl, Or.inl (hq.hDQ hd)⟩)
  unfold s234_Gd
  constructor
  · rintro ⟨d, hd, h1⟩
    exact ⟨d, hd, by rw [← hD d hd]; exact h1⟩
  · rintro ⟨d, hd, h1⟩
    exact ⟨d, hd, by rw [hD d hd]; exact h1⟩

lemma s234b_dep_Gd (hq : s234b_QOk Q Dm B π r y) (u v : Fin n) :
    Dep (s234_Gd Dm v) (s234b_Blk Q r y u v) := fun _ _ h => s234b_Gd_congr hq h

lemma s234b_labP_congr {u v : Fin n} {x x' : s234_St n}
    (h : ∀ c ∈ s234b_Blk Q r y u v, x c = x' c) :
    s234b_labP r y Q π x v = s234b_labP r y Q π x' v := by
  unfold s234b_labP
  rw [h (r, v) (Or.inr (Or.inl rfl)), h (v, r) (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩),
    h (v, y) (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩),
    s234_miss_congr (Q := Q) (fun _ _ => rfl) fun d hd => h (v, d) (Or.inl ⟨rfl, Or.inl hd⟩)]

lemma s234b_dep_GdLab (hq : s234b_QOk Q Dm B π r y) (u v : Fin n) (l : s234b_Lab) :
    Dep (fun x : s234_St n => s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l)
      (s234b_Blk Q r y u v) := fun x x' h => by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [s234b_Gd_congr hq h, s234b_labP_congr h]

lemma s234b_blk_disj (hq : s234b_QOk Q Dm B π r y) {v v' : Fin n} (hv : v ∈ B) (hv' : v' ∈ B)
    (h : v ≠ v') (u u' : Fin n) :
    Disjoint (s234b_Blk Q r y u v) (s234b_Blk Q r y u' v') := by
  obtain ⟨a1, a2, a3⟩ := hq.hB v hv
  obtain ⟨b1, b2, b3⟩ := hq.hB v' hv'
  have hU : ∀ {w : Fin n}, w ∈ B → ∀ {z : Fin n}, (z ∈ Q ∨ z = r ∨ z = y) → z ≠ w := by
    intro w hw z hz hzw
    obtain ⟨c1, c2, c3⟩ := hq.hB w hw
    subst hzw
    rcases hz with hz | hz | hz
    · exact c1 hz
    · exact c2 hz
    · exact c3 hz
  rw [Set.disjoint_left]
  rintro c (⟨h1, h2⟩ | rfl | rfl) (⟨h3, h4⟩ | h3 | h3)
  · exact h (h1.symm.trans h3)
  · rw [h3] at h2; exact hU hv' h2 rfl
  · rw [h3] at h2; exact hU hv' h2 rfl
  · exact hU hv h4 rfl
  · exact h (Prod.mk.inj h3).2
  · exact h (Prod.mk.inj h3).2
  · exact hU hv h4 rfl
  · exact h (Prod.mk.inj h3).2
  · exact h (Prod.mk.inj h3).2

/-! ## The probability of a label -/

lemma s234b_lab_adm (hq : s234b_QOk Q Dm B π r y) {v : Fin n} {x : s234_St n}
    (h : s234_Gd Dm v x) : ∃ i, (s234b_labP r y Q π x v).2.2 (.inl i) = false := by
  obtain ⟨d, hd, h1⟩ := h
  obtain ⟨i, hi⟩ := (hq.hDm d (hq.hDQ hd)).1 hd
  exact ⟨i, s234_miss_false.2 ⟨d, hq.hDQ hd, hi, h1⟩⟩

/-- **The upper bound**: `P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}`. -/
lemma s234b_pr_lab_le (v : Fin n) (l : s234b_Lab) :
    pr (1 / 2) (fun x : s234_St n => s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ≤
      (1 / 2 : ℝ) ^ s234b_sG Q π l.2.2 := by
  classical
  set W := Q.filter fun d => l.2.2 (π d) = true with hW
  have hcard : (W.image fun d => ((v, d) : Fin n × Fin n)).card = s234b_sG Q π l.2.2 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; rfl
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (W.image fun d => ((v, d) : Fin n × Fin n))
  rw [hcard, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  refine pr_mono (by norm_num) (by norm_num) ?_
  rintro x ⟨-, hl⟩ c hc'
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc'
  have e1 : s234_miss Q π x v = l.2.2 := congrArg (fun l : s234b_Lab => l.2.2) hl
  obtain ⟨hdQ, hm⟩ := mem_filter.1 hd
  rw [← e1] at hm
  exact s234_miss_true.1 hm d hdQ rfl

/-- **The lower bound**: `P(Gd v ∧ lab v = ℓ) ≥ 2^{-s(M) - 13}` for a label with `M_D` proper,
when all classes are non-empty. -/
lemma s234b_pr_lab_ge (hq : s234b_QOk Q Dm B π r y) (hQ : ∀ i, ∃ d ∈ Q, π d = i) {v : Fin n}
    (hv : v ∈ B) (l : s234b_Lab) (hl : ∃ i, l.2.2 (.inl i) = false) :
    (1 / 2 : ℝ) ^ (s234b_sG Q π l.2.2 + 13) ≤
      pr (1 / 2) (fun x : s234_St n => s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) := by
  classical
  choose rQ hrQ hrQ' using hQ
  obtain ⟨hvQ, hvr, hvy⟩ := hq.hB v hv
  set Qm := Q.filter fun d => l.2.2 (π d) = true with hQm
  set W := Qm ∪ (univ : Finset s234b_X).image rQ with hW
  set K := ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)) ∪
    W.image (fun d => ((v, d) : Fin n × Fin n)) with hK
  set cs : Fin n × Fin n → Bool := fun c =>
    if c = (r, v) then l.1 else if c = (v, r) then l.2.1.1 else if c = (v, y) then l.2.1.2
    else !l.2.2 (π c.2) with hcs
  have h10 : (univ : Finset s234b_X).card = 10 := by simp [Finset.card_univ]
  have hWcard : W.card ≤ s234b_sG Q π l.2.2 + 10 := by
    have a1 : W.card ≤ Qm.card + ((univ : Finset s234b_X).image rQ).card := card_union_le _ _
    have a2 : ((univ : Finset s234b_X).image rQ).card ≤ 10 := card_image_le.trans h10.le
    have e : s234b_sG Q π l.2.2 = Qm.card := rfl
    omega
  have hKcard : K.card ≤ s234b_sG Q π l.2.2 + 13 := by
    have a1 : K.card ≤ ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card +
        (W.image (fun d => ((v, d) : Fin n × Fin n))).card := card_union_le _ _
    have a2 : ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card ≤ 3 := card_le_three
    have a3 : (W.image (fun d => ((v, d) : Fin n × Fin n))).card ≤ W.card := card_image_le
    omega
  have hpr := pr_allEq (p := (1 / 2 : ℝ)) K cs
  have hprod : ∏ i ∈ K, af (1 / 2) (cs i) = (1 / 2 : ℝ) ^ K.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num
  calc (1 / 2 : ℝ) ^ (s234b_sG Q π l.2.2 + 13) ≤ (1 / 2 : ℝ) ^ K.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKcard
    _ = pr (1 / 2) (fun x : s234_St n => ∀ i ∈ K, x i = cs i) := by rw [hpr, hprod]
    _ ≤ _ := pr_mono (by norm_num) (by norm_num) fun x hx => ?_
  have h1 : x (r, v) = l.1 := by
    have := hx (r, v) (by simp [hK])
    simpa [hcs] using this
  have h2 : x (v, r) = l.2.1.1 := by
    have := hx (v, r) (by simp [hK])
    simpa [hcs, hvr] using this
  have h3 : x (v, y) = l.2.1.2 := by
    have := hx (v, y) (by simp [hK])
    simpa [hcs, hvr, hvy, hq.hry.symm] using this
  have h5 : ∀ d ∈ Q, d ∈ W → x (v, d) = !l.2.2 (π d) := by
    intro d hd hdW
    have := hx (v, d) (by rw [hK]; exact mem_union_right _ (mem_image_of_mem _ hdW))
    have hdr : d ≠ r := fun h => hq.hrQ (h ▸ hd)
    have hdy : d ≠ y := fun h => hq.hyQ (h ▸ hd)
    simpa [hcs, hvr, hdr, hdy] using this
  have hrW : ∀ i, rQ i ∈ W := fun i => mem_union_right _ (mem_image_of_mem rQ (mem_univ i))
  have hm : ∀ i, s234_miss Q π x v i = l.2.2 i := by
    intro i
    cases hi : l.2.2 i with
    | false =>
      exact s234_miss_false.2 ⟨rQ i, hrQ i, hrQ' i, by
        rw [h5 _ (hrQ i) (hrW i), hrQ' i, hi]; rfl⟩
    | true =>
      refine s234_miss_true.2 fun d hd hπ => ?_
      rw [h5 d hd (mem_union_left _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩)), hπ, hi]
      rfl
  obtain ⟨iD, hiD⟩ := hl
  refine ⟨⟨rQ (.inl iD), (hq.hDm _ (hrQ _)).2 ⟨iD, hrQ' _⟩, ?_⟩, ?_⟩
  · rw [h5 _ (hrQ _) (hrW _), hrQ' _, hiD]; rfl
  · exact Prod.ext h1 (Prod.ext (Prod.ext h2 h3) (funext hm))

/-! ## Products over the bulk -/

/-- **A class with large `s(M)` is empty**: first moment. -/
lemma s234b_pr_small (hq : s234b_QOk Q Dm B π r y) (l : s234b_Lab) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s234_Gd Dm v x) ∧
      ∃ v ∈ B, s234b_labP r y Q π x v = l) ≤
      B.card * ((1 / 2 : ℝ) ^ s234b_sG Q π l.2.2 * s234_g Dm ^ (B.card - 1)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s234_Gd Dm v x) ∧
      ∃ v ∈ B, s234b_labP r y Q π x v = l) →
      ∃ v ∈ B, (s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ∧
        ∀ v' ∈ B.erase v, s234_Gd Dm v' x := by
    rintro x ⟨hG, v, hv, hl⟩
    exact ⟨v, hv, ⟨hG v hv, hl⟩, fun v' hv' => hG v' (mem_of_mem_erase hv')⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ v ∈ B,
      pr (1 / 2) (fun x : s234_St n => (s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ∧
        ∀ v' ∈ B.erase v, s234_Gd Dm v' x) ≤
      (1 / 2 : ℝ) ^ s234b_sG Q π l.2.2 * s234_g Dm ^ (B.card - 1) := by
    intro v hv
    have hdepv : ∀ v' ∈ B.erase v, Dep (s234_Gd Dm v') (s234b_Blk Q r y r v') :=
      fun v' _ => s234b_dep_Gd hq r v'
    rw [pr_and (s234b_dep_GdLab hq r v l)
      (DependsOn.forall_finset _ _ (fun v' => s234b_Blk Q r y r v') hdepv)
      (Set.disjoint_iUnion₂_right.2 fun v' hv' =>
        s234b_blk_disj hq hv (mem_of_mem_erase hv') (ne_of_mem_erase hv').symm r r),
      pr_forall_finset _ _ (fun v' => s234b_Blk Q r y r v') hdepv
        (fun a ha b hb hab =>
          s234b_blk_disj hq (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab r r),
      Finset.prod_congr rfl fun v' _ => s234_pr_Gd v', Finset.prod_const,
      card_erase_of_mem hv]
    exact mul_le_mul_of_nonneg_right (s234b_pr_lab_le v l) (pow_nonneg s234_g_nonneg _)
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **A class with small `s(M)` is hit by `u`**: a product over the bulk. -/
lemma s234b_pr_large (hq : s234b_QOk Q Dm B π r y) (hQ : ∀ i, ∃ d ∈ Q, π d = i)
    (l : s234b_Lab) (hl : ∃ i, l.2.2 (.inl i) = false) {s0 : ℕ}
    (hs : s234b_sG Q π l.2.2 ≤ s0) {u : Fin n} (hu : u ≠ r) :
    pr (1 / 2) (fun x : s234_St n => ∀ v ∈ B,
      s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true)) ≤
      (s234_g Dm - (1 / 2 : ℝ) ^ (s0 + 14)) ^ B.card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ v ∈ B, Dep (fun x : s234_St n =>
      s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true))
      (s234b_Blk Q r y u v) := by
    intro v _ x x' h
    change (_ ∧ ¬ (_ ∧ _)) ↔ (_ ∧ ¬ (_ ∧ _))
    rw [s234b_Gd_congr hq h, s234b_labP_congr h, h (u, v) (Or.inr (Or.inr rfl))]
  rw [pr_forall_finset _ _ (fun v => s234b_Blk Q r y u v) hdep
    (fun a ha b hb hab => s234b_blk_disj hq ha hb hab u u), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => s230_pr_nonneg _) (fun v hv => ?_)
  obtain ⟨hvQ, hvr, hvy⟩ := hq.hB v hv
  have hA : pr (1 / 2) (fun x : s234_St n =>
      (s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ∧ x (u, v) = true) =
      pr (1 / 2) (fun x : s234_St n => s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) *
        (1 / 2) := by
    rw [pr_and (s234b_dep_GdLab hq r v l) (s230_dep_eq ((u, v) : Fin n × Fin n) true),
      s230_pr_eq]
    rw [Set.disjoint_singleton_right]
    rintro (⟨-, h2⟩ | h | h)
    · rcases h2 with h2 | h2 | h2
      · exact hvQ h2
      · exact hvr h2
      · exact hvy h2
    · exact hu (Prod.mk.inj h).1
    · exact hu (Prod.mk.inj h).1
  have hsum := s230_pr_or_disj (A := fun x : s234_St n =>
      (s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ∧ x (u, v) = true)
    (B := fun x : s234_St n =>
      s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true))
    (fun x ⟨⟨⟨_, h1⟩, h2⟩, ⟨_, h3⟩⟩ => h3 ⟨h1, h2⟩)
  rw [pr_congr (fun x : s234_St n => (by tauto :
    (((s234_Gd Dm v x ∧ s234b_labP r y Q π x v = l) ∧ x (u, v) = true) ∨
      (s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true))) ↔
      s234_Gd Dm v x)), s234_pr_Gd v, hA] at hsum
  have hge := s234b_pr_lab_ge hq hQ hv l hl
  have hpow : (1 / 2 : ℝ) ^ (s0 + 13) ≤ (1 / 2 : ℝ) ^ (s234b_sG Q π l.2.2 + 13) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  have e : (1 / 2 : ℝ) ^ (s0 + 14) = (1 / 2 : ℝ) ^ (s0 + 13) * (1 / 2) := by
    rw [← pow_succ]
  rw [e]
  linarith

/-- The bound of `s234b_pr_fail3`, for a bulk of `b` points and `g = 1 - 2^{-d}`. -/
noncomputable def s234b_eps3 (n d b s0 s1 : ℕ) : ℝ :=
  8192 * (b * ((1 / 2 : ℝ) ^ s1 * (1 - (1 / 2 : ℝ) ^ d) ^ (b - 1)) +
    n * ((1 - (1 / 2 : ℝ) ^ d) - (1 / 2 : ℝ) ^ (s0 + 14)) ^ b)

lemma s234b_eps3_nonneg {d : ℕ} (hd : 1 ≤ d) (n b s0 s1 : ℕ) : 0 ≤ s234b_eps3 n d b s0 s1 := by
  unfold s234b_eps3
  have h1 : (1 / 2 : ℝ) ^ d ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have h2 : (1 / 2 : ℝ) ^ (s0 + 14) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_one] at h1 h2
  have h3 : 0 ≤ (1 - (1 / 2 : ℝ) ^ d) - (1 / 2 : ℝ) ^ (s0 + 14) := by linarith
  have h4 : 0 ≤ 1 - (1 / 2 : ℝ) ^ d := by linarith
  positivity

set_option maxRecDepth 8000 in
lemma s234b_card_lab : (univ : Finset s234b_Lab).card = 8192 := by
  rw [Finset.card_univ]
  simp

set_option maxRecDepth 8000 in
/-- **For good classes**, the shape conditions N3 and N4 fail with small probability. -/
theorem s234b_pr_fail3 (hq : s234b_QOk Q Dm B π r y) (hD1 : 1 ≤ Dm.card)
    {S : Finset s234b_Lab} (hS : ∀ l ∈ S, ∃ i, l.2.2 (.inl i) = false) {s0 s1 : ℕ}
    (hKG : s234b_KG Q π S s0 s1) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ B, s234_Gd Dm v x) ∧
      ¬ (s234b_N3 Q B π r y S x ∧ s234b_N4 Q B π r y S x)) ≤
      s234b_eps3 n Dm.card B.card s0 s1 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hQ, hW0, hW1⟩ := hKG
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s234_Gd Dm v x) ∧
      ¬ (s234b_N3 Q B π r y S x ∧ s234b_N4 Q B π r y S x)) →
      ∃ l ∈ (univ : Finset s234b_Lab),
        (((∃ i, l.2.2 (.inl i) = false) ∧ s1 ≤ s234b_sG Q π l.2.2) ∧
          ((∀ v ∈ B, s234_Gd Dm v x) ∧ ∃ v ∈ B, s234b_labP r y Q π x v = l)) ∨
        (l ∈ S ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ B,
            s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s234b_N3 Q B π r y S x
    · have h4 : ¬ s234b_N4 Q B π r y S x := fun h4 => hno ⟨h3, h4⟩
      unfold s234b_N4 at h4
      push Not at h4
      obtain ⟨l, hl, u, hu, hmiss⟩ := h4
      refine ⟨l, mem_univ _, Or.inr ⟨hl, u, mem_erase.2 ⟨hu, mem_univ _⟩,
        fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
      exact absurd h.2 (by simpa using hmiss v hv h.1)
    · unfold s234b_N3 at h3
      push Not at h3
      obtain ⟨v, hv, hvS⟩ := h3
      have hadm := s234b_lab_adm hq (hG v hv)
      exact ⟨_, mem_univ _, Or.inl ⟨⟨hadm, hW1 _ hvS hadm⟩, hG, v, hv, rfl⟩⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hg0 := s234_g_nonneg (D := Dm)
  have hb0' : 0 ≤ s234_g Dm - (1 / 2 : ℝ) ^ (s0 + 14) := by
    have hg := s234_g_ge hD1
    have h2 : (1 / 2 : ℝ) ^ (s0 + 14) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h2
    linarith
  have hone : ∀ l ∈ (univ : Finset s234b_Lab), pr (1 / 2) (fun x : s234_St n =>
        (((∃ i, l.2.2 (.inl i) = false) ∧ s1 ≤ s234b_sG Q π l.2.2) ∧
          ((∀ v ∈ B, s234_Gd Dm v x) ∧ ∃ v ∈ B, s234b_labP r y Q π x v = l)) ∨
        (l ∈ S ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ B,
            s234_Gd Dm v x ∧ ¬ (s234b_labP r y Q π x v = l ∧ x (u, v) = true))) ≤
      B.card * ((1 / 2 : ℝ) ^ s1 * s234_g Dm ^ (B.card - 1)) +
        n * (s234_g Dm - (1 / 2 : ℝ) ^ (s0 + 14)) ^ B.card := by
    intro l _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : (∃ i, l.2.2 (.inl i) = false) ∧ s1 ≤ s234b_sG Q π l.2.2
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s234b_pr_small hq l).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond.2
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : l ∈ S
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u hu =>
          s234b_pr_large hq hQ l (hS l hcond) (hW0 l hcond) (ne_of_mem_erase hu)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb0' _)
        have : ((univ : Finset (Fin n)).erase r).card ≤ n :=
          (card_erase_le).trans (by simp)
        exact_mod_cast this
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, s234b_card_lab]
  unfold s234b_eps3 s234_g
  push_cast; ring

end Modal.S234
