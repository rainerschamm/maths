import Maths.Random.S234BKey
import Maths.Random.S207Bad
import Maths.Random.S212Cond

/-!
# S234, part 14: the set `K` for `ψ₂` (the second level)

`D = D⁻ ∪ {y}` (`insert y Dm`). For a point `v ∈ R` and a `K`-index `l = (c, α)` the event
`s234b_KQ l v`: `v → y`, `v` has no arrow into `D⁻`, `[r → v] = c`, `[v → r] = α`, that is,
`v ∈ K_l`. The assignment of a frame is `s234b_kc x` (`some l` on `K_l`, `none` elsewhere).

* `s234b_kc_iff`: `kc x = a` and "every point of `R` has an arrow into `D`" hold iff `a` is
  `none` outside `R`, every `v ∈ R` with `a v = some l` has `KQ l v`, and every bulk point of `a`
  has an arrow into `D⁻`. So given the assignment the rows of the points of `R` stay independent;
* `s234b_pr_prodH`: `P(A ∧ (∀ w ∈ S, w → D) ∧ C) = P(A) g^{|S|} P(C)` for `A` on the arrows
  inside `U` and `C` on other arrows; `s234b_pr_KQ`: `P(KQ l v) = 2^{-(|D⁻| + 3)}`;
* `s234b_pr_notConcK`: on `A ∧ (R → D)`, the sizes of the four classes `K_l` are within `s` of
  `|R| t`, `t = 2^{-(|D⁻|+3)}/g`, except with conditional probability `4 |R| t/s²` (Chebyshev
  on an event; the book: a multiplicative Chernoff bound).
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (Dm E : Finset (Fin n)) (r y : Fin n)

/-- `v ∈ K_l`. -/
def s234b_KQ (l : Bool × Bool) (v : Fin n) (x : s234_St n) : Prop :=
  (x (v, y) = true ∧ x (r, v) = l.1 ∧ x (v, r) = l.2) ∧ ∀ d ∈ Dm, x (v, d) = false

/-- The assignment of a frame: `some l` on `K_l`, `none` elsewhere. -/
def s234b_kc (x : s234_St n) (v : Fin n) : Option (Bool × Bool) :=
  if v ∈ s234b_KS Dm E r y x then some (s234b_patD r x v) else none

/-- The arrows that `KQ l v` uses. -/
def s234b_BlkK (v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ (c.2 ∈ insert y Dm ∨ c.2 = r)) ∨ c = (r, v)}

/-- `t`: the conditional probability of `v ∈ K_l`. -/
noncomputable def s234b_t : ℝ :=
  1 / 8 * (1 / 2 : ℝ) ^ Dm.card / s234_g (insert y Dm)

variable {Dm E r y} {x : s234_St n} {a : Fin n → Option (Bool × Bool)}

lemma s234b_kc_some {v : Fin n} (hv : v ∈ s234b_R Dm E r y) (l : Bool × Bool) :
    s234b_kc Dm E r y x v = some l ↔ s234b_KQ Dm r y l v x := by
  unfold s234b_kc s234b_KQ
  by_cases h : v ∈ s234b_KS Dm E r y x
  · obtain ⟨-, h1, h2⟩ := s234b_mem_KS.1 h
    simp only [h, ↓reduceIte, Option.some.injEq]
    unfold s234b_patD
    constructor
    · intro e; exact ⟨⟨h1, congrArg Prod.fst e, congrArg Prod.snd e⟩, h2⟩
    · rintro ⟨⟨-, e1, e2⟩, -⟩; exact Prod.ext e1 e2
  · simp only [h, ↓reduceIte]
    refine ⟨fun e => (by cases e), fun e => ?_⟩
    exact absurd (s234b_mem_KS.2 ⟨hv, e.1.1, e.2⟩) h

lemma s234b_kc_none {v : Fin n} : s234b_kc Dm E r y x v = none ↔ v ∉ s234b_KS Dm E r y x := by
  unfold s234b_kc
  by_cases h : v ∈ s234b_KS Dm E r y x <;> simp [h]

/-- **The assignment and the rows**: a product description of `kc x = a ∧ (R → D)`. -/
theorem s234b_kc_iff :
    (s234b_kc Dm E r y x = a ∧ ∀ v ∈ s234b_R Dm E r y, s234_Gd (insert y Dm) v x) ↔
    ((∀ v, v ∉ s234b_R Dm E r y → a v = none) ∧
      (∀ v ∈ s234b_R Dm E r y, ∀ l, a v = some l → s234b_KQ Dm r y l v x) ∧
      ∀ v ∈ s234b_Ba Dm E r y a, s234_Gd Dm v x) := by
  constructor
  · rintro ⟨rfl, hG⟩
    refine ⟨fun v hv => ?_, fun v hv l hl => (s234b_kc_some hv l).1 hl, fun v hv => ?_⟩
    · exact s234b_kc_none.2 fun h => hv (s234b_mem_KS.1 h).1
    · obtain ⟨hR, hn⟩ := s234b_mem_Ba.1 hv
      have hK := s234b_kc_none.1 hn
      obtain ⟨d, hd, hx⟩ := hG v hR
      by_contra hno
      refine hK (s234b_mem_KS.2 ⟨hR, ?_, fun d' hd' => ?_⟩)
      · rcases mem_insert.1 hd with rfl | hd
        · exact hx
        · exact absurd ⟨d, hd, hx⟩ hno
      · by_contra hne
        exact hno ⟨d', hd', by simpa using hne⟩
  · rintro ⟨h1, h2, h3⟩
    have hy : ∀ v ∈ s234b_R Dm E r y, ∀ l, a v = some l → x (v, y) = true :=
      fun v hv l hl => (h2 v hv l hl).1.1
    refine ⟨funext fun v => ?_, fun v hv => ?_⟩
    · by_cases hv : v ∈ s234b_R Dm E r y
      · cases hl : a v with
        | some l => exact (s234b_kc_some hv l).2 (h2 v hv l hl)
        | none =>
          refine s234b_kc_none.2 fun hK => ?_
          obtain ⟨d, hd, hx⟩ := h3 v (s234b_mem_Ba.2 ⟨hv, hl⟩)
          have := (s234b_mem_KS.1 hK).2.2 d hd
          rw [this] at hx; exact Bool.false_ne_true hx
      · rw [h1 v hv]
        exact s234b_kc_none.2 fun h => hv (s234b_mem_KS.1 h).1
    · cases hl : a v with
      | some l => exact ⟨y, mem_insert_self _ _, hy v hv l hl⟩
      | none =>
        obtain ⟨d, hd, hx⟩ := h3 v (s234b_mem_Ba.2 ⟨hv, hl⟩)
        exact ⟨d, mem_insert_of_mem hd, hx⟩

/-! ## Probabilities -/

lemma s234b_dep_KQ (l : Bool × Bool) (v : Fin n) :
    Dep (s234b_KQ Dm r y l v) (s234b_BlkK Dm r y v) := by
  intro x x' h
  unfold s234b_KQ
  rw [h (v, y) (Or.inl ⟨rfl, Or.inl (mem_insert_self _ _)⟩), h (r, v) (Or.inr rfl),
    h (v, r) (Or.inl ⟨rfl, Or.inr rfl⟩)]
  refine and_congr Iff.rfl (forall₂_congr fun d hd => ?_)
  rw [h (v, d) (Or.inl ⟨rfl, Or.inl (mem_insert_of_mem hd)⟩)]

/-- `P(KQ l v) = 2^{-(|D⁻| + 3)}`. -/
lemma s234b_pr_KQ (hc : s234b_Cf Dm E r y) {v : Fin n} (hv : v ∈ s234b_R Dm E r y)
    (l : Bool × Bool) :
    pr (1 / 2) (s234b_KQ Dm r y l v) = 1 / 8 * (1 / 2 : ℝ) ^ Dm.card := by
  classical
  obtain ⟨hvD, -, hvr, hvy⟩ := s234b_mem_R.1 hv
  have hd2 : Dep (fun x : s234_St n => ∀ d ∈ Dm, x (v, d) = false)
      {c | c.1 = v ∧ c.2 ∈ Dm} := fun x x' h =>
    forall₂_congr fun d hd => by rw [h (v, d) ⟨rfl, hd⟩]
  unfold s234b_KQ
  rw [pr_and (s230_dep_eq3 _ _ _ _ _ _) hd2, s230_pr_eq3]
  · have e : pr (1 / 2) (fun x : s234_St n => ∀ d ∈ Dm, x (v, d) = false) =
        (1 / 2 : ℝ) ^ Dm.card := by
      have h := pr_allFalse (p := (1 / 2 : ℝ)) (Dm.image fun d => ((v, d) : Fin n × Fin n))
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
      rw [← h]
      exact pr_congr fun x => by simp
    rw [e]
  · exact fun h => hvr (Prod.mk.inj h).1
  · exact fun h => hc.hry (Prod.mk.inj h).2.symm
  · exact fun h => hvr (Prod.mk.inj h).1.symm
  · rw [Set.disjoint_left]
    rintro c (rfl | rfl | rfl) ⟨h1, h2⟩
    · exact hc.hyD h2
    · exact hvD h2
    · exact hc.hrD h2

lemma s234b_R_notMem_U {v : Fin n} (hv : v ∈ s234b_R Dm E r y) : v ∉ s234b_U Dm E r y := by
  unfold s234b_R at hv; exact mem_compl.1 hv

/-- **The product**: `P(A ∧ (∀ w ∈ S, w → D) ∧ C) = P(A) g^{|S|} P(C)`. -/
theorem s234b_pr_prodH (A C : s234_St n → Prop)
    (hA : Dep A ↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y)) (S : Finset (Fin n))
    (hS : S ⊆ s234b_R Dm E r y) (KC : Set (Fin n × Fin n)) (hC : Dep C KC)
    (h1 : ∀ c ∈ KC, c ∉ (↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) : Set (Fin n × Fin n)))
    (h2 : ∀ c ∈ KC, c.1 ∉ S ∨ c.2 ∉ insert y Dm) :
    pr (1 / 2) (fun x => A x ∧ (∀ w ∈ S, s234_Gd (insert y Dm) w x) ∧ C x) =
      pr (1 / 2) A * s234_g (insert y Dm) ^ S.card * pr (1 / 2) C := by
  have hdep : ∀ w ∈ S, Dep (s234_Gd (insert y Dm) w)
      {c : Fin n × Fin n | c.1 = w ∧ c.2 ∈ insert y Dm} :=
    fun w _ => s230_dep_hit w (insert y Dm)
  have hall := DependsOn.forall_finset S _
    (fun w => {c : Fin n × Fin n | c.1 = w ∧ c.2 ∈ insert y Dm}) hdep
  rw [pr_and hA (hall.and hC), pr_and hall hC,
    pr_forall_finset _ _ (fun w => {c : Fin n × Fin n | c.1 = w ∧ c.2 ∈ insert y Dm}) hdep,
    Finset.prod_congr rfl fun w _ => s234_pr_Gd w, Finset.prod_const, mul_assoc]
  · intro w _ w' _ hww'
    rw [Set.disjoint_left]
    rintro c ⟨h, -⟩ ⟨h', -⟩
    exact hww' (h.symm.trans h')
  · rw [Set.disjoint_left]
    intro c hc1 hc2
    simp only [Set.mem_iUnion] at hc1
    obtain ⟨w, hw, hcw, hcD⟩ := hc1
    rcases h2 c hc2 with h | h
    · exact h (hcw ▸ hw)
    · exact h hcD
  · rw [Set.disjoint_left]
    rintro c hcU (hc1 | hc2)
    · simp only [Set.mem_iUnion] at hc1
      obtain ⟨w, hw, hcw, -⟩ := hc1
      exact s234b_R_notMem_U (hS hw) (hcw ▸ (mem_product.1 (mem_coe.1 hcU)).1)
    · exact h1 c hc2 hcU

lemma s234b_blkK_off {v : Fin n} (hv : v ∈ s234b_R Dm E r y) :
    ∀ c ∈ s234b_BlkK Dm r y v,
      c ∉ (↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) : Set (Fin n × Fin n)) := by
  rintro c (⟨h, -⟩ | h) hcU
  · exact s234b_R_notMem_U hv (h ▸ (mem_product.1 (mem_coe.1 hcU)).1)
  · rw [h] at hcU; exact s234b_R_notMem_U hv (mem_product.1 (mem_coe.1 hcU)).2

lemma s234b_blkK_disj {v v' : Fin n} (hv : v ∈ s234b_R Dm E r y)
    (hv' : v' ∈ s234b_R Dm E r y) (h : v ≠ v') :
    Disjoint (s234b_BlkK Dm r y v) (s234b_BlkK Dm r y v') := by
  have hr := (s234b_mem_R.1 hv).2.2.1
  have hr' := (s234b_mem_R.1 hv').2.2.1
  rw [Set.disjoint_left]
  rintro c (⟨h1, -⟩ | rfl) (⟨h2, -⟩ | h2)
  · exact h (h1.symm.trans h2)
  · rw [h2] at h1; exact hr h1.symm
  · exact hr' h2.symm
  · exact h (Prod.mk.inj h2).2

/-- **The sizes of the classes of `K`**: Chebyshev on the event `A ∧ (R → D)`. -/
theorem s234b_pr_notConcK (hc : s234b_Cf Dm E r y) (A : s234_St n → Prop)
    (hA : Dep A ↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y)) {h k : ℕ} {s : ℝ} (hs : 0 < s)
    (hμ : s + |((s234b_R Dm E r y).card : ℝ) * s234b_t Dm y - 3 * k / 5| ≤ ((h : ℝ) + 1) / 5) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ s234b_R Dm E r y, s234_Gd (insert y Dm) v x) ∧
      ¬ s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x)) ≤
      pr (1 / 2) (fun x => A x ∧ ∀ v ∈ s234b_R Dm E r y, s234_Gd (insert y Dm) v x) *
        (4 * ((s234b_R Dm E r y).card * s234b_t Dm y / s ^ 2)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set R := s234b_R Dm E r y with hR
  set g := s234_g (insert y Dm) with hg
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) (s234_g_ge (by simp))
  set κ : ℝ := 1 / 8 * (1 / 2 : ℝ) ^ Dm.card with hκ
  have ht : s234b_t Dm y = κ / g := rfl
  have ht0 : 0 ≤ s234b_t Dm y := by rw [ht]; positivity
  set H : s234_St n → Prop := fun x => A x ∧ ∀ v ∈ R, s234_Gd (insert y Dm) v x with hH
  have hPH : pr (1 / 2) H = pr (1 / 2) A * g ^ R.card := by
    have := s234b_pr_prodH A (fun _ => True) hA R subset_rfl ∅ (fun _ _ _ => Iff.rfl)
      (fun c hc => absurd hc (Set.notMem_empty c)) (fun c hc => absurd hc (Set.notMem_empty c))
    rw [pr_true, mul_one] at this
    rw [← this]
    exact pr_congr fun x => by simp [hH]
  have hKG : ∀ l v x, s234b_KQ Dm r y l v x → s234_Gd (insert y Dm) v x :=
    fun l v x h => ⟨y, mem_insert_self _ _, h.1.1⟩
  -- one point
  have h1 : ∀ l, ∀ v ∈ R, pr (1 / 2) (fun x => H x ∧ s234b_KQ Dm r y l v x) =
      s234b_t Dm y * pr (1 / 2) H := by
    intro l v hv
    have e := s234b_pr_prodH A (s234b_KQ Dm r y l v) hA (R.erase v) (erase_subset _ _)
      (s234b_BlkK Dm r y v) (s234b_dep_KQ l v) (s234b_blkK_off hv) (fun c hc => by
        rcases hc with ⟨h, -⟩ | h
        · exact Or.inl fun hm => (ne_of_mem_erase hm) h
        · rw [h]; exact Or.inl fun hm => (s234b_mem_R.1 (mem_of_mem_erase hm)).2.2.1 rfl)
    rw [card_erase_of_mem hv, s234b_pr_KQ hc hv, ← hg, ← hκ] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s234b_KQ Dm r y l v x) =
        pr (1 / 2) (fun x => A x ∧ (∀ w ∈ R.erase v, s234_Gd (insert y Dm) w x) ∧
          s234b_KQ Dm r y l v x) := by
      refine pr_congr fun x => ⟨fun ⟨⟨a1, a2⟩, a3⟩ =>
        ⟨a1, fun w hw => a2 w (mem_of_mem_erase hw), a3⟩, fun ⟨a1, a2, a3⟩ =>
        ⟨⟨a1, fun w hw => ?_⟩, a3⟩⟩
      by_cases hwv : w = v
      · rw [hwv]; exact hKG l v x a3
      · exact a2 w (mem_erase.2 ⟨hwv, hw⟩)
    rw [e2, e, hPH, ht]
    have hc1 : R.card = (R.card - 1) + 1 := by
      have := card_pos.2 ⟨v, hv⟩; omega
    rw [hc1, pow_succ, Nat.add_sub_cancel]
    field_simp
  -- two points
  have h2 : ∀ l, ∀ v ∈ R, ∀ w ∈ R, v ≠ w →
      pr (1 / 2) (fun x => H x ∧ s234b_KQ Dm r y l v x ∧ s234b_KQ Dm r y l w x) =
      s234b_t Dm y ^ 2 * pr (1 / 2) H := by
    intro l v hv w hw hvw
    have hCC : pr (1 / 2) (fun x => s234b_KQ Dm r y l v x ∧ s234b_KQ Dm r y l w x) =
        κ * κ := by
      rw [pr_and (s234b_dep_KQ l v) (s234b_dep_KQ l w) (s234b_blkK_disj hv hw hvw),
        s234b_pr_KQ hc hv, s234b_pr_KQ hc hw]
    have e := s234b_pr_prodH A (fun x => s234b_KQ Dm r y l v x ∧ s234b_KQ Dm r y l w x) hA
      ((R.erase v).erase w) ((erase_subset _ _).trans (erase_subset _ _))
      (s234b_BlkK Dm r y v ∪ s234b_BlkK Dm r y w)
      ((s234b_dep_KQ l v).and (s234b_dep_KQ l w))
      (fun c hc => hc.elim (s234b_blkK_off hv c) (s234b_blkK_off hw c)) (fun c hc => by
        rcases hc with (⟨h, -⟩ | h) | (⟨h, -⟩ | h)
        · exact Or.inl fun hm => (ne_of_mem_erase (mem_of_mem_erase hm)) h
        · rw [h]; exact Or.inl fun hm =>
            (s234b_mem_R.1 (mem_of_mem_erase (mem_of_mem_erase hm))).2.2.1 rfl
        · exact Or.inl fun hm => (ne_of_mem_erase hm) h
        · rw [h]; exact Or.inl fun hm =>
            (s234b_mem_R.1 (mem_of_mem_erase (mem_of_mem_erase hm))).2.2.1 rfl)
    have hw' : w ∈ R.erase v := mem_erase.2 ⟨hvw.symm, hw⟩
    rw [card_erase_of_mem hw', card_erase_of_mem hv, hCC, ← hg] at e
    have e2 : pr (1 / 2) (fun x => H x ∧ s234b_KQ Dm r y l v x ∧ s234b_KQ Dm r y l w x) =
        pr (1 / 2) (fun x => A x ∧ (∀ u ∈ (R.erase v).erase w, s234_Gd (insert y Dm) u x) ∧
          s234b_KQ Dm r y l v x ∧ s234b_KQ Dm r y l w x) := by
      refine pr_congr fun x => ⟨fun ⟨⟨a1, a2⟩, a3⟩ =>
        ⟨a1, fun u hu => a2 u (mem_of_mem_erase (mem_of_mem_erase hu)), a3⟩,
        fun ⟨a1, a2, a3⟩ => ⟨⟨a1, fun u hu => ?_⟩, a3⟩⟩
      by_cases huv : u = v
      · rw [huv]; exact hKG l v x a3.1
      · by_cases huw : u = w
        · rw [huw]; exact hKG l w x a3.2
        · exact a2 u (mem_erase.2 ⟨huw, mem_erase.2 ⟨huv, hu⟩⟩)
    rw [e2, e, hPH, ht]
    have hc2 : R.card = (R.card - 1 - 1) + 2 := by
      have : 1 < R.card := Finset.one_lt_card.2 ⟨v, hv, w, hw, hvw⟩
      omega
    have e3 : g ^ R.card = g ^ (R.card - 1 - 1) * g ^ 2 := by rw [← pow_add, ← hc2]
    rw [e3]
    field_simp
  -- Chebyshev for each class
  have hcheb : ∀ l, pr (1 / 2) (fun x => H x ∧ s ≤
      |((R.filter fun v => s234b_KQ Dm r y l v x).card : ℝ) - R.card * s234b_t Dm y|) ≤
      pr (1 / 2) H * (R.card * s234b_t Dm y / s ^ 2) := fun l => by
    have := Modal.S207.s207_cheb R H (fun v x => s234b_KQ Dm r y l v x) ht0 (h1 l) (h2 l) hs
    convert this using 1
  have hsplit : ∀ x : s234_St n, (H x ∧ ¬ s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x)) →
      ∃ l ∈ (univ : Finset (Bool × Bool)), H x ∧ s ≤
        |((R.filter fun v => s234b_KQ Dm r y l v x).card : ℝ) - R.card * s234b_t Dm y| := by
    rintro x ⟨hHx, hno⟩
    unfold s234b_ConcK at hno
    push Not at hno
    obtain ⟨l, hl⟩ := hno
    refine ⟨l, mem_univ _, hHx, ?_⟩
    have ef : ((s234b_R Dm E r y).filter fun v => s234b_kc Dm E r y x v = some l) =
        R.filter fun v => s234b_KQ Dm r y l v x := by
      ext v
      simp only [mem_filter]
      exact and_congr_right fun hv => s234b_kc_some hv l
    rw [ef] at hl
    generalize (R.filter fun v => s234b_KQ Dm r y l v x).card = c at hl ⊢
    generalize (R.card : ℝ) * s234b_t Dm y = μ at hμ ⊢
    have hab := neg_abs_le (μ - 3 * (k : ℝ) / 5)
    have hab2 := le_abs_self (μ - 3 * (k : ℝ) / 5)
    by_cases h1 : 3 * k ≤ 5 * c + h
    · have h2 := hl h1
      have h3 : (3 : ℝ) * k + h + 1 ≤ 5 * c := by exact_mod_cast h2
      rw [le_abs]; left; linarith
    · have h3 : 5 * (c : ℝ) + h + 1 ≤ 3 * k := by
        push Not at h1; exact_mod_cast h1
      rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  refine (Finset.sum_le_sum fun l _ => hcheb l).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((univ : Finset (Bool × Bool)).card : ℝ) = 4 := by simp [Finset.card_univ]
  rw [this]; ring

end Modal.S234
