import Maths.Random.S214Cheb

/-!
# S214: the conditions `H` given `E` and the sizes (the book's "fair coins given the blocks")

All bounds are `P(E_τ ∧ bad) ≤ P(E_τ) ε`, by conditioning (`s055_pr_condition_mul`) on the
arrows examined so far and union bounds over the fresh arrows:

* `pr_B2`: a point outside `S` misses two blocks: `ε = 16 n 2^{-(s+L)}` when every block has at
  least `(s+L)/2` points (the book's `6n2^{-s-2log s}`);
* `pr_B3`: a point of a block misses a block: `ε = 16 M 2^{-⌊s/2⌋}` when the blocks have between
  `s/2` and `M` points (the book: `4·2.4s·2^{-0.4s}`);
* `pr_B4`: a point of `D` misses `Q₁` or `Q₀`: `ε = 2s 2^{-⌊s/2⌋}` (the arrows from `D` are not
  examined by `Q_a` and `E`: conditioning on `K_A = {i | i.2 ∈ S ∨ i.1 = r}`);
* `pr_B5`: some big block has fewer than `N₀` points with `c = 1` (`Zc`), given
  `|R_a| ≥ ρ` and the block sizes: `ε = 80 · 2^M/ρ` (Chebyshev, for the book's
  `10 e^{-N/40}`);
* `pr_B6`: some point other than `r` misses some `Zc` while all have at least `N₀` points:
  `ε = 10 n 2^{-N₀}` — a two-stage conditioning (`pr_condition2`): first on `K_A`, which fixes
  the set `C₀` of the points with `c = 0`, then on `K_A` and all arrows into `C₀`, which fixes the
  blocks and `Zc`; the arrows from `D` and from outside `S` into the points with `c = 1` are
  still fresh (the book's "its arrows to the points with `c = 1` are fair coins").
-/

namespace Modal.S214

open Modal.Random Modal.S213 Finset
open Modal.S207 (St Rx Kfull Kin beta beta_pos s207_cheb)

variable {n : ℕ} {D : Finset (Fin n)} {r : Fin n}

lemma bex_congr' {α : Type*} {s : Finset α} {p q : α → Prop} (h : ∀ a ∈ s, p a ↔ q a) :
    (∃ a ∈ s, p a) ↔ (∃ a ∈ s, q a) :=
  ⟨fun ⟨a, ha, hp⟩ => ⟨a, ha, (h a ha).1 hp⟩, fun ⟨a, ha, hq⟩ => ⟨a, ha, (h a ha).2 hq⟩⟩

lemma pr_exists_le_c {κ : Type*} (s : Finset κ) (A : κ → St n → Prop) {a : ℝ}
    (ha : ∀ j ∈ s, pr (1 / 2) (A j) ≤ a) :
    pr (1 / 2) (fun x => ∃ j ∈ s, A j x) ≤ s.card * a :=
  (pr_exists_le (by norm_num) (by norm_num) s A).trans ((Finset.sum_le_sum ha).trans (by simp))

/-- **Two-stage conditioning.** -/
theorem pr_condition2 {ι : Type*} [Fintype ι] [DecidableEq ι] {K0 : Set ι}
    {α β : Type*} [DecidableEq α] (H : (ι → Bool) → Prop) (hH : Modal.Random.DependsOn H K0)
    (g0 : (ι → Bool) → α) (hg0 : ∀ x y, (∀ i ∈ K0, x i = y i) → g0 x = g0 y)
    (K1 : α → Set ι) (hK : ∀ a, K0 ⊆ K1 a) (g1 : α → (ι → Bool) → β)
    (hg1 : ∀ a x y, (∀ i ∈ K1 a, x i = y i) → g1 a x = g1 a y)
    (G : α → β → Prop) (F : α → β → (ι → Bool) → Prop)
    (hF : ∀ a b, G a b → Modal.Random.DependsOn (F a b) (K1 a)ᶜ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a b, G a b → pr (1 / 2) (F a b) ≤ ε) :
    pr (1 / 2) (fun x => H x ∧ G (g0 x) (g1 (g0 x) x) ∧ F (g0 x) (g1 (g0 x) x) x) ≤
      pr (1 / 2) H * ε := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [pr_eq_sum_value g0 (fun a x => H x ∧ G a (g1 a x) ∧ F a (g1 a x) x)]
  have hterm : ∀ a ∈ (univ : Finset (ι → Bool)).image g0,
      pr (1 / 2) (fun x => g0 x = a ∧ (H x ∧ G a (g1 a x) ∧ F a (g1 a x) x)) ≤
        pr (1 / 2) (fun x => g0 x = a ∧ H x) * ε := by
    intro a _
    have hdep : Modal.Random.DependsOn (fun x => g0 x = a ∧ H x) (K1 a) := by
      intro x y h
      have h0 : ∀ i ∈ K0, x i = y i := fun i hi => h i (hK a hi)
      show (g0 x = a ∧ H x) ↔ (g0 y = a ∧ H y)
      rw [hg0 x y h0, hH x y h0]
    have := s055_pr_condition_mul hp hp1 (K := K1 a) (fun x => g0 x = a ∧ H x) hdep (g1 a)
      (hg1 a) (G a) (F a) (hF a) hε0 (hε a)
    refine le_trans (le_of_eq (pr_congr fun x => ?_)) this
    tauto
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  rw [pr_eq_sum_value g0 (fun _ x => H x)]

/-! ## The coordinate sets -/

/-- `K_A`: the arrows into `S` and the arrows from `r`. -/
def KA (D : Finset (Fin n)) (r : Fin n) : Set (Fin n × Fin n) := {i | i.2 ∈ Sg D r ∨ i.1 = r}

lemma KA_sub_Kin : KA D r ⊆ Kin (Sg D r) := by
  rintro ⟨a, b⟩ (h | h)
  · exact Or.inr h
  · simp only at h; subst h; exact Or.inl r_mem_Sg

lemma dep_Ev_KA : Modal.Random.DependsOn (Ev D r) (KA D r) := by
  intro x y h
  simp only [Ev, pre, cnd]
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun v _ => not_congr
    (and_congr ?_ ?_))
  · rw [h i (Or.inl (mem_product.1 hi).2)]
  · rw [h (r, v) (Or.inr rfl)]
  · exact forall₂_congr fun d hd => by rw [h (v, d) (Or.inl (D_sub_Sg hd))]

/-- No arrow from `y` into a set `Q` of points outside `S`. -/
lemma pr_noArrow_from (y : Fin n) (Q : Finset (Fin n)) :
    pr (1 / 2) (fun x : St n => ∀ w ∈ Q, x (y, w) = false) = (1 / 2) ^ Q.card := by
  rw [pr_congr (B := fun x : St n => ∀ i ∈ ({y} : Finset (Fin n)) ×ˢ Q, x i = false)
    (fun x => by simp), pr_allFalse, card_product, card_singleton, one_mul]; norm_num

/-! ## (h1): points outside `S` missing two blocks -/

/-- The sizes of the blocks. -/
def SizeOK (s L M : ℕ) (bl : Bool × Bool → Finset (Fin n)) : Prop :=
  ∀ k, s + L ≤ 2 * (bl k).card ∧ (bl k).card ≤ M

/-- Structural facts about a family of blocks. -/
def BlkOK (D : Finset (Fin n)) (r : Fin n) (bl : Bool × Bool → Finset (Fin n)) : Prop :=
  (∀ k, bl k ⊆ (Sg D r)ᶜ) ∧ ∀ k k', k ≠ k' → Disjoint (bl k) (bl k')

lemma blk_OK (x : St n) : BlkOK D r (blk D r x) := by
  refine ⟨fun k v hv => mem_compl.2 (mem_blk.1 hv).1, fun k k' h => ?_⟩
  rw [Finset.disjoint_left]
  exact fun v h1 h2 => blk_disj h h1 h2

open Classical in
lemma blk_dep (x y : St n) (h : ∀ i ∈ Kin (Sg D r), x i = y i) : blk D r x = blk D r y := by
  funext k
  rw [blk_eq, blk_eq]
  refine Finset.filter_congr fun v hv => ?_
  exact dep_Ablk (D := D) (r := r) k v x y fun i hi => h i (by
    simp only [Kfull, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton] at hi
    rcases hi with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact Or.inr h2
    · exact Or.inl h1)

lemma dep_noArrow2 (bl : Bool × Bool → Finset (Fin n)) (hbl : BlkOK D r bl)
    (F : Fin n → (Bool × Bool) → St n → Prop)
    (hF : ∀ v k x y, (∀ w ∈ bl k, x (v, w) = y (v, w)) → (F v k x ↔ F v k y)) (V : Finset (Fin n))
    (hV : V ⊆ (Sg D r)ᶜ) (P : St n → Fin n → Prop)
    (hP : ∀ v x y, (∀ k, ∀ w ∈ bl k, x (v, w) = y (v, w)) → (P x v ↔ P y v)) :
    Modal.Random.DependsOn (fun x => ∃ v ∈ V, P x v) (Kin (Sg D r))ᶜ := by
  intro x y h
  refine bex_congr' fun v hv => hP v x y fun k w hw => h _ ?_
  simp only [Kin, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
  exact ⟨mem_compl.1 (hV hv), mem_compl.1 (hbl.1 k hw)⟩

/-- **(h1), outside the blocks.** -/
theorem pr_B2 (s L M : ℕ) :
    pr (1 / 2) (fun x => Ev D r x ∧ SizeOK s L M (blk D r x) ∧
      ∃ v ∈ (Sg D r)ᶜ, ∃ k ∈ (univ : Finset (Bool × Bool)), ∃ k' ∈ (univ : Finset (Bool × Bool)),
        k ≠ k' ∧ miss D r x v k ∧ miss D r x v k') ≤
      pr (1 / 2) (Ev D r) * (n * 16 * (1 / 2) ^ (s + L)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin (Sg D r)) (Ev D r) dep_Ev
    (fun x => blk D r x) (fun x y h => blk_dep x y h)
    (fun bl => SizeOK s L M bl ∧ BlkOK D r bl)
    (fun bl x => ∃ v ∈ (Sg D r)ᶜ, ∃ k ∈ (univ : Finset (Bool × Bool)),
      ∃ k' ∈ (univ : Finset (Bool × Bool)),
        k ≠ k' ∧ (∀ w ∈ bl k, x (v, w) = false) ∧ (∀ w ∈ bl k', x (v, w) = false))
    (fun bl hbl => by
      refine dep_noArrow2 bl hbl.2 (fun _ _ _ => True) (fun _ _ _ _ _ => Iff.rfl) _ le_rfl
        (fun x v => ∃ k ∈ (univ : Finset (Bool × Bool)), ∃ k' ∈ (univ : Finset (Bool × Bool)),
          k ≠ k' ∧ (∀ w ∈ bl k, x (v, w) = false) ∧ (∀ w ∈ bl k', x (v, w) = false)) ?_
      intro v x y h
      refine bex_congr' fun k _ => bex_congr' fun k' _ => and_congr_right fun _ =>
        and_congr (forall₂_congr fun w hw => by rw [h k w hw])
          (forall₂_congr fun w hw => by rw [h k' w hw]))
    (ε := n * 16 * (1 / 2) ^ (s + L)) (by positivity) (fun bl ⟨hs, hb⟩ => by
      refine (pr_exists_le_c _ _ (a := 16 * (1 / 2) ^ (s + L)) fun v _ => ?_).trans ?_
      · refine (pr_exists_le_c _ _ (a := 4 * (1 / 2) ^ (s + L)) fun k _ => ?_).trans
          (le_of_eq (by simp; ring))
        refine (pr_exists_le_c _ _ (a := (1 / 2) ^ (s + L)) fun k' _ => ?_).trans
          (le_of_eq (by simp))
        by_cases hkk : k = k'
        · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (s + L))
          exact (pr_congr fun x => by simp [hkk]).trans pr_false
        · refine (pr_mono hp hp1 (B := fun x : St n => ∀ w ∈ bl k ∪ bl k', x (v, w) = false)
            fun x hx => fun w hw => (mem_union.1 hw).elim (hx.2.1 w) (hx.2.2 w)).trans ?_
          rw [pr_noArrow_from, card_union_of_disjoint (hb.2 k k' hkk)]
          refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
          have := (hs k).1; have := (hs k').1; omega
      · have : ((Sg D r)ᶜ.card : ℝ) ≤ n := by
          exact_mod_cast (card_le_univ _).trans (by simp)
        have : (0 : ℝ) ≤ 16 * (1 / 2) ^ (s + L) := by positivity
        nlinarith)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, blk_OK x⟩, hx.2.2⟩

/-- **(h1), inside the blocks.** -/
theorem pr_B3 (s L M : ℕ) :
    pr (1 / 2) (fun x => Ev D r x ∧ SizeOK s L M (blk D r x) ∧
      ∃ v ∈ univ.biUnion (blk D r x), ∃ k ∈ (univ : Finset (Bool × Bool)), miss D r x v k) ≤
      pr (1 / 2) (Ev D r) * (16 * M * (1 / 2) ^ (s / 2)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin (Sg D r)) (Ev D r) dep_Ev
    (fun x => blk D r x) (fun x y h => blk_dep x y h)
    (fun bl => SizeOK s L M bl ∧ BlkOK D r bl)
    (fun bl x => ∃ v ∈ univ.biUnion bl, ∃ k ∈ (univ : Finset (Bool × Bool)),
      ∀ w ∈ bl k, x (v, w) = false)
    (fun bl hbl => by
      refine dep_noArrow2 bl hbl.2 (fun _ _ _ => True) (fun _ _ _ _ _ => Iff.rfl) _
        (fun v hv => by
          obtain ⟨k, -, hk⟩ := mem_biUnion.1 hv; exact hbl.2.1 k hk)
        (fun x v => ∃ k ∈ (univ : Finset (Bool × Bool)), ∀ w ∈ bl k, x (v, w) = false) ?_
      intro v x y h
      exact bex_congr' fun k _ => forall₂_congr fun w hw => by rw [h k w hw])
    (ε := 16 * M * (1 / 2) ^ (s / 2)) (by positivity) (fun bl ⟨hs, hb⟩ => by
      refine (pr_exists_le_c _ _ (a := 4 * (1 / 2) ^ (s / 2)) fun v _ => ?_).trans ?_
      · refine (pr_exists_le_c _ _ (a := (1 / 2) ^ (s / 2)) fun k _ => ?_).trans
          (le_of_eq (by simp))
        rw [pr_noArrow_from]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have := (hs k).1; omega
      · have hc : ((univ.biUnion bl).card : ℝ) ≤ 4 * M := by
          have h1 := card_biUnion_le (s := (univ : Finset (Bool × Bool))) (t := bl)
          have h2 : ∑ k ∈ (univ : Finset (Bool × Bool)), (bl k).card ≤
              ∑ _k ∈ (univ : Finset (Bool × Bool)), M := Finset.sum_le_sum fun k _ => (hs k).2
          simp only [sum_const, card_univ, smul_eq_mul] at h2
          have : (univ.biUnion bl).card ≤ 4 * M := by
            have hc4 : Fintype.card (Bool × Bool) = 4 := rfl
            rw [hc4] at h2; omega
          exact_mod_cast this
        have : (0 : ℝ) ≤ 4 * (1 / 2) ^ (s / 2) := by positivity
        nlinarith)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, blk_OK x⟩, hx.2.2⟩

/-! ## (h3): the points of `D` and `Q₁`, `Q₀` -/

open Classical in
lemma blkQ_dep (x y : St n) (h : ∀ i ∈ KA D r, x i = y i) :
    (fun a => blk D r x (false, a)) = (fun a => blk D r y (false, a)) := by
  funext a
  rw [blk_eq, blk_eq]
  refine Finset.filter_congr fun v hv => ?_
  have h1 : x (r, v) = y (r, v) := h _ (Or.inr rfl)
  have h2 : x (v, r) = y (v, r) := h _ (Or.inl r_mem_Sg)
  have h3 : bv D x v ↔ bv D y v := by
    unfold bv
    exact exists_congr fun d => and_congr_right fun hd => by
      rw [h (v, d) (Or.inl (D_sub_Sg hd))]
  simp only [Ablk, h1, h2, Bool.false_eq_true, ↓reduceIte, h3]

/-- **(h3).** -/
theorem pr_B4 (hr : r ∉ D) (s L M : ℕ) (hD : D.card = s) :
    pr (1 / 2) (fun x => Ev D r x ∧ SizeOK s L M (blk D r x) ∧
      ∃ d ∈ D, ∃ a ∈ (univ : Finset Bool), ∀ w ∈ blk D r x (false, a), x (d, w) = false) ≤
      pr (1 / 2) (Ev D r) * (2 * s * (1 / 2) ^ (s / 2)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := KA D r) (Ev D r) dep_Ev_KA
    (fun x => fun a => blk D r x (false, a)) (fun x y h => blkQ_dep x y h)
    (fun Q => (∀ a, s ≤ 2 * (Q a).card) ∧ ∀ a, Q a ⊆ (Sg D r)ᶜ)
    (fun Q x => ∃ d ∈ D, ∃ a ∈ (univ : Finset Bool), ∀ w ∈ Q a, x (d, w) = false)
    (fun Q hQ => by
      intro x y h
      refine bex_congr' fun d hd => bex_congr' fun a _ => forall₂_congr fun w hw => ?_
      rw [h (d, w) ?_]
      simp only [KA, Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
      exact ⟨mem_compl.1 (hQ.2 a hw), fun e => hr (e ▸ hd)⟩)
    (ε := 2 * s * (1 / 2) ^ (s / 2)) (by positivity) (fun Q ⟨hs, hb⟩ => by
      refine (pr_exists_le_c _ _ (a := 2 * (1 / 2) ^ (s / 2)) fun d _ => ?_).trans ?_
      · refine (pr_exists_le_c _ _ (a := (1 / 2) ^ (s / 2)) fun a _ => ?_).trans
          (le_of_eq (by simp))
        rw [pr_noArrow_from]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have := hs a; omega
      · rw [hD]; ring_nf; exact le_refl _)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  refine ⟨hx.1, ⟨fun a => ?_, fun a v hv => mem_compl.2 (mem_blk.1 hv).1⟩, hx.2.2⟩
  show s ≤ 2 * (blk D r x (false, a)).card
  have := (hx.2.1 (false, a)).1; omega

end Modal.S214
