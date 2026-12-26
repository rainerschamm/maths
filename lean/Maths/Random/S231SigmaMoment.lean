import Maths.Random.S231SigmaCond

/-!
# S231σ, part 5: the bulk conditions, given the set `K` of `K`-points

Source: the monograph, chapter 14, proof of Theorem 14.40(b) (`\stno{231}`), conditions (S5),
(S6). The analogue of the second half of `Maths/Random/S238Cond.lean` for the book's frames
`𝓗^τ_σ`.

For a configuration (`s231sg_Cf`, `Q = {o, d} ∪ D0 ∪ E0`, `rr ∈ {o, d}`), a set `Ks` of
`K`-points and the bulk `B = T \ Ks`:

* `s231sg_N2` (**N2**): every point of `D0 ∪ E0 ∪ Ks` has an arrow into both `E`-classes, and
  every point of `(Q \ {rr}) ∪ Ks` has an arrow into each of the four `K`-classes
  `K_{c,α} = {w ∈ Ks : [rr → w] = c, [w → o] = α}`;
* `s231sg_GoodF`: N2, N3 and N4 for the classes of `x` (`s231sg_N3F`, `s231sg_N4F`);
* `s231sg_cond_K`: given `A`, the rows of the points of `Ks` into `{d} ∪ D0`, and the classes
  (`ConcF`), the bulk rows hit `D0` and `E0` but `GoodF` fails with probability at most
  `g^{|B|} · 6 (|Q| + |Ks|) 2^{-smin} + ε₃` (conditioning on the coins of `A`, of the patterns
  and of those rows);
* `s231sg_pr_bulk`: summed over the sets `Ks` (`s234b_sum_cond`);
* `s231sg_shape_fail`: **the shape conditions fail with small conditional probability**: given
  `Core`, `ConcF ∧ GoodF` fails with probability at most `μ/s² + (|D0| + |E0| + h₁)/t_b² +
  256 (s₁ - s₀) · 2/w + ε`.
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.S230 Modal.S234 Modal.S238

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D0 E0 : Finset (Fin n)) (o d rr : Fin n)

/-- N2: the arrows into the `E`-classes and the `K`-classes. -/
def s231sg_N2 (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  (∀ u ∈ D0 ∪ E0 ∪ Ks, ∀ i : Bool, ∃ e ∈ E0, x (e, o) = i ∧ x (u, e) = true) ∧
  ∀ u ∈ (s231sg_Q D0 E0 o d).erase rr ∪ Ks, ∀ p : Bool × Bool,
    ∃ w ∈ Ks, (x (rr, w), x (w, o)) = p ∧ x (u, w) = true

/-- The conditions N2, N3, N4 for the classes of `x`. -/
def s231sg_GoodF (s0 : ℕ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  s231sg_N2 D0 E0 o d rr Ks x ∧
  s231sg_N3F (s231sg_Fxx D0 E0 o d rr Ks x) (s231sg_Bk D0 E0 o d Ks) s0 x ∧
  s231sg_N4F (s231sg_Fxx D0 E0 o d rr Ks x) (s231sg_Bk D0 E0 o d Ks) s0 x

/-- The coins conditioned on: those of `A`, the patterns, and the rows of `Ks` into `{d} ∪ D0`. -/
def s231sg_Kc (SA : Set (Fin n × Fin n)) (Ks : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {c | c ∈ SA ∨ (c.1 ∈ D0 ∪ E0 ∪ Ks ∧ c.2 = o) ∨ (c.1 = rr ∧ c.2 ∈ Ks) ∨
    (c.1 ∈ Ks ∧ c.2 ∈ insert d D0)}

/-- N2 for the classes of a fixed `a'`. -/
def s231sg_N2a (a' : s234_St n) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  (∀ u ∈ D0 ∪ E0 ∪ Ks, ∀ i : Bool,
    ∃ e ∈ E0.filter (fun e => a' (e, o) = i), x (u, e) = true) ∧
  ∀ u ∈ (s231sg_Q D0 E0 o d).erase rr ∪ Ks, ∀ p : Bool × Bool,
    ∃ w ∈ Ks.filter (fun w => (a' (rr, w), a' (w, o)) = p), x (u, w) = true

variable {D0 E0 o d rr}

lemma s231sg_pr_miss (S : Finset (Fin n)) (u : Fin n) {s : ℕ} (hs : s ≤ S.card) :
    pr (1 / 2) (fun x : s234_St n => ¬ ∃ e ∈ S, x (u, e) = true) ≤ (1 / 2 : ℝ) ^ s := by
  classical
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (S.image fun e => ((u, e) : Fin n × Fin n))
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  refine le_trans (le_of_eq ?_)
    (h.le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs))
  refine pr_congr fun x => ?_
  simp only [mem_image, forall_exists_index, and_imp, not_exists, not_and]
  constructor
  · rintro h c e he rfl
    simpa using h e he
  · intro h e he
    simpa using h (u, e) e he rfl

/-- A union bound over the points of `X` and a finite index. -/
lemma s231sg_pr_union {α : Type*} [Fintype α] (X : Finset (Fin n))
    (P : Fin n → α → s234_St n → Prop) {ε : ℝ} (h : ∀ u ∈ X, ∀ i, pr (1 / 2) (P u i) ≤ ε) :
    pr (1 / 2) (fun x => ∃ u ∈ X, ∃ i, P u i x) ≤ X.card * (Fintype.card α * ε) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (pr_exists_le hp hp1 _ _).trans ?_
  have hu : ∀ u ∈ X, pr (1 / 2) (fun x => ∃ i, P u i x) ≤ Fintype.card α * ε := by
    intro u hu
    refine (pr_mono hp hp1 (B := fun x => ∃ i ∈ (univ : Finset α), P u i x)
      fun x ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩).trans ((pr_exists_le hp hp1 _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => h u hu i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  refine (Finset.sum_le_sum hu).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **N2 fails with small probability**, for fixed classes of at least `smin` points. -/
theorem s231sg_pr_notN2a (a' : s234_St n) (Ks : Finset (Fin n)) {smin : ℕ}
    (hE : ∀ i, smin ≤ (E0.filter fun e => a' (e, o) = i).card)
    (hK : ∀ p, smin ≤ (Ks.filter fun w => (a' (rr, w), a' (w, o)) = p).card) :
    pr (1 / 2) (fun x : s234_St n => ¬ s231sg_N2a D0 E0 o d rr a' Ks x) ≤
      6 * (((s231sg_Q D0 E0 o d).card : ℝ) + Ks.card) * (1 / 2 : ℝ) ^ smin := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set Q := s231sg_Q D0 E0 o d with hQ
  have hsplit : ∀ x : s234_St n, ¬ s231sg_N2a D0 E0 o d rr a' Ks x →
      (∃ u ∈ D0 ∪ E0 ∪ Ks, ∃ i : Bool,
        ¬ ∃ e ∈ E0.filter (fun e => a' (e, o) = i), x (u, e) = true) ∨
      (∃ u ∈ Q.erase rr ∪ Ks, ∃ p : Bool × Bool,
        ¬ ∃ w ∈ Ks.filter (fun w => (a' (rr, w), a' (w, o)) = p), x (u, w) = true) := by
    intro x hx
    by_contra hno
    obtain ⟨h1, h2⟩ := not_or.1 hno
    exact hx ⟨fun u hu i => by_contra fun h => h1 ⟨u, hu, i, h⟩,
      fun u hu p => by_contra fun h => h2 ⟨u, hu, p, h⟩⟩
  have hU1 := s231sg_pr_union (D0 ∪ E0 ∪ Ks)
    (fun u (i : Bool) (x : s234_St n) =>
      ¬ ∃ e ∈ E0.filter (fun e => a' (e, o) = i), x (u, e) = true)
    (fun u _ i => s231sg_pr_miss _ u (hE i))
  have hU2 := s231sg_pr_union (Q.erase rr ∪ Ks)
    (fun u (p : Bool × Bool) (x : s234_St n) =>
      ¬ ∃ w ∈ Ks.filter (fun w => (a' (rr, w), a' (w, o)) = p), x (u, w) = true)
    (fun u _ p => s231sg_pr_miss _ u (hK p))
  have c1 : ((D0 ∪ E0 ∪ Ks).card : ℝ) ≤ (Q.card : ℝ) + Ks.card := by
    have hsub : D0 ∪ E0 ⊆ Q := fun u hu => by
      rw [hQ, s231sg_mem_Q]; rcases mem_union.1 hu with h | h <;> tauto
    have := (card_union_le (D0 ∪ E0) Ks).trans
      (Nat.add_le_add_right (card_le_card hsub) _)
    exact_mod_cast this
  have c2 : ((Q.erase rr ∪ Ks).card : ℝ) ≤ (Q.card : ℝ) + Ks.card := by
    have := (card_union_le (Q.erase rr) Ks).trans
      (Nat.add_le_add_right (card_le_card (erase_subset rr Q)) _)
    exact_mod_cast this
  have hB : Fintype.card Bool = 2 := rfl
  have hBB : Fintype.card (Bool × Bool) = 4 := rfl
  rw [hB] at hU1
  rw [hBB] at hU2
  have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ smin := by positivity
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans
    ((add_le_add hU1 hU2).trans ?_))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right c1 hq, mul_le_mul_of_nonneg_right c2 hq]

/-! ## The coins that are not conditioned on -/

section off

variable {SA : Set (Fin n × Fin n)} {Ks : Finset (Fin n)}

lemma s231sg_off_col (hok : s231sg_AOk D0 E0 o d SA) {u v : Fin n}
    (hv : v ∈ s231sg_Bk D0 E0 o d Ks) : (u, v) ∉ s231sg_Kc D0 E0 o d rr SA Ks := by
  obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
  obtain ⟨h1, h2, h3, -⟩ := s231sg_mem_T'.1 hT
  rintro (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
  · exact s231sg_mem_T.1 hT (mem_product.1 (mem_coe.1 (hok.sub h))).2
  · exact h1 h
  · exact hK h
  · rcases mem_insert.1 h with h | h
    · exact h2 h
    · exact h3 h

lemma s231sg_off_row (hok : s231sg_AOk D0 E0 o d SA) (hrr : rr = o ∨ rr = d) {v w : Fin n}
    (hv : v ∈ s231sg_Bk D0 E0 o d Ks) : (v, w) ∉ s231sg_Kc D0 E0 o d rr SA Ks := by
  obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
  obtain ⟨-, -, h3, h4⟩ := s231sg_mem_T'.1 hT
  rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · exact s231sg_mem_T.1 hT (mem_product.1 (mem_coe.1 (hok.sub h))).1
  · rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact h3 h
      · exact h4 h
    · exact hK h
  · have h' : v = rr := h
    exact s231sg_rr_notT hrr (h' ▸ hT)
  · exact hK h

lemma s231sg_off_E (hc : s231sg_Cf D0 E0 o d) (hok : s231sg_AOk D0 E0 o d SA)
    (hKs : Ks ⊆ s231sg_T D0 E0 o d) {u e : Fin n} (hu : u ∈ D0 ∪ E0 ∪ Ks) (he : e ∈ E0) :
    (u, e) ∉ s231sg_Kc D0 E0 o d rr SA Ks := by
  rintro (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
  · rcases mem_union.1 hu with h' | h'
    · exact hok.xe _ h ⟨h', he⟩
    · exact s231sg_mem_T.1 (hKs h') (mem_product.1 (mem_coe.1 (hok.sub h))).1
  · exact hc.hoE (h ▸ he)
  · exact (s231sg_mem_T'.1 (hKs h)).2.2.2 he
  · rcases mem_insert.1 h with h | h
    · exact hc.hdE (h ▸ he)
    · exact Finset.disjoint_left.1 hc.hDE h he

lemma s231sg_off_K (hok : s231sg_AOk D0 E0 o d SA) (hrr : rr = o ∨ rr = d)
    (hKs : Ks ⊆ s231sg_T D0 E0 o d) {u w : Fin n}
    (hu : u ∈ (s231sg_Q D0 E0 o d).erase rr ∪ Ks) (hw : w ∈ Ks) :
    (u, w) ∉ s231sg_Kc D0 E0 o d rr SA Ks := by
  have hT := hKs hw
  obtain ⟨h1, h2, h3, -⟩ := s231sg_mem_T'.1 hT
  rintro (h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
  · exact s231sg_mem_T.1 hT (mem_product.1 (mem_coe.1 (hok.sub h))).2
  · exact h1 h
  · rcases mem_union.1 hu with h' | h'
    · exact ne_of_mem_erase h' h
    · have h'' : u = rr := h
      exact s231sg_rr_notT hrr (h'' ▸ hKs h')
  · rcases mem_insert.1 h with h | h
    · exact h2 h
    · exact h3 h

end off

lemma s231sg_GdF_iff (F : s231sg_Fx n) (v : Fin n) (x : s234_St n) :
    s231sg_GdF F v x ↔ s238_Gb F.D0 F.E0 v x := by
  unfold s231sg_GdF s231sg_admB s231sg_labF s238_Gb
  simp only [decide_eq_false_iff_not, not_forall, Bool.not_eq_false, exists_prop]
  constructor
  · rintro ⟨⟨i, w, hw, -, hx⟩, ⟨j, w', hw', -, hx'⟩⟩
    exact ⟨⟨w, hw, hx⟩, ⟨w', hw', hx'⟩⟩
  · rintro ⟨⟨w, hw, hx⟩, ⟨w', hw', hx'⟩⟩
    exact ⟨⟨_, w, hw, rfl, hx⟩, ⟨_, w', hw', rfl, hx'⟩⟩

/-! ## Conditioning on the set `K` -/

/-- **Conditioning for a fixed set of `K`-points**: given `A`, the rows of `Ks` into `{d} ∪ D0`
and the classes, the bulk rows hit `D0` and `E0` but `GoodF` fails with small probability. -/
theorem s231sg_cond_K (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    (A : s234_St n → Prop) {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hok : s231sg_AOk D0 E0 o d SA) {Ks : Finset (Fin n)} (hKs : Ks ⊆ s231sg_T D0 E0 o d)
    {tb : ℝ} {h0 h1 s0 s1 smin : ℕ} (hD2 : 2 ≤ D0.card) (hE2 : 2 ≤ E0.card)
    (hsmin : 1 ≤ smin) (hsD : tb < D0.card / 2) (hsE : (smin : ℝ) ≤ E0.card / 2 - tb)
    (hsK : (smin : ℝ) ≤ h0 / 4 - tb) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) ∧
      s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ∧
      ((∀ v ∈ s231sg_Bk D0 E0 o d Ks, s238_Gb D0 E0 v x) ∧
        ¬ s231sg_GoodF D0 E0 o d rr s0 Ks x)) ≤
      pr (1 / 2) (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) *
        (s238_g D0 E0 ^ (s231sg_Bk D0 E0 o d Ks).card *
          (6 * (((s231sg_Q D0 E0 o d).card : ℝ) + Ks.card) * (1 / 2 : ℝ) ^ smin) +
          s231sg_eps3 n (s231sg_Bk D0 E0 o d Ks).card s0 s1 (s238_g D0 E0)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set Kc := s231sg_Kc D0 E0 o d rr SA Ks with hKc
  set Q := s231sg_Q D0 E0 o d with hQ
  set B := s231sg_Bk D0 E0 o d Ks with hB
  have hg1 := s238_g_ge hD2 hE2
  have hg0 : 0 ≤ s238_g D0 E0 := s238_g_nonneg
  have hH : Dep (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) Kc := by
    refine (hA.and (DependsOn.forall_finset Ks _ (fun v => s238_KpBlk D0 d v)
      fun v _ => s238_dep_Kp v)).mono ?_
    rintro c' (hc' | hc')
    · exact Or.inl hc'
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨v, hv, hcv, hcD⟩ := hc'
      exact Or.inr (Or.inr (Or.inr ⟨hcv ▸ hv, hcD⟩))
  have hpat : ∀ x x' : s234_St n, (∀ c ∈ Kc, x c = x' c) →
      s231sg_PatEq D0 E0 o rr Ks x x' := fun x x' h =>
    ⟨fun u hu => h _ (Or.inr (Or.inl ⟨hu, rfl⟩)),
      fun w hw => h _ (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))⟩
  have hG : Dep (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks) Kc := fun x x' h =>
    s231sg_ConcF_congr (hpat x x' h) _ _ _ _ _
  have hε0 : 0 ≤ s238_g D0 E0 ^ B.card *
      (6 * ((Q.card : ℝ) + Ks.card) * (1 / 2 : ℝ) ^ smin) +
      s231sg_eps3 n B.card s0 s1 (s238_g D0 E0) :=
    add_nonneg (by positivity) (s231sg_eps3_nonneg hg1 _ _ _ _)
  refine Modal.S212.cond_restrict Kc _ _ _ hH hG hε0 fun a' ha' => ?_
  obtain ⟨⟨hBD, hBE, hBK⟩, hGap, hK0, -⟩ := ha'
  set F := s231sg_Fxx D0 E0 o d rr Ks a' with hF
  have hoff : ∀ x : s234_St n, ∀ c', c' ∉ Kc → Modal.S212.merge Kc a' x c' = x c' :=
    fun x c' hc' => Modal.S212.merge_off hc'
  have hPm : ∀ x : s234_St n, s231sg_PatEq D0 E0 o rr Ks (Modal.S212.merge Kc a' x) a' :=
    fun x => hpat _ _ fun c' hc' => Modal.S212.merge_on hc'
  have hBT : ∀ {v}, v ∈ B → v ∈ s231sg_T D0 E0 o d := fun h => (s231sg_mem_Bk.1 h).1
  -- the label of a bulk point
  have hlab : ∀ x : s234_St n, ∀ v ∈ B,
      s231sg_labF (s231sg_Fxx D0 E0 o d rr Ks (Modal.S212.merge Kc a' x))
        (Modal.S212.merge Kc a' x) v = s231sg_labF F x v := by
    intro x v hv
    rw [s231sg_labF_congrF (d := d) (hPm x)]
    refine s231sg_labF_congr fun c' hc' => hoff x c' ?_
    obtain ⟨c1, c2⟩ := c'
    rcases hc' with ⟨h1, -⟩ | h1
    · change c1 = v at h1
      subst h1; exact s231sg_off_row hok hrr hv
    · rw [h1]; exact s231sg_off_col hok hv
  have hsF : ∀ x : s234_St n, ∀ t,
      s231sg_sF (s231sg_Fxx D0 E0 o d rr Ks (Modal.S212.merge Kc a' x)) t = s231sg_sF F t :=
    fun x t => s231sg_sF_congr (hPm x) t
  have hN2 : ∀ x : s234_St n, (s231sg_N2 D0 E0 o d rr Ks (Modal.S212.merge Kc a' x) ↔
      s231sg_N2a D0 E0 o d rr a' Ks x) := by
    intro x
    unfold s231sg_N2 s231sg_N2a
    refine and_congr (forall₂_congr fun u hu => forall_congr' fun i => ?_)
      (forall₂_congr fun u hu => forall_congr' fun p => ?_)
    · constructor
      · rintro ⟨e, he, h1, h2⟩
        refine ⟨e, mem_filter.2 ⟨he, ?_⟩, ?_⟩
        · rw [← h1, Modal.S212.merge_on (Or.inr (Or.inl ⟨by simp [he], rfl⟩))]
        · rw [← h2, hoff x _ (s231sg_off_E hc hok hKs hu he)]
      · rintro ⟨e, he, h2⟩
        obtain ⟨he, h1⟩ := mem_filter.1 he
        refine ⟨e, he, ?_, ?_⟩
        · rw [Modal.S212.merge_on (Or.inr (Or.inl ⟨by simp [he], rfl⟩)), h1]
        · rw [hoff x _ (s231sg_off_E hc hok hKs hu he), h2]
    · have e1 : ∀ w ∈ Ks, (Modal.S212.merge Kc a' x (rr, w),
          Modal.S212.merge Kc a' x (w, o)) = (a' (rr, w), a' (w, o)) := fun w hw => by
        rw [(hPm x).2 w hw, (hPm x).1 w (by simp [hw])]
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        refine ⟨w, mem_filter.2 ⟨hw, by rw [← e1 w hw, h1]⟩, ?_⟩
        rw [← h2, hoff x _ (s231sg_off_K hok hrr hKs hu hw)]
      · rintro ⟨w, hw, h2⟩
        obtain ⟨hw, h1⟩ := mem_filter.1 hw
        refine ⟨w, hw, by rw [e1 w hw, h1], ?_⟩
        rw [hoff x _ (s231sg_off_K hok hrr hKs hu hw), h2]
  have hN3 : ∀ x : s234_St n,
      (s231sg_N3F (s231sg_Fxx D0 E0 o d rr Ks (Modal.S212.merge Kc a' x)) B s0
        (Modal.S212.merge Kc a' x) ↔ s231sg_N3F F B s0 x) := by
    intro x
    unfold s231sg_N3F
    exact forall₂_congr fun v hv => by rw [hsF, hlab x v hv]
  have hN4 : ∀ x : s234_St n,
      (s231sg_N4F (s231sg_Fxx D0 E0 o d rr Ks (Modal.S212.merge Kc a' x)) B s0
        (Modal.S212.merge Kc a' x) ↔ s231sg_N4F F B s0 x) := by
    intro x
    unfold s231sg_N4F
    refine forall_congr' fun L => forall_congr' fun _ => ?_
    rw [hsF]
    refine forall_congr' fun _ => forall_congr' fun u => forall_congr' fun _ =>
      exists_congr fun v => and_congr_right fun hv => ?_
    rw [hlab x v hv, hoff x _ (s231sg_off_col hok hv)]
  have hGb : ∀ x : s234_St n, ∀ v ∈ B,
      (s238_Gb D0 E0 v (Modal.S212.merge Kc a' x) ↔ s238_Gb D0 E0 v x) := by
    intro x v hv
    unfold s238_Gb
    refine and_congr (exists_congr fun w => and_congr Iff.rfl ?_)
      (exists_congr fun w => and_congr Iff.rfl ?_)
    · rw [hoff x _ (s231sg_off_row hok hrr hv)]
    · rw [hoff x _ (s231sg_off_row hok hrr hv)]
  have hcongr : ∀ x : s234_St n,
      ((∀ v ∈ B, s238_Gb D0 E0 v (Modal.S212.merge Kc a' x)) ∧
        ¬ s231sg_GoodF D0 E0 o d rr s0 Ks (Modal.S212.merge Kc a' x)) ↔
      ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧
        ¬ (s231sg_N2a D0 E0 o d rr a' Ks x ∧ s231sg_N3F F B s0 x ∧ s231sg_N4F F B s0 x)) := by
    intro x
    unfold s231sg_GoodF
    rw [hN2, hN3, hN4]
    exact and_congr (forall₂_congr fun v hv => hGb x v hv) Iff.rfl
  rw [pr_congr hcongr]
  -- the classes
  have hcls : ∀ (P : Finset (Fin n)) (f : Fin n → Bool) (c0 : ℝ) (i : Bool),
      |((P.filter fun u => f u = i).card : ℝ) - c0| < tb →
        c0 - tb < (P.filter fun u => f u = i).card :=
    fun P f c0 i h => by have := (abs_lt.1 h).1; linarith
  have hEc : ∀ i, smin ≤ (E0.filter fun e => a' (e, o) = i).card := fun i => by
    have := hcls E0 (fun e => a' (e, o)) _ i (hBE i)
    have h' : (smin : ℝ) < (E0.filter fun e => a' (e, o) = i).card := by linarith
    exact_mod_cast h'.le
  have hKc' : ∀ p, smin ≤ (Ks.filter fun w => (a' (rr, w), a' (w, o)) = p).card := fun p => by
    have h1 := (abs_lt.1 (hBK p)).1
    have h2 : (h0 : ℝ) ≤ Ks.card := by exact_mod_cast hK0
    have h' : (smin : ℝ) < (Ks.filter fun w => (a' (rr, w), a' (w, o)) = p).card := by
      unfold s231sg_cntK at h1; linarith
    exact_mod_cast h'.le
  have hDc : ∀ i, ∃ w ∈ D0, a' (w, o) = i := fun i => by
    have := hcls D0 (fun e => a' (e, o)) _ i (hBD i)
    have h' : 0 < (D0.filter fun e => a' (e, o) = i).card := by
      have : (0 : ℝ) < (D0.filter fun e => a' (e, o) = i).card := by linarith
      exact_mod_cast this
    obtain ⟨w, hw⟩ := card_pos.1 h'
    exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
  have hEne : ∀ i, ∃ w ∈ E0, a' (w, o) = i := fun i => by
    obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le hsmin (hEc i))
    exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
  have hKne : ∀ p, ∃ w ∈ Ks, (a' (rr, w), a' (w, o)) = p := fun p => by
    obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le hsmin (hKc' p))
    exact ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
  have hKG : s231sg_KGF F s0 s1 := ⟨⟨hDc, hEne, hKne⟩, hGap⟩
  have hKD : ∀ w ∈ Ks, w ∉ D0 := fun w hw => (s231sg_mem_T'.1 (hKs hw)).2.2.1
  have hKE : ∀ w ∈ Ks, w ∉ E0 := fun w hw => (s231sg_mem_T'.1 (hKs hw)).2.2.2
  have hoK : o ∉ Ks := fun h => (s231sg_mem_T'.1 (hKs h)).1 rfl
  have hdK : d ∉ Ks := fun h => (s231sg_mem_T'.1 (hKs h)).2.1 rfl
  have hOk : s231sg_Ok F B :=
    { od := hc.hod
      oP := by
        show o ∉ D0 ∪ E0 ∪ Ks
        simp [hc.hoD, hc.hoE, hoK]
      dP := by
        show d ∉ D0 ∪ E0 ∪ Ks
        simp [hc.hdD, hc.hdE, hdK]
      DE := hc.hDE
      DK := Finset.disjoint_left.2 fun {w} hw hw' => hKD w hw' hw
      EK := Finset.disjoint_left.2 fun {w} hw hw' => hKE w hw' hw
      BP := by
        rw [Finset.disjoint_left]
        intro v hv hvP
        obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
        obtain ⟨h1, h2, h3, h4⟩ := s231sg_mem_T'.1 hT
        rcases s231sg_mem_PF.1 hvP with h | h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
        · exact hK h
      Br := fun h => s231sg_rr_notT hrr (hBT h) }
  have hgv : ∀ v ∈ B, pr (1 / 2) (s231sg_GdF F v) = s238_g D0 E0 := fun v _ => by
    rw [pr_congr (s231sg_GdF_iff F v)]
    exact s238_pr_Gb hc.hDE v
  -- split
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧
      ¬ (s231sg_N2a D0 E0 o d rr a' Ks x ∧ s231sg_N3F F B s0 x ∧ s231sg_N4F F B s0 x)) →
      ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧ ¬ s231sg_N2a D0 E0 o d rr a' Ks x) ∨
      ((∀ v ∈ B, s231sg_GdF F v x) ∧ ¬ (s231sg_N3F F B s0 x ∧ s231sg_N4F F B s0 x)) := by
    rintro x ⟨hGx, hno⟩
    by_cases h2 : s231sg_N2a D0 E0 o d rr a' Ks x
    · exact Or.inr ⟨fun v hv => (s231sg_GdF_iff F v x).2 (hGx v hv), fun h => hno ⟨h2, h⟩⟩
    · exact Or.inl ⟨hGx, h2⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_
    (s231sg_pr_fail3 hOk hgv hg1 hKG)))
  -- the rows of the bulk are independent of the rows of `Q ∪ Ks`
  have hdepG : ∀ v ∈ B, Dep (s238_Gb D0 E0 v)
      {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0} := fun v _ => s238_dep_Gb v
  have hdepN : Dep (fun x : s234_St n => ¬ s231sg_N2a D0 E0 o d rr a' Ks x)
      {c' : Fin n × Fin n | c'.1 ∈ Q ∪ Ks} := by
    intro x x' hx
    unfold s231sg_N2a
    refine not_congr (and_congr (forall₂_congr fun u hu => forall_congr' fun i =>
      exists_congr fun e => and_congr_right fun _ => ?_)
      (forall₂_congr fun u hu => forall_congr' fun i =>
      exists_congr fun e => and_congr_right fun _ => ?_))
    · have huQ : u ∈ Q ∪ Ks := by
        rcases mem_union.1 hu with h | h
        · refine mem_union_left _ ?_
          rw [hQ, s231sg_mem_Q]; rcases mem_union.1 h with h | h <;> tauto
        · exact mem_union_right _ h
      rw [hx (u, e) huQ]
    · have huQ : u ∈ Q ∪ Ks := by
        rcases mem_union.1 hu with h | h
        · exact mem_union_left _ (mem_of_mem_erase h)
        · exact mem_union_right _ h
      rw [hx (u, e) huQ]
  rw [pr_and (DependsOn.forall_finset B _
    (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG) hdepN,
    pr_forall_finset _ _ (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG,
    Finset.prod_congr rfl fun v _ => s238_pr_Gb hc.hDE v, Finset.prod_const]
  · exact mul_le_mul_of_nonneg_left (s231sg_pr_notN2a a' Ks hEc hKc') (pow_nonneg hg0 _)
  · intro v _ v' _ hvv'
    rw [Set.disjoint_left]
    rintro c' ⟨h1, -⟩ ⟨h2, -⟩
    exact hvv' (h1.symm.trans h2)
  · rw [Set.disjoint_left]
    intro c' hc1 hc2
    simp only [Set.mem_iUnion] at hc1
    obtain ⟨v, hv, hcv, -⟩ := hc1
    have hc2' : c'.1 ∈ Q ∪ Ks := hc2
    rw [hcv] at hc2'
    obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
    rcases mem_union.1 hc2' with h | h
    · exact s231sg_mem_T.1 hT h
    · exact hK h

/-! ## Summing over the sets of `K`-points -/

/-- **The set `K` and the rows**: a product description of `KS x = Ks ∧ rows`. -/
lemma s231sg_ks_iff {Ks : Finset (Fin n)} {x : s234_St n} :
    (s231sg_KS D0 E0 o d x = Ks ∧ ∀ v ∈ s231sg_T D0 E0 o d, s238_RowOK D0 E0 d v x) ↔
    (Ks ⊆ s231sg_T D0 E0 o d ∧ (∀ v ∈ Ks, s238_Kp D0 d v x) ∧
      ∀ v ∈ s231sg_Bk D0 E0 o d Ks, s238_Gb D0 E0 v x) := by
  constructor
  · rintro ⟨rfl, hrow⟩
    refine ⟨s231sg_KS_sub, fun v hv => (s231sg_mem_KS.1 hv).2, fun v hv => ?_⟩
    obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
    rcases hrow v hT with h | h
    · exact absurd (s231sg_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  · rintro ⟨hsub, hK, hG⟩
    refine ⟨?_, fun v hv => ?_⟩
    · ext v
      rw [s231sg_mem_KS]
      constructor
      · rintro ⟨hT, hKp⟩
        by_contra hv
        obtain ⟨⟨w, hw, hx⟩, -⟩ := hG v (s231sg_mem_Bk.2 ⟨hT, hv⟩)
        rw [hKp.2 w hw] at hx
        exact Bool.false_ne_true hx
      · exact fun hv => ⟨hsub hv, hK v hv⟩
    · by_cases hvK : v ∈ Ks
      · exact Or.inl (hK v hvK)
      · exact Or.inr (hG v (s231sg_mem_Bk.2 ⟨hv, hvK⟩))

/-- **The bulk conditions fail with small conditional probability**, summed over the sets of
`K`-points. -/
theorem s231sg_pr_bulk (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    (A : s234_St n → Prop) {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hok : s231sg_AOk D0 E0 o d SA) {tb : ℝ} {h0 h1 s0 s1 smin : ℕ} (hD2 : 2 ≤ D0.card)
    (hE2 : 2 ≤ E0.card) (hsmin : 1 ≤ smin) (hsD : tb < D0.card / 2)
    (hsE : (smin : ℝ) ≤ E0.card / 2 - tb) (hsK : (smin : ℝ) ≤ h0 / 4 - tb) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = (s231sg_T D0 E0 o d).card → h0 ≤ kk → kk ≤ h1 →
      s238_g D0 E0 ^ bb * (6 * (((s231sg_Q D0 E0 o d).card : ℝ) + kk) * (1 / 2 : ℝ) ^ smin) +
        s231sg_eps3 n bb s0 s1 (s238_g D0 E0) ≤ s238_g D0 E0 ^ bb * ε) :
    pr (1 / 2) (fun x => s231sg_Core D0 E0 o d A x ∧
      (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x ∧
        ¬ s231sg_GoodF D0 E0 o d rr s0 (s231sg_KS D0 E0 o d x) x)) ≤
      pr (1 / 2) (s231sg_Core D0 E0 o d A) * ε := by
  classical
  have hg0 : 0 ≤ s238_g D0 E0 := s238_g_nonneg
  refine s234b_sum_cond (s231sg_KS D0 E0 o d) (s231sg_Core D0 E0 o d A)
    (fun Ks x => s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ∧
      ¬ s231sg_GoodF D0 E0 o d rr s0 Ks x) fun Ks => ?_
  by_cases hgood : Ks ⊆ s231sg_T D0 E0 o d ∧ h0 ≤ Ks.card ∧ Ks.card ≤ h1
  · obtain ⟨hKs, hK0, hK1⟩ := hgood
    set B := s231sg_Bk D0 E0 o d Ks with hB
    have e1 : ∀ x : s234_St n,
        (s231sg_KS D0 E0 o d x = Ks ∧ s231sg_Core D0 E0 o d A x) ↔
        ((A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) ∧ ∀ v ∈ B, s238_Gb D0 E0 v x) := by
      intro x
      have := s231sg_ks_iff (D0 := D0) (E0 := E0) (o := o) (d := d) (x := x) (Ks := Ks)
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨-, h4, h5⟩ := this.1 ⟨h1, h3⟩
        exact ⟨⟨h2, h4⟩, h5⟩
      · rintro ⟨⟨h2, h4⟩, h5⟩
        obtain ⟨h1, h3⟩ := this.2 ⟨hKs, h4, h5⟩
        exact ⟨h1, h2, h3⟩
    have e2 : ∀ x : s234_St n, (s231sg_KS D0 E0 o d x = Ks ∧ (s231sg_Core D0 E0 o d A x ∧
        (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ∧
          ¬ s231sg_GoodF D0 E0 o d rr s0 Ks x))) ↔
        ((A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) ∧ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ∧
          ((∀ v ∈ B, s238_Gb D0 E0 v x) ∧ ¬ s231sg_GoodF D0 E0 o d rr s0 Ks x)) := by
      intro x
      have := e1 x
      tauto
    rw [pr_congr e1, pr_congr e2]
    have hH : Dep (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x)
        (SA ∪ ⋃ v ∈ Ks, s238_KpBlk D0 d v) :=
      hA.and (DependsOn.forall_finset Ks _ (fun v => s238_KpBlk D0 d v)
        fun v _ => s238_dep_Kp v)
    have hdepG : ∀ v ∈ B, Dep (s238_Gb D0 E0 v)
        {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0} := fun v _ => s238_dep_Gb v
    have hden : pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) ∧
        ∀ v ∈ B, s238_Gb D0 E0 v x) =
        pr (1 / 2) (fun x => A x ∧ ∀ v ∈ Ks, s238_Kp D0 d v x) * s238_g D0 E0 ^ B.card := by
      rw [pr_and hH (DependsOn.forall_finset B _
        (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG),
        pr_forall_finset _ _ (fun v => {c' : Fin n × Fin n | c'.1 = v ∧ c'.2 ∈ D0 ∪ E0}) hdepG,
        Finset.prod_congr rfl fun v _ => s238_pr_Gb hc.hDE v, Finset.prod_const]
      · intro v _ v' _ hvv'
        rw [Set.disjoint_left]
        rintro c' ⟨h1, -⟩ ⟨h2, -⟩
        exact hvv' (h1.symm.trans h2)
      · rw [Set.disjoint_left]
        intro c' hc1 hc2
        simp only [Set.mem_iUnion] at hc2
        obtain ⟨v, hv, hcv, -⟩ := hc2
        obtain ⟨hT, hK⟩ := s231sg_mem_Bk.1 hv
        rcases hc1 with h | h
        · exact s231sg_mem_T.1 hT (hcv ▸ (mem_product.1 (mem_coe.1 (hok.sub h))).1)
        · simp only [Set.mem_iUnion] at h
          obtain ⟨v', hv', hcv', -⟩ := h
          exact hK (by rw [← hcv, hcv']; exact hv')
    rw [hden]
    refine (s231sg_cond_K hc hrr A hA hok hKs (h1 := h1) (s1 := s1) hD2 hE2 hsmin hsD hsE
      hsK).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ s238_g D0 E0 ^ B.card * ε)
      (pr_nonneg (by norm_num) (by norm_num) _)) (le_of_eq (by ring))
    have hcard : B.card + Ks.card = (s231sg_T D0 E0 o d).card := by
      rw [hB]; unfold s231sg_Bk
      exact card_sdiff_add_card_eq_card hKs
    exact hε B.card Ks.card hcard hK0 hK1
  · have hz : pr (1 / 2) (fun x => s231sg_KS D0 E0 o d x = Ks ∧ (s231sg_Core D0 E0 o d A x ∧
        (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 Ks x ∧
          ¬ s231sg_GoodF D0 E0 o d rr s0 Ks x))) = 0 := by
      rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
      refine pr_congr fun x => iff_of_false ?_ id
      rintro ⟨h1', -, h2, -⟩
      exact hgood ⟨h1' ▸ s231sg_KS_sub, h2.2.2⟩
    rw [hz]
    exact mul_nonneg (pr_nonneg (by norm_num) (by norm_num) _) hε0

/-- **The shape conditions fail with small conditional probability**: given `Core`, the classes
or N2, N3, N4 fail with probability at most `μ/s² + (|D0| + |E0| + h₁)/t_b² +
256 (s₁ - s₀) · 2/w + ε`. -/
theorem s231sg_shape_fail (hc : s231sg_Cf D0 E0 o d) (hrr : rr = o ∨ rr = d)
    (A : s234_St n → Prop) {SA : Set (Fin n × Fin n)} (hA : Dep A SA)
    (hok : s231sg_AOk D0 E0 o d SA) {w h0 h1 s0 s1 smin : ℕ} {s ε tb : ℝ} (htb : 0 < tb)
    (hw : 0 < w) (hD : 16 * w ^ 2 ≤ D0.card) (hE : 16 * w ^ 2 ≤ E0.card)
    (hK : 16 * w ^ 2 ≤ h0) (hs1 : s1 ≤ h0) (hsmin : 1 ≤ smin) (hsD : tb < D0.card / 2)
    (hsE : (smin : ℝ) ≤ E0.card / 2 - tb) (hsK : (smin : ℝ) ≤ h0 / 4 - tb) (hs : 0 < s)
    (hμ0 : (h0 : ℝ) + s ≤
      (s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0))
    (hμ1 : (s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0) + s ≤ h1)
    (hε0 : 0 ≤ ε)
    (hε : ∀ bb kk : ℕ, bb + kk = (s231sg_T D0 E0 o d).card → h0 ≤ kk → kk ≤ h1 →
      s238_g D0 E0 ^ bb * (6 * (((s231sg_Q D0 E0 o d).card : ℝ) + kk) * (1 / 2 : ℝ) ^ smin) +
        s231sg_eps3 n bb s0 s1 (s238_g D0 E0) ≤ s238_g D0 E0 ^ bb * ε) :
    pr (1 / 2) (fun x => s231sg_Core D0 E0 o d A x ∧
      ¬ (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x ∧
        s231sg_GoodF D0 E0 o d rr s0 (s231sg_KS D0 E0 o d x) x)) ≤
      pr (1 / 2) (s231sg_Core D0 E0 o d A) *
        ((s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0) / s ^ 2 +
          ((((D0.card : ℝ) + E0.card + h1) / tb ^ 2 +
            256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w)) + ε)) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ hw
  have hD2 : 2 ≤ D0.card := by omega
  have hE2 : 2 ≤ E0.card := by omega
  have hT1 := s231sg_pr_notK hc A hA hok.sub hs
  have hT2 := s231sg_pr_key hc hrr A hA hok htb hw hD hE hK hs1 (h1 := h1) (s0 := s0)
  have hT3 := s231sg_pr_bulk hc hrr A hA hok hD2 hE2 hsmin hsD hsE hsK hε0 hε
  have hsplit : ∀ x : s234_St n, (s231sg_Core D0 E0 o d A x ∧
      ¬ (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x ∧
        s231sg_GoodF D0 E0 o d rr s0 (s231sg_KS D0 E0 o d x) x)) →
      ((s231sg_Core D0 E0 o d A x ∧
        s ≤ |((s231sg_KS D0 E0 o d x).card : ℝ) -
          (s231sg_T D0 E0 o d).card * (s238_kap D0 / s238_rho D0 E0)|) ∨
      (s231sg_Core D0 E0 o d A x ∧
        (h0 ≤ (s231sg_KS D0 E0 o d x).card ∧ (s231sg_KS D0 E0 o d x).card ≤ h1) ∧
        ¬ s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x)) ∨
      (s231sg_Core D0 E0 o d A x ∧
        (s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x ∧
          ¬ s231sg_GoodF D0 E0 o d rr s0 (s231sg_KS D0 E0 o d x) x)) := by
    rintro x ⟨hC, hno⟩
    by_cases hsz : h0 ≤ (s231sg_KS D0 E0 o d x).card ∧ (s231sg_KS D0 E0 o d x).card ≤ h1
    · by_cases hCo : s231sg_ConcF D0 E0 o d rr tb h0 h1 s0 s1 (s231sg_KS D0 E0 o d x) x
      · exact Or.inr ⟨hC, hCo, fun hG => hno ⟨hCo, hG⟩⟩
      · exact Or.inl (Or.inr ⟨hC, hsz, hCo⟩)
    · refine Or.inl (Or.inl ⟨hC, ?_⟩)
      generalize (s231sg_KS D0 E0 o d x).card = kk at hsz
      generalize ((s231sg_T D0 E0 o d).card : ℝ) * (s238_kap D0 / s238_rho D0 E0) = μ
        at hμ0 hμ1
      by_cases h : h0 ≤ kk
      · have h' : h1 + 1 ≤ kk := by
          by_contra hlt
          exact hsz ⟨h, by omega⟩
        have h'' : (h1 : ℝ) + 1 ≤ kk := by exact_mod_cast h'
        rw [le_abs]; left; linarith
      · have h' : kk + 1 ≤ h0 := by omega
        have h'' : (kk : ℝ) + 1 ≤ h0 := by exact_mod_cast h'
        rw [le_abs]; right; linarith
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans
    ((add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add hT1 hT2)) hT3).trans (le_of_eq ?_)))
  ring

end Modal.S231
