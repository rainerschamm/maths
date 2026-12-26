import Maths.Statements.S230SigmaFrame
import Maths.Statements.S055

/-!
# S230σ, part 2: the conditions (N5), (N6) and (Bal) fail with small probability

Source: the monograph, chapter 14, proof of Theorem 14.37(b) (`\stno{230}`), conditions (S4),
(S5). This file strengthens `Maths/Random/S230Cond.lean` and `S230Shape.lean` (which bound the
failure of N3, N4 only) by the conditions of `Maths/Statements/S230SigmaFrame.lean` that decide
*which* labels occur:

* `s230sg_pr_fail3`: for a good key, `P(all Gd ∧ ¬ (N3 ∧ N5 ∧ N6))` has the same bound as
  `s230_pr_fail3` (a label with `s(M) ≥ s₁` that occurs is charged to the first moment, and an
  admissible label with `s(M) ≤ s₀` that does not occur to the product over `T` with `u = y`);
* `s230sg_cond`: the conditioning on the arrows inside `U`, as `s230_cond`;
* `s230sg_pr_notBal`: `P(¬ Bal_sb) ≤ (|D| + |E₀|)/sb²` (Chebyshev, `s055_cheb`, for each of the
  eight class sizes, a count of pairwise independent events of probability `1/4`);
* `s230sg_shape_fail`: `P((A ∧ all Gd) ∧ ¬ (Shape ∧ KG ∧ Bal ∧ N5 ∧ N6))` is at most
  `P(A) g^{|T|} (ε_key + ε_Bal + ε_N2) + P(A) ε₃`, as `s230_shape_fail` with the term `ε_Bal`
  added.
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} {D E0 : Finset (Fin n)} {r y : Fin n}

/-- **Given a good key**, N3, N5 or N6 fails with small probability. -/
theorem s230sg_pr_fail3 (hc : s230_Cf D E0 r y) {π : Fin n → s230_P} {s0 s1 : ℕ}
    (hKG : s230_KG D E0 s0 s1 π) :
    pr (1 / 2) (fun x : s230_St n => (∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ (s230_N3P D E0 r y π x ∧ s230sg_N5P D E0 r y s0 π x ∧ s230sg_N6P D E0 r y s0 π x)) ≤
      2048 * ((s230_T D E0 r y).card * ((1 / 2 : ℝ) ^ s1 *
          s230_g D E0 ^ ((s230_T D E0 r y).card - 1)) +
        n * (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ (s230_T D E0 r y).card) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hD, hE, hW⟩ := hKG
  set T := s230_T D E0 r y with hT
  have hsplit : ∀ x : s230_St n, ((∀ v ∈ T, s230_Gd D E0 v x) ∧
      ¬ (s230_N3P D E0 r y π x ∧ s230sg_N5P D E0 r y s0 π x ∧ s230sg_N6P D E0 r y s0 π x)) →
      ∃ l ∈ (univ : Finset s230_Lab),
        ((s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s230_Gd D E0 v x) ∧ ∃ v ∈ T, s230_labP D E0 r y π x v = l)) ∨
        ((s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s230_N3P D E0 r y π x
    · by_cases h5 : s230sg_N5P D E0 r y s0 π x
      · have h6 : ¬ s230sg_N6P D E0 r y s0 π x := fun h6 => hno ⟨h3, h5, h6⟩
        unfold s230sg_N6P at h6
        push Not at h6
        obtain ⟨l, hadm, hs, hnone⟩ := h6
        refine ⟨l, mem_univ _, Or.inr ⟨⟨hadm, hs⟩,
          y, mem_erase.2 ⟨hc.hry.symm, mem_univ _⟩, fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
        exact hnone v hv h.1
      · unfold s230sg_N5P at h5
        push Not at h5
        obtain ⟨v, hv, hs⟩ := h5
        have hadm := s230_lab_adm (r := r) (y := y) π (hG v hv)
        rcases hW _ _ hadm.1 hadm.2 with hs' | hs'
        · omega
        · exact ⟨_, mem_univ _, Or.inl ⟨⟨hadm, hs'⟩, hG, v, hv, rfl⟩⟩
    · unfold s230_N3P at h3
      push Not at h3
      obtain ⟨u, hu, v, hv, hmiss⟩ := h3
      have hadm := s230_lab_adm (r := r) (y := y) π (hG v hv)
      rcases hW _ _ hadm.1 hadm.2 with hs | hs
      · refine ⟨_, mem_univ _, Or.inr ⟨⟨hadm, hs⟩, u, mem_erase.2 ⟨hu, mem_univ _⟩,
          fun v' hv' => ⟨hG v' hv', fun h => ?_⟩⟩⟩
        exact absurd h.2 (by simpa using hmiss v' hv' h.1)
      · exact ⟨_, mem_univ _, Or.inl ⟨⟨hadm, hs⟩, hG, v, hv, rfl⟩⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hg0 := s230_g_nonneg (D := D) (E0 := E0)
  have hone : ∀ l ∈ (univ : Finset s230_Lab), pr (1 / 2) (fun x : s230_St n =>
        ((s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s230_Gd D E0 v x) ∧ ∃ v ∈ T, s230_labP D E0 r y π x v = l)) ∨
        ((s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true))) ≤
      T.card * ((1 / 2 : ℝ) ^ s1 * s230_g D E0 ^ (T.card - 1)) +
        n * (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ T.card := by
    intro l _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s230_pr_small hc π l).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond.2
      · rw [pr_congr (fun x : s230_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u hu =>
          s230_pr_large hc π hD hE l hcond.1 hcond.2 (ne_of_mem_erase hu)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hpow : 0 ≤ (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ T.card := by
          rcases T.eq_empty_or_nonempty with hT0 | ⟨v, hv⟩
          · rw [hT0]; simp
          · refine pow_nonneg ?_ _
            have h1 := s230_pr_lab_ge hc π hD hE hv l hcond.1
            have h2 : pr (1 / 2) (fun x : s230_St n =>
                s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ≤ s230_g D E0 := by
              rw [← s230_pr_Gd hc v]
              exact pr_mono hp hp1 fun x hx => hx.1
            have h3 : (1 / 2 : ℝ) ^ (s0 + 12) ≤
                (1 / 2 : ℝ) ^ (s230_sP D E0 π l.2.2.1 l.2.2.2 + 11) :=
              pow_le_pow_of_le_one hp hp1 (by omega)
            linarith
        refine mul_le_mul_of_nonneg_right ?_ hpow
        have : ((univ : Finset (Fin n)).erase r).card ≤ n :=
          (card_erase_le).trans (by simp)
        exact_mod_cast this
      · rw [pr_congr (fun x : s230_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        rcases T.eq_empty_or_nonempty with hT0 | ⟨v, hv⟩
        · rw [hT0]; simp
        · -- the bound is non-negative: it is at least a probability
          have h2 := s230_g_nonneg (D := D) (E0 := E0)
          by_cases hneg : 0 ≤ s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)
          · positivity
          · refine (hneg ?_).elim
            have h1 : (1 / 2 : ℝ) ^ (s0 + 12) ≤ (1 / 2 : ℝ) ^ (0 + 11) :=
              pow_le_pow_of_le_one hp hp1 (by omega)
            have h3 := s230_pr_lab_ge hc π hD hE hv s230_ctr
              ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩
            have h4 : pr (1 / 2) (fun x : s230_St n =>
                s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = s230_ctr) ≤ s230_g D E0 := by
              rw [← s230_pr_Gd hc v]
              exact pr_mono hp hp1 fun x hx => hx.1
            have h5 : s230_sP D E0 π s230_ctr.2.2.1 s230_ctr.2.2.2 = 0 := by
              simp [s230_sP, s230_ctr]
            rw [h5] at h3
            linarith
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (univ : Finset s230_Lab).card = 2048 := by
    simp [Finset.card_univ]
  rw [this]; push_cast; ring

/-- **Conditioning on the arrows inside `U`**, for N3, N5 and N6. -/
theorem s230sg_cond (hc : s230_Cf D E0 r y) (hD : 1 ≤ D.card) (hE : 1 ≤ E0.card)
    (A : s230_St n → Prop) (hA : Dep A ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y)) (s0 s1 : ℕ) :
    pr (1 / 2) (fun x => A x ∧ s230_KG D E0 s0 s1 (s230_pat r y x) ∧
      ((∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
        ¬ (s230_N3P D E0 r y (s230_pat r y x) x ∧ s230sg_N5P D E0 r y s0 (s230_pat r y x) x ∧
          s230sg_N6P D E0 r y s0 (s230_pat r y x) x))) ≤
      pr (1 / 2) A * s230_eps3 D E0 r y s0 s1 := by
  classical
  set K : Set (Fin n × Fin n) := ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) with hK
  have hmemK : ∀ u w, u ∈ s230_U D E0 r y → w ∈ s230_U D E0 r y → (u, w) ∈ K :=
    fun u w hu hw => mem_coe.2 (mem_product.2 ⟨hu, hw⟩)
  have hDU : ∀ d ∈ D ∪ E0, d ∈ s230_U D E0 r y := fun d hd => by
    rcases mem_union.1 hd with h | h
    · exact s230_mem_U.2 (Or.inl h)
    · exact s230_mem_U.2 (Or.inr (Or.inl h))
  have hrU : r ∈ s230_U D E0 r y := s230_mem_U.2 (by simp)
  have hyU : y ∈ s230_U D E0 r y := s230_mem_U.2 (by simp)
  have hG : Dep (fun x : s230_St n => s230_KG D E0 s0 s1 (s230_pat r y x)) K := by
    intro x x' h
    refine s230_KG_congr (fun u hu => ?_) s0 s1
    unfold s230_pat
    rw [h (u, r) (hmemK u r (hDU u hu) hrU), h (u, y) (hmemK u y (hDU u hu) hyU)]
  refine Modal.S212.cond_restrict K A _ _ hA hG (s230_eps3_nonneg hD hE s0 s1) fun a ha => ?_
  have hU : ∀ v ∈ s230_T D E0 r y, ∀ c : Fin n × Fin n, (c.1 = v ∨ c.2 = v) → c ∉ K := by
    intro v hv c hcv hcK
    have := mem_product.1 (mem_coe.1 hcK)
    rcases hcv with h | h
    · exact s230_T_notMem_U hv (h ▸ this.1)
    · exact s230_T_notMem_U hv (h ▸ this.2)
  have hoff : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y, ∀ c : Fin n × Fin n,
      (c.1 = v ∨ c.2 = v) → Modal.S212.merge K a x c = x c :=
    fun x v hv c hcv => Modal.S212.merge_off (hU v hv c hcv)
  have hpat : ∀ x : s230_St n, ∀ d ∈ D ∪ E0,
      s230_pat r y (Modal.S212.merge K a x) d = s230_pat r y a d := by
    intro x d hd
    unfold s230_pat
    rw [Modal.S212.merge_on (hmemK d r (hDU d hd) hrU),
      Modal.S212.merge_on (hmemK d y (hDU d hd) hyU)]
  have hlab : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y,
      s230_labP D E0 r y (s230_pat r y (Modal.S212.merge K a x)) (Modal.S212.merge K a x) v =
        s230_labP D E0 r y (s230_pat r y a) x v := by
    intro x v hv
    unfold s230_labP
    rw [hoff x v hv (r, v) (Or.inr rfl), hoff x v hv (v, r) (Or.inl rfl),
      hoff x v hv (v, y) (Or.inl rfl),
      s230_miss_congr (Q := D) (fun d hd => hpat x d (mem_union_left _ hd))
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl)),
      s230_miss_congr (Q := E0) (fun d hd => hpat x d (mem_union_right _ hd))
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl))]
  have hGd : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y,
      (s230_Gd D E0 v (Modal.S212.merge K a x) ↔ s230_Gd D E0 v x) := by
    intro x v hv
    unfold s230_Gd
    constructor
    · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
      exact ⟨⟨d, hd, by rw [← hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩,
        ⟨e, he, by rw [← hoff x v hv (v, e) (Or.inl rfl)]; exact h2⟩⟩
    · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
      exact ⟨⟨d, hd, by rw [hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩,
        ⟨e, he, by rw [hoff x v hv (v, e) (Or.inl rfl)]; exact h2⟩⟩
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (s230sg_pr_fail3 hc ha)
  have hsP : ∀ l : s230_Lab, s230_sP D E0 (s230_pat r y (Modal.S212.merge K a x)) l.2.2.1
      l.2.2.2 = s230_sP D E0 (s230_pat r y a) l.2.2.1 l.2.2.2 :=
    fun l => s230_sP_congr (fun d hd => hpat x d hd) _ _
  have e1 : (∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v (Modal.S212.merge K a x)) ↔
      ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x := forall₂_congr fun v hv => hGd x v hv
  have e3 : s230_N3P D E0 r y (s230_pat r y (Modal.S212.merge K a x))
      (Modal.S212.merge K a x) ↔ s230_N3P D E0 r y (s230_pat r y a) x := by
    unfold s230_N3P
    refine forall₂_congr fun u _ => forall₂_congr fun v hv => ?_
    constructor
    · rintro ⟨v', hv', h1, h2⟩
      exact ⟨v', hv', by rw [← hlab x v' hv', ← hlab x v hv]; exact h1,
        by rw [← hoff x v' hv' (u, v') (Or.inr rfl)]; exact h2⟩
    · rintro ⟨v', hv', h1, h2⟩
      exact ⟨v', hv', by rw [hlab x v' hv', hlab x v hv]; exact h1,
        by rw [hoff x v' hv' (u, v') (Or.inr rfl)]; exact h2⟩
  have e5 : s230sg_N5P D E0 r y s0 (s230_pat r y (Modal.S212.merge K a x))
      (Modal.S212.merge K a x) ↔ s230sg_N5P D E0 r y s0 (s230_pat r y a) x := by
    unfold s230sg_N5P
    refine forall₂_congr fun v hv => ?_
    rw [hlab x v hv, hsP]
  have e6 : s230sg_N6P D E0 r y s0 (s230_pat r y (Modal.S212.merge K a x))
      (Modal.S212.merge K a x) ↔ s230sg_N6P D E0 r y s0 (s230_pat r y a) x := by
    unfold s230sg_N6P
    refine forall_congr' fun l => imp_congr_right fun _ => ?_
    rw [hsP l]
    refine imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [← hlab x v hv]; exact h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [hlab x v hv]; exact h⟩
  rw [e1, e3, e5, e6]

/-! ## (Bal) -/

lemma s230sg_cls_congr {π π' : Fin n → s230_P} (h : ∀ u ∈ D ∪ E0, π u = π' u) (i : s230_P) :
    s230sg_cls D π i = s230sg_cls D π' i ∧ s230sg_cls E0 π i = s230sg_cls E0 π' i := by
  unfold s230sg_cls
  constructor
  · congr 1; exact filter_congr fun d hd => by rw [h d (mem_union_left _ hd)]
  · congr 1; exact filter_congr fun d hd => by rw [h d (mem_union_right _ hd)]

lemma s230sg_dep_Bal (sb : ℝ) :
    Dep (fun x : s230_St n => ¬ s230sg_Bal D E0 sb (s230_pat r y x)) (s230_K2 D E0 r y) := by
  intro x x' h
  have hc := s230sg_cls_congr (s230_pat_congr (D := D) (E0 := E0) (r := r) (y := y) h)
  change ¬ (∀ i, _) ↔ ¬ (∀ i, _)
  refine not_congr (forall_congr' fun i => ?_)
  rw [(hc i).1, (hc i).2]

/-- One class: Chebyshev. -/
lemma s230sg_pr_cls (Q : Finset (Fin n)) (hry : r ≠ y) (i : s230_P) {sb : ℝ} (hsb : 0 < sb) :
    pr (1 / 2) (fun x : s230_St n =>
      ¬ |(s230sg_cls Q (s230_pat r y x) i : ℝ) - Q.card / 4| < sb) ≤ Q.card / 4 / sb ^ 2 := by
  classical
  have h1 : ∀ u ∈ Q, pr (1 / 2) (fun x : s230_St n => s230_pat r y x u = i) = 1 / 4 := by
    intro u _
    rw [pr_congr fun x => s230_pat_eq_iff x u i]
    exact s230_pr_eq2 (fun h => hry (Prod.mk.inj h).2) _ _
  have hdep : ∀ u : Fin n, Dep (fun x : s230_St n => s230_pat r y x u = i)
      {c | c = (u, r) ∨ c = (u, y)} := by
    intro u x x' h
    change _ = _ ↔ _ = _
    unfold s230_pat
    rw [h (u, r) (Or.inl rfl), h (u, y) (Or.inr rfl)]
  have h2 : ∀ u ∈ Q, ∀ w ∈ Q, u ≠ w → pr (1 / 2) (fun x : s230_St n =>
      s230_pat r y x u = i ∧ s230_pat r y x w = i) = (1 / 4) ^ 2 := by
    intro u hu w hw huw
    rw [pr_and (hdep u) (hdep w), h1 u hu, h1 w hw]
    · ring
    · rw [Set.disjoint_left]
      rintro c (rfl | rfl) (h | h) <;> exact huw (Prod.mk.inj h).1
  have := s055_cheb (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) Q
    (fun u (x : s230_St n) => s230_pat r y x u = i) (by norm_num) h1 h2 hsb
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (this.trans (le_of_eq (by ring)))
  unfold s230sg_cls
  rw [not_lt, show (Q.card : ℝ) / 4 = Q.card * (1 / 4) by ring]

/-- **(Bal) fails with probability at most `(|D| + |E₀|)/sb²`.** -/
theorem s230sg_pr_notBal (hry : r ≠ y) {sb : ℝ} (hsb : 0 < sb) :
    pr (1 / 2) (fun x : s230_St n => ¬ s230sg_Bal D E0 sb (s230_pat r y x)) ≤
      (D.card + E0.card) / sb ^ 2 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s230_St n, ¬ s230sg_Bal D E0 sb (s230_pat r y x) →
      (∃ i ∈ (univ : Finset s230_P),
        ¬ |(s230sg_cls D (s230_pat r y x) i : ℝ) - D.card / 4| < sb) ∨
      (∃ i ∈ (univ : Finset s230_P),
        ¬ |(s230sg_cls E0 (s230_pat r y x) i : ℝ) - E0.card / 4| < sb) := by
    intro x hx
    unfold s230sg_Bal at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    by_cases h : |(s230sg_cls D (s230_pat r y x) i : ℝ) - D.card / 4| < sb
    · exact Or.inr ⟨i, mem_univ _, not_lt.2 (hi h)⟩
    · exact Or.inl ⟨i, mem_univ _, h⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans ?_)
  have hD := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    s230sg_pr_cls (r := r) (y := y) D hry i hsb)
  have hE := (pr_exists_le hp hp1 univ _).trans (Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    s230sg_pr_cls (r := r) (y := y) E0 hry i hsb)
  rw [Finset.sum_const, nsmul_eq_mul] at hD hE
  have h4 : ((univ : Finset s230_P).card : ℝ) = 4 := by simp [Finset.card_univ]
  rw [h4] at hD hE
  have : (4 : ℝ) * (D.card / 4 / sb ^ 2) + 4 * (E0.card / 4 / sb ^ 2) =
      (D.card + E0.card) / sb ^ 2 := by ring
  linarith

/-! ## The shape conditions with (KG), (Bal), (N5), (N6) -/

/-- The strengthened shape conditions. -/
def s230sg_ShapeP (s0 s1 : ℕ) (sb : ℝ) (x : s230_St n) : Prop :=
  s230_Shape D E0 r y x ∧ s230_KG D E0 s0 s1 (s230_pat r y x) ∧
    s230sg_Bal D E0 sb (s230_pat r y x) ∧ s230sg_N5P D E0 r y s0 (s230_pat r y x) x ∧
      s230sg_N6P D E0 r y s0 (s230_pat r y x) x

/-- **The strengthened shape conditions fail with small conditional probability.** -/
theorem s230sg_shape_fail (hc : s230_Cf D E0 r y) (A : s230_St n → Prop)
    (hA : Dep A (↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) \ s230_K2 D E0 r y)) (s0 s1 : ℕ)
    {w : ℕ} (hw : 0 < w) (hDw : 16 * w ^ 2 ≤ D.card) (hEw : 16 * w ^ 2 ≤ E0.card)
    {sb : ℝ} (hsb : 0 < sb) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ s230sg_ShapeP (D := D) (E0 := E0) (r := r) (y := y) s0 s1 sb x) ≤
      pr (1 / 2) A * s230_g D E0 ^ (s230_T D E0 r y).card *
        (4 * (3 / 4 : ℝ) ^ D.card + 4 * (3 / 4 : ℝ) ^ E0.card +
          256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) + (D.card + E0.card) / sb ^ 2 +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card) +
      pr (1 / 2) A * s230_eps3 D E0 r y s0 s1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD1 : 1 ≤ D.card := by nlinarith
  have hE1 : 1 ≤ E0.card := by nlinarith
  have hAU : Dep A ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) := hA.mono Set.sdiff_subset
  have hdepB : Dep (fun x => A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x)
      (s230_K2 D E0 r y)ᶜ := by
    refine (hA.and (DependsOn.forall_finset _ _ (fun v => s230_Blk D E0 r y r v)
      fun v _ => s230_dep_Gd r v)).mono ?_
    rintro c (hc' | hc')
    · exact hc'.2
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨v, hv, hcv⟩ := hc'
      obtain ⟨hvD, hvE, -, -⟩ := s230_mem_T.1 hv
      rintro ⟨h1, -⟩
      have hr : r ∉ D ∪ E0 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
      rcases hcv with ⟨h, -⟩ | h | h
      · rw [h] at h1; exact (mem_union.1 h1).elim hvD hvE
      · rw [h] at h1; exact hr h1
      · rw [h] at h1; exact hr h1
  have hdepK : Dep (fun x : s230_St n => (¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨
      ¬ s230sg_Bal D E0 sb (s230_pat r y x)) ∨ ¬ s230_N2 D E0 r y x) (s230_K2 D E0 r y) :=
    fun x x' h => or_congr (or_congr (s230_dep_KG s0 s1 x x' h) (s230sg_dep_Bal sb x x' h))
      (s230_dep_N2 x x' h)
  have h1 := pr_and (p := (1 / 2 : ℝ)) hdepB hdepK disjoint_compl_left
  rw [s230_pr_base hc A hAU] at h1
  have h2 : pr (1 / 2) (fun x : s230_St n => (¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨
      ¬ s230sg_Bal D E0 sb (s230_pat r y x)) ∨ ¬ s230_N2 D E0 r y x) ≤
      4 * (3 / 4 : ℝ) ^ D.card + 4 * (3 / 4 : ℝ) ^ E0.card +
          256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) + (D.card + E0.card) / sb ^ 2 +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card :=
    (pr_or_le hp hp1 _ _).trans (add_le_add ((pr_or_le hp hp1 _ _).trans
      (add_le_add (s230_pr_notKG hc.hry hc.hDE hw hDw hEw s0 s1) (s230sg_pr_notBal hc.hry hsb)))
      (s230_pr_notN2 hc))
  have h3 := s230sg_cond hc hD1 hE1 A hAU s0 s1
  have hsplit : ∀ x : s230_St n, ((A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ s230sg_ShapeP (D := D) (E0 := E0) (r := r) (y := y) s0 s1 sb x) →
      ((A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
        ((¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨ ¬ s230sg_Bal D E0 sb (s230_pat r y x)) ∨
          ¬ s230_N2 D E0 r y x)) ∨
      (A x ∧ s230_KG D E0 s0 s1 (s230_pat r y x) ∧
        ((∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
          ¬ (s230_N3P D E0 r y (s230_pat r y x) x ∧
            s230sg_N5P D E0 r y s0 (s230_pat r y x) x ∧
            s230sg_N6P D E0 r y s0 (s230_pat r y x) x))) := by
    rintro x ⟨⟨hAx, hG⟩, hS⟩
    by_cases hK : s230_KG D E0 s0 s1 (s230_pat r y x)
    · by_cases hBl : s230sg_Bal D E0 sb (s230_pat r y x)
      · by_cases hN : s230_N2 D E0 r y x
        · refine Or.inr ⟨hAx, hK, hG, fun h => hS ⟨⟨hK.1, hK.2.1, hN, h.1, ?_⟩, hK, hBl,
            h.2.1, h.2.2⟩⟩
          obtain ⟨v, hv, hv'⟩ := h.2.2 s230_ctr ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩
            (by simp [s230_sP, s230_ctr])
          exact ⟨v, hv, hv'⟩
        · exact Or.inl ⟨⟨hAx, hG⟩, Or.inr hN⟩
      · exact Or.inl ⟨⟨hAx, hG⟩, Or.inl (Or.inr hBl)⟩
    · exact Or.inl ⟨⟨hAx, hG⟩, Or.inl (Or.inl hK)⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ h3))
  rw [h1]
  refine mul_le_mul_of_nonneg_left h2 (mul_nonneg (s230_pr_nonneg _) (pow_nonneg s230_g_nonneg _))

end Modal.S230
