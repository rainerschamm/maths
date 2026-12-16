import Maths.Random.S212Cond3

/-!
# S212: (h1) and (h2), the bound

`pr_D_h12bad`: `P(D ∧ G ∧ ¬((h1) ∧ (h2))) ≤ P(D) · ε₁₂`,
`ε₁₂ = 64 |Out| 2^{-2L} + 8 M_b 2^{-L} + 8 (8 L_m + 1) 2^{-L} + 44 n e^{-Λ}`,
where `G` says that the small sets have between `L` and `L_m` points, `|B₁₀| ≤ M_b`, and the
candidate counts are at least `T`; `Λ ≤ p_κ T` with `p_κ` a lower bound for the probability
that a candidate is good.
-/

namespace Modal.S212

open Finset Modal.Random Real

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

lemma smallSet_disj (a : St n) {j j' : Sm} (h : j ≠ j') :
    Disjoint (smallSet S x0 r j a) (smallSet S x0 r j' a) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  rw [mem_smallSet] at h1 h2
  exact h (Option.some_injective _ (h1.symm.trans h2))

lemma smallSet_sub_Uall (a : St n) (j : Sm) : smallSet S x0 r j a ⊆ Uall S x0 r a := by
  classical
  intro u hu
  unfold Uall
  rw [mem_filter]
  exact ⟨smallIdx_some_out (mem_smallSet.1 hu), by rw [mem_smallSet.1 hu]; simp⟩

lemma card_Uall_le (a : St n) {Lm : ℕ} (h : ∀ j, (smallSet S x0 r j a).card ≤ Lm) :
    (Uall S x0 r a).card ≤ 8 * Lm := by
  classical
  have hsub : Uall S x0 r a ⊆ (univ : Finset Sm).biUnion fun j => smallSet S x0 r j a := by
    intro u hu
    unfold Uall at hu
    obtain ⟨-, hne⟩ := mem_filter.1 hu
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
    exact mem_biUnion.2 ⟨j, mem_univ _, mem_smallSet.2 hj⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j : Sm, (smallSet S x0 r j a).card ≤ ∑ _j : Sm, Lm := Finset.sum_le_sum fun j _ => h j
    _ = 8 * Lm := by rw [Finset.sum_const, card_univ]; rfl

/-- A lower bound for the probability of a good candidate. -/
noncomputable def pk (L Lm : ℕ) (κ : Kd) : ℝ :=
  (1 / 2) * (match κ.miss with | none => 1 | some _ => (1 / 2) ^ Lm) * (1 - (1 / 2) ^ L) ^ 8

lemma Kd_h (κ : Kd) : κ.h1 = true ∨ κ.h0 = true := by
  rcases κ with _ | _ | _ <;> simp [Kd.h1, Kd.h0]

lemma half_pow_le_one (m : ℕ) : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The probability that `v` misses exactly `κ.miss`. -/
lemma pr_exact_ge (a : St n) {L Lm : ℕ} (hsz : ∀ j, L ≤ (smallSet S x0 r j a).card ∧
    (smallSet S x0 r j a).card ≤ Lm) (κ : Kd) (v : Fin n) :
    (match κ.miss with | none => 1 | some _ => (1 / 2) ^ Lm) * (1 - (1 / 2 : ℝ) ^ L) ^ 8 ≤
      pr (1 / 2) (fun x : St n => ∀ j ∈ (univ : Finset Sm),
        ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j)) := by
  classical
  have hdep : ∀ j ∈ (univ : Finset Sm), Random.DependsOn (fun x : St n =>
      ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j))
      ↑({v} ×ˢ smallSet S x0 r j a) := fun j _ x y h => by
    show ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j) ↔
      ((∀ u ∈ smallSet S x0 r j a, y (v, u) = false) ↔ κ.miss = some j)
    rw [show (∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔
      (∀ u ∈ smallSet S x0 r j a, y (v, u) = false) from
      forall₂_congr fun u hu => by rw [h (v, u) (by simp [hu])]]
  rw [pr_forall_finset _ _ _ hdep (fun j _ j' _ hjj' =>
    disj_out_out (smallSet_disj a hjj') v)]
  have hq := half_pow_le_one L
  have hterm : ∀ j : Sm, (if κ.miss = some j then (1 / 2 : ℝ) ^ Lm else 1 - (1 / 2) ^ L) ≤
      pr (1 / 2) (fun x : St n =>
        ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j)) := by
    intro j
    by_cases hj : κ.miss = some j
    · rw [if_pos hj]
      rw [show pr (1 / 2) (fun x : St n =>
          ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j)) =
          pr (1 / 2) (fun x : St n => ∀ u ∈ smallSet S x0 r j a, x (v, u) = false) from
          pr_congr fun x => by simp [hj], pr_allF_out]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hsz j).2
    · rw [if_neg hj]
      rw [show pr (1 / 2) (fun x : St n =>
          ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j)) =
          pr (1 / 2) (fun x : St n => ∃ u ∈ smallSet S x0 r j a, x (v, u) = true) from
          pr_congr fun x => by simp [hj], pr_some_out]
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hsz j).1
      linarith
  have hnn : ∀ j : Sm, 0 ≤ (if κ.miss = some j then (1 / 2 : ℝ) ^ Lm else 1 - (1 / 2) ^ L) :=
    fun j => by split_ifs <;> [positivity; linarith]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun j _ => hnn j) fun j _ => hterm j)
  rcases hm : κ.miss with _ | m
  · simp only [reduceCtorEq, if_false, Finset.prod_const, card_univ]
    simp only [one_mul]; rfl
  · rw [← Finset.mul_prod_erase _ _ (mem_univ m), if_pos rfl]
    rw [Finset.prod_congr rfl (g := fun _ => 1 - (1 / 2 : ℝ) ^ L) (fun j hj => by
      rw [if_neg (fun h => (ne_of_mem_erase hj) (Option.some_injective _ h).symm)]),
      Finset.prod_const, card_erase_of_mem (mem_univ m), card_univ]
    simp only
    have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ L := by linarith
    have h1 : (1 - (1 / 2 : ℝ) ^ L) ^ 8 ≤ (1 - (1 / 2 : ℝ) ^ L) ^ 7 :=
      pow_le_pow_of_le_one h0 (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ L by positivity]) (by norm_num)
    have : Fintype.card Sm = 8 := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma pk_nonneg (L Lm : ℕ) (κ : Kd) : 0 ≤ pk L Lm κ := by
  unfold pk
  have := half_pow_le_one L
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ L := by linarith
  rcases κ.miss <;> simp only <;> positivity

lemma pk_le_one (L Lm : ℕ) (κ : Kd) : pk L Lm κ ≤ 1 := by
  unfold pk
  have h1 := half_pow_le_one L
  have h2 := half_pow_le_one Lm
  have h3 : 0 ≤ 1 - (1 / 2 : ℝ) ^ L := by linarith
  have h4 : (1 - (1 / 2 : ℝ) ^ L) ^ 8 ≤ 1 :=
    pow_le_one₀ h3 (by linarith [show (0:ℝ) ≤ (1/2)^L by positivity])
  have h5 : (match κ.miss with | none => (1 : ℝ) | some _ => (1 / 2) ^ Lm) ≤ 1 := by
    rcases κ.miss <;> simp only <;> linarith
  have h6 : 0 ≤ (match κ.miss with | none => (1 : ℝ) | some _ => (1 / 2) ^ Lm) := by
    rcases κ.miss <;> simp only <;> positivity
  calc (1 / 2 : ℝ) * (match κ.miss with | none => (1 : ℝ) | some _ => (1 / 2) ^ Lm) *
        (1 - (1 / 2) ^ L) ^ 8 ≤ 1 / 2 * 1 * 1 := by gcongr
    _ ≤ 1 := by norm_num

include hS0 in
/-- **One `w` and one big index.** -/
theorem pr_F4_one (a : St n) {L Lm : ℕ} (hsz : ∀ j, L ≤ (smallSet S x0 r j a).card ∧
    (smallSet S x0 r j a).card ≤ Lm) {T : Bool → Bool → ℕ} (hC : Cok S x0 r T a) (w : Fin n)
    (i : Bool × Bool × Kd) {Λ : ℝ} (hΛ : Λ ≤ pk L Lm i.2.2 * T i.2.2.h1 i.2.2.h0) :
    pr (1 / 2) (fun x => ∀ v ∈ Cw S x0 r a w i, ¬ Egood S x0 r a w i.2.2 v x) ≤ exp (-Λ) := by
  classical
  obtain ⟨a', b', κ⟩ := i
  simp only at hΛ ⊢
  -- the candidates
  have hCw : ∀ v ∈ Cw S x0 r a w (a', b', κ), v ∈ OutF S x0 r ∧ a (x0, v) = true ∧ v ≠ w := by
    intro v hv
    unfold Cw at hv
    simp only at hv
    split_ifs at hv with h1 h2
    · obtain ⟨h3, h4, -⟩ := CS_spec hv
      exact ⟨h3, h4, fun h => (mem_OutF.1 h3).1 (h ▸ h1)⟩
    · obtain ⟨h3, h4, -⟩ := CS_spec hv
      exact ⟨h3, h4, fun h => (mem_OutF.1 h3).2.1 (h.trans h2)⟩
    · obtain ⟨h3, h4, -⟩ := CS_spec (mem_of_mem_erase hv)
      exact ⟨h3, h4, ne_of_mem_erase hv⟩
  have hnotU : ∀ v ∈ Cw S x0 r a w (a', b', κ), v ∉ Uall S x0 r a := by
    intro v hv hU
    unfold Uall at hU
    exact (mem_filter.1 hU).2 (smallIdx_none_of_c (hCw v hv).2.1)
  have hcard : T κ.h1 κ.h0 ≤ (Cw S x0 r a w (a', b', κ)).card := by
    have hc := hC a' b' κ.h1 κ.h0 (Kd_h κ)
    unfold Cw
    simp only
    split_ifs with h1 h2
    · exact hc.2 w h1
    · exact (Nat.le_succ _).trans hc.1
    · rw [card_erase_eq_ite]; split_ifs <;> omega
  -- independence over the candidates
  let Ks : Fin n → Set (Fin n × Fin n) := fun v => ↑({(w, v)} ∪ {v} ×ˢ Uall S x0 r a)
  have hdep : ∀ v ∈ Cw S x0 r a w (a', b', κ),
      Random.DependsOn (fun x => ¬ Egood S x0 r a w κ v x) (Ks v) := by
    intro v _ x y h
    refine not_congr ?_
    unfold Egood
    rw [show x (w, v) = y (w, v) from h _ (by simp [Ks])]
    refine and_congr Iff.rfl (forall_congr' fun j => iff_congr (forall₂_congr fun u hu => ?_)
      Iff.rfl)
    rw [h (v, u) (by simp [Ks, smallSet_sub_Uall a j hu])]
  have hdisj : ∀ v ∈ Cw S x0 r a w (a', b', κ), ∀ v' ∈ Cw S x0 r a w (a', b', κ), v ≠ v' →
      Disjoint (Ks v) (Ks v') := by
    intro v hv v' hv' hvv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [mem_union, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hvv' (h1b.symm.trans h4)
    · exact hnotU v hv (h1b ▸ h4)
    · exact hnotU v' hv' (h4 ▸ h1b)
    · exact hvv' (h1a.symm.trans h3)
  rw [pr_forall_finset _ _ Ks hdep hdisj]
  -- each factor
  have hfac : ∀ v ∈ Cw S x0 r a w (a', b', κ),
      pr (1 / 2) (fun x => ¬ Egood S x0 r a w κ v x) ≤ 1 - pk L Lm κ := by
    intro v hv
    have hadd := pr_add_not (p := (1 / 2 : ℝ)) (Egood S x0 r a w κ v)
    suffices pk L Lm κ ≤ pr (1 / 2) (Egood S x0 r a w κ v) by linarith
    have hA : Random.DependsOn (fun x : St n => w ∉ S → w ≠ x0 → x (w, v) = true)
        ↑({(w, v)} : Finset (Fin n × Fin n)) := fun x y h => by
      show (w ∉ S → w ≠ x0 → x (w, v) = true) ↔ (w ∉ S → w ≠ x0 → y (w, v) = true)
      rw [h (w, v) (by simp)]
    have hB : Random.DependsOn (fun x : St n => ∀ j ∈ (univ : Finset Sm),
        ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j))
        ↑({v} ×ˢ Uall S x0 r a) := fun x y h => by
      refine forall₂_congr fun j _ => iff_congr (forall₂_congr fun u hu => ?_) Iff.rfl
      rw [h (v, u) (by simp [smallSet_sub_Uall a j hu])]
    have hd : Disjoint (↑({(w, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
        ↑({v} ×ˢ Uall S x0 r a) := by
      rw [Finset.disjoint_coe, Finset.disjoint_singleton_left]
      simp only [mem_product, mem_singleton, not_and]
      exact fun h => absurd h.symm (hCw v hv).2.2
    have e := pr_and (p := (1 / 2 : ℝ)) hA hB hd
    rw [show pr (1 / 2) (Egood S x0 r a w κ v) = pr (1 / 2) (fun x =>
        (w ∉ S → w ≠ x0 → x (w, v) = true) ∧ ∀ j ∈ (univ : Finset Sm),
          ((∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j)) from
        pr_congr fun x => by simp [Egood], e]
    have hAp : 1 / 2 ≤ pr (1 / 2) (fun x : St n => w ∉ S → w ≠ x0 → x (w, v) = true) := by
      by_cases hw : w ∉ S ∧ w ≠ x0
      · rw [show pr (1 / 2) (fun x : St n => w ∉ S → w ≠ x0 → x (w, v) = true) =
          pr (1 / 2) (fun x : St n => x (w, v) = true) from pr_congr fun x => by simp [hw],
          pr_atom]
      · rw [show pr (1 / 2) (fun x : St n => w ∉ S → w ≠ x0 → x (w, v) = true) =
          pr (1 / 2) (fun _ : St n => True) from pr_congr fun x => by
            simp only [iff_true]; intro h1 h2; exact absurd ⟨h1, h2⟩ hw, pr_true]
        norm_num
    have hBp := pr_exact_ge a hsz κ v
    unfold pk
    have h0 : 0 ≤ (match κ.miss with | none => (1 : ℝ) | some _ => (1 / 2) ^ Lm) *
        (1 - (1 / 2 : ℝ) ^ L) ^ 8 := by
      have := half_pow_le_one L
      have : 0 ≤ 1 - (1 / 2 : ℝ) ^ L := by linarith
      rcases κ.miss <;> simp only <;> positivity
    rw [mul_assoc]
    exact mul_le_mul hAp hBp h0 (pr_nonneg (by norm_num) (by norm_num) _)
  have hpk0 := pk_nonneg L Lm κ
  have hpk1 := pk_le_one L Lm κ
  calc ∏ v ∈ Cw S x0 r a w (a', b', κ), pr (1 / 2) (fun x => ¬ Egood S x0 r a w κ v x)
      ≤ ∏ _v ∈ Cw S x0 r a w (a', b', κ), (1 - pk L Lm κ) :=
        Finset.prod_le_prod₀ (fun v _ => pr_nonneg (by norm_num) (by norm_num) _) hfac
    _ = (1 - pk L Lm κ) ^ (Cw S x0 r a w (a', b', κ)).card := Finset.prod_const _
    _ ≤ (1 - pk L Lm κ) ^ T κ.h1 κ.h0 :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hcard
    _ ≤ exp (-pk L Lm κ) ^ T κ.h1 κ.h0 :=
        pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) _
    _ = exp (-(pk L Lm κ * T κ.h1 κ.h0)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ exp (-Λ) := exp_le_exp.2 (by linarith)

/-- `ε₁₂`. -/
noncomputable def eps12 (n N L Lm Mb : ℕ) (Λ : ℝ) : ℝ :=
  N * 64 * (1 / 2) ^ (2 * L) + Mb * 8 * (1 / 2) ^ L + (8 * Lm + 1) * 8 * (1 / 2) ^ L +
    n * 44 * exp (-Λ)

lemma card_idx : Fintype.card (Bool × Bool × Kd) = 44 := by decide

lemma pr_F1_le (a : St n) {L Lm : ℕ} (hsz : SZok S x0 r L Lm a) :
    pr (1 / 2) (F1 S x0 r a) ≤ (OutF S x0 r).card * 64 * (1 / 2) ^ (2 * L) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  unfold F1
  refine (pr_exists_le hp hp1 _ _).trans ?_
  have : ∀ v ∈ OutF S x0 r, pr (1 / 2) (fun x => ∃ jj ∈ (univ : Finset (Sm × Sm)).filter
      (fun jj => jj.1 ≠ jj.2), ∀ u ∈ smallSet S x0 r jj.1 a ∪ smallSet S x0 r jj.2 a,
        x (v, u) = false) ≤ 64 * (1 / 2) ^ (2 * L) := by
    intro v _
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have hj : ∀ jj ∈ (univ : Finset (Sm × Sm)).filter (fun jj => jj.1 ≠ jj.2),
        pr (1 / 2) (fun x : St n => ∀ u ∈ smallSet S x0 r jj.1 a ∪ smallSet S x0 r jj.2 a,
          x (v, u) = false) ≤ (1 / 2) ^ (2 * L) := by
      intro jj hjj
      rw [pr_allF_out, card_union_of_disjoint (smallSet_disj a (mem_filter.1 hjj).2)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by have := (hsz jj.1).1; have := (hsz jj.2).1; omega)
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (((univ : Finset (Sm × Sm)).filter (fun jj => jj.1 ≠ jj.2)).card : ℝ) ≤ 64 := by
      have h := card_filter_le (univ : Finset (Sm × Sm)) (fun jj => jj.1 ≠ jj.2)
      have h' : (univ : Finset (Sm × Sm)).card = 64 := rfl
      rw [h'] at h
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this (by positivity)
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma pr_miss8 (a : St n) {L Lm : ℕ} (hsz : SZok S x0 r L Lm a) (w : Fin n) :
    pr (1 / 2) (fun x => ∃ j ∈ (univ : Finset Sm),
      ∀ u ∈ smallSet S x0 r j a, x (w, u) = false) ≤ 8 * (1 / 2) ^ L := by
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (le_of_eq (pr_allF_out _ w)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hsz j).1)).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (univ : Finset Sm).card = 8 := rfl
  rw [this]; norm_num

lemma pr_F2_le (a : St n) {L Lm Mb : ℕ} (hsz : SZok S x0 r L Lm a) (hB : Bok S x0 r Mb a) :
    pr (1 / 2) (F2 S x0 r a) ≤ Mb * 8 * (1 / 2) ^ L := by
  unfold F2
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  refine (Finset.sum_le_sum fun v _ => pr_miss8 a hsz v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : ((B10set S x0 r a).card : ℝ) ≤ Mb := by exact_mod_cast hB
  nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ L by positivity]

lemma pr_F3_le (a : St n) {L Lm : ℕ} (hsz : SZok S x0 r L Lm a) :
    pr (1 / 2) (F3 S x0 r a) ≤ (8 * Lm + 1) * 8 * (1 / 2) ^ L := by
  unfold F3
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => pr_miss8 a hsz w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := card_insert_le r (Uall S x0 r a)
  have h2 := card_Uall_le a fun j => (hsz j).2
  have : ((insert r (Uall S x0 r a)).card : ℝ) ≤ 8 * Lm + 1 := by exact_mod_cast (by omega)
  nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ L by positivity]

include hS0 in
lemma pr_F4_le (a : St n) {L Lm : ℕ} (hsz : SZok S x0 r L Lm a) {T : Bool → Bool → ℕ}
    (hC : Cok S x0 r T a) {Λ : ℝ} (hΛ : ∀ κ : Kd, Λ ≤ pk L Lm κ * T κ.h1 κ.h0) :
    pr (1 / 2) (F4 S x0 r a) ≤ n * 44 * exp (-Λ) := by
  unfold F4
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
  have : ∀ w ∈ (univ : Finset (Fin n)),
      pr (1 / 2) (fun x => ∃ i ∈ (univ : Finset (Bool × Bool × Kd)),
      ∀ v ∈ Cw S x0 r a w i, ¬ Egood S x0 r a w i.2.2 v x) ≤ 44 * exp (-Λ) := by
    intro w _
    refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => pr_F4_one hS0 a hsz hC w i (hΛ i.2.2)).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, card_idx]; simp
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

include hS0 hSr hxr in
/-- **(h1) and (h2).** -/
theorem pr_D_h12bad (L Lm Mb : ℕ) (T : Bool → Bool → ℕ) {Λ : ℝ}
    (hΛ : ∀ κ : Kd, Λ ≤ pk L Lm κ * T κ.h1 κ.h0) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ Gb S x0 r L Lm Mb T x ∧ ¬ H12cond S x0 r x) ≤
      pr (1 / 2) (Dev S x0 r) * eps12 n (OutF S x0 r).card L Lm Mb Λ := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hε0 : 0 ≤ eps12 n (OutF S x0 r).card L Lm Mb Λ := by unfold eps12; positivity
  refine cond_restrict (Kb S x0 r) _ _ _ dep_Dev_Kb (dep_Gb L Lm Mb T) hε0 fun a ha => ?_
  obtain ⟨hsz, hB, hC⟩ := ha
  have b1 := pr_F1_le a hsz
  have b2 := pr_F2_le a hsz hB
  have b3 := pr_F3_le a hsz
  have b4 := pr_F4_le hS0 a hsz hC hΛ
  have o1 := pr_or_le hp hp1 (F3 S x0 r a) (F4 S x0 r a)
  have o2 := pr_or_le hp hp1 (F2 S x0 r a) (fun x => F3 S x0 r a x ∨ F4 S x0 r a x)
  have o3 := pr_or_le hp hp1 (F1 S x0 r a)
    (fun x => F2 S x0 r a x ∨ F3 S x0 r a x ∨ F4 S x0 r a x)
  have hm := pr_mono hp hp1 (fun x h => cover12 hS0 hSr hxr a x h)
  unfold eps12
  linarith

end Modal.S212
