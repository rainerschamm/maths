import Maths.Random.S041SeedsLim

/-!
# S42 (Theorem 7.8) in full

`forest_present`: under (C1)–(C3) (`ForestData`), `ℱ` is present for every `0 < p < 1`.

The book's "Finding the seeds": the seed points with a loop get fixed seeds; for each seed point
`y` without a loop the seed ranges over the `k`-subsets of its part `W_y` (the book's block
`V_i`); `X` = the number of tuples of independent seeds. By Lemma 43 and Markov's inequality,
`Pr(no partition, X ≥ ∏ E I_y / 2^u) ≤ 2^u δ`, and `Pr(X < ∏ E I_y / 2^u) ≤ ∑_y Pr(I_y ≤ E I_y/2)`.
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {RF : F → F → Prop} {p : ℝ}

/-- The seed points without loops. -/
noncomputable def Uf (D : ForestData RF) : Finset F :=
  univ.filter fun y => D.IsSeed y ∧ ¬ RF y y

/-- The fixed seeds of the seed points with loops. -/
noncomputable def S0 (D : ForestData RF) (p : ℝ) (n : ℕ) (y : F) : Finset (Fin n) :=
  if D.IsSeed y then pick (fun Q => Q ⊆ W n y ∧ Q.card = kS p F n) else ∅

/-- The candidate seeds of `y`. -/
noncomputable def cand (D : ForestData RF) (p : ℝ) (n : ℕ) (y : F) : Finset (Finset (Fin n)) :=
  if y ∈ Uf D then (W n y).powersetCard (kS p F n) else {S0 D p n y}

/-- The tuples of seeds. -/
noncomputable def tuples (D : ForestData RF) (p : ℝ) (n : ℕ) : Finset (F → Finset (Fin n)) :=
  Fintype.piFinset (cand D p n)

section Tuples

variable {D : ForestData RF} {n : ℕ} (hW : ∀ y : F, kS p F n ≤ (W n y).card)
include hW

lemma tuples_spec {T : F → Finset (Fin n)} (hT : T ∈ tuples D p n) (y : F) :
    T y ⊆ W n y ∧ (D.IsSeed y → (T y).card = kS p F n) := by
  have h := Fintype.mem_piFinset.1 hT y
  unfold cand at h
  split_ifs at h with hy
  · exact ⟨(Finset.mem_powersetCard.1 h).1, fun _ => (Finset.mem_powersetCard.1 h).2⟩
  · rw [Finset.mem_singleton.1 h]
    unfold S0
    split_ifs with hs
    · have := pick_spec (Finset.exists_subset_card_eq (hW y))
      exact ⟨this.1, fun _ => this.2⟩
    · exact ⟨Finset.empty_subset _, fun h' => absurd h' hs⟩

lemma tuples_disj {T : F → Finset (Fin n)} (hT : T ∈ tuples D p n) : SeedsDisj D T :=
  fun y y' _ _ hne => Finset.disjoint_of_subset_left (tuples_spec hW hT y).1
    (Finset.disjoint_of_subset_right (tuples_spec hW hT y').1
      (Finset.disjoint_left.2 fun _ h1 h2 => hne (W_disj h1 h2)))

omit hW in
lemma indep_iff (T : F → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Indep D n T x ↔ ∀ y ∈ Uf D, s055Ind (T y) x := by
  simp only [Indep, Uf, Finset.mem_filter, Finset.mem_univ, true_and, s055Ind]
  exact ⟨fun h y hy => h y hy.1 hy.2, fun h y hs hl => h y ⟨hs, hl⟩⟩

lemma card_tuples :
    ((tuples D p n).card : ℝ) = ∏ y ∈ Uf D, ((W n y).card.choose (kS p F n) : ℝ) := by
  have key : ∀ y, (((cand D p n y).card : ℕ) : ℝ) =
      if y ∈ Uf D then ((W n y).card.choose (kS p F n) : ℝ) else 1 := by
    intro y
    unfold cand
    split_ifs with h1
    · rw [Finset.card_powersetCard]
    · simp
  rw [tuples, Fintype.card_piFinset]
  push_cast
  rw [Finset.prod_congr rfl fun y _ => key y, Finset.prod_ite_mem, Finset.univ_inter]

lemma pr_indep_tuple (hp : 0 ≤ p) (hp1 : p ≤ 1) {T : F → Finset (Fin n)}
    (hT : T ∈ tuples D p n) :
    pr p (Indep D n T) = ((1 - p) ^ (kS p F n ^ 2)) ^ (Uf D).card := by
  have hK : ∀ x, Indep D n T x ↔ ∀ e ∈ (Uf D).biUnion (fun y => T y ×ˢ T y), x e = false := by
    intro x
    rw [indep_iff]
    simp only [Finset.mem_biUnion, Finset.mem_product, s055Ind]
    constructor
    · rintro h ⟨u, v⟩ ⟨y, hy, hu, hv⟩
      exact h y hy u hu v hv
    · intro h y hy u hu v hv
      exact h (u, v) ⟨y, hy, hu, hv⟩
  rw [pr_congr hK, pr_allFalse, Finset.card_biUnion]
  · rw [← pow_mul, Finset.sum_congr rfl fun y hy => by
      rw [Finset.card_product, (tuples_spec hW hT y).2
        (Finset.mem_filter.1 hy).2.1]]
    rw [Finset.sum_const, smul_eq_mul, sq, mul_comm]
  · intro y _ y' _ hne
    refine Finset.disjoint_left.2 fun e he he' => ?_
    rw [Finset.mem_product] at he he'
    exact hne (W_disj ((tuples_spec hW hT y).1 he.1) ((tuples_spec hW hT y').1 he'.1))

lemma sum_pr_indep (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ T ∈ tuples D p n, pr p (Indep D n T) =
      ∏ y ∈ Uf D, ((W n y).card.choose (kS p F n) : ℝ) * (1 - p) ^ (kS p F n ^ 2) := by
  rw [Finset.sum_congr rfl fun T hT => pr_indep_tuple hW hp hp1 hT, Finset.sum_const,
    nsmul_eq_mul, card_tuples hW, Finset.prod_mul_distrib, Finset.prod_const]

omit hW in
lemma card_filter_tuples (x : Fin n × Fin n → Bool) :
    ((tuples D p n).filter (fun T => Indep D n T x)).card =
      ∏ y ∈ Uf D, (((W n y).powersetCard (kS p F n)).filter (fun S => s055Ind S x)).card := by
  have e : (tuples D p n).filter (fun T => Indep D n T x) = Fintype.piFinset (fun y =>
      if y ∈ Uf D then ((W n y).powersetCard (kS p F n)).filter (fun S => s055Ind S x)
      else {S0 D p n y}) := by
    ext T
    simp only [Finset.mem_filter, tuples, Fintype.mem_piFinset, cand, indep_iff]
    constructor
    · rintro ⟨h1, h2⟩ y
      have := h1 y
      split_ifs at this ⊢ with hy
      · exact Finset.mem_filter.2 ⟨this, h2 y hy⟩
      · exact this
    · intro h
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · have := h y
        split_ifs at this ⊢ with hy
        · exact (Finset.mem_filter.1 this).1
        · exact this
      · have := h y
        rw [s041_if_pos hy] at this
        exact (Finset.mem_filter.1 this).2
  rw [e, Fintype.card_piFinset]
  have key : ∀ y, (if y ∈ Uf D then ((W n y).powersetCard (kS p F n)).filter
      (fun S => s055Ind S x) else {S0 D p n y}).card =
      if y ∈ Uf D then (((W n y).powersetCard (kS p F n)).filter (fun S => s055Ind S x)).card
      else 1 := by
    intro y; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun y _ => key y, Finset.prod_ite_mem, Finset.univ_inter]

omit hW in
lemma IW_eq_card (Wy : Finset (Fin n)) (k : ℕ) (x : Fin n × Fin n → Bool) :
    IW Wy k x = ((Wy.powersetCard k).filter (fun S => s055Ind S x)).card := by
  rw [IW, Finset.card_filter]
  push_cast
  rfl

end Tuples

/-- **S42 = Theorem 7.8 (forests)**, every `0 < p < 1`. -/
theorem forest_present (hp0 : 0 < p) (hp1 : p < 1) (D : ForestData RF) : Present p RF := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  set u := (Uf D).card with hu
  have hev : ∀ δ > 0, δ ≤ 1 → ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ δ := by
    intro δ hδ hδ1
    set δ1 := δ / (2 * 2 ^ u) with hδ1d
    set ε := δ / (2 * (u + 1)) with hεd
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεd, div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      linarith
    filter_upwards [lemma43_eventually hp0 hp1 D (δ := δ1) (by positivity),
      s041_ev_block (F := F) hp0 hp1 hε0 hε1, s041_ev_kS_le (F := F) hp0 hp1,
      eventually_ge_atTop (Fintype.card F)] with n h43 hblk hW hnN
    set k := kS p F n with hk
    have hWn : ∀ y : F, (n : ℝ) / (2 * Fintype.card F) ≤ (W n y).card := by
      intro y
      have h := sigma_le_card_W (n := n) y (by rw [kF_succ]; exact hnN)
      have hNk' : ((kF F : ℕ) : ℝ) + 1 = Fintype.card F := by exact_mod_cast (kF_succ (F := F))
      rwa [hNk'] at h
    set μ : F → ℝ := fun y => ((W n y).card.choose k : ℝ) * (1 - p) ^ (k ^ 2) with hμ
    have hμ0 : ∀ y, 0 < μ y := fun y => by
      have : (0 : ℝ) < (W n y).card.choose k := by exact_mod_cast Nat.choose_pos (hW y)
      positivity
    set c := (∏ y ∈ Uf D, μ y) / 2 ^ u with hc
    have hP0 : 0 < ∏ y ∈ Uf D, μ y := Finset.prod_pos fun y _ => hμ0 y
    have hc0 : 0 < c := by positivity
    let X : (Fin n × Fin n → Bool) → ℝ := fun x =>
      (((tuples D p n).filter (fun T => Indep D n T x)).card : ℝ)
    rw [prob_eq_pr]
    -- split by the size of `X`
    have hsplit := pr_mono hp hp1' (A := fun x : Fin n × Fin n → Bool =>
        ¬ MapsOnto (rel fun u v => x (u, v)) RF)
      (B := fun x => (¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ c ≤ X x) ∨ X x < c)
      fun x hx => by
        by_cases h : c ≤ X x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (lt_of_not_ge h)
    have hor := pr_or_le hp hp1' (fun x => ¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ c ≤ X x)
      (fun x => X x < c)
    -- Markov
    have hM : pr p (fun x => ¬ MapsOnto (rel fun u v => x (u, v)) RF ∧ c ≤ X x) ≤ δ / 2 := by
      refine (s041_markov hp hp1' (tuples D p n) (fun T x => Indep D n T x) _ hc0).trans ?_
      have h1 : ∑ T ∈ tuples D p n, pr p (fun x => ¬ MapsOnto (rel fun u v => x (u, v)) RF ∧
          Indep D n T x) ≤ ∑ T ∈ tuples D p n, pr p (Indep D n T) * δ1 := by
        refine Finset.sum_le_sum fun T hT => ?_
        refine le_of_eq_of_le (pr_congr fun x => and_comm) ?_
        exact h43 T (fun y hy => (tuples_spec hW hT y).2 hy) (tuples_disj hW hT)
      rw [← Finset.sum_mul, sum_pr_indep hW hp hp1'] at h1
      rw [div_le_iff₀ hc0]
      refine h1.trans (le_of_eq ?_)
      rw [hc, hδ1d]
      have : (2 : ℝ) ^ u ≠ 0 := by positivity
      field_simp
      ring
    -- the lower tail of `X`
    have hT : pr p (fun x => X x < c) ≤ δ / 2 := by
      have himp : ∀ x, X x < c → ∃ y ∈ Uf D, IW (W n y) k x ≤ μ y / 2 := by
        intro x hx
        by_contra hno
        push Not at hno
        have hX : X x = ∏ y ∈ Uf D, IW (W n y) k x := by
          simp only [X, card_filter_tuples, IW_eq_card]
          push_cast
          rfl
        have : c ≤ X x := by
          rw [hX, hc, div_eq_mul_inv, ← inv_pow, hu, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun y _ => by have := hμ0 y; positivity)
            fun y hy => by have := hno y hy; linarith
        linarith
      refine (pr_mono hp hp1' himp).trans ((pr_exists_le hp hp1' _ _).trans ?_)
      calc ∑ y ∈ Uf D, pr p (fun x => IW (W n y) k x ≤ μ y / 2) ≤ ∑ _y ∈ Uf D, ε :=
            Finset.sum_le_sum fun y _ => hblk (W n y) (hWn y)
        _ = u * ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ δ / 2 := by
            rw [hεd]
            have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [hev (min ((1 - a) / 2) 1) (by positivity) (min_le_right _ _)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  have := min_le_left ((1 - a) / 2) 1
  linarith

end Modal.S041
