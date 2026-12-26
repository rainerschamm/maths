import Maths.Statements.S196Pool

/-!
# S196, stage 5: the conditional measure `Pr⁻` (monograph Theorem 10.25,
`thm:axiom-share-upper`, Step 3 of the proof of (a), "The conditional measure")

Notation of `S196Plan.lean`: indices `J' : Finset (Fin b)`, pairwise disjoint `t`-sets
`T_i = Ts i` (`i ∈ J'`), `T* = s196Star J' Ts`, `V° = univ \ T*`. For `w ∈ V°` and `i ∈ J'` the
*block* of `(w, i)` is `s172Kw (T_i) w`, the `2t` arrows between `w` and `T_i`.

* `s196_Kw_blocks_disj`: the blocks of different pairs `(w, i)` are disjoint.
* `s196_pr_blocks`, `s196_pr_blocks_le`: events `E w i` that depend only on the block of `(w, i)`
  are independent: `Pr(∀ w ∈ W, ∀ i ∈ L, E w i) = ∏_{w ∈ W} ∏_{i ∈ L} Pr(E w i)` for `W ⊆ V°`,
  `L ⊆ J'`. This is the book's statement that under `Pr⁻` the pairs `ξ_i(w)` are independent:
  every bound "under `Pr⁻`" below is a bound `Pr(G1⁻ ∧ A) ≤ Pr(G1⁻) c`, proved by factorising
  over the blocks.
* `s196G1L J' L Ts`: (G1⁻ᵢ) for all `i ∈ L` (with `V° = univ \ T*` for `J'`); `s196G1L J' J' Ts`
  is the plan's `s196G1minus J' Ts`. `s196_pr_G1L`: `Pr(G1⁻_L) = ∏_{w ∈ V°} ∏_{i ∈ L} α`
  and `s196_pr_G1L_pow`: `= α^{|L| (k - |J'| t)}`.
* `s196_pr_G1minus` (discharges the plan's `s196PrG1minus`): `Pr(G1⁻) = α^{m(k - mt)}`,
  `m = |J'|`, `α = s172α t`.
* Per block: `s196_pr_notbad_pat` (`Pr(¬bad ∧ a_w = a) ≤ α · 2^{1-t}`, the book's first fact
  of `eq:196-uniform`) and `s196_pr_notbad_false` (`Pr(¬bad ∧ all arrows of F absent) ≤
  α (1/(2α))^{|F|}`, the book's second fact, with `1 - 2^{-t}` replaced by `α ≥ 1 - 2^{-t}`).
* `s196_union_card`: `|I| g ≤ |⋃_{i ∈ I} R_i| + ∑_{v ∈ Q} (#{i ∈ I : P i v} - 1)` for `g`-sets
  `R_i ⊆ Q` with `P i v` on `R_i` (the book's `|⋃ G_i°| ≥ |I| g - ov(I, (a_i))`).
* `s196_inv_pow_le_two`: `(1/α)^N ≤ 2` if `4 · 2^{-t} N ≤ 1` (the plan's corrected hypothesis).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b : ℕ}

/-! ## Blocks -/

lemma s196_mem_star {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {i : Fin b}
    (hi : i ∈ J') {w : Fin k} (hw : w ∈ Ts i) : w ∈ s196Star J' Ts :=
  mem_biUnion.2 ⟨i, hi, hw⟩

lemma s196_not_mem_T {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {i : Fin b}
    (hi : i ∈ J') {w : Fin k} (hw : w ∉ s196Star J' Ts) : w ∉ Ts i := fun h =>
  hw (s196_mem_star hi h)

/-- The blocks of different pairs `(w, i)` are disjoint. -/
lemma s196_Kw_blocks_disj {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i'))
    {w w' : Fin k} (hw : w ∉ s196Star J' Ts) (hw' : w' ∉ s196Star J' Ts) {i i' : Fin b}
    (hi : i ∈ J') (hi' : i' ∈ J') (hne : (w, i) ≠ (w', i')) :
    Disjoint (s172Kw (Ts i) w) (s172Kw (Ts i') w') := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  simp only [s172Kw, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · have hww : w = w' := a1.symm.trans a2
    by_cases hii : i = i'
    · exact hne (by rw [hww, hii])
    · exact disjoint_left.1 (hdisj i hi i' hi' hii) b1 b2
  · exact s196_not_mem_T hi' hw (by rw [← a1]; exact a2)
  · exact s196_not_mem_T hi hw' (by rw [← a2]; exact a1)
  · have hww : w = w' := b1.symm.trans b2
    by_cases hii : i = i'
    · exact hne (by rw [hww, hii])
    · exact disjoint_left.1 (hdisj i hi i' hi' hii) a1 a2

/-- **Independence over blocks.** -/
theorem s196_pr_blocks {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i'))
    (W : Finset (Fin k)) (hW : ∀ w ∈ W, w ∉ s196Star J' Ts) (L : Finset (Fin b)) (hL : L ⊆ J')
    (E : Fin k → Fin b → (Fin k × Fin k → Bool) → Prop)
    (hE : ∀ w ∈ W, ∀ i ∈ L, Random.DependsOn (E w i) (s172Kw (Ts i) w)) :
    pr (1 / 2 : ℝ) (fun e => ∀ w ∈ W, ∀ i ∈ L, E w i e) =
      ∏ w ∈ W, ∏ i ∈ L, pr (1 / 2 : ℝ) (E w i) := by
  rw [← prod_product (s := W) (t := L) (f := fun x => pr (1 / 2 : ℝ) (E x.1 x.2))]
  rw [← pr_forall_finset (W ×ˢ L) (fun x => E x.1 x.2) (fun x => s172Kw (Ts x.2) x.1)
    (fun x hx => hE x.1 (mem_product.1 hx).1 x.2 (mem_product.1 hx).2)
    (fun x hx y hy hne => s196_Kw_blocks_disj hdisj (hW x.1 (mem_product.1 hx).1)
      (hW y.1 (mem_product.1 hy).1) (hL (mem_product.1 hx).2) (hL (mem_product.1 hy).2) hne)]
  exact pr_congr fun e => by
    simp only [mem_product, and_imp, Prod.forall]
    exact ⟨fun h a c ha hc => h a ha c hc, fun h a ha c hc => h a c ha hc⟩

/-- **Independence over blocks**, as an upper bound. -/
theorem s196_pr_blocks_le {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i'))
    (W : Finset (Fin k)) (hW : ∀ w ∈ W, w ∉ s196Star J' Ts) (L : Finset (Fin b)) (hL : L ⊆ J')
    (E : Fin k → Fin b → (Fin k × Fin k → Bool) → Prop)
    (hE : ∀ w ∈ W, ∀ i ∈ L, Random.DependsOn (E w i) (s172Kw (Ts i) w))
    (c : Fin k → Fin b → ℝ) (hc : ∀ w ∈ W, ∀ i ∈ L, pr (1 / 2 : ℝ) (E w i) ≤ c w i) :
    pr (1 / 2 : ℝ) (fun e => ∀ w ∈ W, ∀ i ∈ L, E w i e) ≤ ∏ w ∈ W, ∏ i ∈ L, c w i := by
  rw [s196_pr_blocks hdisj W hW L hL E hE]
  exact prod_le_prod₀ (fun w _ => prod_nonneg fun i _ => pr_nonneg (by norm_num) (by norm_num) _)
    fun w hw => prod_le_prod₀ (fun i _ => pr_nonneg (by norm_num) (by norm_num) _)
      fun i hi => hc w hw i hi

/-! ## (G1⁻) -/

/-- (G1⁻ᵢ) for all `i ∈ L`: no `w ∈ V° = univ \ T*` is `T_i`-bad. -/
def s196G1L (J' L : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)) (e : Fin k × Fin k → Bool) :
    Prop :=
  ∀ i ∈ L, s196G1V (univ \ s196Star J' Ts) (Ts i) (s172Data (Ts i) e)

lemma s196_G1L_iff {J' L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} (hL : L ⊆ J')
    (e : Fin k × Fin k → Bool) :
    s196G1L J' L Ts e ↔
      ∀ w ∈ univ \ s196Star J' Ts, ∀ i ∈ L, ¬ s172Bad (Ts i) (s172Data (Ts i) e) w := by
  constructor
  · intro h w hw i hi
    exact h i hi w hw (s196_not_mem_T (hL hi) (mem_sdiff.1 hw).2)
  · intro h i hi w hw _
    exact h w hw i hi

lemma s196_G1L_dep {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {i : Fin b} (hi : i ∈ J')
    {w : Fin k} (hw : w ∈ univ \ s196Star J' Ts) :
    Random.DependsOn (fun e => ¬ s172Bad (Ts i) (s172Data (Ts i) e) w) (s172Kw (Ts i) w) :=
  (s172_dep_bad (s196_not_mem_T hi (mem_sdiff.1 hw).2)).not

lemma s196_pr_notbad_eq {T : Finset (Fin k)} {t : ℕ} (hT : T.card = t) {w : Fin k} (hw : w ∉ T) :
    pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w) = s172α t := by
  rw [s172_pr_notbad hw, hT]; rfl

/-- `Pr(G1⁻_L)` as a product over the blocks. -/
theorem s196_pr_G1L {J' L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {t : ℕ}
    (hcard : ∀ i ∈ J', (Ts i).card = t)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hL : L ⊆ J') :
    pr (1 / 2 : ℝ) (s196G1L J' L Ts) =
      ∏ _w ∈ univ \ s196Star J' Ts, ∏ _i ∈ L, s172α t := by
  rw [pr_congr (s196_G1L_iff hL)]
  rw [s196_pr_blocks hdisj _ (fun w hw => (mem_sdiff.1 hw).2) L hL _
    (fun w hw i hi => s196_G1L_dep (hL hi) hw)]
  exact prod_congr rfl fun w hw => prod_congr rfl fun i hi =>
    s196_pr_notbad_eq (hcard i (hL hi)) (s196_not_mem_T (hL hi) (mem_sdiff.1 hw).2)

/-- `|T*| = |J'| t`. -/
lemma s196_card_star {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {t : ℕ}
    (hcard : ∀ i ∈ J', (Ts i).card = t)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) :
    (s196Star J' Ts).card = J'.card * t := by
  unfold s196Star
  rw [card_biUnion hdisj, sum_congr rfl hcard, sum_const, smul_eq_mul]

lemma s196_card_out_star {J' : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {t : ℕ}
    (hcard : ∀ i ∈ J', (Ts i).card = t)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) :
    (univ \ s196Star J' Ts).card = k - J'.card * t := by
  rw [s172_card_out, s196_card_star hcard hdisj]

theorem s196_pr_G1L_pow {J' L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {t : ℕ}
    (hcard : ∀ i ∈ J', (Ts i).card = t)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hL : L ⊆ J') :
    pr (1 / 2 : ℝ) (s196G1L J' L Ts) = s172α t ^ (L.card * (k - J'.card * t)) := by
  rw [s196_pr_G1L hcard hdisj hL, prod_const, prod_const, s196_card_out_star hcard hdisj,
    ← pow_mul]

/-- **`Pr(G1⁻) = α^{m(k - mt)}`** (the plan's `s196PrG1minus`). -/
theorem s196_pr_G1minus : s196PrG1minus := by
  intro k b t J' Ts hcard hdisj
  exact s196_pr_G1L_pow hcard hdisj subset_rfl

/-- `G1⁻_{L₁ ∪ L₂}` splits for disjoint `L₁, L₂`. -/
lemma s196_pr_G1L_split {J' L₁ L₂ : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {t : ℕ}
    (hcard : ∀ i ∈ J', (Ts i).card = t)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (h1 : L₁ ⊆ J')
    (h2 : L₂ ⊆ J') (h12 : Disjoint L₁ L₂) :
    pr (1 / 2 : ℝ) (s196G1L J' L₁ Ts) * pr (1 / 2 : ℝ) (s196G1L J' L₂ Ts) =
      pr (1 / 2 : ℝ) (s196G1L J' (L₁ ∪ L₂) Ts) := by
  rw [s196_pr_G1L_pow hcard hdisj h1, s196_pr_G1L_pow hcard hdisj h2,
    s196_pr_G1L_pow hcard hdisj (union_subset h1 h2), card_union_of_disjoint h12, ← pow_add,
    add_mul]

/-! ## One block -/

lemma s196_dep_pat {T : Finset (Fin k)} {w : Fin k} (a : Finset (Fin k)) :
    Random.DependsOn (fun e => s172Pat T e w = a) (s172Kw T w) := fun e e' h => by
  have : s172Pat T e w = s172Pat T e' w :=
    filter_congr fun s hs => by rw [h (w, s) (Or.inl ⟨rfl, hs⟩)]
  change _ = a ↔ _ = a
  rw [this]

lemma s196_dep_false {T : Finset (Fin k)} {w : Fin k} (F : Finset (Fin k × Fin k))
    (hF : ∀ x ∈ F, x ∈ s172Kw T w) :
    Random.DependsOn (fun e => ∀ x ∈ F, e x = false) (s172Kw T w) := fun e e' h =>
  forall₂_congr fun x hx => by rw [h x (hF x hx)]

lemma s196_pr_pat {T : Finset (Fin k)} {w : Fin k} (hw : w ∉ T) {a : Finset (Fin k)}
    (ha : a ⊆ T) : pr (1 / 2 : ℝ) (fun e => s172Pat T e w = a) = (1 / 2 : ℝ) ^ T.card := by
  rw [← s172_pr_row w T (fun s => decide (s ∈ a))]
  refine pr_congr fun e => ?_
  have := s172_pat_eq_iff hw ha e
  rw [s172Data_out hw] at this
  exact this

lemma s196_half_le_α (t : ℕ) : (1 / 2 : ℝ) ≤ s172α t := by
  have := (s172α_bounds t).1; linarith

lemma s196_α_pos (t : ℕ) : 0 < s172α t := by
  have := (s172α_bounds t).1; linarith

/-- `Pr(¬bad ∧ a_w = a) ≤ α · 2^{1-t}`. -/
lemma s196_pr_notbad_pat {T : Finset (Fin k)} {t : ℕ} (hT : T.card = t) {w : Fin k}
    (hw : w ∉ T) {a : Finset (Fin k)} (ha : a ⊆ T) :
    pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w ∧ s172Pat T e w = a) ≤
      s172α t * (2 * (1 / 2 : ℝ) ^ t) := by
  refine (pr_mono (by norm_num) (by norm_num) fun e h => h.2).trans ?_
  rw [s196_pr_pat hw ha, hT]
  have h1 := s196_half_le_α t
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  nlinarith

/-- `Pr(¬bad ∧ all arrows of F absent) ≤ α (1/(2α))^{|F|}`. -/
lemma s196_pr_notbad_false {T : Finset (Fin k)} {t : ℕ} (hT : T.card = t) {w : Fin k}
    (hw : w ∉ T) (F : Finset (Fin k × Fin k)) :
    pr (1 / 2 : ℝ) (fun e => ¬ s172Bad T (s172Data T e) w ∧ ∀ x ∈ F, e x = false) ≤
      s172α t * (1 / (2 * s172α t)) ^ F.card := by
  have hα := s196_α_pos t
  have hα1 := (s172α_bounds t).2
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0, pow_zero, mul_one, ← s196_pr_notbad_eq hT hw]
    exact pr_mono (by norm_num) (by norm_num) fun e h => h.1
  · refine (pr_mono (by norm_num) (by norm_num) fun e h => h.2).trans ?_
    rw [pr_allFalse]
    have hpow : s172α t ^ F.card ≤ s172α t := pow_le_of_le_one hα.le hα1 hpos.ne'
    rw [div_pow, one_pow, mul_pow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    rw [show s172α t * (1 / (2 ^ F.card * s172α t ^ F.card)) =
      (1 / 2) ^ F.card * (s172α t / s172α t ^ F.card) by
        rw [one_div_pow]; field_simp]
    have : 1 ≤ s172α t / s172α t ^ F.card := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact hpow
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ F.card := by positivity
    nlinarith

/-! ## Two numerical facts -/

/-- `(1/α)^N ≤ 2` if `4 · 2^{-t} N ≤ 1`. -/
lemma s196_inv_pow_le_two {t N : ℕ} (h : 4 * (1 / 2 : ℝ) ^ t * N ≤ 1) :
    (1 / s172α t) ^ N ≤ 2 := by
  have hα := s196_α_pos t
  set x : ℝ := (1 / 2) ^ t with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hαx : 1 - x ≤ s172α t := by
    unfold s172α; rw [← hx]; nlinarith
  have hb := one_add_mul_le_pow (a := -x) (by linarith) N
  have hpow : (1 - x) ^ N ≤ s172α t ^ N :=
    pow_le_pow_left₀ (by linarith) hαx N
  have hN : 1 / 2 ≤ s172α t ^ N := by
    have : (1 : ℝ) + N * (-x) = 1 - x * N := by ring
    rw [this, ← sub_eq_add_neg] at hb
    nlinarith
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  linarith

/-! ## The size of a union of reserved sets -/

/-- `|I| g ≤ |⋃_{i ∈ I} R_i| + ∑_{v ∈ Q} (#{i ∈ I : P i v} - 1)` for `g`-sets `R_i ⊆ Q` on which
`P i` holds. -/
lemma s196_union_card {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (Q : Finset α) (R : ι → Finset α) (P : ι → α → Prop) [∀ i v, Decidable (P i v)] (g : ℕ)
    (hR : ∀ i ∈ I, R i ⊆ Q ∧ (R i).card = g ∧ ∀ v ∈ R i, P i v) :
    I.card * g ≤ (I.biUnion R).card + ∑ v ∈ Q, ((I.filter fun i => P i v).card - 1) := by
  set U := I.biUnion R
  have hUQ : U ⊆ Q := biUnion_subset.2 fun i hi => (hR i hi).1
  have h1 : I.card * g = ∑ i ∈ I, (R i).card := by
    rw [sum_congr rfl fun i hi => (hR i hi).2.1, sum_const, smul_eq_mul]
  have h2 : ∀ i ∈ I, (R i).card = ∑ v ∈ U, if v ∈ R i then 1 else 0 := by
    intro i hi
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp only [mem_filter, U, mem_biUnion]
    exact ⟨fun h => ⟨⟨i, hi, h⟩, h⟩, fun h => h.2⟩
  have h3 : ∑ i ∈ I, (R i).card = ∑ v ∈ U, (I.filter fun i => v ∈ R i).card := by
    rw [sum_congr rfl h2, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_boole, Nat.cast_id]
  have h4 : ∀ v ∈ U, (I.filter fun i => v ∈ R i).card ≤ (I.filter fun i => P i v).card :=
    fun v _ => card_le_card fun i hi => by
      obtain ⟨hiI, hv⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨hiI, (hR i hiI).2.2 v hv⟩
  calc I.card * g = ∑ v ∈ U, (I.filter fun i => v ∈ R i).card := h1.trans h3
    _ ≤ ∑ v ∈ U, (1 + ((I.filter fun i => P i v).card - 1)) :=
        sum_le_sum fun v hv => by have := h4 v hv; omega
    _ = U.card + ∑ v ∈ U, ((I.filter fun i => P i v).card - 1) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ U.card + ∑ v ∈ Q, ((I.filter fun i => P i v).card - 1) :=
        Nat.add_le_add_left (sum_le_sum_of_subset hUQ) _

end Modal
