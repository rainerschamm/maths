import Maths.Statements.S196C3

/-!
# S196, stage 5: Claim 4, witnesses of type B (monograph Theorem 10.25,
`thm:axiom-share-upper`, Step 3 of the proof of (a), Claim 4)

Notation of `S196Plan.lean` and `S196C3Blocks.lean`. A witness of `¬(G3)` for `T_i`
(`s196Wit`) is a point `u ∉ T_i`, a cell `a ⊊ T_i`, a point `s ∈ Σ_a` and no arrow from `u` to
`G°_{a,s} \ {u}` (`G°_{a,s} = s196Res`, a `g`-subset of `C_a ∩ Ξ_s ∩ Q`). It is of type B if
`u ∉ T*`.

**Theorem** (`s196_claim4`, discharges the plan's `s196Claim4`). For pairwise disjoint `t`-sets
`T_i ⊆ univ \ Q` (`i ∈ J'`, `m = |J'|`) and `m₀ ≤ m_B`,
`Pr(G1⁻ ∧ all T_i good ∧ 𝒪 ∧ s196TypeB m_B) ≤ Pr(G1⁻) · 2^m (k 2^t t 2^{-(g/2-1)})^{m_B}`.

**Proof** (the book's). Union bound over `I` (`C(m, m_B) ≤ 2^m`) and, for `i ∈ I`, the name
`(u_i, a_i, s_i)` of a witness (`k · 2^t · t` choices). For fixed names (`s196_pr_B_fixed`)
condition, with `s055_pr_condition_mul`, on the arrows with one end in some `T_i`, `i ∈ J'`
(the book's `ξ_i` and `Y`): this fixes the data `(a_w, M_w)` of every `T_i`, so goodness, `𝒪`
and the reserved sets (`s196Name`, `s196ovD`). The witness arrows `E_B = ⋃_i {u_i} ×
(G°_i \ {u_i})` join points of `V°`, so are fresh fair coins: probability `2^{-|E_B|}`. On `𝒪`,
`|E_B| ≥ |I| g - ov(I, (a_i)) - |I| ≥ |I| (g/2 - 1)` (`s196_arrB_card`, through
`s196_union_card`: the second coordinates of `E_B` cover `⋃ G°_i` but for the at most `|I|`
pairs `(u_i, u_i)`).

**Deviations.** The book's bound is under `Pr⁻`; here it is `Pr(G1⁻ ∧ ·) ≤ Pr(G1⁻) c₄`, the same
thing. The witness point `s_i` is counted among the `t` points of `T_i` (it lies in
`Σ_a ⊆ T_i`); the book counts the groups (`k`) instead of `2^t t`. The hypothesis `Even g` is
not used, nor is the disjointness of the `T_i` (all arrows with one end in `T*` are conditioned
on).

**Not formalised** here: the book's specialisation `2^{m'-(m'/2)(3h-3)}` (asymptotic, stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b : ℕ}

/-! ## Named witnesses -/

/-- The deterministic conditions on a name `(a, s)` of a group of `T` with data `D`. -/
def s196Name (Q T : Finset (Fin k)) (j g : ℕ) (D : s172D k) (a : Finset (Fin k)) (s : Fin k) :
    Prop :=
  (∀ w, (D w).2 ⊆ T) ∧ s172G1 T D ∧ s196G2 Q T j g D ∧ a ⊆ T ∧ a ≠ T ∧ s ∈ s172SigA T j D a

lemma s196_res_name {Q T : Finset (Fin k)} {j g : ℕ} {D : s172D k} {a : Finset (Fin k)}
    {s : Fin k} (h : s196Name Q T j g D a s) :
    s196Res Q T j g D a s ⊆ Q ∧ (s196Res Q T j g D a s).card = g ∧
      ∀ v ∈ s196Res Q T j g D a s, (D v).1 = a := by
  obtain ⟨hD, h1, h2, haT, ha, hs⟩ := h
  obtain ⟨hsub, hc⟩ := s196_res_sub hD h1 h2 (mem_powerset.2 haT) ha hs
  refine ⟨fun v hv => ?_, hc, fun v hv => ?_⟩
  · have := hsub hv
    simp only [s196CXQ, mem_inter] at this
    exact this.2
  · have := hsub hv
    simp only [s196CXQ, s172CX, mem_inter, mem_filter] at this
    exact this.1.2.1

/-- The overlap in terms of the data: patterns `(D_i v).1`. -/
def s196ovD (Q : Finset (Fin k)) (I : Finset (Fin b)) (a : Fin b → Finset (Fin k))
    (Dt : Fin b → s172D k) : ℕ :=
  ∑ v ∈ Q, ((I.filter fun i => (Dt i v).1 = a i).card - 1)

lemma s196_ovD_eq {Q : Finset (Fin k)} {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {a : Fin b → Finset (Fin k)} {Dt : Fin b → s172D k} {e : Fin k × Fin k → Bool}
    (hQ : ∀ i ∈ I, Disjoint (Ts i) Q) (hD : ∀ i ∈ I, Dt i = s172Data (Ts i) e) :
    s196ovD Q I a Dt = s196ov Q Ts I a e := by
  unfold s196ovD s196ov
  refine sum_congr rfl fun v hv => ?_
  congr 2
  refine filter_congr fun i hi => ?_
  have hvT : v ∉ Ts i := fun h => disjoint_left.1 (hQ i hi) h hv
  rw [hD i hi, s172Data_out hvT]

lemma s196_union_ov {Q : Finset (Fin k)} {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {j g : ℕ} {Dt : Fin b → s172D k} {a : Fin b → Finset (Fin k)} {s : Fin b → Fin k}
    (h : ∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i)) :
    I.card * g ≤ (I.biUnion fun i => s196Res Q (Ts i) j g (Dt i) (a i) (s i)).card +
      s196ovD Q I a Dt := by
  classical
  unfold s196ovD
  exact s196_union_card I Q _ (fun i v => (Dt i v).1 = a i) g fun i hi =>
    s196_res_name (h i hi)

/-! ## The coordinates fixed by conditioning -/

/-- The arrows with one end in some `T_i`, `i ∈ L`. -/
def s196KJ (L : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)) : Set (Fin k × Fin k) :=
  {x | ∃ i ∈ L, x ∈ s172KT (Ts i)}

lemma s196_mem_KJ {L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {x : Fin k × Fin k}
    {i : Fin b} (hi : i ∈ L) (hx : x ∈ s172KT (Ts i)) : x ∈ s196KJ L Ts := ⟨i, hi, hx⟩

lemma s196_not_mem_KJ {L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} {x : Fin k × Fin k}
    (h : ∀ i ∈ L, x.1 ∉ Ts i ∧ x.2 ∉ Ts i) : x ∈ (s196KJ L Ts)ᶜ := by
  rintro ⟨i, hi, hx⟩
  simp only [s172KT, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact (h i hi).1 h1
  · exact (h i hi).2 h2

lemma s196_G1L_depKJ {J' L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)} :
    Random.DependsOn (s196G1L J' L Ts) (s196KJ L Ts) := fun e e' h => by
  unfold s196G1L
  exact forall₂_congr fun i hi => by
    rw [s172_data_depT (T := Ts i) fun x hx => h x (s196_mem_KJ hi hx)]

/-- The data of the `T_i`, `i ∈ L` (a function of the arrows of `s196KJ L Ts`). -/
def s196DataL (L : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)) (e : Fin k × Fin k → Bool) :
    Fin b → s172D k :=
  fun i => if i ∈ L then s172Data (Ts i) e else fun _ => (∅, ∅)

lemma s196_dataL_congr {L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    (x y : Fin k × Fin k → Bool) (h : ∀ i ∈ s196KJ L Ts, x i = y i) :
    s196DataL L Ts x = s196DataL L Ts y := by
  funext i
  unfold s196DataL
  split_ifs with hi
  · exact s172_data_depT fun z hz => h z (s196_mem_KJ hi hz)
  · rfl

lemma s196_dataL_of {L : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {e : Fin k × Fin k → Bool} {i : Fin b} (hi : i ∈ L) :
    s196DataL L Ts e i = s172Data (Ts i) e := by
  simp only [s196DataL, hi, ↓reduceIte]

/-! ## Type B, fixed names -/

/-- The arrows of the type-B witnesses: `⋃_{i ∈ I} {u_i} × (G°_i \ {u_i})`. -/
noncomputable def s196ArrB (Q : Finset (Fin k)) (Ts : Fin b → Finset (Fin k)) (j g : ℕ)
    (I : Finset (Fin b))
    (u : Fin b → Fin k) (a : Fin b → Finset (Fin k)) (s : Fin b → Fin k)
    (Dt : Fin b → s172D k) : Finset (Fin k × Fin k) :=
  I.biUnion fun i => ((s196Res Q (Ts i) j g (Dt i) (a i) (s i)).erase (u i)).image
    fun v => (u i, v)

/-- On `𝒪`: `|E_B| ≥ |I| (g/2 - 1)`. -/
lemma s196_arrB_card {Q : Finset (Fin k)} {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {j g : ℕ} {Dt : Fin b → s172D k} {u : Fin b → Fin k} {a : Fin b → Finset (Fin k)}
    {s : Fin b → Fin k} (h : ∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i))
    (hov : 2 * s196ovD Q I a Dt < I.card * g) :
    I.card * (g / 2 - 1) ≤ (s196ArrB Q Ts j g I u a s Dt).card := by
  classical
  set R : Fin b → Finset (Fin k) := fun i => s196Res Q (Ts i) j g (Dt i) (a i) (s i)
  set A' : Finset (Fin k × Fin k) := I.biUnion fun i => (R i).image fun v => (u i, v)
  have h1 := s196_union_ov h
  have hU : (I.biUnion R).card ≤ A'.card := by
    refine (card_le_card ?_).trans (card_image_le (s := A') (f := Prod.snd))
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact mem_image.2 ⟨(u i, v), mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨v, hvi, rfl⟩⟩, rfl⟩
  have hA : A'.card ≤ (s196ArrB Q Ts j g I u a s Dt).card + I.card := by
    refine (card_le_card (t := s196ArrB Q Ts j g I u a s Dt ∪ I.image fun i => (u i, u i))
      ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    by_cases hvu : v = u i
    · exact mem_union_right _ (mem_image.2 ⟨i, hi, by rw [hvu]⟩)
    · exact mem_union_left _ (mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨v, mem_erase.2 ⟨hvu, hv⟩, rfl⟩⟩)
  have h3 : 2 * (I.card * (g / 2 - 1)) ≤ I.card * g - 2 * I.card := by
    have : 2 * (g / 2 - 1) ≤ g - 2 := by omega
    calc 2 * (I.card * (g / 2 - 1)) = I.card * (2 * (g / 2 - 1)) := by ring
      _ ≤ I.card * (g - 2) := Nat.mul_le_mul_left _ this
      _ = I.card * g - 2 * I.card := by rw [Nat.mul_sub, mul_comm I.card 2]
  have h1' : I.card * g ≤ (I.biUnion R).card + s196ovD Q I a Dt := h1
  omega

/-- **Claim 4 for fixed names.** -/
theorem s196_pr_B_fixed {t j g m₀ : ℕ} {Q : Finset (Fin k)} {J' I : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)} (hT : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q)
    (hIJ : I ⊆ J') (hm : m₀ ≤ I.card)
    (u : Fin b → Fin k) (a : Fin b → Finset (Fin k)) (s : Fin b → Fin k)
    (hu : ∀ i ∈ I, u i ∉ s196Star J' Ts) :
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ ∀ i ∈ I, a i ⊆ Ts i ∧ a i ≠ Ts i ∧
        s i ∈ s172SigA (Ts i) j (s172Data (Ts i) e) (a i) ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) (a i) (s i), v ≠ u i →
          e (u i, v) = false) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * (1 / 2 : ℝ) ^ (I.card * (g / 2 - 1)) := by
  classical
  let G : (Fin b → s172D k) → Prop := fun Dt =>
    (∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i)) ∧ 2 * s196ovD Q I a Dt < I.card * g
  let F : (Fin b → s172D k) → (Fin k × Fin k → Bool) → Prop := fun Dt e =>
    ∀ x ∈ s196ArrB Q Ts j g I u a s Dt, e x = false
  have hF : ∀ Dt, G Dt → Random.DependsOn (F Dt) (s196KJ J' Ts)ᶜ := by
    intro Dt hG e e' h
    change (∀ x ∈ _, _) ↔ (∀ x ∈ _, _)
    refine forall₂_congr fun x hx => ?_
    rw [h x ?_]
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    have hvQ := (s196_res_name (hG.1 i hi)).1 (mem_erase.1 hv).2
    exact s196_not_mem_KJ fun l hl =>
      ⟨s196_not_mem_T hl (hu i hi), fun h' => disjoint_left.1 (hT l hl).2 h' hvQ⟩
  have hε : ∀ Dt, G Dt → pr (1 / 2 : ℝ) (F Dt) ≤ (1 / 2 : ℝ) ^ (I.card * (g / 2 - 1)) := by
    intro Dt hG
    have := pr_allFalse (p := (1 / 2 : ℝ)) (s196ArrB Q Ts j g I u a s Dt)
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
    calc pr (1 / 2 : ℝ) (F Dt) = (1 / 2 : ℝ) ^ (s196ArrB Q Ts j g I u a s Dt).card := this
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (s196_arrB_card hG.1 hG.2)
  have hmain := s055_pr_condition_mul (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (s196G1minus J' Ts) s196_G1L_depKJ (s196DataL J' Ts) s196_dataL_congr G F hF
    (by positivity) hε
  refine le_trans (pr_mono (by norm_num) (by norm_num) ?_) hmain
  rintro e ⟨h1, hgood, hO, hw⟩
  have hgD : ∀ i ∈ I, s196DataL J' Ts e i = s172Data (Ts i) e := fun i hi =>
    s196_dataL_of (hIJ hi)
  refine ⟨h1, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · rw [hgD i hi]
    obtain ⟨ha, hne, hs, -⟩ := hw i hi
    exact ⟨fun w => (s172Data_sub e w).2, (hgood i (hIJ hi)).1, (hgood i (hIJ hi)).2, ha, hne,
      hs⟩
  · rw [s196_ovD_eq (fun i hi => (hT i (hIJ hi)).2) hgD]
    exact hO I hIJ hm a fun i hi => (hw i hi).1
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    rw [hgD i hi] at hv
    exact (hw i hi).2.2.2 v (mem_erase.1 hv).2 (mem_erase.1 hv).1

/-! ## Counting the names -/

lemma s196_card_pi_ite {X : Type*} (I : Finset (Fin b)) (B : Fin b → Finset X)
    (x0 : X) (n : ℕ) (hB : ∀ i ∈ I, (B i).card = n) :
    (Fintype.piFinset fun i => if i ∈ I then B i else {x0}).card = n ^ I.card := by
  rw [Fintype.card_piFinset]
  rw [show (∏ i, (if i ∈ I then B i else {x0}).card) = ∏ i, (if i ∈ I then n else 1) from
    prod_congr rfl fun i _ => by
      split_ifs with hi
      · exact hB i hi
      · exact card_singleton x0]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- **Claim 4** (the plan's `s196Claim4`). -/
theorem s196_claim4 : s196Claim4 := by
  intro k b t j g m₀ mB Q J' Ts hT hdisj _ hmB
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set G := pr (1 / 2 : ℝ) (s196G1minus J' Ts)
  have hG0 : 0 ≤ G := pr_nonneg hhalf hhalf1 _
  have hc4 : 0 ≤ s196c4 k J'.card t g mB := by unfold s196c4; positivity
  rcases Nat.eq_zero_or_pos mB with h0 | hmB1
  · subst h0
    simp only [s196c4, pow_zero, mul_one]
    calc _ ≤ G := pr_mono hhalf hhalf1 fun e h => h.1
      _ ≤ G * 2 ^ J'.card := le_mul_of_one_le_right hG0 (one_le_pow₀ (by norm_num))
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    refine le_trans (pr_mono (B := fun _ => False) hhalf hhalf1 ?_) ?_
    · rintro e ⟨-, -, -, I, -, hI, hB⟩
      obtain ⟨i, hi⟩ := card_pos.1 (hI ▸ hmB1)
      obtain ⟨u, -⟩ := hB i hi
      exact u.elim0
    · rw [pr_false]; exact mul_nonneg hG0 hc4
  set u0 : Fin k := ⟨0, hk⟩
  set X := Fin k × Finset (Fin k) × Fin k
  let A : Finset (Fin b) → Fin b → Finset X := fun I i =>
    if i ∈ I then univ ×ˢ ((Ts i).powerset ×ˢ Ts i) else {(u0, ∅, u0)}
  let Ev : Finset (Fin b) → (Fin b → X) → (Fin k × Fin k → Bool) → Prop := fun I c e =>
    (∀ i ∈ I, (c i).1 ∉ s196Star J' Ts) ∧ (s196G1minus J' Ts e ∧
      (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧ s196O Q J' Ts g m₀ e ∧
      ∀ i ∈ I, (c i).2.1 ⊆ Ts i ∧ (c i).2.1 ≠ Ts i ∧
        (c i).2.2 ∈ s172SigA (Ts i) j (s172Data (Ts i) e) (c i).2.1 ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) (c i).2.1 (c i).2.2, v ≠ (c i).1 →
          e ((c i).1, v) = false)
  have hsub : ∀ e, (s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ s196TypeB Q J' Ts j g mB e) →
      ∃ I ∈ J'.powersetCard mB, ∃ c ∈ Fintype.piFinset (A I), Ev I c e := by
    rintro e ⟨h1, hgood, hO, I, hIJ, hI, hB⟩
    have hc : ∀ i, ∃ x ∈ A I i, i ∈ I → (x.1 ∉ s196Star J' Ts ∧ x.2.1 ⊆ Ts i ∧
        x.2.1 ≠ Ts i ∧ x.2.2 ∈ s172SigA (Ts i) j (s172Data (Ts i) e) x.2.1 ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) x.2.1 x.2.2, v ≠ x.1 →
          e (x.1, v) = false) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨u, hu, -, a, ha, hne, s, hs, hw⟩ := hB i hi
        have hsT : s ∈ Ts i :=
          s172SigA_sub (fun w => (s172Data_sub e w).2) (hgood i (hIJ hi)).1 hne hs
        refine ⟨(u, a, s), ?_, fun _ => ⟨hu, mem_powerset.1 ha, hne, hs, hw⟩⟩
        simp only [A, hi, ↓reduceIte]
        exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨ha, hsT⟩⟩
      · exact ⟨(u0, ∅, u0), by simp [A, hi], fun h => absurd h hi⟩
    choose c hcA hcP using hc
    exact ⟨I, mem_powersetCard.2 ⟨hIJ, hI⟩, c, Fintype.mem_piFinset.2 hcA,
      fun i hi => (hcP i hi).1, h1, hgood, hO, fun i hi => (hcP i hi).2⟩
  have hterm : ∀ I ∈ J'.powersetCard mB, ∀ c ∈ Fintype.piFinset (A I),
      pr (1 / 2 : ℝ) (Ev I c) ≤ G * (1 / 2 : ℝ) ^ (mB * (g / 2 - 1)) := by
    intro I hI c _
    obtain ⟨hIJ, hIc⟩ := mem_powersetCard.1 hI
    by_cases hu : ∀ i ∈ I, (c i).1 ∉ s196Star J' Ts
    · refine (pr_mono hhalf hhalf1 fun e h => h.2).trans ?_
      have := s196_pr_B_fixed (j := j) (g := g) hT hIJ (hIc ▸ hmB) (fun i => (c i).1)
        (fun i => (c i).2.1) (fun i => (c i).2.2) hu
      rw [hIc] at this
      exact this
    · refine le_trans (pr_mono (B := fun _ => False) hhalf hhalf1 fun e h => hu h.1) ?_
      rw [pr_false]; positivity
  have hcard : ∀ I ∈ J'.powersetCard mB,
      ((Fintype.piFinset (A I)).card : ℝ) = ((k : ℝ) * 2 ^ t * t) ^ mB := by
    intro I hI
    obtain ⟨hIJ, hIc⟩ := mem_powersetCard.1 hI
    rw [s196_card_pi_ite I _ (u0, ∅, u0) (k * (2 ^ t * t)) fun i hi => by
      rw [card_product, card_product, card_univ, Fintype.card_fin, card_powerset,
        (hT i (hIJ hi)).1], hIc]
    push_cast; ring
  have hch : ((J'.card.choose mB : ℕ) : ℝ) ≤ 2 ^ J'.card := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ I ∈ J'.powersetCard mB,
        ∃ c ∈ Fintype.piFinset (A I), Ev I c e) := pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ I ∈ J'.powersetCard mB, ∑ c ∈ Fintype.piFinset (A I), pr (1 / 2 : ℝ) (Ev I c) := by
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun I _ => ?_)
        exact pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ I ∈ J'.powersetCard mB, ∑ _c ∈ Fintype.piFinset (A I),
          G * (1 / 2 : ℝ) ^ (mB * (g / 2 - 1)) :=
        sum_le_sum fun I hI => sum_le_sum fun c hc => hterm I hI c hc
    _ = ∑ _I ∈ J'.powersetCard mB, ((k : ℝ) * 2 ^ t * t) ^ mB *
          (G * (1 / 2 : ℝ) ^ (mB * (g / 2 - 1))) := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_const, nsmul_eq_mul, hcard I hI]
    _ = (J'.card.choose mB : ℝ) * (G * ((k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1)) ^ mB) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_pow, mul_comm mB, pow_mul]
        ring
    _ ≤ 2 ^ J'.card * (G * ((k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1)) ^ mB) :=
        mul_le_mul_of_nonneg_right hch (mul_nonneg hG0 (by positivity))
    _ = G * s196c4 k J'.card t g mB := by unfold s196c4; ring

end Modal
