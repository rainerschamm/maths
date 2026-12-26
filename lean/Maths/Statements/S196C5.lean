import Maths.Statements.S196C4

/-!
# S196, stage 5: Claim 5, witnesses of type A (monograph Theorem 10.25,
`thm:axiom-share-upper`, Step 3 of the proof of (a), Claim 5)

Notation of `S196Plan.lean`, `S196C3Blocks.lean` and `S196C4.lean`. A witness of `¬(G3)` for
`T_i` is of type A if its point `u` lies in `T*`, so in `T_l` for some `l ∈ J'`, `l ≠ i`. The
plan's event `s196TypeA m_A` already contains the choice of the book's `I'`: `m_A` indices `i`
whose witnesses lie in `T_{ι i}` with `ι i ∈ J' \ I` (`s196Quarter`, in `S196Step3.lean`,
produces it).

**Theorem** (`s196_claim5`, discharges the plan's `s196Claim5`). For pairwise disjoint `t`-sets
`T_i ⊆ univ \ Q` (`i ∈ J'`, `m = |J'|`), `m₀ ≤ m_A` and `4 · 2^{-t} m g ≤ 1`,
`Pr(G1⁻ ∧ all T_i good ∧ 𝒪 ∧ s196TypeA m_A) ≤ Pr(G1⁻) · 2^{m+1} (m t² 2^t 2^{-g/2})^{m_A}`.

**Proof** (the book's). Union bound over `I` (`C(m, m_A) ≤ 2^m`) and, for `i ∈ I`, the name
`(u_i, a_i, s_i)` with `u_i ∈ T*` (`m t · 2^t · t` choices). For fixed names
(`s196_pr_A_fixed`), condition (`s055_pr_condition_mul`) on the arrows with one end in some
`T_i`, `i ∈ I` (the book's `ξ_i`, `i ∈ I'`): this fixes (G1⁻ᵢ), goodness of `T_i`, the
overlap of `I` and the reserved sets `G°_i`. What remains (`s196_pr_A_rest`) is (G1⁻ₗ) for
`l ∈ J' \ I` and the absence of the arrows `E_A = ⋃_{i ∈ I} {u_i} × G°_i`, all of which lie in
the blocks `(v, l)` (`v ∈ Q`, `u_i ∈ T_l`, `l ∈ J' \ I`). Per block,
`Pr(¬bad ∧ c given arrows absent) ≤ α (1/(2α))^c` (`s196_pr_notbad_false`), so the
probability is at most `Pr(G1⁻_{J' \ I}) 2^{-|E_A|} α^{-|E_A|}`, with
`|I| g/2 ≤ |E_A| ≤ |I| g` (`s196_arrA_card_ge`, `_le`, the former on `𝒪` through
`s196_union_card`) and `α^{-mg} ≤ 2` (`s196_inv_pow_le_two`).

**Deviations.** The book's `(1-2^{-t})^{-1}` per non-empty set `B_{v,l}` is `α^{-1}` per arrow
here (`α ≥ 1 - 2^{-t}`); the book's `(1-2^{-t})^{-m'g} ≤ e^{2^{1-t}m'g} ≤ 2` is replaced by
Bernoulli's inequality under the plan's hypothesis `4 · 2^{-t} m g ≤ 1`. The witness point
`s_i` is counted among the `t` points of `T_i` and `ι(i)` is not chosen separately (it is the
`l` with `u_i ∈ T_l`), so there are `m t · 2^t t` names per index (the book: `b t 2^t t`).
The hypothesis `Even g` is not used.

**Not formalised** here: the book's specialisation `2^{m'+1-(m'/6) 2.5h}` (asymptotic, stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b : ℕ}

/-- The arrows of the type-A witnesses: `⋃_{i ∈ I} {u_i} × G°_i`. -/
noncomputable def s196ArrA (Q : Finset (Fin k)) (Ts : Fin b → Finset (Fin k)) (j g : ℕ)
    (I : Finset (Fin b)) (u : Fin b → Fin k) (a : Fin b → Finset (Fin k)) (s : Fin b → Fin k)
    (Dt : Fin b → s172D k) : Finset (Fin k × Fin k) :=
  I.biUnion fun i => (s196Res Q (Ts i) j g (Dt i) (a i) (s i)).image fun v => (u i, v)

/-- On `𝒪`: `|E_A| ≥ |I| (g/2)`. -/
lemma s196_arrA_card_ge {Q : Finset (Fin k)} {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {j g : ℕ} {Dt : Fin b → s172D k} {u : Fin b → Fin k} {a : Fin b → Finset (Fin k)}
    {s : Fin b → Fin k} (h : ∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i))
    (hov : 2 * s196ovD Q I a Dt < I.card * g) :
    I.card * (g / 2) ≤ (s196ArrA Q Ts j g I u a s Dt).card := by
  classical
  have h1 := s196_union_ov h
  have hU : (I.biUnion fun i => s196Res Q (Ts i) j g (Dt i) (a i) (s i)).card ≤
      (s196ArrA Q Ts j g I u a s Dt).card := by
    refine (card_le_card ?_).trans (card_image_le (s := s196ArrA Q Ts j g I u a s Dt)
      (f := Prod.snd))
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact mem_image.2 ⟨(u i, v), mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨v, hvi, rfl⟩⟩, rfl⟩
  have h3 : 2 * (I.card * (g / 2)) ≤ I.card * g := by
    calc 2 * (I.card * (g / 2)) = I.card * (2 * (g / 2)) := by ring
      _ ≤ I.card * g := Nat.mul_le_mul_left _ (by omega)
  omega

/-- `|E_A| ≤ |I| g`. -/
lemma s196_arrA_card_le {Q : Finset (Fin k)} {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {j g : ℕ} {Dt : Fin b → s172D k} {u : Fin b → Fin k} {a : Fin b → Finset (Fin k)}
    {s : Fin b → Fin k} (h : ∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i)) :
    (s196ArrA Q Ts j g I u a s Dt).card ≤ I.card * g := by
  classical
  refine card_biUnion_le.trans ?_
  calc ∑ i ∈ I, ((s196Res Q (Ts i) j g (Dt i) (a i) (s i)).image fun v => (u i, v)).card
      ≤ ∑ _i ∈ I, g := sum_le_sum fun i hi =>
        card_image_le.trans (s196_res_name (h i hi)).2.1.le
    _ = I.card * g := by rw [sum_const, smul_eq_mul]

/-- An arrow of a block `(w, l)`, `l ∉ I`, is not fixed by the data of the `T_i`, `i ∈ I`. -/
lemma s196_Kw_notin_KJ {J' I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hIJ : I ⊆ J')
    {l : Fin b} (hl : l ∈ J' \ I) {w : Fin k} (hw : w ∈ univ \ s196Star J' Ts)
    {x : Fin k × Fin k} (hx : x ∈ s172Kw (Ts l) w) : x ∈ (s196KJ I Ts)ᶜ := by
  obtain ⟨hlJ, hlI⟩ := mem_sdiff.1 hl
  refine s196_not_mem_KJ fun i hi => ?_
  have hli : l ≠ i := fun h => hlI (h ▸ hi)
  have hwi : w ∉ Ts i := s196_not_mem_T (hIJ hi) (mem_sdiff.1 hw).2
  have hd := hdisj l hlJ i (hIJ hi) hli
  simp only [s172Kw, Set.mem_ofPred_eq] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hwi, fun h => disjoint_left.1 hd h2 h⟩
  · exact ⟨fun h => disjoint_left.1 hd h1 h, h2 ▸ hwi⟩

/-- **What remains after conditioning**: (G1⁻ₗ) for `l ∈ J' \ I` and no arrow of `E_A`. -/
theorem s196_pr_A_rest {t j g : ℕ} {Q : Finset (Fin k)} {J' I : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)} (hT : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hIJ : I ⊆ J')
    (u : Fin b → Fin k) (a : Fin b → Finset (Fin k)) (s : Fin b → Fin k)
    (hu : ∀ i ∈ I, ∃ l ∈ J' \ I, u i ∈ Ts l) {Dt : Fin b → s172D k}
    (hG : (∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i)) ∧
      2 * s196ovD Q I a Dt < I.card * g)
    (h4 : 4 * (1 / 2 : ℝ) ^ t * J'.card * g ≤ 1) :
    pr (1 / 2 : ℝ) (fun e => s196G1L J' (J' \ I) Ts e ∧
        ∀ x ∈ s196ArrA Q Ts j g I u a s Dt, e x = false) ≤
      pr (1 / 2 : ℝ) (s196G1L J' (J' \ I) Ts) * (2 * (1 / 2 : ℝ) ^ (I.card * (g / 2))) := by
  classical
  have hcard : ∀ i ∈ J', (Ts i).card = t := fun i hi => (hT i hi).1
  set V := univ \ s196Star J' Ts
  set L := J' \ I
  have hL : L ⊆ J' := sdiff_subset
  set A := s196ArrA Q Ts j g I u a s Dt
  set F : Fin k → Fin b → Finset (Fin k × Fin k) := fun w l =>
    A.filter fun x => x.1 ∈ Ts l ∧ x.2 = w
  set E : Fin k → Fin b → (Fin k × Fin k → Bool) → Prop := fun w l e =>
    ¬ s172Bad (Ts l) (s172Data (Ts l) e) w ∧ ∀ x ∈ F w l, e x = false
  have hQV : Q ⊆ V := fun v hv => mem_sdiff.2 ⟨mem_univ _, fun h => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 h
    exact disjoint_left.1 (hT i hi).2 hvi hv⟩
  have hsub : ∀ e, (s196G1L J' L Ts e ∧ ∀ x ∈ A, e x = false) → ∀ w ∈ V, ∀ l ∈ L, E w l e := by
    rintro e ⟨h1, h2⟩ w hw l hl
    exact ⟨(s196_G1L_iff hL e).1 h1 w hw l hl, fun x hx => h2 x (mem_filter.1 hx).1⟩
  have hdep : ∀ w ∈ V, ∀ l ∈ L, Random.DependsOn (E w l) (s172Kw (Ts l) w) :=
    fun w hw l hl e e' h => and_congr (s196_G1L_dep (hL hl) hw e e' h)
      (s196_dep_false (F w l) (fun x hx => Or.inr ⟨(mem_filter.1 hx).2.1,
        (mem_filter.1 hx).2.2⟩) e e' h)
  set β : ℝ := 1 / (2 * s172α t)
  have hα := s196_α_pos t
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by
    have := s196_half_le_α t
    rw [div_le_one (by positivity)]; linarith
  have hc : ∀ w ∈ V, ∀ l ∈ L, pr (1 / 2 : ℝ) (E w l) ≤ s172α t * β ^ (F w l).card :=
    fun w hw l hl => s196_pr_notbad_false (hcard l (hL hl))
      (s196_not_mem_T (hL hl) (mem_sdiff.1 hw).2) (F w l)
  have hcover : A.card ≤ ∑ w ∈ V, ∑ l ∈ L, (F w l).card := by
    refine (card_le_card (t := V.biUnion fun w => L.biUnion fun l => F w l) ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun w _ => card_biUnion_le))
    intro x hx
    obtain ⟨i, hi, hx'⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx'
    obtain ⟨l, hl, hul⟩ := hu i hi
    have hvQ := (s196_res_name (hG.1 i hi)).1 hv
    exact mem_biUnion.2 ⟨v, hQV hvQ, mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨hx, hul, rfl⟩⟩⟩
  have hAle : A.card ≤ J'.card * g :=
    (s196_arrA_card_le hG.1).trans (Nat.mul_le_mul_right _ (card_le_card hIJ))
  have hAge : I.card * (g / 2) ≤ A.card := s196_arrA_card_ge hG.1 hG.2
  have hinv : (1 / s172α t) ^ A.card ≤ 2 := by
    have h1 : (1 : ℝ) ≤ 1 / s172α t := by
      rw [le_div_iff₀ hα, one_mul]; exact (s172α_bounds t).2
    refine (pow_le_pow_right₀ h1 hAle).trans (s196_inv_pow_le_two ?_)
    push_cast
    linarith [mul_assoc (4 * (1 / 2 : ℝ) ^ t) (J'.card : ℝ) (g : ℝ)]
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∀ w ∈ V, ∀ l ∈ L, E w l e) :=
        pr_mono (by norm_num) (by norm_num) hsub
    _ ≤ ∏ w ∈ V, ∏ l ∈ L, s172α t * β ^ (F w l).card :=
        s196_pr_blocks_le hdisj V (fun w hw => (mem_sdiff.1 hw).2) L hL E hdep _ hc
    _ = pr (1 / 2 : ℝ) (s196G1L J' L Ts) * β ^ (∑ w ∈ V, ∑ l ∈ L, (F w l).card) := by
        rw [s196_pr_G1L hcard hdisj hL, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        refine prod_congr rfl fun w _ => ?_
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    _ ≤ pr (1 / 2 : ℝ) (s196G1L J' L Ts) * β ^ A.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0 hβ1 hcover)
          (pr_nonneg (by norm_num) (by norm_num) _)
    _ ≤ pr (1 / 2 : ℝ) (s196G1L J' L Ts) * (2 * (1 / 2 : ℝ) ^ (I.card * (g / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
        have hsplit : β ^ A.card = (1 / s172α t) ^ A.card * (1 / 2 : ℝ) ^ A.card := by
          rw [← mul_pow]; congr 1; simp only [β]; field_simp
        rw [hsplit]
        have h2 : (1 / 2 : ℝ) ^ A.card ≤ (1 / 2 : ℝ) ^ (I.card * (g / 2)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hAge
        have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ A.card := by positivity
        have h5 : (0 : ℝ) ≤ (1 / s172α t) ^ A.card := by positivity
        nlinarith

/-- **Claim 5 for fixed names.** -/
theorem s196_pr_A_fixed {t j g m₀ : ℕ} {Q : Finset (Fin k)} {J' I : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)} (hT : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q)
    (hdisj : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) (hIJ : I ⊆ J')
    (hm : m₀ ≤ I.card) (u : Fin b → Fin k) (a : Fin b → Finset (Fin k)) (s : Fin b → Fin k)
    (hu : ∀ i ∈ I, ∃ l ∈ J' \ I, u i ∈ Ts l) (h4 : 4 * (1 / 2 : ℝ) ^ t * J'.card * g ≤ 1) :
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ ∀ i ∈ I, a i ⊆ Ts i ∧ a i ≠ Ts i ∧
        s i ∈ s172SigA (Ts i) j (s172Data (Ts i) e) (a i) ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) (a i) (s i), v ≠ u i →
          e (u i, v) = false) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * (2 * (1 / 2 : ℝ) ^ (I.card * (g / 2))) := by
  classical
  have hcard : ∀ i ∈ J', (Ts i).card = t := fun i hi => (hT i hi).1
  have hL : J' \ I ⊆ J' := sdiff_subset
  let G : (Fin b → s172D k) → Prop := fun Dt =>
    (∀ i ∈ I, s196Name Q (Ts i) j g (Dt i) (a i) (s i)) ∧ 2 * s196ovD Q I a Dt < I.card * g
  let F : (Fin b → s172D k) → (Fin k × Fin k → Bool) → Prop := fun Dt e =>
    s196G1L J' (J' \ I) Ts e ∧ ∀ x ∈ s196ArrA Q Ts j g I u a s Dt, e x = false
  have hF : ∀ Dt, G Dt → Random.DependsOn (F Dt) (s196KJ I Ts)ᶜ := by
    intro Dt hG
    have hA : Random.DependsOn (s196G1L J' (J' \ I) Ts) (s196KJ I Ts)ᶜ := fun e e' h => by
      rw [s196_G1L_iff hL, s196_G1L_iff hL]
      exact forall₂_congr fun w hw => forall₂_congr fun l hl =>
        s196_G1L_dep (hL hl) hw e e' fun x hx => h x (s196_Kw_notin_KJ hdisj hIJ hl hw hx)
    have hB : Random.DependsOn (fun e => ∀ x ∈ s196ArrA Q Ts j g I u a s Dt, e x = false)
        (s196KJ I Ts)ᶜ := fun e e' h => forall₂_congr fun x hx => by
      rw [h x ?_]
      obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      have hvQ := (s196_res_name (hG.1 i hi)).1 hv
      obtain ⟨l, hl, hul⟩ := hu i hi
      obtain ⟨hlJ, hlI⟩ := mem_sdiff.1 hl
      exact s196_not_mem_KJ fun i' hi' => ⟨fun h' => disjoint_left.1
        (hdisj l hlJ i' (hIJ hi') fun h => hlI (h ▸ hi')) hul h',
        fun h' => disjoint_left.1 (hT i' (hIJ hi')).2 h' hvQ⟩
    exact (hA.and hB).mono (Set.union_subset le_rfl le_rfl)
  have hε : ∀ Dt, G Dt → pr (1 / 2 : ℝ) (F Dt) ≤
      pr (1 / 2 : ℝ) (s196G1L J' (J' \ I) Ts) * (2 * (1 / 2 : ℝ) ^ (I.card * (g / 2))) :=
    fun Dt hG => s196_pr_A_rest hT hdisj hIJ u a s hu hG h4
  have hmain := s055_pr_condition_mul (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (s196G1L J' I Ts) s196_G1L_depKJ (s196DataL I Ts) s196_dataL_congr G F hF
    (mul_nonneg (pr_nonneg (by norm_num) (by norm_num) _) (by positivity)) hε
  have hsplit := s196_pr_G1L_split hcard hdisj hIJ hL disjoint_sdiff
  rw [union_sdiff_of_subset hIJ] at hsplit
  have hJ : pr (1 / 2 : ℝ) (s196G1minus J' Ts) = pr (1 / 2 : ℝ) (s196G1L J' J' Ts) := rfl
  rw [hJ, ← hsplit, mul_assoc]
  refine le_trans (pr_mono (by norm_num) (by norm_num) ?_) hmain
  rintro e ⟨h1, hgood, hO, hw⟩
  have hgD : ∀ i ∈ I, s196DataL I Ts e i = s172Data (Ts i) e := fun i hi => s196_dataL_of hi
  have hname : ∀ i ∈ I, s196Name Q (Ts i) j g (s172Data (Ts i) e) (a i) (s i) := by
    intro i hi
    obtain ⟨ha, hne, hs, -⟩ := hw i hi
    exact ⟨fun w => (s172Data_sub e w).2, (hgood i (hIJ hi)).1, (hgood i (hIJ hi)).2, ha, hne,
      hs⟩
  refine ⟨fun i hi => h1 i (hIJ hi), ⟨fun i hi => ?_, ?_⟩, fun i hi => h1 i (hL hi), ?_⟩
  · rw [hgD i hi]; exact hname i hi
  · rw [s196_ovD_eq (fun i hi => (hT i (hIJ hi)).2) hgD]
    exact hO I hIJ hm a fun i hi => (hw i hi).1
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    rw [hgD i hi] at hv
    have hvQ := (s196_res_name (hname i hi)).1 hv
    obtain ⟨l, hl, hul⟩ := hu i hi
    have hvu : v ≠ u i := by
      rintro rfl
      exact disjoint_left.1 (hT l (hL hl)).2 hul hvQ
    exact (hw i hi).2.2.2 v hv hvu

/-- **Claim 5** (the plan's `s196Claim5`). -/
theorem s196_claim5 : s196Claim5 := by
  intro k b t j g m₀ mA Q J' Ts hT hdisj _ hmA h4
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcardT : ∀ i ∈ J', (Ts i).card = t := fun i hi => (hT i hi).1
  set G := pr (1 / 2 : ℝ) (s196G1minus J' Ts)
  have hG0 : 0 ≤ G := pr_nonneg hhalf hhalf1 _
  have hc5 : 0 ≤ s196c5 J'.card t g mA := by unfold s196c5; positivity
  rcases Nat.eq_zero_or_pos mA with h0 | hmA1
  · subst h0
    simp only [s196c5, pow_zero, mul_one]
    calc _ ≤ G := pr_mono hhalf hhalf1 fun e h => h.1
      _ ≤ G * 2 ^ (J'.card + 1) := le_mul_of_one_le_right hG0 (one_le_pow₀ (by norm_num))
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    refine le_trans (pr_mono (B := fun _ => False) hhalf hhalf1 ?_) ?_
    · rintro e ⟨-, -, -, I, -, hI, ι, hι⟩
      obtain ⟨i, hi⟩ := card_pos.1 (hI ▸ hmA1)
      obtain ⟨-, u, -⟩ := hι i hi
      exact u.elim0
    · rw [pr_false]; exact mul_nonneg hG0 hc5
  set u0 : Fin k := ⟨0, hk⟩
  set X := Fin k × Finset (Fin k) × Fin k
  set Tst := s196Star J' Ts
  let A : Finset (Fin b) → Fin b → Finset X := fun I i =>
    if i ∈ I then Tst ×ˢ ((Ts i).powerset ×ˢ Ts i) else {(u0, ∅, u0)}
  let Ev : Finset (Fin b) → (Fin b → X) → (Fin k × Fin k → Bool) → Prop := fun I c e =>
    (∀ i ∈ I, ∃ l ∈ J' \ I, (c i).1 ∈ Ts l) ∧ (s196G1minus J' Ts e ∧
      (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧ s196O Q J' Ts g m₀ e ∧
      ∀ i ∈ I, (c i).2.1 ⊆ Ts i ∧ (c i).2.1 ≠ Ts i ∧
        (c i).2.2 ∈ s172SigA (Ts i) j (s172Data (Ts i) e) (c i).2.1 ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) (c i).2.1 (c i).2.2, v ≠ (c i).1 →
          e ((c i).1, v) = false)
  have hsub : ∀ e, (s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ s196TypeA Q J' Ts j g mA e) →
      ∃ I ∈ J'.powersetCard mA, ∃ c ∈ Fintype.piFinset (A I), Ev I c e := by
    rintro e ⟨h1, hgood, hO, I, hIJ, hI, ι, hι⟩
    have hc : ∀ i, ∃ x ∈ A I i, i ∈ I → ((∃ l ∈ J' \ I, x.1 ∈ Ts l) ∧ x.2.1 ⊆ Ts i ∧
        x.2.1 ≠ Ts i ∧ x.2.2 ∈ s172SigA (Ts i) j (s172Data (Ts i) e) x.2.1 ∧
        ∀ v ∈ s196Res Q (Ts i) j g (s172Data (Ts i) e) x.2.1 x.2.2, v ≠ x.1 →
          e (x.1, v) = false) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨hl, u, hu, -, a, ha, hne, s, hs, hw⟩ := hι i hi
        have hsT : s ∈ Ts i :=
          s172SigA_sub (fun w => (s172Data_sub e w).2) (hgood i (hIJ hi)).1 hne hs
        have huT : u ∈ Tst := s196_mem_star (mem_sdiff.1 hl).1 hu
        refine ⟨(u, a, s), ?_, fun _ => ⟨⟨ι i, hl, hu⟩, mem_powerset.1 ha, hne, hs, hw⟩⟩
        simp only [A, hi, ↓reduceIte]
        exact mem_product.2 ⟨huT, mem_product.2 ⟨ha, hsT⟩⟩
      · exact ⟨(u0, ∅, u0), by simp [A, hi], fun h => absurd h hi⟩
    choose c hcA hcP using hc
    exact ⟨I, mem_powersetCard.2 ⟨hIJ, hI⟩, c, Fintype.mem_piFinset.2 hcA,
      fun i hi => (hcP i hi).1, h1, hgood, hO, fun i hi => (hcP i hi).2⟩
  have hterm : ∀ I ∈ J'.powersetCard mA, ∀ c ∈ Fintype.piFinset (A I),
      pr (1 / 2 : ℝ) (Ev I c) ≤ G * (2 * (1 / 2 : ℝ) ^ (mA * (g / 2))) := by
    intro I hI c _
    obtain ⟨hIJ, hIc⟩ := mem_powersetCard.1 hI
    by_cases hu : ∀ i ∈ I, ∃ l ∈ J' \ I, (c i).1 ∈ Ts l
    · refine (pr_mono hhalf hhalf1 fun e h => h.2).trans ?_
      have := s196_pr_A_fixed (j := j) (g := g) hT hdisj hIJ (hIc ▸ hmA) (fun i => (c i).1)
        (fun i => (c i).2.1) (fun i => (c i).2.2) hu h4
      rw [hIc] at this
      exact this
    · refine le_trans (pr_mono (B := fun _ => False) hhalf hhalf1 fun e h => hu h.1) ?_
      rw [pr_false]; positivity
  have hcard : ∀ I ∈ J'.powersetCard mA,
      ((Fintype.piFinset (A I)).card : ℝ) = ((J'.card : ℝ) * t * t * 2 ^ t) ^ mA := by
    intro I hI
    obtain ⟨hIJ, hIc⟩ := mem_powersetCard.1 hI
    rw [s196_card_pi_ite I _ (u0, ∅, u0) (J'.card * t * (2 ^ t * t)) fun i hi => by
      rw [card_product, card_product, card_powerset, (hT i (hIJ hi)).1,
        s196_card_star hcardT hdisj], hIc]
    push_cast; ring
  have hch : ((J'.card.choose mA : ℕ) : ℝ) ≤ 2 ^ J'.card := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ I ∈ J'.powersetCard mA,
        ∃ c ∈ Fintype.piFinset (A I), Ev I c e) := pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ I ∈ J'.powersetCard mA, ∑ c ∈ Fintype.piFinset (A I), pr (1 / 2 : ℝ) (Ev I c) := by
        refine (pr_exists_le hhalf hhalf1 _ _).trans (sum_le_sum fun I _ => ?_)
        exact pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ I ∈ J'.powersetCard mA, ∑ _c ∈ Fintype.piFinset (A I),
          G * (2 * (1 / 2 : ℝ) ^ (mA * (g / 2))) :=
        sum_le_sum fun I hI => sum_le_sum fun c hc => hterm I hI c hc
    _ = ∑ _I ∈ J'.powersetCard mA, ((J'.card : ℝ) * t * t * 2 ^ t) ^ mA *
          (G * (2 * (1 / 2 : ℝ) ^ (mA * (g / 2)))) := by
        refine sum_congr rfl fun I hI => ?_
        rw [sum_const, nsmul_eq_mul, hcard I hI]
    _ = (J'.card.choose mA : ℝ) * (G * (2 *
          ((J'.card : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2)) ^ mA)) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_pow, mul_comm mA, pow_mul]
        ring
    _ ≤ 2 ^ J'.card * (G * (2 *
          ((J'.card : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2)) ^ mA)) :=
        mul_le_mul_of_nonneg_right hch (mul_nonneg hG0 (by positivity))
    _ = G * s196c5 J'.card t g mA := by unfold s196c5; ring

end Modal
