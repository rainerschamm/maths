import Maths.Statements.S196C1Pools

/-!
# S196, stage 4: Step 2 and Claim 2 (monograph Theorem 10.25, `thm:axiom-share-upper`, Step 2 of
the proof of (a))

Notation of `S196Plan.lean`: pools `pl : s196Pools k b d`, `V_i = Q ∪ P_i`, `R = univ \ Q`
(`s196Rset`), the event `S_i` (`s196S`), the selected candidate `T_i` (`s196Sel`), trouble
(`s196Trouble R P_i T r`: (B) a `T`-bad point in `R \ P_i`, or (C) `r` points of `R \ P_i` with one
pattern on `T`), good sets (`s196Good`).

* `s196_sel_spec`: if `S` holds, the selected `T` is a `t`-subset of the pool and a candidate.
* `s196_goodOfNoTrouble` (discharges the plan's `s196GoodOfNoTrouble`): for `1 ≤ r`, if `S_i`
  holds and `i` is not in trouble, then `T_i` is a good `t`-subset of `P_i` (the book's
  argument: (G1) from (G1ᵢ) on `V_i` and from no (B) on `R \ P_i`; (G2)(ii) as
  `|U_a| ≤ |U_a ∩ V_i| + |U_a \ V_i| ≤ (j - r) + (r - 1)`).
* Witnesses (`s196Hold`, `s196WitSet`): trouble for `T ⊆ P` gives a witness of the first kind,
  `w ∈ R \ P` with all `t` arrows from `T` to `w` present, or of the second kind, an `r`-set
  `K ⊆ R \ P` whose columns `K × {s}`, `s ∈ T`, are constant (`s196_witness`).
* `s196_pr_hold` (the book's two bullet points): for pairwise disjoint `t`-sets `T_i`, `i ∈ I`,
  and one witness `W i` for each `i`, all witnesses hold with probability at most
  `∏_{i ∈ I} c(W i)`, `c = 2^{-t}` for the first kind and `2^{-(r-1)(t-r)}` for the second.
  The columns of a second-kind witness that contain an arrow fixed by a first-kind witness are
  dropped; there are at most `|K| = r` of them.
* `s196_pr_trouble_fixed`: for fixed `T_i ⊆ P_i`, `|T_i| = t`, `i ∈ I`, all `i ∈ I` are in
  trouble with probability at most `ϱ^{|I|}`, `ϱ = |R| 2^{-t} + |R|^r 2^{-(r-1)(t-r)}` (a union
  bound over the choice of the witnesses).
* `s196_claim2` (**Claim 2**, discharges the plan's `s196Claim2`):
  `Pr(#{i : S_i ∧ trouble_i} ≥ b⁺) ≤ C(b, b⁺) ϱ^{b⁺}`.

**Proof of Claim 2 and deviations.** The book conditions on `𝔖₁` (the arrows inside the pools
and between the pools and `Q`), which fixes the `T_i`, and observes that the arrows of the
witnesses are independent of `𝔖₁`. Here this is `s055_pr_condition_mul` with `K = 𝔖₁`, the
value `g = (T_i)_i` (which depends only on `𝔖₁`, `s196_sel_congr`) and the trouble events for
fixed `T_i` (which depend only on arrows outside `𝔖₁`, `s196_trouble_dep`). The bound is
unconditional (the book's bound holds given `𝔖₁`; the plan asks for the unconditional form).
The second-kind witnesses are counted by `C(|R \ P_i|, r) ≤ |R|^r`; the book's `|R|^r` is kept
in `ϱ`. The hypothesis `r ≤ t` of the plan is not used (with natural subtraction the bound is
valid for all `r`, `t`).

**Not formalised** here: the size of `ϱ` (the book's `ϱ ≤ 2k^{-δ/5}`; stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-! ## The deterministic step -/

/-- If `S` holds, the selected set is a `t`-subset of the pool and a candidate. -/
lemma s196_sel_spec {Q V P : Finset (Fin k)} {t j g r : ℕ} {e : Fin k × Fin k → Bool}
    (h : s196S Q V P t j g r e) :
    s196Sel Q V P t j g r e ∈ P.powersetCard t ∧
      s196Cand Q V (s196Sel Q V P t j g r e) j g r e := by
  obtain ⟨T, hT, hc⟩ := h
  have h' : ∃ T, T ∈ P.powersetCard t ∧ s196Cand Q V T j g r e := ⟨T, hT, hc⟩
  unfold s196Sel s196Choose
  split_ifs with hh
  · exact Classical.choose_spec hh
  · exact absurd h' hh

/-- **Step 2, the deterministic part** (the plan's `s196GoodOfNoTrouble`). -/
theorem s196_goodOfNoTrouble : s196GoodOfNoTrouble := by
  intro k b d pl i t j g r e hr hS hnt
  obtain ⟨hsel, h1, h2⟩ := s196_sel_spec hS
  refine ⟨hsel, ?_, ?_⟩
  · intro w hwT hbad
    by_cases hwV : w ∈ s196V pl i
    · exact h1 w hwV hwT hbad
    · refine hnt (Or.inl ⟨w, ?_, hbad⟩)
      simp only [s196V, mem_union, not_or] at hwV
      simp [s196Rset, hwV.1, hwV.2]
  · intro a ha hne
    obtain ⟨hi, hii⟩ := h2 a ha hne
    refine ⟨hi, ?_⟩
    set T := s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e
    set U := s172U T j (s172Data T e) a
    have hsplit := card_inter_add_card_sdiff U (s196V pl i)
    have hlt : (U \ s196V pl i).card < r := by
      by_contra hc
      push Not at hc
      obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq hc
      apply hnt
      refine Or.inr ⟨K, fun w hw => ?_, hKc, ?_⟩
      · have hwV := (mem_sdiff.1 (hK hw)).2
        simp only [s196V, mem_union, not_or] at hwV
        simp [s196Rset, hwV.1, hwV.2]
      · have hpat : ∀ w ∈ K, s172Pat T e w = a := by
          intro w hw
          have hwU := (mem_sdiff.1 (hK hw)).1
          simp only [U, s172U, mem_filter, mem_sdiff, mem_univ, true_and] at hwU
          rw [s172Data_out hwU.1] at hwU
          exact hwU.2.1
        intro w hw w' hw'
        rw [hpat w hw, hpat w' hw']
    omega

/-! ## Witnesses of trouble -/

/-- The witness events: first kind `inl w` (all arrows from `T` to `w`), second kind `inr K`
(every column `K × {s}`, `s ∈ T`, constant). -/
def s196Hold (T : Finset (Fin k)) (e : Fin k × Fin k → Bool) : Fin k ⊕ Finset (Fin k) → Prop :=
  Sum.elim (fun w => ∀ s ∈ T, e (s, w) = true)
    (fun K => ∀ s ∈ T, ∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s))

/-- The possible witnesses: the points of `R \ P` and the `r`-subsets of `R \ P`. -/
def s196WitSet (R P : Finset (Fin k)) (r : ℕ) : Finset (Fin k ⊕ Finset (Fin k)) :=
  (R \ P).disjSum ((R \ P).powersetCard r)

/-- The probability bound of one witness. -/
noncomputable def s196cw (t r : ℕ) : Fin k ⊕ Finset (Fin k) → ℝ :=
  Sum.elim (fun _ => (1 / 2 : ℝ) ^ t) (fun _ => (1 / 2 : ℝ) ^ ((r - 1) * (t - r)))

/-- Trouble has a witness. -/
lemma s196_witness {R P T : Finset (Fin k)} {r : ℕ} (hTP : T ⊆ P) {e : Fin k × Fin k → Bool}
    (h : s196Trouble R P T r e) : ∃ x ∈ s196WitSet R P r, s196Hold T e x := by
  rcases h with ⟨w, hw, hbad⟩ | ⟨K, hK, hKc, hpat⟩
  · have hwT : w ∉ T := fun h => (mem_sdiff.1 hw).2 (hTP h)
    exact ⟨Sum.inl w, inl_mem_disjSum.2 hw, ((s172_bad_iff hwT e).1 hbad).1⟩
  · refine ⟨Sum.inr K, inr_mem_disjSum.2 (mem_powersetCard.2 ⟨hK, hKc⟩), ?_⟩
    intro s hs x hx y hy
    have := congrArg (s ∈ ·) (hpat x hx y hy)
    simp only [s172Pat, mem_filter, hs, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this

lemma s196_pr_le_one (A : (Fin k × Fin k → Bool) → Prop) : pr (1 / 2 : ℝ) A ≤ 1 := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) A
  have := pr_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun x => ¬ A x)
  linarith

/-- A column `K × {s}` is constant with probability at most `2^{-(|K|-1)}`. -/
lemma s196_pr_col_const (K : Finset (Fin k)) (s : Fin k) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s)) ≤
      (1 / 2 : ℝ) ^ (K.card - 1) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rcases K.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · rw [card_empty, Nat.zero_sub, pow_zero]
    exact s196_pr_le_one _
  · have hsub : ∀ e : Fin k × Fin k → Bool, (∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s)) →
        (∀ x ∈ K, e (x, s) = (fun _ => true) x) ∨ (∀ x ∈ K, e (x, s) = (fun _ => false) x) := by
      intro e h
      cases hb : e (x0, s)
      · exact Or.inr fun x hx => by rw [h x hx x0 hx0, hb]
      · exact Or.inl fun x hx => by rw [h x hx x0 hx0, hb]
    refine (pr_mono hhalf hhalf1 hsub).trans ((pr_or_le hhalf hhalf1 _ _).trans ?_)
    rw [s172_pr_col, s172_pr_col]
    have hc : K.card = K.card - 1 + 1 := by
      have := card_pos.2 ⟨x0, hx0⟩
      omega
    rw [hc, pow_succ, Nat.add_sub_cancel]
    ring_nf
    exact le_refl _

/-! ## The probability of a choice of witnesses -/

section hold

variable {b : ℕ}

/-- The arrows fixed by the witnesses of the first kind. -/
def s196A1 (I : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (W : Fin b → Fin k ⊕ Finset (Fin k)) : Finset (Fin k × Fin k) :=
  I.biUnion fun i => Sum.elim (fun w => (Ts i).image fun s => (s, w)) (fun _ => ∅) (W i)

lemma s196_mem_A1 {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {W : Fin b → Fin k ⊕ Finset (Fin k)} {a : Fin k × Fin k} :
    a ∈ s196A1 I Ts W ↔ ∃ i ∈ I, W i = Sum.inl a.2 ∧ a.1 ∈ Ts i := by
  unfold s196A1
  rw [mem_biUnion]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  obtain ⟨a1, a2⟩ := a
  rcases W i with w | K
  · simp only [Sum.elim_inl, mem_image, Prod.mk.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      exact ⟨rfl, hs⟩
    · rintro ⟨rfl, h⟩
      exact ⟨a1, h, rfl, rfl⟩
  · simp

/-- The columns of a second-kind witness `K` for `T` that contain no fixed arrow are
constant. -/
def s196Col (T : Finset (Fin k)) (A : Finset (Fin k × Fin k)) (e : Fin k × Fin k → Bool) :
    Fin k ⊕ Finset (Fin k) → Prop :=
  Sum.elim (fun _ => True) (fun K => ∀ s ∈ T.filter (fun s => ∀ x ∈ K, (x, s) ∉ A),
    ∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s))

/-- The arrows read by `s196Col`. -/
def s196ColSet (T : Finset (Fin k)) (A : Finset (Fin k × Fin k)) :
    Fin k ⊕ Finset (Fin k) → Set (Fin k × Fin k) :=
  Sum.elim (fun _ => ∅) (fun K => {a | a.1 ∈ K ∧ a.2 ∈ T.filter (fun s => ∀ x ∈ K, (x, s) ∉ A)})

lemma s196_col_dep (T : Finset (Fin k)) (A : Finset (Fin k × Fin k))
    (x : Fin k ⊕ Finset (Fin k)) :
    Random.DependsOn (fun e => s196Col T A e x) (s196ColSet T A x) := by
  intro e e' h
  rcases x with w | K
  · simp [s196Col]
  · simp only [s196Col, Sum.elim_inr]
    refine forall₂_congr fun s hs => forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
    rw [h (x, s) ⟨hx, hs⟩, h (y, s) ⟨hy, hs⟩]

/-- The number of dropped columns is at most `|K|`. -/
lemma s196_card_dropped {I : Finset (Fin b)} {Ts : Fin b → Finset (Fin k)}
    {W : Fin b → Fin k ⊕ Finset (Fin k)}
    (hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Ts i) (Ts i')) (T K : Finset (Fin k)) :
    (T.filter fun s => ¬ ∀ x ∈ K, (x, s) ∉ s196A1 I Ts W).card ≤ K.card := by
  classical
  set E := T.filter fun s => ¬ ∀ x ∈ K, (x, s) ∉ s196A1 I Ts W
  have hex : ∀ s ∈ E, ∃ x ∈ K, (x, s) ∈ s196A1 I Ts W := by
    intro s hs
    have := (mem_filter.1 hs).2
    push Not at this
    exact this
  let f : Fin k → Fin k := fun s =>
    if h : ∃ x ∈ K, (x, s) ∈ s196A1 I Ts W then h.choose else s
  have hf : ∀ s ∈ E, f s ∈ K ∧ (f s, s) ∈ s196A1 I Ts W := by
    intro s hs
    have h := hex s hs
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  refine card_le_card_of_injOn f (fun s hs => (hf s hs).1) ?_
  intro s hs s' hs' heq
  obtain ⟨i1, hi1, hW1, hx1⟩ := s196_mem_A1.1 (hf s hs).2
  obtain ⟨i2, hi2, hW2, hx2⟩ := s196_mem_A1.1 (hf s' hs').2
  simp only at hW1 hx1 hW2 hx2
  rw [heq] at hx1
  by_cases h12 : i1 = i2
  · subst h12
    rw [hW1] at hW2
    exact Sum.inl_injective hW2
  · exact absurd hx2 (disjoint_left.1 (hdisj i1 hi1 i2 hi2 h12) hx1)

/-- **The probability of a choice of witnesses** (the book's two bullet points). -/
theorem s196_pr_hold (I : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (W : Fin b → Fin k ⊕ Finset (Fin k)) {t r : ℕ} (hc : ∀ i ∈ I, (Ts i).card = t)
    (hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Ts i) (Ts i'))
    (hW : ∀ i ∈ I, ∀ K, W i = Sum.inr K → K.card = r) :
    pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Hold (Ts i) e (W i)) ≤
      ∏ i ∈ I, s196cw t r (W i) := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set A := s196A1 I Ts W
  have hsub : ∀ e : Fin k × Fin k → Bool, (∀ i ∈ I, s196Hold (Ts i) e (W i)) →
      (∀ a ∈ A, e a = true) ∧ ∀ i ∈ I, s196Col (Ts i) A e (W i) := by
    intro e h
    refine ⟨fun a ha => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, hWi, ha1⟩ := s196_mem_A1.1 ha
      have := h i hi
      rw [hWi] at this
      exact this a.1 ha1
    · have := h i hi
      rcases hWi : W i with w | K
      · simp [s196Col]
      · rw [hWi] at this
        simp only [s196Col, Sum.elim_inr]
        exact fun s hs => this s (mem_filter.1 hs).1
  have hdep1 : Random.DependsOn (fun e : Fin k × Fin k → Bool => ∀ a ∈ A, e a = true)
      (↑A : Set (Fin k × Fin k)) := fun e e' h =>
    forall₂_congr fun a ha => by rw [h a (mem_coe.2 ha)]
  have hdep2 : Random.DependsOn (fun e => ∀ i ∈ I, s196Col (Ts i) A e (W i))
      (↑A : Set (Fin k × Fin k))ᶜ := by
    intro e e' h
    refine forall₂_congr fun i _ => s196_col_dep (Ts i) A (W i) e e' fun a ha => h a ?_
    rcases hWi : W i with w | K
    · rw [hWi] at ha
      simp [s196ColSet] at ha
    · rw [hWi] at ha
      simp only [s196ColSet, Sum.elim_inr, mem_filter, Set.mem_ofPred_eq] at ha
      exact fun hA => ha.2.2 a.1 ha.1 hA
  have hpr1 : pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ∀ a ∈ A, e a = true) =
      ∏ i ∈ I, Sum.elim (fun _ => (1 / 2 : ℝ) ^ t) (fun _ => 1) (W i) := by
    rw [pr_allTrue]
    have hcard : A.card = ∑ i ∈ I, Sum.elim (fun _ => t) (fun _ => 0) (W i) := by
      simp only [A, s196A1]
      rw [card_biUnion]
      · refine sum_congr rfl fun i hi => ?_
        rcases W i with w | K
        · simp only [Sum.elim_inl]
          rw [card_image_of_injective _ fun s s' h => (Prod.ext_iff.1 h).1, hc i hi]
        · simp
      · intro i hi i' hi' hne
        simp only [Function.onFun]
        rcases W i with w | K
        · rcases W i' with w' | K'
          · simp only [Sum.elim_inl]
            refine disjoint_left.2 fun a ha ha' => ?_
            obtain ⟨s, hs, rfl⟩ := mem_image.1 ha
            obtain ⟨s', hs', he⟩ := mem_image.1 ha'
            have : s' = s := (Prod.ext_iff.1 he).1
            subst this
            exact disjoint_left.1 (hdisj i hi i' hi' hne) hs hs'
          · simp
        · simp
    rw [hcard, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    rcases W i with w | K <;> simp
  have hpr2 : pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Col (Ts i) A e (W i)) ≤
      ∏ i ∈ I, Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) (W i) := by
    rw [pr_forall_finset I (fun i e => s196Col (Ts i) A e (W i))
      (fun i => s196ColSet (Ts i) A (W i))
      (fun i _ => s196_col_dep (Ts i) A (W i))]
    · refine prod_le_prod₀ (fun i _ => pr_nonneg hhalf hhalf1 _) fun i hi => ?_
      rcases hWi : W i with w | K
      · simp only [s196Col, Sum.elim_inl]
        exact s196_pr_le_one _
      · simp only [s196Col, Sum.elim_inr]
        set F := (Ts i).filter fun s => ∀ x ∈ K, (x, s) ∉ A
        rw [pr_forall_finset F (fun s e => ∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s))
          (fun s => {a | a.1 ∈ K ∧ a.2 = s})
          (fun s _ e e' h => forall₂_congr fun x hx => forall₂_congr fun y hy => by
            rw [h (x, s) ⟨hx, rfl⟩, h (y, s) ⟨hy, rfl⟩])
          (fun s _ s' _ hne => Set.disjoint_left.2 fun a h1 h2 => hne (h1.2.symm.trans h2.2))]
        have hK := hW i hi K hWi
        have hcol : ∀ s ∈ F, pr (1 / 2 : ℝ)
            (fun e : Fin k × Fin k → Bool => ∀ x ∈ K, ∀ y ∈ K, e (x, s) = e (y, s)) ≤
            (1 / 2 : ℝ) ^ (r - 1) := fun s _ => hK ▸ s196_pr_col_const K s
        refine (prod_le_prod₀ (fun s _ => pr_nonneg hhalf hhalf1 _) hcol).trans ?_
        rw [prod_const, ← pow_mul]
        refine pow_le_pow_of_le_one hhalf hhalf1 (Nat.mul_le_mul_left _ ?_)
        have h1 : F.card + ((Ts i).filter fun s => ¬ ∀ x ∈ K, (x, s) ∉ A).card = t := by
          rw [← hc i hi]
          exact card_filter_add_card_filter_not _
        have h2 : ((Ts i).filter fun s => ¬ ∀ x ∈ K, (x, s) ∉ A).card ≤ K.card :=
          s196_card_dropped hdisj (Ts i) K
        omega
    · intro i hi i' hi' hne
      refine Set.disjoint_left.2 fun a h1 h2 => ?_
      rcases hWi : W i with w | K
      · rw [hWi] at h1; simp [s196ColSet] at h1
      · rcases hWi' : W i' with w' | K'
        · rw [hWi'] at h2; simp [s196ColSet] at h2
        · rw [hWi] at h1
          rw [hWi'] at h2
          simp only [s196ColSet, Sum.elim_inr, mem_filter, Set.mem_ofPred_eq] at h1 h2
          exact disjoint_left.1 (hdisj i hi i' hi' hne) h1.2.1 h2.2.1
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => (∀ a ∈ A, e a = true) ∧
          ∀ i ∈ I, s196Col (Ts i) A e (W i)) := pr_mono hhalf hhalf1 hsub
    _ = pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ∀ a ∈ A, e a = true) *
          pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Col (Ts i) A e (W i)) :=
        pr_and hdep1 hdep2 disjoint_compl_right
    _ ≤ (∏ i ∈ I, Sum.elim (fun _ => (1 / 2 : ℝ) ^ t) (fun _ => 1) (W i)) *
          ∏ i ∈ I, Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ) ^ ((r - 1) * (t - r)))
            (W i) := by
        rw [hpr1]
        exact mul_le_mul_of_nonneg_left hpr2 (prod_nonneg fun i _ => by
          rcases W i with w | K <;> simp)
    _ = _ := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rcases W i with w | K <;> simp [s196cw]

end hold

/-! ## Trouble for fixed sets -/

section fixed

variable {b d : ℕ}

/-- The sum of the witness bounds over the witnesses of one index. -/
lemma s196_sum_wit (R P : Finset (Fin k)) (t r : ℕ) :
    ∑ x ∈ s196WitSet R P r, s196cw t r x ≤
      (R.card : ℝ) * (1 / 2 : ℝ) ^ t + (R.card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) := by
  rw [s196WitSet, sum_disjSum]
  simp only [s196cw, Sum.elim_inl, Sum.elim_inr, sum_const, card_powersetCard, nsmul_eq_mul]
  have h1 : ((R \ P).card : ℝ) ≤ R.card := by
    exact_mod_cast card_le_card sdiff_subset
  have h2 : (((R \ P).card.choose r : ℕ) : ℝ) ≤ (R.card : ℝ) ^ r := by
    have := (Nat.choose_le_pow (R \ P).card r).trans
      (Nat.pow_le_pow_left (card_le_card sdiff_subset) r)
    exact_mod_cast this
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ ((r - 1) * (t - r)) := by positivity
  have := mul_le_mul_of_nonneg_right h1 h3
  have := mul_le_mul_of_nonneg_right h2 h4
  linarith

/-- **All indices of `I` in trouble, for fixed sets `T_i`**: probability at most `ϱ^{|I|}`. -/
theorem s196_pr_trouble_fixed (pl : s196Pools k b d) (I : Finset (Fin b))
    (Ts : Fin b → Finset (Fin k)) {t r : ℕ} (hTs : ∀ i ∈ I, Ts i ⊆ pl.P i ∧ (Ts i).card = t) :
    pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Trouble (s196Rset pl) (pl.P i) (Ts i) r e) ≤
      ((s196Rset pl).card * (1 / 2 : ℝ) ^ t +
        ((s196Rset pl).card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) ^ I.card := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let A : Fin b → Finset (Fin k ⊕ Finset (Fin k)) := fun i =>
    if i ∈ I then s196WitSet (s196Rset pl) (pl.P i) r else {Sum.inr ∅}
  have hdisj : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (Ts i) (Ts i') := fun i hi i' hi' hne =>
    disjoint_of_subset_left (hTs i hi).1 (disjoint_of_subset_right (hTs i' hi').1
      (pl.disj_P i i' hne))
  have hsub : ∀ e, (∀ i ∈ I, s196Trouble (s196Rset pl) (pl.P i) (Ts i) r e) →
      ∃ W ∈ Fintype.piFinset A, ∀ i ∈ I, s196Hold (Ts i) e (W i) := by
    intro e he
    have : ∀ i, ∃ x ∈ A i, (i ∈ I → s196Hold (Ts i) e x) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨x, hx, hh⟩ := s196_witness (hTs i hi).1 (he i hi)
        exact ⟨x, by simp only [A, hi, ↓reduceIte]; exact hx, fun _ => hh⟩
      · exact ⟨Sum.inr ∅, by simp [A, hi], fun h => absurd h hi⟩
    choose W hWA hWH using this
    exact ⟨W, Fintype.mem_piFinset.2 hWA, fun i hi => hWH i hi⟩
  have hterm : ∀ W ∈ Fintype.piFinset A,
      pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Hold (Ts i) e (W i)) ≤
        ∏ i, (if i ∈ I then s196cw t r (W i) else 1) := by
    intro W hW
    rw [prod_ite_mem, univ_inter]
    refine s196_pr_hold (r := r) I Ts W (fun i hi => (hTs i hi).2) hdisj fun i hi K hK => ?_
    have := Fintype.mem_piFinset.1 hW i
    simp only [A, hi, ↓reduceIte, s196WitSet, hK, inr_mem_disjSum, mem_powersetCard] at this
    exact this.2
  have hfac : ∀ i, ∑ x ∈ A i, (if i ∈ I then s196cw t r x else 1) ≤
      if i ∈ I then ((s196Rset pl).card * (1 / 2 : ℝ) ^ t +
        ((s196Rset pl).card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) else 1 := by
    intro i
    by_cases hi : i ∈ I
    · simp only [A, hi, ↓reduceIte]
      exact s196_sum_wit _ _ t r
    · simp [A, hi]
  calc _ ≤ pr (1 / 2 : ℝ) (fun e => ∃ W ∈ Fintype.piFinset A,
          ∀ i ∈ I, s196Hold (Ts i) e (W i)) := pr_mono hhalf hhalf1 hsub
    _ ≤ ∑ W ∈ Fintype.piFinset A, pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196Hold (Ts i) e (W i)) :=
        pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ W ∈ Fintype.piFinset A, ∏ i, (if i ∈ I then s196cw t r (W i) else 1) :=
        sum_le_sum hterm
    _ = ∏ i, ∑ x ∈ A i, (if i ∈ I then s196cw t r x else 1) :=
        (prod_univ_sum A fun i x => if i ∈ I then s196cw t r x else 1).symm
    _ ≤ ∏ i : Fin b, (if i ∈ I then ((s196Rset pl).card * (1 / 2 : ℝ) ^ t +
          ((s196Rset pl).card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) else 1) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => ?_) fun i _ => hfac i
        split_ifs
        · rcases x with w | K <;> simp [s196cw]
        · norm_num
    _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

end fixed

/-! ## Claim 2 -/

section claim2

variable {b d : ℕ}

/-- The selected set depends only on the arrows of its pool. -/
lemma s196_sel_congr {Q P : Finset (Fin k)} {t j g r : ℕ} {e e' : Fin k × Fin k → Bool}
    (h : ∀ a ∈ s196Kpool Q P, e a = e' a) :
    s196Sel Q (Q ∪ P) P t j g r e = s196Sel Q (Q ∪ P) P t j g r e' := by
  have hfun : (fun T => T ∈ P.powersetCard t ∧ s196Cand Q (Q ∪ P) T j g r e) =
      (fun T => T ∈ P.powersetCard t ∧ s196Cand Q (Q ∪ P) T j g r e') :=
    funext fun T => propext (and_congr_right fun hT => s196_cand_congr subset_union_left
      fun w hw => s196_data_pool (mem_powersetCard.1 hT).1 h hw)
  unfold s196Sel
  rw [hfun]

/-- The arrows between `T ⊆ P_i` and `w ∈ R \ P_i` are not arrows of any pool. -/
lemma s196_Kw_out (pl : s196Pools k b d) {i : Fin b} {T : Finset (Fin k)} (hTP : T ⊆ pl.P i)
    {w : Fin k} (hw : w ∈ s196Rset pl \ pl.P i) :
    s172Kw T w ⊆ (⋃ i', s196Kpool pl.Q (pl.P i'))ᶜ := by
  intro a ha hK
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hK
  have hwQ : w ∉ pl.Q := by
    have := (mem_sdiff.1 hw).1
    simp only [s196Rset, mem_sdiff, mem_univ, true_and] at this
    exact this
  have hwP : w ∉ pl.P i := (mem_sdiff.1 hw).2
  have hPQ := disjoint_left.1 (pl.disj_Q i)
  have hPP : ∀ x, x ∈ pl.P i → x ∈ pl.P i' → i = i' := by
    intro x hx hx'
    by_contra hne
    exact disjoint_left.1 (pl.disj_P i i' hne) hx hx'
  simp only [s172Kw, Set.mem_ofPred_eq] at ha
  simp only [s196Kpool, Set.mem_ofPred_eq] at hi'
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hi'
    have hs := hTP h2
    rcases hi' with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact hwP (hPP _ hs a2 ▸ a1)
    · exact hPQ hs a2
    · exact hwQ a1
  · rw [h2] at hi'
    have hs := hTP h1
    rcases hi' with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact hwP (hPP _ hs a1 ▸ a2)
    · exact hwQ a2
    · exact hPQ hs a1

/-- Trouble for a fixed `T ⊆ P_i` depends only on the arrows outside the pools. -/
lemma s196_trouble_dep (pl : s196Pools k b d) {i : Fin b} {T : Finset (Fin k)}
    (hTP : T ⊆ pl.P i) (r : ℕ) :
    Random.DependsOn (fun e => s196Trouble (s196Rset pl) (pl.P i) T r e)
      (⋃ i', s196Kpool pl.Q (pl.P i'))ᶜ := by
  intro e e' h
  have hd : ∀ w ∈ s196Rset pl \ pl.P i, s172Data T e w = s172Data T e' w := fun w hw =>
    s172_data_dep (fun hT => (mem_sdiff.1 hw).2 (hTP hT)) fun a ha => h a (s196_Kw_out pl hTP hw ha)
  have hp : ∀ w ∈ s196Rset pl \ pl.P i, s172Pat T e w = s172Pat T e' w := by
    intro w hw
    have hwT : w ∉ T := fun hT => (mem_sdiff.1 hw).2 (hTP hT)
    have := congrArg Prod.fst (hd w hw)
    rwa [s172Data_out hwT, s172Data_out hwT] at this
  unfold s196Trouble
  refine or_congr (exists_congr fun w => and_congr_right fun hw => ?_) (exists_congr fun K => ?_)
  · unfold s172Bad
    rw [hd w hw]
  · constructor
    · rintro ⟨hK, hc, hpat⟩
      refine ⟨hK, hc, fun w hw w' hw' => ?_⟩
      rw [← hp w (hK hw), ← hp w' (hK hw')]
      exact hpat w hw w' hw'
    · rintro ⟨hK, hc, hpat⟩
      refine ⟨hK, hc, fun w hw w' hw' => ?_⟩
      rw [hp w (hK hw), hp w' (hK hw')]
      exact hpat w hw w' hw'

open Classical in
/-- **Claim 2** (the plan's `s196Claim2`). -/
theorem s196_claim2 : s196Claim2 := by
  intro k b d pl t j g r bp _
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set R := s196Rset pl
  set ϱ := (R.card : ℝ) * (1 / 2 : ℝ) ^ t + (R.card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))
  have hϱ : 0 ≤ ϱ := by positivity
  set Sel := fun (i : Fin b) e => s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e
  have hI : ∀ I ∈ (univ : Finset (Fin b)).powersetCard bp,
      pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, s196S pl.Q (s196V pl i) (pl.P i) t j g r e ∧
        s196Trouble R (pl.P i) (Sel i e) r e) ≤ ϱ ^ bp := by
    intro I hI
    have hIc := (mem_powersetCard.1 hI).2
    have h := s055_pr_condition_mul hhalf hhalf1 (K := ⋃ i', s196Kpool pl.Q (pl.P i'))
      (fun _ => True) (fun _ _ _ => Iff.rfl) (fun e i => Sel i e)
      (fun e e' h => funext fun i => s196_sel_congr fun a ha =>
        h a (Set.mem_iUnion.2 ⟨i, ha⟩))
      (fun Ts => ∀ i ∈ I, Ts i ⊆ pl.P i ∧ (Ts i).card = t)
      (fun Ts e => ∀ i ∈ I, s196Trouble R (pl.P i) (Ts i) r e)
      (fun Ts hTs => fun e e' h => forall₂_congr fun i hi =>
        s196_trouble_dep pl (hTs i hi).1 r e e' h)
      (pow_nonneg hϱ _)
      (fun Ts hTs => hIc ▸ s196_pr_trouble_fixed pl I Ts hTs)
    rw [pr_true, one_mul] at h
    refine (pr_mono hhalf hhalf1 fun e he => ?_).trans h
    refine ⟨trivial, fun i hi => ?_, fun i hi => (he i hi).2⟩
    exact mem_powersetCard.1 (s196_sel_spec (he i hi).1).1
  have hsub : ∀ e : Fin k × Fin k → Bool, bp ≤ (univ.filter fun i =>
      s196S pl.Q (s196V pl i) (pl.P i) t j g r e ∧ s196Trouble R (pl.P i) (Sel i e) r e).card →
      ∃ I ∈ (univ : Finset (Fin b)).powersetCard bp, ∀ i ∈ I,
        s196S pl.Q (s196V pl i) (pl.P i) t j g r e ∧ s196Trouble R (pl.P i) (Sel i e) r e := by
    intro e he
    obtain ⟨I, hIs, hIc⟩ := exists_subset_card_eq he
    exact ⟨I, mem_powersetCard.2 ⟨subset_univ _, hIc⟩, fun i hi => (mem_filter.1 (hIs hi)).2⟩
  calc _ ≤ _ := pr_mono hhalf hhalf1 hsub
    _ ≤ _ := pr_exists_le hhalf hhalf1 _ _
    _ ≤ ∑ _I ∈ (univ : Finset (Fin b)).powersetCard bp, ϱ ^ bp := sum_le_sum hI
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end claim2

end Modal
