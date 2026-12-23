import Maths.Random.S121Gen

/-!
# S121/S123, part 2: the close pairs, generically

The close pairs of Theorems 121 and 123 (book: appendix A1, "The close pairs"). Fix a
configuration `ω` and a *matching* `σ : Fin 3 → Fin 4`: the core set `i` of a second
configuration `ω'` is compared with the set `ω (σ i)` (`σ = id` in Theorem 123; in Theorem 121
the three rotations of the cycle). The *new* points of core set `i` are `ω' i \ ω (σ i)`
(`s121New`). The cost of a new point is weighted by `βu` if it lies in the configuration `ω` and
by `βa` otherwise (`s121Wt`, the product of the weights of the new points).

`s121_close_sum`: suppose

* the core of a good configuration determines it (`hdet`; the book: `T' = Z(J') \ ...`),
* the forbidden core arrows `K(ω')` (pairs `Pc` among the core sets) are absent when `G_ω'`
  holds (`hK`),
* a close `ω'` without new points is `ω` itself whenever `G_ω ∧ G_ω'` holds (`hsame`),
* **the cost bound** (`hcost`, the statement's own combinatorics): for close `ω'` with a new
  point, `q^{|K(ω') \ A(ω)|} ≤ ∏_{new z} (βu or βa)`.

Then the close pairs of `ω` contribute at most
`Pr(G_ω) + q^{|A|} e₀^{n-u-c} · 24 M^E (M W)`, with `W = n βa + u βu`, `c` the total size of the
core, `M ≥ |ω (σ i)|` and `|ω (σ i)| ≤ |ω' i| + e_i`, `E = ∑ e_i`, provided `M W ≤ 1/2`.

The proof is the book's: the sum over the pendant set `T'` is over disjoint events
(`s121_sum_pr_le`); for the core `(ω' 0, ω' 1, ω' 2)` the device of Theorem 79
(`s079_pr_close_le`: drop the requirements of the points of `U ∪ U'`) gives
`q^{|A ∪ K|} e₀^{n - u - c}`; the sum over the cores is a union bound over the core set `i₀` with
a new point, and for each core set the sum over its choices is `s093_sum_sets_le`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The core of a configuration. -/
def s121core (ω : Fin 4 → Finset (Fin n)) : Fin 3 → Finset (Fin n) := fun i => ω i.castSucc

/-- The new points of core set `i` of `c`, compared with `ω (σ i)`. -/
def s121New (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4) (c : Fin 3 → Finset (Fin n))
    (i : Fin 3) : Finset (Fin n) :=
  c i \ ω (σ i)

/-- The weight of a point. -/
noncomputable def s121wt (U : Finset (Fin n)) (βa βu : ℝ) (z : Fin n) : ℝ :=
  if z ∈ U then βu else βa

/-- The product of the weights of the new points. -/
noncomputable def s121Wt (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4)
    (c : Fin 3 → Finset (Fin n)) (βa βu : ℝ) : ℝ :=
  ∏ i, ∏ z ∈ s121New ω σ c i, s121wt (s062U ω) βa βu z

lemma s121wt_nonneg {U : Finset (Fin n)} {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) (z : Fin n) :
    0 ≤ s121wt U βa βu z := by
  unfold s121wt; split_ifs <;> assumption

lemma s121Wt_nonneg (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4) (c : Fin 3 → Finset (Fin n))
    {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) : 0 ≤ s121Wt ω σ c βa βu :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => s121wt_nonneg ha hu _

/-- **Disjoint events**: if at most one of the events `B ω'` holds at a time and each implies
`E`, then `∑ Pr(A ∧ B ω') ≤ Pr(A ∧ E)`. -/
lemma s121_sum_pr_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {α : Type*} (F : Finset α)
    (A E : (Fin n × Fin n → Bool) → Prop) (B : α → (Fin n × Fin n → Bool) → Prop)
    (huniq : ∀ x, ∀ a ∈ F, ∀ b ∈ F, B a x → B b x → a = b)
    (hE : ∀ x, ∀ a ∈ F, B a x → E x) :
    ∑ a ∈ F, pr p (fun x => A x ∧ B a x) ≤ pr p (fun x => A x ∧ E x) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt p x := Finset.prod_nonneg fun i _ => af_nonneg hp hp1 _
  by_cases h : ∃ a ∈ F, A x ∧ B a x
  · obtain ⟨a, ha, hA, hB⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [hA, hB, hE x a ha hB]
    · intro b hb hba
      have : ¬ (A x ∧ B b x) := fun h' => hba (huniq x b hb a ha h'.2 hB)
      simp [this]
  · push Not at h
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun a ha => ?_)) ?_
    · have : ¬ (A x ∧ B a x) := fun h' => h a ha h'.1 h'.2
      simp only [this, ite_false]
    · split_ifs <;> linarith

/-- A sum over the elements satisfying one of finitely many conditions. -/
lemma s121_sum_exists_le {α : Type*} (F : Finset α) (Q : Fin 3 → α → Prop)
    [∀ i, DecidablePred (Q i)] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ F.filter (fun a => ∃ i, Q i a), g a ≤ ∑ i, ∑ a ∈ F.filter (Q i), g a := by
  classical
  calc ∑ a ∈ F.filter (fun a => ∃ i, Q i a), g a
      ≤ ∑ a ∈ F.filter (fun a => ∃ i, Q i a), ∑ i, (if Q i a then g a else 0) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨i, hi⟩ := (mem_filter.1 ha).2
        calc g a = if Q i a then g a else 0 := by simp [hi]
          _ ≤ ∑ j, (if Q j a then g a else 0) :=
            Finset.single_le_sum (f := fun j => if Q j a then g a else 0)
              (fun j _ => by split_ifs <;> simp [hg a]) (mem_univ i)
    _ ≤ ∑ a ∈ F, ∑ i, (if Q i a then g a else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
          Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hg a]
    _ = ∑ i, ∑ a ∈ F.filter (Q i), g a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]

/-- The sum over one core set. -/
lemma s121_sum_one (X : Finset (Fin n)) (k e m₀ M : ℕ) (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hX : X.card ≤ k + e) (hXM : X.card ≤ M) (hM : 1 ≤ M) {W : ℝ}
    (hW : ∑ v ∈ univ \ X, w v ≤ W) (hMW : (M : ℝ) * W ≤ 1 / 2) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => m₀ ≤ (S' \ X).card),
      ∏ v ∈ S' \ X, w v ≤ 2 * (M : ℝ) ^ e * ((M : ℝ) * W) ^ m₀ := by
  have hW0 : 0 ≤ ∑ v ∈ univ \ X, w v := Finset.sum_nonneg fun v _ => hw v
  have hfilt : (powersetCard k (univ : Finset (Fin n))).filter (fun S' => m₀ ≤ (S' \ X).card) =
      (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => m₀ ≤ (S' \ X).card ∧ (S' \ X).card ≤ k) := by
    refine Finset.filter_congr fun S' hS' => ?_
    have : (S' \ X).card ≤ k := by
      rw [← (mem_powersetCard.1 hS').2]; exact card_le_card sdiff_subset
    simp [this]
  rw [hfilt]
  refine (s093_sum_sets_le X k e m₀ k M w hw hX hXM hM).trans ?_
  have hM0 : (0 : ℝ) ≤ M := by positivity
  refine (s093_geom_le hM0 hW0 ((mul_le_mul_of_nonneg_left hW hM0).trans hMW) m₀ k e).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hW hM0) _) (by positivity)

/-- `∑_v wt(v) ≤ n βa + |U| βu`. -/
lemma s121_sum_wt_le (U X : Finset (Fin n)) {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) :
    ∑ v ∈ univ \ X, s121wt U βa βu v ≤ n * βa + U.card * βu := by
  calc ∑ v ∈ univ \ X, s121wt U βa βu v ≤ ∑ v, s121wt U βa βu v :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => s121wt_nonneg ha hu v
    _ ≤ ∑ v, (βa + if v ∈ U then βu else 0) :=
        Finset.sum_le_sum fun v _ => by unfold s121wt; split_ifs <;> linarith
    _ = n * βa + U.card * βu := by
        rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        simp

/-- **The sum over the cores** with a new point in some core set. -/
theorem s121_sum_cores (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4) (s : Fin 4 → ℕ)
    {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu) (M : ℕ) (hM : 1 ≤ M) (e : Fin 3 → ℕ)
    (he : ∀ i, (ω (σ i)).card ≤ s i.castSucc + e i) (hXM : ∀ i, (ω (σ i)).card ≤ M)
    (hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2) :
    ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
        (fun c => ∃ i, (s121New ω σ c i).Nonempty), s121Wt ω σ c βa βu ≤
      24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu)) := by
  classical
  set W := (n : ℝ) * βa + (s062U ω).card * βu
  have hW0 : 0 ≤ W := by positivity
  refine (s121_sum_exists_le _ (fun i c => (s121New ω σ c i).Nonempty) _
    (fun c => s121Wt_nonneg ω σ c ha hu)).trans ?_
  -- one term for each `i₀`
  have hone : ∀ i₀ : Fin 3, ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
      powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
        (fun c => (s121New ω σ c i₀).Nonempty),
      s121Wt ω σ c βa βu ≤ 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
    intro i₀
    have hset : (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
        (fun c => (s121New ω σ c i₀).Nonempty) = Fintype.piFinset (fun i =>
          (powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card)) := by
      ext c
      rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      simp only [Finset.mem_filter, s121New]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨h1 i, ?_⟩
        split_ifs with h
        · subst h; exact card_pos.2 h2
        · exact Nat.zero_le _
      · intro h
        refine ⟨fun i => (h i).1, ?_⟩
        have := (h i₀).2
        simp only [ite_true] at this
        exact card_pos.1 this
    rw [hset]
    unfold s121Wt s121New
    rw [← Finset.prod_univ_sum (t := fun i =>
          (powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card))
      (f := fun i S' => ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z)]
    have hfac : ∀ i, ∑ S' ∈ (powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card),
          ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z ≤
        2 * (M : ℝ) ^ e i * ((M : ℝ) * W) ^ (if i = i₀ then 1 else 0) :=
      fun i => s121_sum_one (ω (σ i)) (s i.castSucc) (e i) _ M _
        (fun v => s121wt_nonneg ha hu v) (he i) (hXM i) hM
        (s121_sum_wt_le (s062U ω) (ω (σ i)) ha hu) hMW
    calc ∏ i, ∑ S' ∈ (powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
          (fun S' => (if i = i₀ then 1 else 0) ≤ (S' \ ω (σ i)).card),
          ∏ z ∈ S' \ ω (σ i), s121wt (s062U ω) βa βu z
        ≤ ∏ i : Fin 3, (2 * (M : ℝ) ^ e i * ((M : ℝ) * W) ^ (if i = i₀ then 1 else 0)) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun S' _ =>
            Finset.prod_nonneg fun z _ => s121wt_nonneg ha hu z) fun i _ => hfac i
      _ = 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
          rw [Fin.prod_univ_three, Fin.sum_univ_three]
          fin_cases i₀ <;> simp <;> ring
  calc ∑ i, ∑ c ∈ (Fintype.piFinset fun i : Fin 3 =>
        powersetCard (s i.castSucc) (univ : Finset (Fin n))).filter
          (fun c => (s121New ω σ c i).Nonempty), s121Wt ω σ c βa βu
      ≤ ∑ _i : Fin 3, 8 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = 24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * W) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin]; ring

/-- `pr` of an impossible event. -/
lemma s121_pr_false (A : (Fin n × Fin n → Bool) → Prop) (h : ∀ x, ¬ A x) : pr p A = 0 := by
  unfold pr
  exact Finset.sum_eq_zero fun x _ => by simp [h x]

/-- **The close pairs.** -/
theorem s121_close_sum (P : Fin 4 → Fin 4 × Fin 4) (Pc : Fin 3 → Fin 3 × Fin 3)
    (s : Fin 4 → ℕ) (hp : 0 ≤ p) (hp1 : p ≤ 1) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (σ : Fin 3 → Fin 4)
    (cl : (Fin 4 → Finset (Fin n)) → Prop) [DecidablePred cl]
    (hK : ∀ ω' ∈ s062Cfg n s, ∀ x, s121Good P ω' x →
      ∀ i ∈ s120Forb Pc (s121core ω'), x i = false)
    (hdet : ∀ ω' ∈ s062Cfg n s, ∀ ω'' ∈ s062Cfg n s, ∀ x, s121Good P ω' x →
      s121Good P ω'' x → s121core ω' = s121core ω'' → ω' = ω'')
    (hsame : ∀ ω' ∈ s062Cfg n s, cl ω' → (∀ i, s121New ω σ (s121core ω') i = ∅) →
      ∀ x, s121Good P ω x → s121Good P ω' x → ω' = ω)
    {βa βu : ℝ} (ha : 0 ≤ βa) (hu : 0 ≤ βu)
    (hcost : ∀ ω' ∈ s062Cfg n s, cl ω' → (∃ i, (s121New ω σ (s121core ω') i).Nonempty) →
      (1 - p) ^ (s120Forb Pc (s121core ω') \ s120Forb P ω).card ≤
        s121Wt ω σ (s121core ω') βa βu)
    (M : ℕ) (hM : 1 ≤ M) (e : Fin 3 → ℕ)
    (he : ∀ i, (ω (σ i)).card ≤ s i.castSucc + e i) (hXM : ∀ i, (ω (σ i)).card ≤ M)
    (hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2) :
    ∑ ω' ∈ (s062Cfg n s).filter cl, pr p (fun x => s121Good P ω x ∧ s121Good P ω' x) ≤
      pr p (s121Good P ω) + (1 - p) ^ (s120Forb P ω).card *
        s062e0 (1 - p) s s121rq ^ (n - (∑ a, s a + ∑ i : Fin 3, s i.castSucc)) *
        (24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu))) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q s s121rq with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg hq0 hq1 _ _
  have he01 : e0 ≤ 1 := s062e0_le_one hq0 hq1 _ _
  set C := (s062Cfg n s).filter cl
  set Nw : (Fin 4 → Finset (Fin n)) → Prop :=
    fun ω' => ∃ i, (s121New ω σ (s121core ω') i).Nonempty
  set f := fun ω' => pr p (fun x => s121Good P ω x ∧ s121Good P ω' x)
  rw [← Finset.sum_filter_add_sum_filter_not C Nw]
  -- no new point: only `ω` itself
  have h0 : ∑ ω' ∈ C.filter (fun ω' => ¬ Nw ω'), f ω' ≤ pr p (s121Good P ω) := by
    have hle : ∀ ω' ∈ C.filter (fun ω' => ¬ Nw ω'),
        f ω' ≤ if ω' = ω then pr p (s121Good P ω) else 0 := by
      intro ω' hω'
      simp only [C, Nw, mem_filter, not_exists, not_nonempty_iff_eq_empty] at hω'
      split_ifs with h
      · exact pr_mono hp hp1 fun x hx => hx.1
      · refine le_of_eq (s121_pr_false _ fun x hx => h ?_)
        exact hsame ω' hω'.1.1 hω'.1.2 hω'.2 x hx.1 hx.2
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact pr_nonneg hp hp1 _
  -- with a new point: by the core
  set C1 := C.filter Nw
  set T3 := Fintype.piFinset fun i : Fin 3 =>
    powersetCard (s i.castSucc) (univ : Finset (Fin n))
  have hcore_mem : ∀ ω' ∈ s062Cfg n s, s121core ω' ∈ T3 := fun ω' hω' => by
    rw [Fintype.mem_piFinset]; intro i
    exact mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hω').1 _⟩
  set Z := (1 - p) ^ (s120Forb P ω).card * e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s i.castSucc))
  have hZ0 : 0 ≤ Z := by positivity
  have hfib : ∀ c ∈ C1.image s121core, ∑ ω' ∈ C1.filter (fun ω' => s121core ω' = c), f ω' ≤
      Z * s121Wt ω σ c βa βu := by
    intro c hc
    obtain ⟨ω₁, hω₁, rfl⟩ := mem_image.1 hc
    have hω₁' : ω₁ ∈ s062Cfg n s ∧ cl ω₁ ∧ Nw ω₁ := by
      simp only [C1, C, mem_filter] at hω₁; exact ⟨hω₁.1.1, hω₁.1.2, hω₁.2⟩
    set K := s120Forb Pc (s121core ω₁)
    have h1 := s121_sum_pr_le hp hp1 (C1.filter (fun ω' => s121core ω' = s121core ω₁))
      (s121Good P ω) (fun x => ∀ i ∈ K, x i = false) (fun ω' => s121Good P ω')
      (fun x a ha b hb hxa hxb => by
        simp only [C1, C, mem_filter] at ha hb
        exact hdet a ha.1.1.1 b hb.1.1.1 x hxa hxb (ha.2.trans hb.2.symm))
      (fun x a ha hxa => by
        simp only [C1, C, mem_filter] at ha
        have := hK a ha.1.1.1 x hxa
        rw [ha.2] at this
        exact this)
    refine h1.trans ?_
    -- the device
    set S' := univ.biUnion (s121core ω₁)
    have hKS : K ⊆ S' ×ˢ S' := by
      rintro ⟨u, v⟩ h
      simp only [K, s120Forb, mem_biUnion, mem_univ, true_and, mem_product] at h
      obtain ⟨e', hu', hv'⟩ := h
      simp only [S', mem_product, mem_biUnion, mem_univ, true_and]
      exact ⟨⟨_, hu'⟩, ⟨_, hv'⟩⟩
    have h2 := s079_pr_close_le hp hp1 hω s121_rq_inj (s121_forb_sub (P := P) ω)
      (G := s121Good P ω) (fun x hG i hi => hG.1.1 i hi) (fun x hG v hv => s121_good_E hG hv)
      S' K hKS
    refine h2.trans ?_
    -- `|A ∪ K| = |A| + |K \ A|`
    have hAK : (s120Forb P ω ∪ K).card = (s120Forb P ω).card + (K \ s120Forb P ω).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    -- the exponent of `e₀`
    have hS'c : S'.card ≤ ∑ i : Fin 3, s i.castSucc := by
      refine (card_biUnion_le).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      exact (s062_mem_cfg.1 hω₁'.1).1 _
    have hexp : n - (∑ a, s a + ∑ i : Fin 3, s i.castSucc) ≤
        (univ \ (s062U ω ∪ S')).card := by
      have h3 : (s062U ω ∪ S').card ≤ ∑ a, s a + ∑ i : Fin 3, s i.castSucc := by
        refine (card_union_le _ _).trans ?_
        rw [s062_card_U hω]; omega
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have he' : e0 ^ (univ \ (s062U ω ∪ S')).card ≤
        e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s i.castSucc)) :=
      pow_le_pow_of_le_one he00 he01 hexp
    have hc := hcost ω₁ hω₁'.1 hω₁'.2.1 hω₁'.2.2
    rw [hAK, pow_add]
    calc (1 - p) ^ (s120Forb P ω).card * (1 - p) ^ (K \ s120Forb P ω).card *
          s062e0 (1 - p) s s121rq ^ (univ \ (s062U ω ∪ S')).card
        ≤ (1 - p) ^ (s120Forb P ω).card * s121Wt ω σ (s121core ω₁) βa βu *
          e0 ^ (n - (∑ a, s a + ∑ i : Fin 3, s i.castSucc)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) he'
            (by positivity) (by
              have := s121Wt_nonneg ω σ (s121core ω₁) ha hu; positivity)
      _ = Z * s121Wt ω σ (s121core ω₁) βa βu := by ring
  have h1 : ∑ ω' ∈ C1, f ω' ≤ Z * ∑ c ∈ C1.image s121core, s121Wt ω σ c βa βu := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun ω' h => mem_image_of_mem s121core h),
      Finset.mul_sum]
    exact Finset.sum_le_sum hfib
  have hsub : C1.image s121core ⊆ T3.filter
      (fun c => ∃ i, (s121New ω σ c i).Nonempty) := by
    intro c hc
    obtain ⟨ω₁, hω₁, rfl⟩ := mem_image.1 hc
    simp only [C1, C, mem_filter] at hω₁
    exact mem_filter.2 ⟨hcore_mem ω₁ hω₁.1.1, hω₁.2⟩
  have h2 : ∑ c ∈ C1.image s121core, s121Wt ω σ c βa βu ≤
      24 * (M : ℝ) ^ (∑ i, e i) * ((M : ℝ) * (n * βa + (s062U ω).card * βu)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
      s121Wt_nonneg ω σ c ha hu).trans (s121_sum_cores ω σ s ha hu M hM e he hXM hMW)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hZ0)
  change ∑ ω' ∈ C.filter Nw, f ω' + ∑ ω' ∈ C.filter (fun ω' => ¬ Nw ω'), f ω' ≤ _
  linarith

end Modal.Random
