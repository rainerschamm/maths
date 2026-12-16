import Maths.Statements.S217.Structure
import Maths.Random.Indep
import Maths.Random.AlmostSure
import Maths.Random.DaggerSum

/-!
# S217(b): the first-moment bound

For a set `D` of `s ≥ 1` points and two different points `r, b ∉ D`, `F(D, r, b)` is the event: no
arrow
inside `D` (`s²` arrows); none between `r` and `D`, none between `b` and `D` (`4s`); `r → b`; `r ↛
r`;
and no point `v ∉ D ∪ {r, b}` is *bad*, where `v` is bad if `r → v`, `v` has no arrow into `D`, `v`
receives an arrow from `D`, and `v` has an arrow to `r` or to `b`. By (a), if `τ†` is realised then
`F(D, r, b)` holds for some triple (`realises_Fev`). At `p = 1/2`,

  `P(F(D, r, b)) = 2^{-s²-4s-2} (1 - (3/8) 2^{-s} (1 - 2^{-s}))^{n-s-2}`   (`prob_Fev`),

and the union bound over the `C(n,s)(n-s)(n-s-1)` triples gives the sum of the statement.
-/

namespace Modal.S217

open Modal.Random Finset

variable {n : ℕ}

/-- `v` is bad for `(D, r, b)`. -/
def Bad (D : Finset (Fin n)) (r b : Fin n) (E : Config n) (v : Fin n) : Prop :=
  E r v = true ∧ (∀ u ∈ D, E v u = false) ∧ (∃ u ∈ D, E u v = true) ∧
    (E v r = true ∨ E v b = true)

/-- The event `F(D, r, b)`. -/
def Fev (D : Finset (Fin n)) (r b : Fin n) (E : Config n) : Prop :=
  (∀ u ∈ D, ∀ v ∈ D, E u v = false) ∧
  (∀ u ∈ D, E r u = false ∧ E u r = false ∧ E b u = false ∧ E u b = false) ∧
  E r b = true ∧ E r r = false ∧
  ∀ v, v ∉ D → v ≠ r → v ≠ b → ¬ Bad D r b E v

/-- By S217(a): a realisation of `τ†` gives some `F(D, r, b)`. -/
theorem realises_Fev (E : Config n) (h : ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) :
    ∃ D : Finset (Fin n), ∃ r b, D.Nonempty ∧ r ∉ D ∧ b ∉ D ∧ r ≠ b ∧ Fev D r b E := by
  classical
  obtain ⟨V, r, hr⟩ := h
  obtain ⟨hne, hrD, hind, hrD', hloop, ⟨b, hrb, hb⟩, hbD, hb3⟩ := S217a (R := rel E) hr
  set D : Finset (Fin n) := univ.filter fun u => Sat (rel E) V gD1 u
  have hmem : ∀ u, u ∈ D ↔ Sat (rel E) V gD1 u := fun u => by simp [D]
  have hf : ∀ {u v : Fin n}, ¬ rel E u v → E u v = false := fun h => by simpa [rel] using h
  obtain ⟨hbr, hbnD, hbDarr⟩ := hbD b hrb hb
  refine ⟨D, r, b, ?_, fun h => hrD ((hmem r).1 h), fun h => hbnD ((hmem b).1 h), fun h => hbr
      h.symm,
    ?_, ?_, hrb, hf hloop, ?_⟩
  · obtain ⟨u, hu⟩ := hne
    exact ⟨u, (hmem u).2 hu⟩
  · intro u hu v hv
    exact hf (hind u ((hmem u).1 hu) v ((hmem v).1 hv))
  · intro u hu
    have hu' := (hmem u).1 hu
    exact ⟨hf (hrD' u hu').1, hf (hrD' u hu').2, hf (hbDarr u hu').1, hf (hbDarr u hu').2⟩
  · rintro v hvD - - ⟨hrv, hnoD, ⟨u, hu, huv⟩, hvrb⟩
    rcases hb3 b hrb hb v hrv (fun h => hvD ((hmem v).2 h)) with h | h | h
    · obtain ⟨u', hu', hvu'⟩ := h
      have := hnoD u' ((hmem u').2 hu')
      simp [rel, this] at hvu'
    · exact (h u ((hmem u).1 hu)).2 huv
    · rcases hvrb with h' | h'
      · exact h.1 h'
      · exact h.2.1 h'

/-! ## The probability of `F(D, r, b)` at `p = 1/2` -/

section prob

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma dep_allEq (K : Finset ι) (c : Bool) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = c) ↑K := fun x y h => by
  constructor
  · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
  · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi

omit [Fintype ι] [DecidableEq ι] in
lemma dep_someTrue (K : Finset ι) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h => by
  constructor
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, by rw [← h i (Finset.mem_coe.2 hi)]; exact hx⟩
  · rintro ⟨i, hi, hy⟩; exact ⟨i, hi, by rw [h i (Finset.mem_coe.2 hi)]; exact hy⟩

end prob

variable (D : Finset (Fin n)) (r b : Fin n)

/-- The arrows that decide whether `v` is bad. -/
def Kv (v : Fin n) : Finset (Fin n × Fin n) :=
  {(r, v)} ∪ ({v} ×ˢ D) ∪ (D ×ˢ {v}) ∪ {(v, r), (v, b)}

/-- `v` is bad, as an event on the arrows. -/
def badX (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧ (∀ i ∈ {v} ×ˢ D, x i = false) ∧
    (∃ i ∈ D ×ˢ {v}, x i = true) ∧ (∃ i ∈ ({(v, r), (v, b)} : Finset _), x i = true)

/-- The prescribed arrows, in five groups. -/
def preX (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ D ×ˢ D, x i = false) ∧ (∀ i ∈ ({r, b} : Finset _) ×ˢ D, x i = false) ∧
    (∀ i ∈ D ×ˢ ({r, b} : Finset _), x i = false) ∧
    (∀ i ∈ ({(r, b)} : Finset _), x i = true) ∧ (∀ i ∈ ({(r, r)} : Finset _), x i = false)

/-- The points that can be bad. -/
def Rest : Finset (Fin n) := univ \ (D ∪ {r, b})

variable {D r b}

/-- The direction of the decomposition that the union bound needs. -/
lemma Fev_imp (x : Fin n × Fin n → Bool) (h : Fev D r b (fun u v => x (u, v))) :
    preX D r b x ∧ ∀ v ∈ Rest D r b, ¬ badX D r b v x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    exact h1 u hu v hv
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    simp only at hu hv
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact (h2 v hv).1
    · rw [Finset.mem_singleton.1 hu]; exact (h2 v hv).2.2.1
  · rintro ⟨u, v⟩ hi
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hi
    simp only at hu hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact (h2 u hu).2.1
    · rw [Finset.mem_singleton.1 hv]; exact (h2 u hu).2.2.2
  · intro i hi
    rw [Finset.mem_singleton.1 hi]; exact h3
  · intro i hi
    rw [Finset.mem_singleton.1 hi]; exact h4
  · intro v hv hbad
    simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨b1, b2, b3, b4⟩ := hbad
    refine h5 v hv.1 hv.2.1 hv.2.2 ⟨b1 _ (Finset.mem_singleton_self _),
      fun u hu => b2 _ (Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hu⟩), ?_, ?_⟩
    · obtain ⟨⟨u, w⟩, hi, hx⟩ := b3
      obtain ⟨hu, hw⟩ := Finset.mem_product.1 hi
      simp only [Finset.mem_singleton] at hu hw
      subst hw
      exact ⟨u, hu, hx⟩
    · obtain ⟨i, hi, hx⟩ := b4
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact Or.inl hx
      · rw [Finset.mem_singleton.1 hi] at hx; exact Or.inr hx

/-- Disjointness of sets of arrows, from the positions of `r`, `b` and the points `v`. -/
macro "disj_tac" : tactic => `(tactic| (
  rw [Set.disjoint_left]
  rintro ⟨u, w⟩ h1 h2
  simp only [Set.mem_union, Finset.coe_union, Finset.mem_coe, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, Prod.mk.injEq, Kv, Rest,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or, exists_prop] at h1 h2
  aesop))

/-- The probability that `v` is bad, at `p = 1/2`. -/
lemma pr_badX (hr : r ∉ D) (hb : b ∉ D) (hrb : r ≠ b) {v : Fin n} (hv : v ∈ Rest D r b) :
    pr (1 / 2) (badX D r b v) =
      1 / 2 * (1 / 2) ^ D.card * (1 - (1 / 2) ^ D.card) * (1 - (1 / 2) ^ 2) := by
  simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  obtain ⟨hvD, hvr, hvb⟩ := hv
  unfold badX
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_someTrue _).and (dep_someTrue _)))
    (by disj_tac)]
  rw [pr_and (dep_allEq _ _) ((dep_someTrue _).and (dep_someTrue _)) (by disj_tac)]
  rw [pr_and (dep_someTrue _) (dep_someTrue _) (by disj_tac)]
  rw [pr_allTrue, pr_allFalse, pr_someTrue, pr_someTrue]
  have h2 : ({(v, r), (v, b)} : Finset (Fin n × Fin n)).card = 2 := by
    rw [Finset.card_pair]; simp [hrb]
  simp only [Finset.card_singleton, Finset.card_product, h2, one_mul, mul_one]
  ring

/-- The probability of the prescribed arrows and of "no `v` is bad", at `p = 1/2`. -/
lemma pr_Fev (hr : r ∉ D) (hb : b ∉ D) (hrb : r ≠ b) :
    pr (1 / 2) (fun x => preX D r b x ∧ ∀ v ∈ Rest D r b, ¬ badX D r b v x) =
      (1 / 2) ^ (D.card ^ 2 + 4 * D.card + 2) *
        (1 - 3 / 8 * (1 / 2) ^ D.card * (1 - (1 / 2) ^ D.card)) ^ (n - D.card - 2) := by
  classical
  have hdepB : ∀ v ∈ Rest D r b, Modal.Random.DependsOn (fun x => ¬ badX D r b v x)
      ↑(Kv D r b v) := fun v _ =>
    ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_someTrue _).and (dep_someTrue _)))).not.mono
      (by intro i hi; simp only [Kv, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  have hdepNB := DependsOn.forall_finset (Rest D r b) (fun v x => ¬ badX D r b v x)
    (fun v => ↑(Kv D r b v)) hdepB
  have hNB : pr (1 / 2) (fun x => ∀ v ∈ Rest D r b, ¬ badX D r b v x) =
      (1 - 3 / 8 * (1 / 2) ^ D.card * (1 - (1 / 2) ^ D.card)) ^ (n - D.card - 2) := by
    rw [pr_forall_finset _ _ _ hdepB (fun v hv v' hv' hvv' => by
      simp only [Rest, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv hv'
      disj_tac)]
    have : ∀ v ∈ Rest D r b, pr (1 / 2) (fun x => ¬ badX D r b v x) =
        1 - 3 / 8 * (1 / 2) ^ D.card * (1 - (1 / 2) ^ D.card) := by
      intro v hv
      have := pr_add_not (p := (1 / 2 : ℝ)) (badX D r b v)
      rw [pr_badX hr hb hrb hv] at this
      linarith
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    have hcard : (D ∪ {r, b}).card = D.card + 2 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u hu hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with rfl | rfl <;> contradiction), Finset.card_pair hrb]
    rw [Rest, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_univ, hcard]
    omega
  have hdepPre := (dep_allEq (D ×ˢ D) false).and ((dep_allEq (({r, b} : Finset _) ×ˢ D) false).and
    ((dep_allEq (D ×ˢ ({r, b} : Finset _)) false).and ((dep_allEq ({(r, b)} : Finset _) true).and
    (dep_allEq ({(r, r)} : Finset _) false))))
  unfold preX
  rw [pr_and hdepPre hdepNB (by disj_tac), hNB]
  congr 1
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and ((dep_allEq _ _).and
    (dep_allEq _ _)))) (by disj_tac)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and ((dep_allEq _ _).and (dep_allEq _ _)))
    (by disj_tac)]
  rw [pr_and (dep_allEq _ _) ((dep_allEq _ _).and (dep_allEq _ _)) (by disj_tac)]
  rw [pr_and (dep_allEq _ _) (dep_allEq _ _) (by disj_tac)]
  rw [pr_allFalse, pr_allFalse, pr_allFalse, pr_allTrue, pr_allFalse]
  simp only [Finset.card_product, Finset.card_pair hrb, Finset.card_singleton]
  ring

/-- The summand of S217(b). -/
noncomputable def gTerm (n s : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) * (1 - 3 / 8 * (1 / 2 : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s)) ^ (n -
      s - 2)

/-- **S217(b)**, the union bound: the probability that `𝒢_n` has a valuation and a point of type
`τ†` is
at most `∑_{s ≥ 1} C(n,s) (n-s)(n-s-1) 2^{-s²-4s-2} (1 - (3/8) 2^{-s} (1 - 2^{-s}))^{n-s-2}`. -/
theorem S217b_bound (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) ≤
      ∑ s ∈ Icc 1 n, (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) * gTerm n s := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set T : Finset (Finset (Fin n) × Fin n × Fin n) :=
    univ.filter fun t => t.1.Nonempty ∧ t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2
  calc prob (1 / 2) (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w)
      ≤ prob (1 / 2) (fun E : Config n => ∃ t ∈ T, Fev t.1 t.2.1 t.2.2 E) := by
        refine prob_mono hp hp1 fun E h => ?_
        obtain ⟨D, r, b, hD, hr, hb, hrb, hF⟩ := realises_Fev E h
        exact ⟨(D, r, b), by simp [T, hD, hr, hb, hrb], hF⟩
    _ ≤ ∑ t ∈ T, prob (1 / 2) (Fev (n := n) t.1 t.2.1 t.2.2) := prob_exists_le hp hp1 _ _
    _ ≤ ∑ t ∈ T, gTerm n t.1.card := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [prob_eq_pr]
        refine (pr_mono hp hp1 fun x hx => Fev_imp x hx).trans (le_of_eq ?_)
        rw [pr_Fev ht.2.1 ht.2.2.1 ht.2.2.2, gTerm]
    _ = ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.Nonempty),
          ((Dᶜ.offDiag.card : ℕ) : ℝ) * gTerm n D.card := by
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : D.Nonempty
        · simp only [hD, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          congr 1
          ext ⟨r, b⟩
          simp [Finset.mem_offDiag]
        · simp [hD]
    _ = ∑ s ∈ Icc 1 n, (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) * gTerm n s :=
        by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
          (t := Icc 1 n) (fun D hD => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
            simp only [Finset.mem_Icc]
            exact ⟨Finset.card_pos.2 hD, by simpa using Finset.card_le_univ D⟩)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        have hfib : (univ.filter (fun D : Finset (Fin n) => D.Nonempty)).filter
            (fun D => D.card = s) = powersetCard s univ := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨Finset.card_pos.1 (by omega), h⟩⟩
        rw [hfib]
        have hterm : ∀ D ∈ powersetCard s (univ : Finset (Fin n)),
            ((Dᶜ.offDiag.card : ℕ) : ℝ) * gTerm n D.card =
              ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) * gTerm n s := by
          intro D hD
          have hc : D.card = s := (Finset.mem_powersetCard.1 hD).2
          have hcc : Dᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hc]
          rw [Finset.offDiag_card, hcc, hc]
          have : (n - s) * (n - s) - (n - s) = (n - s) * (n - s - 1) := by
            rw [Nat.mul_sub_one]
          rw [this]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **S217(b)**: the bound tends to `0`, so `τ†` is almost surely not realised, and
**`φ† ∈ ML^as` at `p = 1/2`** (the first half of S217(e)). -/
theorem S217b : phiDagger ∈ MLas (1 / 2) ℕ := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hlim := dagger_sum_tendsto_zero
  refine mem_MLas_of_lower hp hp1 (fun n => 1 - ∑ s ∈ Icc 1 n, (n.choose s : ℝ) *
    ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) * gTerm n s) ?_ fun n => ?_
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    simp only [gTerm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  · have hsplit := prob_add_not (p := (1 / 2 : ℝ))
      (fun E : Config n => ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w)
    have hle := S217b_bound n
    have heq : Pn (1 / 2) n phiDagger = prob (1 / 2) (fun E : Config n =>
        ¬ ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w) := by
      unfold Pn
      congr 1
      funext E
      simp [ValidOn, phiDagger]
    rw [heq]
    linarith

end Modal.S217
