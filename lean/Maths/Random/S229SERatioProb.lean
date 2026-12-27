import Maths.Random.S229SECoinc
import Maths.Random.S229SERatioComb

/-!
# S229SE: the likelihood ratio of case (iii), the probabilistic decomposition (Theorem 14.29)

For a generic pair of admissible triples `t = (D, r, y)`, `t' = (D', r', y')` (`s229se_Gen`)
this file writes `E[wX]` (`s229se_wX` of `S229SEPlan.lean`) as an explicit finite sum, and
bounds the per-point probabilities. Proved, at every size `n`:

* `s229sr_ex_prod4` (general): if `Pat` reads the coordinates `KP`, and the events `A v`, `A' v`
  (`v ∈ G`), `B₁ v` (`v ∈ T₁`), `B₂ v` (`v ∈ T₂`) read pairwise disjoint rows `Rw v` disjoint
  from `KP`, with `G, T₁, T₂` disjoint, then
  `E[1_{Pat} Φ(G ∩ {A}, G ∩ {A'}, T₁ ∩ {B₁}, T₂ ∩ {B₂})] = P(Pat) ∑_{U₁, U₂, S, S'} Φ(S, S', U₁, U₂)
  ∏_{T₁} P(v ∈ U₁ ↔ B₁ v) ∏_{T₂} P(v ∈ U₂ ↔ B₂ v) ∏_G P((v ∈ S ↔ A v) ∧ (v ∈ S' ↔ A' v))`.
* `s229sr_wX_eq` (the application): with `KP` the arrows fixed absent by (C1), (C2) of both
  triples (`s229sr_KP`), `G` the ordinary points (`s229sc_Gs`), `T₁ = (D' \ D) ∪ {r', y'}` (the
  special points that may fall into `E`), `T₂ = (D \ D') ∪ {r, y}`, `A`: misses `D`, `A'`:
  misses `D'`, `B₁`: misses `D \ D'`, `B₂`: misses `D' \ D`, and
  `Φ(S, S', U₁, U₂) = g₀(|S| + |U₁|) g₀(|S'| + |U₂|) 16^{|S ∩ S'| + |U₁| + |U₂|}`,
  `g₀(j) = 1_{m₀ ≤ j + 2 ≤ 3k} f(j + 2)` (`s229sr_g0`): `wX = 1_{Pat} Φ(…)` pointwise, because
  under the patterns `|E| = 2 + |G ∩ E| + |T₁ ∩ E|`, `|E'| = 2 + |G ∩ E'| + |T₂ ∩ E'|` and
  `X = |G ∩ E ∩ E'| + |T₁ ∩ E| + |T₂ ∩ E'|`, and on `T₁` "`v ∈ E`" is `B₁ v`.
* The numbers: `P(Pat) = 2^{-|KP|}` with `|KP| + i² = 2k² + 4k` (`s229sr_card_KP`); on `T₁`
  and `T₂` the probability `β = 2^{-(k-i)}`; on `G` the joint law
  `P(A ∧ A') = 2^{-(2k-i)}`, `P(A ∧ ¬A') = P(¬A ∧ A') = 2^{-k} - 2^{-(2k-i)}`,
  `P(¬A ∧ ¬A') = 1 - 2^{1-k} + 2^{-(2k-i)}`, bounded by
  `(1 + 4b) 2^{i[σ ∧ σ']} π(σ) π(σ')` with `b = 2^{-(2k-i)}` (`s229sr_w_le`).

## Not formalised

Nothing is left out of these statements; the bound itself is assembled in `S229SERatio.lean`.
-/

namespace Modal.S229S

open Finset Real Modal.Random Modal.S228

/-! ## A product formula with four families of rows -/

section product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma s229sr_filter_iff {κ : Type*} {G S : Finset κ} (hS : S ⊆ G) (P : κ → Prop)
    [DecidablePred P] : (∀ v ∈ G, (v ∈ S ↔ P v)) ↔ S = G.filter P := by
  constructor
  · intro h
    ext v
    rw [Finset.mem_filter]
    constructor
    · intro hv; exact ⟨hS hv, (h v (hS hv)).1 hv⟩
    · rintro ⟨hv, hp⟩; exact (h v hv).2 hp
  · rintro rfl v hv
    simp [hv]

omit [Fintype ι] [DecidableEq ι] in
lemma s229sr_disj_U {κ : Type*} (Rw : κ → Set ι) (hR : ∀ v v', v ≠ v' → Disjoint (Rw v) (Rw v'))
    {J J' : Finset κ} (h : Disjoint J J') :
    Disjoint (⋃ v ∈ J, Rw v) (⋃ v ∈ J', Rw v) := by
  refine Set.disjoint_iUnion₂_left.2 fun v hv => Set.disjoint_iUnion₂_right.2 fun v' hv' => ?_
  exact hR v v' fun e => Finset.disjoint_left.1 h hv (e ▸ hv')

omit [Fintype ι] [DecidableEq ι] in
lemma s229sr_disj_K {κ : Type*} (KP : Set ι) (Rw : κ → Set ι) (hK : ∀ v, Disjoint KP (Rw v))
    (J : Finset κ) : Disjoint KP (⋃ v ∈ J, Rw v) :=
  Set.disjoint_iUnion₂_right.2 fun v _ => hK v

open Classical in
/-- **The product formula** with four families of rows. -/
theorem s229sr_ex_prod4 {κ : Type*} (Pat : (ι → Bool) → Prop) (KP : Set ι)
    (hP : Modal.Random.DependsOn Pat KP) (G T1 T2 : Finset κ)
    (A A' B1 B2 : κ → (ι → Bool) → Prop) (Rw : κ → Set ι)
    (hA : ∀ v ∈ G, Modal.Random.DependsOn (A v) (Rw v))
    (hA' : ∀ v ∈ G, Modal.Random.DependsOn (A' v) (Rw v))
    (hB1 : ∀ v ∈ T1, Modal.Random.DependsOn (B1 v) (Rw v))
    (hB2 : ∀ v ∈ T2, Modal.Random.DependsOn (B2 v) (Rw v)) (hK : ∀ v, Disjoint KP (Rw v))
    (hR : ∀ v v', v ≠ v' → Disjoint (Rw v) (Rw v')) (h1 : Disjoint T1 T2)
    (h2 : Disjoint T1 G) (h3 : Disjoint T2 G)
    (Φ : Finset κ → Finset κ → Finset κ → Finset κ → ℝ) :
    ex (1 / 2) (fun x => if Pat x then Φ (G.filter (A · x)) (G.filter (A' · x))
        (T1.filter (B1 · x)) (T2.filter (B2 · x)) else 0) =
      pr (1 / 2) Pat * ∑ U1 ∈ T1.powerset, ∑ U2 ∈ T2.powerset, ∑ S ∈ G.powerset,
        ∑ S' ∈ G.powerset, Φ S S' U1 U2 *
          ((∏ v ∈ T1, pr (1 / 2) (fun x => v ∈ U1 ↔ B1 v x)) *
            (∏ v ∈ T2, pr (1 / 2) (fun x => v ∈ U2 ↔ B2 v x)) *
              ∏ v ∈ G, pr (1 / 2) (fun x => (v ∈ S ↔ A v x) ∧ (v ∈ S' ↔ A' v x))) := by
  classical
  -- the conditions fixing the four sets
  set C1 : Finset κ → (ι → Bool) → Prop := fun U x => ∀ v ∈ T1, (v ∈ U ↔ B1 v x)
  set C2 : Finset κ → (ι → Bool) → Prop := fun U x => ∀ v ∈ T2, (v ∈ U ↔ B2 v x)
  set C3 : Finset κ → Finset κ → (ι → Bool) → Prop := fun S S' x =>
    ∀ v ∈ G, (v ∈ S ↔ A v x) ∧ (v ∈ S' ↔ A' v x)
  set W := T1.powerset ×ˢ (T2.powerset ×ˢ (G.powerset ×ˢ G.powerset))
  set cond : Finset κ × Finset κ × Finset κ × Finset κ → (ι → Bool) → Prop :=
    fun w x => C1 w.1 x ∧ C2 w.2.1 x ∧ C3 w.2.2.1 w.2.2.2 x
  -- `cond w x` pins `w` down
  have hpin : ∀ w ∈ W, ∀ x, cond w x ↔ w = (T1.filter (B1 · x), T2.filter (B2 · x),
      G.filter (A · x), G.filter (A' · x)) := by
    rintro ⟨U1, U2, S, S'⟩ hw x
    simp only [W, Finset.mem_product, Finset.mem_powerset] at hw
    obtain ⟨hU1, hU2, hS, hS'⟩ := hw
    simp only [cond, C1, C2, C3, Prod.mk.injEq]
    rw [s229sr_filter_iff hU1, s229sr_filter_iff hU2, forall₂_and,
      s229sr_filter_iff hS, s229sr_filter_iff hS']
  have hmem : ∀ x, (T1.filter (B1 · x), T2.filter (B2 · x), G.filter (A · x),
      G.filter (A' · x)) ∈ W := fun x => by
    simp only [W, Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
      Finset.filter_subset _ _⟩
  -- pointwise expansion
  have hpt : ∀ x, (if Pat x then Φ (G.filter (A · x)) (G.filter (A' · x))
      (T1.filter (B1 · x)) (T2.filter (B2 · x)) else 0) =
      ∑ w ∈ W, Φ w.2.2.1 w.2.2.2 w.1 w.2.1 * (if Pat x ∧ cond w x then 1 else 0) := by
    intro x
    rw [Finset.sum_eq_single_of_mem _ (hmem x)]
    · by_cases hx : Pat x
      · rw [ite_eq_left hx, ite_eq_left ⟨hx, (hpin _ (hmem x) x).2 rfl⟩, mul_one]
      · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1, mul_zero]
    · intro w hw hne
      rw [ite_eq_right fun h => hne ((hpin w hw x).1 h.2), mul_zero]
  -- the probability of one term
  have hdep1 : ∀ U, Modal.Random.DependsOn (C1 U) (⋃ v ∈ T1, Rw v) := fun U =>
    Modal.Random.DependsOn.forall_finset T1 _ Rw fun v hv x z h =>
      iff_congr Iff.rfl (hB1 v hv x z h)
  have hdep2 : ∀ U, Modal.Random.DependsOn (C2 U) (⋃ v ∈ T2, Rw v) := fun U =>
    Modal.Random.DependsOn.forall_finset T2 _ Rw fun v hv x z h =>
      iff_congr Iff.rfl (hB2 v hv x z h)
  have hdep3 : ∀ S S', Modal.Random.DependsOn (C3 S S') (⋃ v ∈ G, Rw v) := fun S S' =>
    Modal.Random.DependsOn.forall_finset G _ Rw fun v hv x z h =>
      and_congr (iff_congr Iff.rfl (hA v hv x z h)) (iff_congr Iff.rfl (hA' v hv x z h))
  have hprw : ∀ w ∈ W, pr (1 / 2) (fun x => Pat x ∧ cond w x) = pr (1 / 2) Pat *
      ((∏ v ∈ T1, pr (1 / 2) (fun x => v ∈ w.1 ↔ B1 v x)) *
        (∏ v ∈ T2, pr (1 / 2) (fun x => v ∈ w.2.1 ↔ B2 v x)) *
          ∏ v ∈ G, pr (1 / 2) (fun x => (v ∈ w.2.2.1 ↔ A v x) ∧ (v ∈ w.2.2.2 ↔ A' v x))) := by
    rintro ⟨U1, U2, S, S'⟩ _
    have d23 := (hdep2 U2).and (hdep3 S S')
    have d123 := (hdep1 U1).and d23
    rw [pr_and hP d123 (Set.disjoint_union_right.2 ⟨s229sr_disj_K KP Rw hK T1,
      Set.disjoint_union_right.2 ⟨s229sr_disj_K KP Rw hK T2, s229sr_disj_K KP Rw hK G⟩⟩)]
    congr 1
    rw [pr_and (hdep1 U1) d23 (Set.disjoint_union_right.2 ⟨s229sr_disj_U Rw hR h1,
      s229sr_disj_U Rw hR h2⟩), pr_and (hdep2 U2) (hdep3 S S') (s229sr_disj_U Rw hR h3)]
    have e1 : pr (1 / 2) (C1 U1) = ∏ v ∈ T1, pr (1 / 2) (fun x => v ∈ U1 ↔ B1 v x) :=
      pr_forall_finset T1 _ Rw (fun v hv x z h => iff_congr Iff.rfl (hB1 v hv x z h))
        fun v _ v' _ hvv => hR v v' hvv
    have e2 : pr (1 / 2) (C2 U2) = ∏ v ∈ T2, pr (1 / 2) (fun x => v ∈ U2 ↔ B2 v x) :=
      pr_forall_finset T2 _ Rw (fun v hv x z h => iff_congr Iff.rfl (hB2 v hv x z h))
        fun v _ v' _ hvv => hR v v' hvv
    have e3 : pr (1 / 2) (C3 S S') =
        ∏ v ∈ G, pr (1 / 2) (fun x => (v ∈ S ↔ A v x) ∧ (v ∈ S' ↔ A' v x)) :=
      pr_forall_finset G _ Rw (fun v hv x z h =>
        and_congr (iff_congr Iff.rfl (hA v hv x z h)) (iff_congr Iff.rfl (hA' v hv x z h)))
        fun v _ v' _ hvv => hR v v' hvv
    rw [e1, e2, e3]
    dsimp only
    ring
  rw [show (fun x => if Pat x then Φ (G.filter (A · x)) (G.filter (A' · x))
      (T1.filter (B1 · x)) (T2.filter (B2 · x)) else 0) = fun x =>
      ∑ w ∈ W, Φ w.2.2.1 w.2.2.2 w.1 w.2.1 * (if Pat x ∧ cond w x then 1 else 0) from funext hpt,
    s229sc_ex_sum']
  rw [Finset.sum_congr rfl fun w hw => by
    rw [s229sc_ex_cmul, s229sc_ex_ind, hprw w hw]]
  rw [Finset.mul_sum, Finset.sum_product, Finset.sum_congr rfl fun U1 _ => by
    rw [Finset.sum_product, Finset.sum_congr rfl fun U2 _ => by rw [Finset.sum_product]]]
  refine Finset.sum_congr rfl fun U1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  ring

end product

/-! ## The application: patterns, rows and special points -/

section app

variable {n : ℕ}

/-- The arrows fixed absent by (C1), (C2) of both triples. -/
def s229sr_KP (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Finset (Fin n × Fin n) :=
  (D ×ˢ D ∪ D' ×ˢ D') ∪ (({r, y} : Finset (Fin n)) ×ˢ D ∪ ({r', y'} : Finset (Fin n)) ×ˢ D')

/-- The pattern event: no arrow of `KP`. -/
def s229sr_Pat (D D' : Finset (Fin n)) (r y r' y' : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ s229sr_KP D D' r y r' y', x i = false

/-- The row of `v` outside `K`. -/
def s229sr_Rw (K : Finset (Fin n × Fin n)) (v : Fin n) : Set (Fin n × Fin n) :=
  {i | i.1 = v ∧ i ∉ K}

/-- The special points that may fall into `E`: `(D' \ D) ∪ {r', y'}`. -/
def s229sr_T1 (D D' : Finset (Fin n)) (r' y' : Fin n) : Finset (Fin n) := (D' \ D) ∪ {r', y'}

/-- `v` has no arrow into `X`. -/
def s229sr_miss (X : Finset (Fin n)) (v : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ d ∈ X, x (v, d) = false

/-- `g₀(j) = 1_{m₀ ≤ j + 2 ≤ 3k} f(j + 2)`. -/
noncomputable def s229sr_g0 (k m0 j : ℕ) : ℝ :=
  if m0 ≤ j + 2 ∧ j + 2 ≤ 3 * k then s229se_f (j + 2) else 0

/-- `Φ(S, S', U₁, U₂) = g₀(|S| + |U₁|) g₀(|S'| + |U₂|) 16^{|S ∩ S'| + |U₁| + |U₂|}`. -/
noncomputable def s229sr_Phi (k m0 : ℕ) (S S' U1 U2 : Finset (Fin n)) : ℝ :=
  s229sr_g0 k m0 (S.card + U1.card) * s229sr_g0 k m0 (S'.card + U2.card) *
    16 ^ ((S ∩ S').card + U1.card + U2.card)

/-- The hypotheses on a generic pair of admissible triples. -/
def s229sr_Hyp (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Prop :=
  (r ∉ D ∧ y ∉ D ∧ r ≠ y) ∧ (r' ∉ D' ∧ y' ∉ D' ∧ r' ≠ y') ∧
    (r ∉ D' ∧ y ∉ D' ∧ r' ∉ D ∧ y' ∉ D ∧ r ≠ r' ∧ r ≠ y' ∧ y ≠ r' ∧ y ≠ y')

lemma s229sr_hyp_of {D D' : Finset (Fin n)} {r y r' y' : Fin n} (ha : s229se_Adm (D, r, y))
    (ha' : s229se_Adm (D', r', y')) (hg : s229se_Gen (D, r, y) (D', r', y')) :
    s229sr_Hyp D D' r y r' y' := ⟨ha, ha', hg⟩

variable {D D' : Finset (Fin n)} {r y r' y' : Fin n}

lemma s229sr_hyp_swap (h : s229sr_Hyp D D' r y r' y') : s229sr_Hyp D' D r' y' r y := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩⟩ := h
  exact ⟨⟨b1, b2, b3⟩, ⟨a1, a2, a3⟩, ⟨c3, c4, c1, c2, Ne.symm c5, Ne.symm c7, Ne.symm c6,
    Ne.symm c8⟩⟩

lemma s229sr_mem_KP {u v : Fin n} : (u, v) ∈ s229sr_KP D D' r y r' y' ↔
    (u ∈ D ∧ v ∈ D) ∨ (u ∈ D' ∧ v ∈ D') ∨ ((u = r ∨ u = y) ∧ v ∈ D) ∨
      ((u = r' ∨ u = y') ∧ v ∈ D') := by
  simp only [s229sr_KP, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

lemma s229sr_KP_swap {i : Fin n × Fin n} :
    i ∈ s229sr_KP D' D r' y' r y ↔ i ∈ s229sr_KP D D' r y r' y' := by
  obtain ⟨u, v⟩ := i
  rw [s229sr_mem_KP, s229sr_mem_KP]
  tauto

lemma s229sr_Pat_swap {x : Fin n × Fin n → Bool} :
    s229sr_Pat D' D r' y' r y x ↔ s229sr_Pat D D' r y r' y' x :=
  forall_congr' fun _ => imp_congr_left s229sr_KP_swap

lemma s229sr_Gs_swap : s229sc_Gs D' D r' y' r y = s229sc_Gs D D' r y r' y' := by
  ext v
  simp only [s229sc_Gs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma s229sr_mem_Gs {v : Fin n} : v ∈ s229sc_Gs D D' r y r' y' ↔
    v ∉ D ∧ v ∉ D' ∧ v ≠ r ∧ v ≠ y ∧ v ≠ r' ∧ v ≠ y' := by
  simp only [s229sc_Gs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma s229sr_mem_T1 {v : Fin n} : v ∈ s229sr_T1 D D' r' y' ↔
    (v ∈ D' ∧ v ∉ D) ∨ v = r' ∨ v = y' := by
  simp only [s229sr_T1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton]

/-- **The patterns**: (C1), (C2) of both triples. -/
lemma s229sr_pat_iff {x : Fin n × Fin n → Bool} :
    s229se_PatC (D, r, y) x ∧ s229se_PatC (D', r', y') x ↔ s229sr_Pat D D' r y r' y' x := by
  unfold s229se_PatC s229sr_Pat
  dsimp only
  constructor
  · rintro ⟨⟨hDD, hry⟩, ⟨hDD', hry'⟩⟩ ⟨a, b⟩ hi
    rw [s229sr_mem_KP] at hi
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha | ha, hb⟩ | ⟨ha | ha, hb⟩
    · exact hDD a ha b hb
    · exact hDD' a ha b hb
    · subst ha; exact (hry b hb).1
    · subst ha; exact (hry b hb).2
    · subst ha; exact (hry' b hb).1
    · subst ha; exact (hry' b hb).2
  · intro h
    refine ⟨⟨fun u hu v hv => h _ (s229sr_mem_KP.2 (Or.inl ⟨hu, hv⟩)),
      fun d hd => ⟨h _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hd⟩)))),
        h _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hd⟩))))⟩⟩,
      ⟨fun u hu v hv => h _ (s229sr_mem_KP.2 (Or.inr (Or.inl ⟨hu, hv⟩))),
      fun d hd => ⟨h _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hd⟩)))),
        h _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hd⟩))))⟩⟩⟩

/-- `|KP| + i² = |D|² + |D'|² + 2|D| + 2|D'|`. -/
lemma s229sr_card_KP (h : s229sr_Hyp D D' r y r' y') :
    (s229sr_KP D D' r y r' y').card + (D ∩ D').card * (D ∩ D').card =
      D.card * D.card + D'.card * D'.card + 2 * D.card + 2 * D'.card := by
  obtain ⟨⟨hr, hy, hry⟩, ⟨hr', hy', hry'⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩ := h
  unfold s229sr_KP
  have d1 : Disjoint (D ×ˢ D ∪ D' ×ˢ D')
      (({r, y} : Finset (Fin n)) ×ˢ D ∪ ({r', y'} : Finset (Fin n)) ×ˢ D') := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    rcases hb with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;> tauto
  have d2 : Disjoint (({r, y} : Finset (Fin n)) ×ˢ D) (({r', y'} : Finset (Fin n)) ×ˢ D') := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ⟨rfl | rfl, -⟩ <;> rcases hb with ⟨h | h, -⟩ <;> tauto
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2,
    Finset.card_product, Finset.card_product, Finset.card_pair hry, Finset.card_pair hry']
  have h3 := Finset.card_union_add_card_inter (D ×ˢ D) (D' ×ˢ D')
  rw [Finset.product_inter_product, Finset.card_product, Finset.card_product,
    Finset.card_product] at h3
  omega

/-! ### Rows -/

lemma s229sr_dep_miss (K : Finset (Fin n × Fin n)) (X : Finset (Fin n)) (v : Fin n)
    (h : ∀ d ∈ X, (v, d) ∉ K) :
    Modal.Random.DependsOn (s229sr_miss X v) (s229sr_Rw K v) := fun x z hxz =>
  forall₂_congr fun d hd => by rw [hxz (v, d) ⟨rfl, h d hd⟩]

lemma s229sr_Rw_disj (K : Finset (Fin n × Fin n)) (v : Fin n) :
    Disjoint (↑K : Set (Fin n × Fin n)) (s229sr_Rw K v) :=
  Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1

lemma s229sr_Rw_disj' (K : Finset (Fin n × Fin n)) (v v' : Fin n) (h : v ≠ v') :
    Disjoint (s229sr_Rw K v) (s229sr_Rw K v') :=
  Set.disjoint_left.2 fun _ h1 h2 => h (h1.1.symm.trans h2.1)

lemma s229sr_G_off {v : Fin n}
    (hv : v ∈ s229sc_Gs D D' r y r' y') (d : Fin n) : (v, d) ∉ s229sr_KP D D' r y r' y' := by
  rw [s229sr_mem_Gs] at hv
  rw [s229sr_mem_KP]
  tauto

lemma s229sr_T1_off (h : s229sr_Hyp D D' r y r' y') {v : Fin n}
    (hv : v ∈ s229sr_T1 D D' r' y') {d : Fin n} (hd : d ∈ D \ D') :
    (v, d) ∉ s229sr_KP D D' r y r' y' := by
  obtain ⟨⟨hr, hy, -⟩, ⟨hr', hy', -⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩ := h
  rw [s229sr_mem_T1] at hv
  rw [Finset.mem_sdiff] at hd
  rw [s229sr_mem_KP]
  rintro (⟨h5, -⟩ | ⟨-, h5⟩ | ⟨h5 | h5, -⟩ | ⟨-, h5⟩)
  · rcases hv with ⟨-, h6⟩ | rfl | rfl <;> tauto
  · exact hd.2 h5
  · subst h5; rcases hv with ⟨h6, -⟩ | h6 | h6 <;> tauto
  · subst h5; rcases hv with ⟨h6, -⟩ | h6 | h6 <;> tauto
  · exact hd.2 h5

lemma s229sr_T_disj (h : s229sr_Hyp D D' r y r' y') :
    Disjoint (s229sr_T1 D D' r' y') (s229sr_T1 D' D r y) := by
  obtain ⟨⟨hr, hy, -⟩, ⟨hr', hy', -⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩ := h
  rw [Finset.disjoint_left]
  intro v h5 h6
  rw [s229sr_mem_T1] at h5 h6
  rcases h5 with ⟨h7, h8⟩ | rfl | rfl <;> rcases h6 with ⟨h9, h10⟩ | rfl | rfl <;> tauto

lemma s229sr_TG_disj :
    Disjoint (s229sr_T1 D D' r' y') (s229sc_Gs D D' r y r' y') := by
  rw [Finset.disjoint_left]
  intro v h5 h6
  rw [s229sr_mem_T1] at h5
  rw [s229sr_mem_Gs] at h6
  tauto

/-! ### The probabilities of the rows -/

lemma s229sr_pr_miss (X : Finset (Fin n)) (v : Fin n) :
    pr (1 / 2) (s229sr_miss X v) = (1 / 2 : ℝ) ^ X.card := by
  rw [pr_congr (B := fun x => ∀ i ∈ ({v} : Finset (Fin n)) ×ˢ X, x i = false) fun x => by
    simp only [s229sr_miss, Finset.mem_product, Finset.mem_singleton, and_imp, Prod.forall]
    constructor
    · rintro h a b rfl hb; exact h b hb
    · intro h d hd; exact h v d rfl hd]
  rw [pr_allFalse, Finset.card_product, Finset.card_singleton, one_mul, half_sub]

/-- On a special point: `P(v ∈ U ↔ B v) = β` or `1 - β`. -/
lemma s229sr_pr_spec (X U : Finset (Fin n)) (v : Fin n) :
    pr (1 / 2) (fun x => v ∈ U ↔ s229sr_miss X v x) =
      if v ∈ U then (1 / 2 : ℝ) ^ X.card else 1 - (1 / 2 : ℝ) ^ X.card := by
  by_cases hv : v ∈ U
  · rw [ite_eq_left hv, ← s229sr_pr_miss X v]
    exact pr_congr fun x => by simp [hv]
  · rw [ite_eq_right hv, ← s229sr_pr_miss X v]
    have := pr_add_not (p := (1 / 2 : ℝ)) (s229sr_miss X v)
    rw [pr_congr (B := fun x => ¬ s229sr_miss X v x) fun x => by simp [hv]]
    linarith

/-! ### The joint law on an ordinary point -/

/-- The joint law of "`v` misses `D`" and "`v` misses `D'`". -/
noncomputable def s229sr_w (D D' : Finset (Fin n)) (v : Fin n) (σ σ' : Bool) : ℝ :=
  pr (1 / 2) (fun x => (σ = true ↔ s229sr_miss D v x) ∧ (σ' = true ↔ s229sr_miss D' v x))

lemma s229sr_pr_split {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr (1 / 2) (fun x => A x ∧ B x) + pr (1 / 2) (fun x => A x ∧ ¬ B x) = pr (1 / 2) A := by
  rw [← s229sc_pr_or (by rintro x ⟨⟨-, h1⟩, -, h2⟩; exact h2 h1)]
  exact pr_congr fun x => by tauto

lemma s229sr_miss_union (v : Fin n) (x : Fin n × Fin n → Bool) :
    s229sr_miss D v x ∧ s229sr_miss D' v x ↔ s229sr_miss (D ∪ D') v x := by
  simp only [s229sr_miss, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ d (hd | hd)
    · exact h1 d hd
    · exact h2 d hd
  · intro h; exact ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩

/-- The four values of the joint law, with `a = 2^{-|D|}`, `a' = 2^{-|D'|}`,
`b = 2^{-|D ∪ D'|}`. -/
lemma s229sr_w_vals (v : Fin n) :
    s229sr_w D D' v true true = (1 / 2 : ℝ) ^ (D ∪ D').card ∧
    s229sr_w D D' v true false = (1 / 2 : ℝ) ^ D.card - (1 / 2 : ℝ) ^ (D ∪ D').card ∧
    s229sr_w D D' v false true = (1 / 2 : ℝ) ^ D'.card - (1 / 2 : ℝ) ^ (D ∪ D').card ∧
    s229sr_w D D' v false false = 1 - (1 / 2 : ℝ) ^ D.card - (1 / 2 : ℝ) ^ D'.card +
      (1 / 2 : ℝ) ^ (D ∪ D').card := by
  have hTT : s229sr_w D D' v true true = (1 / 2 : ℝ) ^ (D ∪ D').card := by
    rw [← s229sr_pr_miss (D ∪ D') v]
    exact pr_congr fun x => by simp only [true_iff]; exact s229sr_miss_union v x
  have hTF : s229sr_w D D' v true false =
      (1 / 2 : ℝ) ^ D.card - (1 / 2 : ℝ) ^ (D ∪ D').card := by
    have h1 := s229sr_pr_split (s229sr_miss D v) (s229sr_miss D' v)
    rw [s229sr_pr_miss] at h1
    have e1 : pr (1 / 2) (fun x => s229sr_miss D v x ∧ s229sr_miss D' v x) =
        s229sr_w D D' v true true := pr_congr fun x => by simp
    have e2 : pr (1 / 2) (fun x => s229sr_miss D v x ∧ ¬ s229sr_miss D' v x) =
        s229sr_w D D' v true false := pr_congr fun x => by simp
    rw [e1, e2] at h1
    linarith
  have hFT : s229sr_w D D' v false true =
      (1 / 2 : ℝ) ^ D'.card - (1 / 2 : ℝ) ^ (D ∪ D').card := by
    have h1 := s229sr_pr_split (s229sr_miss D' v) (s229sr_miss D v)
    rw [s229sr_pr_miss] at h1
    have e1 : pr (1 / 2) (fun x => s229sr_miss D' v x ∧ s229sr_miss D v x) =
        s229sr_w D D' v true true := pr_congr fun x => by simp [and_comm]
    have e2 : pr (1 / 2) (fun x => s229sr_miss D' v x ∧ ¬ s229sr_miss D v x) =
        s229sr_w D D' v false true := pr_congr fun x => by simp [and_comm]
    rw [e1, e2] at h1
    linarith
  have hFF : s229sr_w D D' v false false = 1 - (1 / 2 : ℝ) ^ D.card -
      (1 / 2 : ℝ) ^ D'.card + (1 / 2 : ℝ) ^ (D ∪ D').card := by
    have h1 := s229sr_pr_split (fun x => ¬ s229sr_miss D v x) (s229sr_miss D' v)
    have h2 := pr_add_not (p := (1 / 2 : ℝ)) (s229sr_miss D v)
    rw [s229sr_pr_miss] at h2
    have e1 : pr (1 / 2) (fun x => ¬ s229sr_miss D v x ∧ s229sr_miss D' v x) =
        s229sr_w D D' v false true := pr_congr fun x => by simp
    have e2 : pr (1 / 2) (fun x => ¬ s229sr_miss D v x ∧ ¬ s229sr_miss D' v x) =
        s229sr_w D D' v false false := pr_congr fun x => by simp
    rw [e1, e2, hFT] at h1
    linarith
  exact ⟨hTT, hTF, hFT, hFF⟩

/-- The comparison of one point with the product law: with `b = L a²`, `1 ≤ L`, `a ≤ 1/2`. -/
lemma s229sr_w_cmp {a b L : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hL : 1 ≤ L) (hb : b = L * a ^ 2)
    (σ σ' : Bool) :
    (if σ then (if σ' then b else a - b) else (if σ' then a - b else 1 - a - a + b)) ≤
      (1 + 4 * b) * (if σ && σ' then L else 1) * (if σ then a else 1 - a) *
        (if σ' then a else 1 - a) := by
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hab : a ^ 2 ≤ b := by rw [hb]; nlinarith
  cases σ <;> cases σ' <;> simp only [Bool.and_true, Bool.and_false, ite_true, ite_false,
    Bool.false_eq_true]
  · -- neither
    nlinarith [mul_nonneg hb0 (sq_nonneg (1 - 2 * a))]
  · nlinarith [mul_nonneg hb0 (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - a))]
  · nlinarith [mul_nonneg hb0 (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - a))]
  · rw [hb]; nlinarith [mul_nonneg (mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ L)) (sq_nonneg a)]

/-- **The joint law against the product law**, for `|D| = |D'| = k`, `i = |D ∩ D'| ≤ k`:
`w ≤ (1 + 4b) 2^{i[σ ∧ σ']} π(σ) π(σ')` with `a = 2^{-k}`, `b = 2^{-(2k-i)}`. -/
lemma s229sr_w_le {k : ℕ} (hk : 1 ≤ k) (hD : D.card = k) (hD' : D'.card = k) (v : Fin n)
    (σ σ' : Bool) :
    s229sr_w D D' v σ σ' ≤ (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - (D ∩ D').card)) *
      (if σ && σ' then (2 : ℝ) ^ (D ∩ D').card else 1) *
        (if σ then (1 / 2 : ℝ) ^ k else 1 - (1 / 2 : ℝ) ^ k) *
          (if σ' then (1 / 2 : ℝ) ^ k else 1 - (1 / 2 : ℝ) ^ k) := by
  set i := (D ∩ D').card with hi
  have hik : i ≤ k := hD ▸ Finset.card_le_card Finset.inter_subset_left
  have hU : (D ∪ D').card = 2 * k - i := by
    have := Finset.card_union_add_card_inter D D'
    omega
  have hb : (1 / 2 : ℝ) ^ (2 * k - i) = (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have e : (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ (2 * k - i) := by
      calc (2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ k) ^ 2 = 2 ^ i * (1 / 2) ^ (2 * k - i + i) := by
            rw [← pow_mul, show k * 2 = 2 * k - i + i by omega]
        _ = ((2 : ℝ) * (1 / 2)) ^ i * (1 / 2) ^ (2 * k - i) := by rw [pow_add, mul_pow]; ring
        _ = _ := by norm_num
    exact e.symm
  have ha : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  obtain ⟨hTT, hTF, hFT, hFF⟩ := s229sr_w_vals (D := D) (D' := D') v
  rw [hU, hD, hD'] at *
  have hc := s229sr_w_cmp (by positivity) ha (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hb σ σ'
  refine le_of_eq_of_le ?_ hc
  cases σ <;> cases σ' <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
    first | exact hTT | exact hTF | exact hFT | exact hFF

lemma s229sr_w_nonneg (v : Fin n) (σ σ' : Bool) : 0 ≤ s229sr_w D D' v σ σ' :=
  pr_nonneg (by norm_num) (by norm_num) _

/-! ### `E`, `E'` and `X` under the patterns -/

lemma s229sr_card3 {α : Type*} [DecidableEq α] {s P Q R : Finset α} (h : s ⊆ P ∪ Q ∪ R)
    (h1 : Disjoint P Q) (h2 : Disjoint P R) (h3 : Disjoint Q R) :
    s.card = (s ∩ P).card + (s ∩ Q).card + (s ∩ R).card := by
  have e : s = s ∩ P ∪ s ∩ Q ∪ s ∩ R := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      have := h hv
      simp only [Finset.mem_union] at this
      tauto
    · tauto
  have d1 : Disjoint (s ∩ P) (s ∩ Q) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h1
  have d2 : Disjoint (s ∩ P ∪ s ∩ Q) (s ∩ R) := Finset.disjoint_union_left.2
    ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h2,
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h3⟩
  calc s.card = (s ∩ P ∪ s ∩ Q ∪ s ∩ R).card := congrArg Finset.card e
    _ = _ := by rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]

section E

variable {x : Fin n × Fin n → Bool} (h : s229sr_Hyp D D' r y r' y')
  (hp : s229sr_Pat D D' r y r' y' x)
include h hp

lemma s229sr_r_E : r ∈ s229s_ED D x := by
  rw [s229se_mem_ED]
  exact ⟨h.1.1, fun d hd => hp _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hd⟩))))⟩

lemma s229sr_y_E : y ∈ s229s_ED D x := by
  rw [s229se_mem_ED]
  exact ⟨h.1.2.1,
    fun d hd => hp _ (s229sr_mem_KP.2 (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hd⟩))))⟩

omit h hp in
lemma s229sr_E_G {v : Fin n} (hv : v ∈ s229sc_Gs D D' r y r' y') :
    v ∈ s229s_ED D x ↔ s229sr_miss D v x := by
  rw [s229se_mem_ED, s229sr_mem_Gs] at *
  exact ⟨fun h' => h'.2, fun h' => ⟨hv.1, h'⟩⟩

lemma s229sr_E_T1 {v : Fin n} (hv : v ∈ s229sr_T1 D D' r' y') :
    v ∈ s229s_ED D x ↔ s229sr_miss (D \ D') v x := by
  obtain ⟨-, ⟨hr', hy', -⟩, ⟨-, -, hr'D, hy'D, -⟩⟩ := h
  have hvD : v ∉ D := by
    rw [s229sr_mem_T1] at hv
    rcases hv with ⟨-, h1⟩ | rfl | rfl
    · exact h1
    · exact hr'D
    · exact hy'D
  rw [s229se_mem_ED]
  constructor
  · rintro ⟨-, h1⟩ d hd
    exact h1 d (Finset.mem_sdiff.1 hd).1
  · intro h1
    refine ⟨hvD, fun d hd => ?_⟩
    by_cases hdD' : d ∈ D'
    · apply hp
      rw [s229sr_mem_KP]
      rw [s229sr_mem_T1] at hv
      rcases hv with ⟨h2, -⟩ | rfl | rfl
      · exact Or.inr (Or.inl ⟨h2, hdD'⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hdD'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hdD'⟩))
    · exact h1 d (Finset.mem_sdiff.2 ⟨hd, hdD'⟩)

omit h hp in
lemma s229sr_ry_disj : Disjoint ({r, y} : Finset (Fin n)) (s229sc_Gs D D' r y r' y') := by
  rw [Finset.disjoint_left]
  intro v hv hG
  rw [s229sr_mem_Gs] at hG
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  tauto

omit hp in
lemma s229sr_ry_T1 : Disjoint ({r, y} : Finset (Fin n)) (s229sr_T1 D D' r' y') := by
  obtain ⟨-, -, ⟨hrD', hyD', -, -, h1, h2, h3, h4⟩⟩ := h
  rw [Finset.disjoint_left]
  intro v hv hT
  rw [s229sr_mem_T1] at hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> tauto

open Classical in
/-- `|E| = |G ∩ E| + |T₁ ∩ E| + 2`, both parts read off the rows. -/
lemma s229sr_card_E :
    (s229s_ED D x).card = ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x)).card +
      ((s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x)).card + 2 := by
  have hsub : s229s_ED D x ⊆ {r, y} ∪ s229sc_Gs D D' r y r' y' ∪ s229sr_T1 D D' r' y' := by
    intro v hv
    have hvD := s229se_ED_inter D v hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, s229sr_mem_Gs,
      s229sr_mem_T1]
    tauto
  rw [s229sr_card3 hsub s229sr_ry_disj (s229sr_ry_T1 h) (s229sr_TG_disj).symm]
  have e1 : s229s_ED D x ∩ {r, y} = {r, y} := Finset.inter_eq_right.2 (by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact s229sr_r_E h hp
    · exact s229sr_y_E h hp)
  have e2 : s229s_ED D x ∩ s229sc_Gs D D' r y r' y' =
      (s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.2, (s229sr_E_G h'.2).1 h'.1⟩,
      fun h' => ⟨(s229sr_E_G h'.1).2 h'.2, h'.1⟩⟩
  have e3 : s229s_ED D x ∩ s229sr_T1 D D' r' y' =
      (s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.2, (s229sr_E_T1 h hp h'.2).1 h'.1⟩,
      fun h' => ⟨(s229sr_E_T1 h hp h'.1).2 h'.2, h'.1⟩⟩
  rw [e1, e2, e3, Finset.card_pair h.1.2.2]
  ring

/-- `|E ∩ T₁| = |E ∩ D'| + |E ∩ {r', y'}|`. -/
lemma s229sr_card_ET1 :
    (s229s_ED D x ∩ s229sr_T1 D D' r' y').card =
      (s229s_ED D x ∩ D').card + (s229s_ED D x ∩ {r', y'}).card := by
  have hd : Disjoint (s229s_ED D x ∩ (D' \ D)) (s229s_ED D x ∩ {r', y'}) := by
    refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff] at hv hv'
    rcases hv' with rfl | rfl
    · exact h.2.1.1 hv.1
    · exact h.2.1.2.1 hv.1
  have e : s229s_ED D x ∩ D' = s229s_ED D x ∩ (D' \ D) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, s229se_ED_inter D v h1⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  rw [e, ← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left]
  rfl

end E

open Classical in
/-- The same facts for the second triple, by symmetry. -/
lemma s229sr_card_E' {x : Fin n × Fin n → Bool} (h : s229sr_Hyp D D' r y r' y')
    (hp : s229sr_Pat D D' r y r' y' x) :
    (s229s_ED D' x).card = ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D' · x)).card +
      ((s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x)).card + 2 := by
  have := s229sr_card_E (s229sr_hyp_swap h) (s229sr_Pat_swap.2 hp)
  rwa [s229sr_Gs_swap] at this

open Classical in
/-- **`X` under the patterns**: `X = |G ∩ E ∩ E'| + |T₁ ∩ E| + |T₂ ∩ E'|`. -/
lemma s229sr_X_eq {x : Fin n × Fin n → Bool} (h : s229sr_Hyp D D' r y r' y')
    (hp : s229sr_Pat D D' r y r' y' x) :
    s229se_X (D, r, y) (D', r', y') x =
      ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x) ∩
        (s229sc_Gs D D' r y r' y').filter (s229sr_miss D' · x)).card +
      ((s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x)).card +
      ((s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x)).card := by
  have h' := s229sr_hyp_swap h
  have hp' := s229sr_Pat_swap.2 hp
  set E := s229s_ED D x
  set E' := s229s_ED D' x
  set G := s229sc_Gs D D' r y r' y'
  obtain ⟨⟨hr, hy, hry⟩, ⟨hr', hy', hry'⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩ := h
  -- `E ∩ E'` lies in `{r, y} ∪ G ∪ {r', y'}`
  have hsub : E ∩ E' ⊆ {r, y} ∪ G ∪ {r', y'} := by
    intro v hv
    rw [Finset.mem_inter] at hv
    have hvD := s229se_ED_inter D v hv.1
    have hvD' := s229se_ED_inter D' v hv.2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, G, s229sr_mem_Gs]
    tauto
  have dRG : Disjoint ({r, y} : Finset (Fin n)) G := s229sr_ry_disj
  have dRR : Disjoint ({r, y} : Finset (Fin n)) {r', y'} := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> tauto
  have dGR : Disjoint G {r', y'} := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [G, s229sr_mem_Gs] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    tauto
  have hc := s229sr_card3 hsub dRG dRR dGR
  have hry_sub : ({r, y} : Finset (Fin n)) ⊆ E := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hh : s229sr_Hyp D D' r y r' y' :=
      ⟨⟨hr, hy, hry⟩, ⟨hr', hy', hry'⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩
    rcases hv with rfl | rfl
    · exact s229sr_r_E hh hp
    · exact s229sr_y_E hh hp
  have hry_sub' : ({r', y'} : Finset (Fin n)) ⊆ E' := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact s229sr_r_E h' hp'
    · exact s229sr_y_E h' hp'
  have e1 : E ∩ E' ∩ {r, y} = E' ∩ {r, y} := by
    ext v
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hry_sub h.2, h.1⟩, h.2⟩⟩
  have e2 : E ∩ E' ∩ G = G.filter (s229sr_miss D · x) ∩ G.filter (s229sr_miss D' · x) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    have hG' : ∀ {v}, v ∈ G → (v ∈ E' ↔ s229sr_miss D' v x) := fun {v} h7 =>
      s229sr_E_G (x := x) (D := D') (D' := D) (r := r') (y := y') (r' := r) (y' := y)
        (by rw [s229sr_Gs_swap]; exact h7)
    constructor
    · rintro ⟨⟨h5, h6⟩, h7⟩
      exact ⟨⟨h7, (s229sr_E_G h7).1 h5⟩, ⟨h7, (hG' h7).1 h6⟩⟩
    · rintro ⟨⟨h7, h5⟩, -, h6⟩
      exact ⟨⟨(s229sr_E_G h7).2 h5, (hG' h7).2 h6⟩, h7⟩
  have e3 : E ∩ E' ∩ {r', y'} = E ∩ {r', y'} := by
    ext v
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hry_sub' h.2⟩, h.2⟩⟩
  have hh : s229sr_Hyp D D' r y r' y' :=
    ⟨⟨hr, hy, hry⟩, ⟨hr', hy', hry'⟩, ⟨hrD', hyD', hr'D, hy'D, h1, h2, h3, h4⟩⟩
  have f1 : E ∩ s229sr_T1 D D' r' y' =
      (s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.2, (s229sr_E_T1 hh hp h'.2).1 h'.1⟩,
      fun h' => ⟨(s229sr_E_T1 hh hp h'.1).2 h'.2, h'.1⟩⟩
  have f2 : E' ∩ s229sr_T1 D' D r y =
      (s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h'' => ⟨h''.2, (s229sr_E_T1 h' hp' h''.2).1 h''.1⟩,
      fun h'' => ⟨(s229sr_E_T1 h' hp' h''.1).2 h''.2, h''.1⟩⟩
  have g1 := s229sr_card_ET1 hh hp
  have g2 := s229sr_card_ET1 h' hp'
  rw [← f1, ← f2, g1, g2]
  unfold s229se_X
  dsimp only
  rw [hc, e1, e2, e3]
  ring

open Classical in
/-- **`wX` as a function of the rows**: `wX = 1_{Pat} Φ(G ∩ E, G ∩ E', T₁ ∩ E, T₂ ∩ E')`. -/
lemma s229sr_wX_eq (k m0 : ℕ) (h : s229sr_Hyp D D' r y r' y') (x : Fin n × Fin n → Bool) :
    s229se_wX k m0 (D, r, y) (D', r', y') x =
      if s229sr_Pat D D' r y r' y' x then
        s229sr_Phi k m0 ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x))
          ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D' · x))
          ((s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x))
          ((s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x)) else 0 := by
  unfold s229se_wX
  by_cases hp : s229sr_Pat D D' r y r' y' x
  · rw [ite_eq_left hp]
    have hpc := s229sr_pat_iff.2 hp
    have hE := s229sr_card_E h hp
    have hE' := s229sr_card_E' h hp
    have hX := s229sr_X_eq h hp
    unfold s229sr_Phi s229sr_g0 s229s_W
    dsimp only
    rw [hE, hE', hX]
    by_cases hW : m0 ≤ ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x)).card +
        ((s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x)).card + 2 ∧
        ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D · x)).card +
        ((s229sr_T1 D D' r' y').filter (s229sr_miss (D \ D') · x)).card + 2 ≤ 3 * k
    · by_cases hW' : m0 ≤ ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D' · x)).card +
          ((s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x)).card + 2 ∧
          ((s229sc_Gs D D' r y r' y').filter (s229sr_miss D' · x)).card +
          ((s229sr_T1 D' D r y).filter (s229sr_miss (D' \ D) · x)).card + 2 ≤ 3 * k
      · rw [ite_eq_left ⟨hpc.1, hpc.2, hW, hW'⟩, ite_eq_left hW, ite_eq_left hW']
        ring
      · rw [ite_eq_right fun h' => hW' h'.2.2.2, ite_eq_right hW']
        ring
    · rw [ite_eq_right fun h' => hW h'.2.2.1, ite_eq_right hW]
      ring
  · rw [ite_eq_right hp, ite_eq_right fun h' => hp (s229sr_pat_iff.1 ⟨h'.1, h'.2.1⟩)]

/-! ### The expectation as a finite sum -/

open Classical in
/-- **`E[wX]` as a finite sum** over the parts of `E`, `E'` among the special and the ordinary
points. -/
theorem s229sr_ex_wX (k m0 : ℕ) (h : s229sr_Hyp D D' r y r' y') :
    ex (1 / 2) (s229se_wX k m0 (D, r, y) (D', r', y')) =
      (1 / 2 : ℝ) ^ (s229sr_KP D D' r y r' y').card *
        ∑ U1 ∈ (s229sr_T1 D D' r' y').powerset, ∑ U2 ∈ (s229sr_T1 D' D r y).powerset,
          ∑ S ∈ (s229sc_Gs D D' r y r' y').powerset, ∑ S' ∈ (s229sc_Gs D D' r y r' y').powerset,
            s229sr_Phi k m0 S S' U1 U2 *
              ((∏ v ∈ s229sr_T1 D D' r' y', if v ∈ U1 then (1 / 2 : ℝ) ^ (D \ D').card
                  else 1 - (1 / 2 : ℝ) ^ (D \ D').card) *
                (∏ v ∈ s229sr_T1 D' D r y, if v ∈ U2 then (1 / 2 : ℝ) ^ (D' \ D).card
                  else 1 - (1 / 2 : ℝ) ^ (D' \ D).card) *
                ∏ v ∈ s229sc_Gs D D' r y r' y', s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S')))
    := by
  set K := s229sr_KP D D' r y r' y'
  have hPat : Modal.Random.DependsOn (s229sr_Pat D D' r y r' y') (↑K : Set _) :=
    Modal.S217.dep_allEq K false
  have hT2 : ∀ v ∈ s229sr_T1 D' D r y, Modal.Random.DependsOn (s229sr_miss (D' \ D) v)
      (s229sr_Rw K v) := fun v hv => s229sr_dep_miss K _ v fun d hd hK =>
    s229sr_T1_off (s229sr_hyp_swap h) hv hd (s229sr_KP_swap.2 hK)
  have hd3 : Disjoint (s229sr_T1 D' D r y) (s229sc_Gs D D' r y r' y') := by
    have := s229sr_TG_disj (D := D') (D' := D) (r := r') (y := y') (r' := r) (y' := y)
    rwa [s229sr_Gs_swap] at this
  have ew := funext (s229sr_wX_eq k m0 h)
  rw [ew]
  rw [s229sr_ex_prod4 (s229sr_Pat D D' r y r' y') (↑K) hPat (s229sc_Gs D D' r y r' y')
    (s229sr_T1 D D' r' y') (s229sr_T1 D' D r y) (s229sr_miss D) (s229sr_miss D')
    (s229sr_miss (D \ D')) (s229sr_miss (D' \ D)) (s229sr_Rw K)
    (fun v hv => s229sr_dep_miss K D v fun d _ => s229sr_G_off hv d)
    (fun v hv => s229sr_dep_miss K D' v fun d _ => s229sr_G_off hv d)
    (fun v hv => s229sr_dep_miss K _ v fun d hd => s229sr_T1_off h hv hd) hT2
    (s229sr_Rw_disj K) (s229sr_Rw_disj' K) (s229sr_T_disj h) s229sr_TG_disj hd3]
  have hpat : pr (1 / 2) (s229sr_Pat D D' r y r' y') = (1 / 2 : ℝ) ^ K.card := by
    unfold s229sr_Pat
    rw [pr_allFalse, half_sub]
  rw [hpat]
  refine congrArg _ (Finset.sum_congr rfl fun U1 _ => Finset.sum_congr rfl fun U2 _ =>
    Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun S' _ => ?_)
  have e1 : ∏ v ∈ s229sr_T1 D D' r' y', pr (1 / 2) (fun x => v ∈ U1 ↔ s229sr_miss (D \ D') v x)
      = ∏ v ∈ s229sr_T1 D D' r' y', if v ∈ U1 then (1 / 2 : ℝ) ^ (D \ D').card
        else 1 - (1 / 2 : ℝ) ^ (D \ D').card :=
    Finset.prod_congr rfl fun v _ => s229sr_pr_spec _ _ _
  have e2 : ∏ v ∈ s229sr_T1 D' D r y, pr (1 / 2) (fun x => v ∈ U2 ↔ s229sr_miss (D' \ D) v x)
      = ∏ v ∈ s229sr_T1 D' D r y, if v ∈ U2 then (1 / 2 : ℝ) ^ (D' \ D).card
        else 1 - (1 / 2 : ℝ) ^ (D' \ D).card :=
    Finset.prod_congr rfl fun v _ => s229sr_pr_spec _ _ _
  have e3 : ∏ v ∈ s229sc_Gs D D' r y r' y', pr (1 / 2)
      (fun x => (v ∈ S ↔ s229sr_miss D v x) ∧ (v ∈ S' ↔ s229sr_miss D' v x)) =
      ∏ v ∈ s229sc_Gs D D' r y r' y', s229sr_w D D' v (decide (v ∈ S)) (decide (v ∈ S')) :=
    Finset.prod_congr rfl fun v _ => pr_congr fun x => by simp only [decide_eq_true_eq]
  rw [e1, e2, e3]

end app

end Modal.S229S
