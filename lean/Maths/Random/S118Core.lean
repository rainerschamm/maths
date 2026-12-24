import Maths.Random.S079Main

/-!
# S118, part 2: the triples `(R, Q, T)` of Theorem 118 and their second-moment pieces

At `p = 1/2`. A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
with sizes `![k, c, b, 0]`: `ω 0 = Q`, `ω 1 = R`, `ω 2 = T` (the clusters of `q'`, `r`, `t`) and
`ω 3 = ∅`. This is Theorem 79's indexing (`S079Defs.lean`) with the fourth set empty, so that the
book's "Lemma 80 without `V`" and the near/swapped-pair machinery of Theorem 79 apply literally
(`s079_far_Lam`, `s079_card_KA`, `s079_sum_RQ` hold for any sizes, the last with `j = 0`).

* The forbidden arrows: `s079A true ω = R × Q ∪ Q × R ∪ T × Q ∪ ∅` (the book's (f)).
* The requirements (`s118rq`): (d2) a point outside `R ∪ T` hits `Q`, (d1) a point outside `Q`
  hits `R`. `s118G ω` is the book's `G_ω`.
* `s118S0 ω`: the book's stage 0, every point of `R ∪ Q ∪ T` sends an arrow into `T`.
  `s118Good ω = G_ω ∧ stage 0`. The two depend on disjoint sets of arrows (those ending in
  `Q ∪ R`, and those from the configuration into `T`), so
  `Pr(Good ω) = Pr(G_ω) (1 - 2^{-b})^{k+c+b}` (`s118_pr_ge`, from below).
* `R` determines the configuration (`s118_det`).
* `s118_close_pr`: the near (or swapped) pairs of `ω`, by uniqueness and the device of S79.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Definitions -/

/-- The requirements of the outside points: hit `Q`, hit `R`. -/
def s118rq : Fin 2 → Fin 4 × Bool := ![(0, true), (1, true)]

/-- Which requirements a point has. -/
def s118Req (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 2) : Prop :=
  (r = 0 → u ∉ ω 1 ∧ u ∉ ω 2) ∧ (r = 1 → u ∉ ω 0)

instance (ω : Fin 4 → Finset (Fin n)) (u : Fin n) (r : Fin 2) :
    Decidable (s118Req ω u r) := by unfold s118Req; infer_instance

/-- The requirement slots. -/
def s118J (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 2) :=
  univ.filter fun ur => s118Req ω ur.1 ur.2

/-- The book's event `G_ω`. -/
def s118G (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s079A true ω, x i = false) ∧
    ∀ ur ∈ s118J ω, ∃ i ∈ s062H s118rq ω ur.1 ur.2, x i = true

/-- Stage 0: every point of the configuration sends an arrow into `T`. -/
def s118S0 (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ s062U ω, ∃ v ∈ ω 2, x (u, v) = true

/-- The event counted by `W`: `G_ω` and stage 0. -/
def s118Good (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s118G ω x ∧ s118S0 ω x

/-- The data with the event `G_ω` alone (for the probability of `G_ω`). -/
def s118DG (n k c b : ℕ) : S062Data n 4 2 where
  s := ![k, c, b, 0]
  a0 := 1
  rq := s118rq
  A := s079A true
  Good := s118G

/-- The data: sizes `(|Q|, |R|, |T|, |V|) = (k, c, b, 0)`, the event `s118Good`. -/
def s118D (n k c b : ℕ) : S062Data n 4 2 where
  s := ![k, c, b, 0]
  a0 := 1
  rq := s118rq
  A := s079A true
  Good := s118Good

lemma s118_rq_inj : Function.Injective s118rq := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [s118rq] at h)

lemma s118_mem_J {ω : Fin 4 → Finset (Fin n)} {ur : Fin n × Fin 2} :
    ur ∈ s118J ω ↔ s118Req ω ur.1 ur.2 := by
  unfold s118J; exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
    ⟨mem_univ _, h⟩⟩

/-! ## The hits -/

section Hits

variable {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s118_forb (hG : s118G ω x) {u v : Fin n} (h : (u, v) ∈ s079A true ω) :
    x (u, v) = false := hG.1 _ h

lemma s118_row (hG : s118G ω x) {u : Fin n} {r : Fin 2} (hr : s118Req ω u r) :
    ∃ v ∈ ω (s118rq r).1, x (u, v) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, r) (s118_mem_J.2 hr)
  have hb : (s118rq r).2 = true := by fin_cases r <;> rfl
  simp only [s062H, hb, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi1
  exact ⟨i2, hi2, hx⟩

lemma s118_hit0 (hG : s118G ω x) {u : Fin n} (h1 : u ∉ ω 1) (h2 : u ∉ ω 2) :
    ∃ v ∈ ω 0, x (u, v) = true :=
  s118_row (r := 0) hG (by simp [s118Req, h1, h2])

lemma s118_hit1 (hG : s118G ω x) {u : Fin n} (h0 : u ∉ ω 0) :
    ∃ v ∈ ω 1, x (u, v) = true :=
  s118_row (r := 1) hG (by simp [s118Req, h0])

lemma s118_good_E (hG : s118G ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s118rq ω u x := by
  intro r
  exact hG.2 (u, r) (by
    rw [s118_mem_J]; simp only [s118Req]
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0⟩)

end Hits

/-! ## `R` determines the configuration -/

section Det

variable {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s118_Z0 (hG : s118G ω x) (u : Fin n) : u ∈ ω 0 ↔ ∀ v ∈ ω 1, x (u, v) = false := by
  constructor
  · intro hu v hv; exact s118_forb hG (s079_mem_A.2 (Or.inr (Or.inl ⟨hu, hv⟩)))
  · intro h
    by_contra hu
    obtain ⟨v, hv, hx⟩ := s118_hit1 hG hu
    rw [h v hv] at hx; exact Bool.false_ne_true hx

lemma s118_Z12 (hG : s118G ω x) (u : Fin n) :
    (u ∈ ω 1 ∨ u ∈ ω 2) ↔ ∀ v ∈ ω 0, x (u, v) = false := by
  constructor
  · rintro (hu | hu) v hv
    · exact s118_forb hG (s079_mem_A.2 (Or.inl ⟨hu, hv⟩))
    · exact s118_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
  · intro h
    by_contra hu
    push Not at hu
    obtain ⟨v, hv, hx⟩ := s118_hit0 hG hu.1 hu.2
    rw [h v hv] at hx; exact Bool.false_ne_true hx

/-- **`R` determines the configuration.** -/
theorem s118_det {k c b : ℕ} {ω' : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![k, c, b, 0])
    (hω' : ω' ∈ s062Cfg n ![k, c, b, 0]) (hG : s118G ω x) (hG' : s118G ω' x)
    (h1 : ω 1 = ω' 1) : ω = ω' := by
  have h0 : ω 0 = ω' 0 := by
    ext u; rw [s118_Z0 hG, s118_Z0 hG', h1]
  have h2 : ω 2 = ω' 2 := by
    ext u
    have e1 := s118_Z12 hG u
    have e2 := s118_Z12 hG' u
    rw [h0] at e1
    have e3 := e1.trans e2.symm
    by_cases hu : u ∈ ω 1
    · have hu' : u ∈ ω' 1 := h1 ▸ hu
      exact ⟨fun h => absurd h (s079_d hω (by decide) hu),
        fun h => absurd h (s079_d hω' (by decide) hu')⟩
    · have hu' : u ∉ ω' 1 := h1 ▸ hu
      simp only [hu, hu', false_or] at e3
      exact e3
  have h3 : ω 3 = ω' 3 := by
    obtain ⟨-, -, -, c3, -⟩ := s062_cfg4 hω
    obtain ⟨-, -, -, c3', -⟩ := s062_cfg4 hω'
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3 c3'
    rw [Finset.card_eq_zero.1 c3, Finset.card_eq_zero.1 c3']
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

end Det

/-! ## The probability of one configuration -/

section Prob

variable {k c b : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s118_V_empty (hω : ω ∈ s062Cfg n ![k, c, b, 0]) : ω 3 = ∅ := by
  obtain ⟨-, -, -, c3, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c3
  exact Finset.card_eq_zero.1 c3

/-- `G_ω` depends only on the arrows that end in `Q ∪ R`. -/
lemma s118_dep_G (hω : ω ∈ s062Cfg n ![k, c, b, 0]) :
    DependsOn (s118G ω) ↑((univ : Finset (Fin n)) ×ˢ (ω 0 ∪ ω 1)) := by
  have hV := s118_V_empty hω
  have hA : ∀ i ∈ s079A true ω, i ∈ (univ : Finset (Fin n)) ×ˢ (ω 0 ∪ ω 1) := by
    rintro ⟨u, v⟩ h
    rw [s079_mem_A] at h
    simp only [mem_product, mem_univ, true_and, mem_union]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
    · rw [hV] at h; exact absurd h (Finset.notMem_empty _)
    · exact absurd h (by simp)
  have hH : ∀ ur : Fin n × Fin 2, ∀ i ∈ s062H s118rq ω ur.1 ur.2,
      i ∈ (univ : Finset (Fin n)) ×ˢ (ω 0 ∪ ω 1) := by
    rintro ⟨u, r⟩ ⟨u', v⟩ h
    fin_cases r <;> simp_all [s062H, s118rq, mem_product]
  intro x y hxy
  unfold s118G
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun ur _ => ?_)
  · rw [hxy i (by exact_mod_cast hA i hi)]
  · exact exists_congr fun i => and_congr_right fun hi => by
      rw [hxy i (by exact_mod_cast hH ur i hi)]

/-- Stage 0 depends only on the arrows from the configuration into `T`. -/
lemma s118_dep_S0 : DependsOn (s118S0 ω) ↑(s062U ω ×ˢ ω 2) := by
  intro x y hxy
  unfold s118S0
  refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
  rw [hxy (u, v) (by simp [hu, hv])]

/-- `Pr(stage 0) = (1 - 2^{-b})^{k + c + b}`. -/
lemma s118_pr_S0 (hω : ω ∈ s062Cfg n ![k, c, b, 0]) :
    pr (1 / 2) (s118S0 ω) = (1 - (1 / 2 : ℝ) ^ b) ^ (k + c + b) := by
  classical
  obtain ⟨-, -, c2, -⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c2
  have hU : (s062U ω).card = k + c + b := by
    rw [s062_card_U hω, Fin.sum_univ_four]; simp
  have h := pr_forall_finset (p := (1 / 2 : ℝ)) (s062U ω)
    (fun u x => ∃ v ∈ ω 2, x (u, v) = true) (fun u => ↑({u} ×ˢ ω 2)) ?_ ?_
  · unfold s118S0
    rw [h]
    have hone : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ v ∈ ω 2, x (u, v) = true) =
        1 - (1 / 2 : ℝ) ^ b := by
      intro u
      have := pr_someTrue (p := (1 / 2 : ℝ)) ({u} ×ˢ ω 2)
      rw [card_product, card_singleton, one_mul, c2,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
      rw [← this]
      exact pr_congr fun x => by simp
    rw [Finset.prod_congr rfl fun u _ => hone u, prod_const, hU]
  · intro u _ x y hxy
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (by simp [hv])]
  · intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, a'⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

/-- **`Pr(Good ω)` from below**: `2^{-|A|} (1 - ε)^{2t} e₀^{n-t} (1 - 2^{-b})^t`. -/
theorem s118_pr_ge (hω : ω ∈ s062Cfg n ![k, c, b, 0]) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (s118DG n k c b).s ((s118DG n k c b).rq r).1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ (2 * c * k + b * k) * (1 - ε) ^ (2 * (k + c + b)) *
      s062e0 (1 - 1 / 2) ![k, c, b, 0] s118rq ^ (n - (k + c + b)) *
        (1 - (1 / 2 : ℝ) ^ b) ^ (k + c + b) ≤ pr (1 / 2) (s118Good ω) := by
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s062_cfg4 hω
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3
  have ht : ∑ i, (s118DG n k c b).s i = k + c + b := by
    simp [s118DG, Fin.sum_univ_four]
  have h := s062_pr_good_ge (by norm_num) (by norm_num) (s118DG n k c b) s118_rq_inj hω
    (s118J ω) ?_ ?_ ?_ (fun x => Iff.rfl) hε hε0 hε1
  · rw [ht, show (s118DG n k c b).A ω = s079A true ω from rfl, s079_card_A true hω] at h
    simp only [mul_zero, add_zero] at h
    have hind := pr_and (p := (1 / 2 : ℝ)) (s118_dep_G hω) (s118_dep_S0 (ω := ω)) (by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [mem_product, mem_univ, true_and, mem_union] at h1 h2
      rcases h1 with h1 | h1
      · exact d02 v h1 h2.2
      · exact d12 v h1 h2.2)
    unfold s118Good
    rw [hind, s118_pr_S0 hω]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (by
      have : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) _)
  · intro u hu r
    have : ∀ i, u ∉ ω i := fun i h => hu (s062_mem_U.2 ⟨i, h⟩)
    rw [s118_mem_J]; simp only [s118Req]
    exact ⟨fun _ => ⟨this 1, this 2⟩, fun _ => this 0⟩
  · rintro ⟨u, r⟩ _ hr
    fin_cases r <;> simp [s118DG, s118rq] at hr
  · rintro ⟨u, r⟩ hur
    rw [s118_mem_J] at hur; simp only [s118Req] at hur
    obtain ⟨r0, r1⟩ := hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    have h1' := s079_mem_A.1 (show (u', v') ∈ s079A true ω from h1)
    fin_cases r
    · have h2' : v' ∈ ω 0 ∧ u = u' := by simpa [s118DG, s118rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      obtain ⟨n1, n2⟩ := r0 rfl
      rcases h1' with ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, -, x2⟩ | ⟨h, -⟩
      · exact n1 x1
      · exact d01 _ hv x2
      · exact n2 x1
      · exact d02 _ hv x2
      · exact absurd h (by simp)
    · have h2' : v' ∈ ω 1 ∧ u = u' := by simpa [s118DG, s118rq, s062H] using h2
      obtain ⟨hv, rfl⟩ := h2'
      have n0 := r1 rfl
      rcases h1' with ⟨-, x2⟩ | ⟨x1, -⟩ | ⟨-, x2⟩ | ⟨-, -, x2⟩ | ⟨h, -⟩
      · exact d01 _ x2 hv
      · exact n0 x1
      · exact d01 _ x2 hv
      · exact d12 _ hv x2
      · exact absurd h (by simp)

end Prob

/-! ## The near (or swapped) pairs of one configuration -/

section Close

variable {k c b : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **The near (or swapped) pairs**: by uniqueness and the device,
`∑_{ω' near X} Pr(Good ω ∧ Good ω') ≤ 2^{-|A|} e₀^{n - t - (c + k)} ∑_{(R', Q')} 2^{-|K \ A|}`. -/
theorem s118_close_pr (hω : ω ∈ s062Cfg n ![k, c, b, 0]) {xi : Fin 4} {M : ℕ}
    (hck : k + c + b + (c + k) ≤ n) :
    ∑ ω' ∈ (s062Cfg n ![k, c, b, 0]).filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s118Good ω x ∧ s118Good ω' x) ≤
      (1 / 2 : ℝ) ^ (s079A true ω).card *
        s062e0 (1 - 1 / 2) ![k, c, b, 0] s118rq ^ (n - (k + c + b) - (c + k)) *
        ∑ RQ ∈ s079PX ω xi c k M, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A true ω).card := by
  classical
  set cfg := s062Cfg n ![k, c, b, 0]
  set e0 := s062e0 (1 - 1 / 2) ![k, c, b, 0] s118rq with he0
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hmaps : ∀ ω' ∈ cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card),
      (ω' 1, ω' 0) ∈ s079PX ω xi c k M := by
    intro ω' h
    obtain ⟨hω', hn⟩ := mem_filter.1 h
    obtain ⟨c0, c1, -, -, d01, -⟩ := s062_cfg4 hω'
    simp only [s079PX, mem_filter, mem_product, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨by simpa using c1, by simpa using c0⟩, Finset.disjoint_left.2 fun v h1 h0 =>
      d01 v h0 h1, ?_⟩
    rw [inter_comm] at hn ⊢; exact hn
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun RQ hRQ => ?_
  obtain ⟨R', Q'⟩ := RQ
  simp only [s079PX, mem_filter, mem_product, mem_powersetCard] at hRQ
  obtain ⟨⟨⟨-, hR'⟩, ⟨-, hQ'⟩⟩, hdisj, -⟩ := hRQ
  have h1 := s062_sum_uniq (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ((cfg.filter (fun ω' => 3 * M < 4 * (ω xi ∩ ω' 1).card)).filter
      (fun ω' => (ω' 1, ω' 0) = (R', Q')))
    (s118Good ω) (fun x => ∀ i ∈ s079K R' Q', x i = false) (fun ω' => s118Good ω')
    (fun x ω1 h1 ω2 h2 g1 g2 => by
      obtain ⟨h1, e1⟩ := mem_filter.1 h1
      obtain ⟨h2, e2⟩ := mem_filter.1 h2
      have e : ω1 1 = ω2 1 := by
        have := e1.trans e2.symm; simp only [Prod.mk.injEq] at this; exact this.1
      exact s118_det (mem_filter.1 h1).1 (mem_filter.1 h2).1 g1.1 g2.1 e)
    (fun x ω1 h1 g1 => by
      obtain ⟨-, e1⟩ := mem_filter.1 h1
      simp only [Prod.mk.injEq] at e1
      intro i hi
      refine s118_forb (ω := ω1) g1.1 ?_
      obtain ⟨u, v⟩ := i
      rw [s079_mem_A]
      simp only [s079K, mem_union, mem_product, ← e1.1, ← e1.2] at hi
      rcases hi with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩))
  refine h1.trans ?_
  have hK : s079K R' Q' ⊆ (R' ∪ Q') ×ˢ (R' ∪ Q') := by
    intro i hi
    simp only [s079K, mem_union, mem_product] at hi ⊢
    tauto
  have h2 := s079_pr_close_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hω s118_rq_inj
    (s079_A_sub true ω) (G := s118Good ω) (fun x g i hi => s118_forb g.1 hi)
    (fun x g v hv => s118_good_E g.1 hv) (R' ∪ Q') (s079K R' Q') hK
  refine h2.trans ?_
  have hcardA : (s079A true ω ∪ s079K R' Q').card =
      (s079A true ω).card + (s079K R' Q' \ s079A true ω).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  have hcardO : n - (k + c + b) - (c + k) ≤ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have h3 := card_union_le (s062U ω) (R' ∪ Q')
    have h4 := card_union_le R' Q'
    have h5 := s062_card_U hω
    rw [Fin.sum_univ_four] at h5
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h5
    omega
  have he : e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card ≤ e0 ^ (n - (k + c + b) - (c + k)) :=
    pow_le_pow_of_le_one he00 he01 hcardO
  rw [hcardA, pow_add, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have : (0 : ℝ) ≤ (1 / 2) ^ (s079K R' Q' \ s079A true ω).card := by positivity
  calc (1 / 2 : ℝ) ^ (s079A true ω).card * (1 / 2) ^ (s079K R' Q' \ s079A true ω).card *
        s062e0 (1 / 2) ![k, c, b, 0] s118rq ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card
      = (1 / 2 : ℝ) ^ (s079A true ω).card * (1 / 2) ^ (s079K R' Q' \ s079A true ω).card *
          e0 ^ (univ \ (s062U ω ∪ (R' ∪ Q'))).card := by
        rw [he0]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (s079A true ω).card * (1 / 2) ^ (s079K R' Q' \ s079A true ω).card *
          e0 ^ (n - (k + c + b) - (c + k)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end Close

end Modal.Random
