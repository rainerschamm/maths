import Maths.Random.S079Asym

/-!
# S141, part 1: the configurations of Theorem 141

At `p = 1/2`. A configuration is a pair `ω = (R, Y)` of disjoint sets of sizes `r` and `q + s`;
`Q = s141Q q ω` is a fixed `q`-subset of `Y` (chosen once for every `Y`) and `S = Y \ Q`. So the
triples `(R, Q, S)` of the book are counted once for each `(R, Q ∪ S)`, which loses only the
factor `C(q + s, q)`. The sets are indexed `X 0 = R`, `X 1 = Q`, `X 2 = S`.

* Forbidden arrows `s141A σ q ω`: `X i × X j` for the pairs `(i, j)` with `s141forb σ i j`:
  `(R, Q)`, `(Q, R)`, `(S, S)` and, by the bits `σ`, `(S, R)`, `(R, S)`, `(S, Q)`, `(Q, S)`.
  `|A| = ∑_{forbidden (i,j)} |X i| |X j|` (`s141_card_A`).
* Requirements (`s141rq`): (d1) a point outside `Q` (outside `Q ∪ S` if `σ_SR`) hits `R`;
  (d2) a point outside the configuration hits `Y = Q ∪ S`. `s141G` is `G_ω` without (d3).
* Stage (d3) (`s141S1`): every point of `Q` (and of `S` if not `σ_SQ`) hits `Q`, every point of
  `R` (if not `σ_RS`) and of `Q` (if not `σ_QS`) hits `S`. It reads arrows disjoint from those of
  `G_ω`, so `Pr(Good) ≥ Pr(G_ω)(1 - 2^{-q})^t (1 - 2^{-s})^t` (`s141_pr_ge`).
* `s141_card_AA`: two configurations share at most `∑ |X i ∩ I| |X j ∩ I|` forbidden arrows,
  `I = U ∩ U'` (the book's `Λ ≤ F(m)`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The four bits of Theorem 141: `σ_SR, σ_RS, σ_SQ, σ_QS`. -/
structure S141Sig where
  sr : Bool
  rs : Bool
  sq : Bool
  qs : Bool

/-- The condition of (P4). -/
def S141Sig.ok (σ : S141Sig) : Prop :=
  (σ.sr && σ.rs) = false ∧ ((σ.sr || σ.rs) = true → σ.sq = false ∧ σ.qs = false)

instance (σ : S141Sig) : Decidable σ.ok := by unfold S141Sig.ok; infer_instance

/-- The forbidden pairs of indices (`0 = R`, `1 = Q`, `2 = S`). -/
def s141forb (σ : S141Sig) (i j : Fin 3) : Bool :=
  (decide (i = 0) && decide (j = 1)) || (decide (i = 1) && decide (j = 0)) ||
    (decide (i = 2) && decide (j = 2)) || (σ.sr && decide (i = 2) && decide (j = 0)) ||
    (σ.rs && decide (i = 0) && decide (j = 2)) || (σ.sq && decide (i = 2) && decide (j = 1)) ||
    (σ.qs && decide (i = 1) && decide (j = 2))

/-- The set `Q`: a fixed `q`-subset of `Y`. -/
noncomputable def s141Q (q : ℕ) (ω : Fin 2 → Finset (Fin n)) : Finset (Fin n) :=
  if h : q ≤ (ω 1).card then Classical.choose (exists_subset_card_eq h) else ∅

/-- The three sets `R, Q, S`. -/
noncomputable def s141X (q : ℕ) (ω : Fin 2 → Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  ![ω 0, s141Q q ω, ω 1 \ s141Q q ω]

/-- The forbidden arrows. -/
noncomputable def s141A (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  ((univ : Finset (Fin 3 × Fin 3)).filter fun ij => s141forb σ ij.1 ij.2 = true).biUnion
    fun ij => s141X q ω ij.1 ×ˢ s141X q ω ij.2

/-- The requirements: hit `R`, hit `Y`. -/
def s141rq : Fin 2 → Fin 2 × Bool := ![(0, true), (1, true)]

lemma s141_rq_inj : Function.Injective s141rq := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (simp [s141rq] at h)

/-- Which requirements a point has. -/
def s141Req (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) (u : Fin n) (r : Fin 2) :
    Prop :=
  (r = 0 → u ∉ s141X q ω 1 ∧ (σ.sr = true → u ∉ s141X q ω 2)) ∧ (r = 1 → u ∉ s062U ω)

open Classical in
/-- The requirement slots. -/
noncomputable def s141J (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n × Fin 2) :=
  univ.filter fun ur => s141Req σ q ω ur.1 ur.2

/-- `G_ω` without (d3). -/
def s141G (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∀ i ∈ s141A σ q ω, x i = false) ∧
    ∀ ur ∈ s141J σ q ω, ∃ i ∈ s062H s141rq ω ur.1 ur.2, x i = true

/-- The points that must hit `Q`, and those that must hit `S`. -/
noncomputable def s141srcQ (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n) :=
  s141X q ω 1 ∪ (if σ.sq then ∅ else s141X q ω 2)

noncomputable def s141srcS (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n) :=
  (if σ.rs then ∅ else s141X q ω 0) ∪ (if σ.qs then ∅ else s141X q ω 1)

/-- Stage (d3). -/
def s141S1 (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∀ u ∈ s141srcQ σ q ω, ∃ v ∈ s141X q ω 1, x (u, v) = true) ∧
    ∀ u ∈ s141srcS σ q ω, ∃ v ∈ s141X q ω 2, x (u, v) = true

/-- The counted event. -/
def s141Good (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  s141G σ q ω x ∧ s141S1 σ q ω x

/-- The number of forbidden arrows. -/
def s141α (σ : S141Sig) (r q s : ℕ) : ℕ :=
  ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun ij => s141forb σ ij.1 ij.2 = true),
    (![r, q, s] : Fin 3 → ℕ) ij.1 * (![r, q, s] : Fin 3 → ℕ) ij.2

/-- The data with `G_ω` alone. -/
noncomputable def s141DG (σ : S141Sig) (n r q s : ℕ) : S062Data n 2 2 where
  s := ![r, q + s]
  a0 := 1
  rq := s141rq
  A := s141A σ q
  Good := s141G σ q

/-- The data. -/
noncomputable def s141D (σ : S141Sig) (n r q s : ℕ) : S062Data n 2 2 where
  s := ![r, q + s]
  a0 := 1
  rq := s141rq
  A := s141A σ q
  Good := s141Good σ q

/-! ## The three sets -/

section Sets

variable {σ : S141Sig} {r q s : ℕ} {ω : Fin 2 → Finset (Fin n)}

lemma s141_Q_spec (hω : ω ∈ s062Cfg n ![r, q + s]) :
    s141Q q ω ⊆ ω 1 ∧ (s141Q q ω).card = q := by
  have h1 : (ω 1).card = q + s := by simpa using (s062_mem_cfg.1 hω).1 1
  have h : q ≤ (ω 1).card := by omega
  unfold s141Q
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec (exists_subset_card_eq h)

lemma s141_X_facts (hω : ω ∈ s062Cfg n ![r, q + s]) :
    (s141X q ω 0).card = r ∧ (s141X q ω 1).card = q ∧ (s141X q ω 2).card = s ∧
      (∀ i j, i ≠ j → Disjoint (s141X q ω i) (s141X q ω j)) ∧
      (∀ u, u ∈ s062U ω ↔ u ∈ s141X q ω 0 ∨ u ∈ s141X q ω 1 ∨ u ∈ s141X q ω 2) := by
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  have c0 : (ω 0).card = r := by simpa using hc 0
  have c1 : (ω 1).card = q + s := by simpa using hc 1
  have d01 : Disjoint (ω 0) (ω 1) := hd 0 1 (by decide)
  obtain ⟨hQ, cQ⟩ := s141_Q_spec hω
  have dRQ : Disjoint (ω 0) (s141Q q ω) := d01.mono_right hQ
  have dRS : Disjoint (ω 0) (ω 1 \ s141Q q ω) := d01.mono_right sdiff_subset
  have dQS : Disjoint (s141Q q ω) (ω 1 \ s141Q q ω) := disjoint_sdiff
  refine ⟨c0, cQ, ?_, ?_, ?_⟩
  · change (ω 1 \ s141Q q ω).card = s
    rw [card_sdiff_of_subset hQ, c1, cQ]; omega
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact dRQ | exact dRQ.symm | exact dRS | exact dRS.symm | exact dQS | exact dQS.symm
  · intro u
    rw [s062_mem_U]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a
      · exact Or.inl ha
      · by_cases h : u ∈ s141Q q ω
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (mem_sdiff.2 ⟨ha, h⟩))
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, hQ h⟩
      · exact ⟨1, (mem_sdiff.1 h).1⟩

lemma s141_X_sub_U (i : Fin 3) : s141X q ω i ⊆ s062U ω := by
  intro u hu
  rw [s062_mem_U]
  fin_cases i
  · exact ⟨0, hu⟩
  · change u ∈ s141Q q ω at hu
    unfold s141Q at hu
    split_ifs at hu with h
    · exact ⟨1, Classical.choose_spec (exists_subset_card_eq h) |>.1 hu⟩
    · simp at hu
  · exact ⟨1, (mem_sdiff.1 hu).1⟩

end Sets

/-! ## The forbidden arrows -/

section Forb

variable {σ : S141Sig} {r q s : ℕ} {ω : Fin 2 → Finset (Fin n)}

lemma s141_mem_A {u v : Fin n} : (u, v) ∈ s141A σ q ω ↔
    ∃ i j, s141forb σ i j = true ∧ u ∈ s141X q ω i ∧ v ∈ s141X q ω j := by
  simp only [s141A, mem_biUnion, mem_filter, mem_univ, true_and, mem_product, Prod.exists]

lemma s141_A_sub (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    s141A σ q ω ⊆ s062U ω ×ˢ s062U ω := by
  rintro ⟨u, v⟩ h
  obtain ⟨i, j, -, hu, hv⟩ := s141_mem_A.1 h
  exact mem_product.2 ⟨s141_X_sub_U i hu, s141_X_sub_U j hv⟩

/-- **The number of forbidden arrows.** -/
theorem s141_card_A (hω : ω ∈ s062Cfg n ![r, q + s]) :
    (s141A σ q ω).card = s141α σ r q s := by
  obtain ⟨c0, c1, c2, hd, -⟩ := s141_X_facts hω
  unfold s141A s141α
  rw [card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    rw [card_product]
    have hc : ∀ i, (s141X q ω i).card = (![r, q, s] : Fin 3 → ℕ) i := by
      intro i; fin_cases i
      exacts [c0, c1, c2]
    rw [hc, hc]
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    obtain ⟨hu, hv⟩ := mem_product.1 h1
    obtain ⟨hu', hv'⟩ := mem_product.1 h2
    by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj; exact hne rfl
      · exact Finset.disjoint_left.1 (hd j j' hj) hv hv'
    · exact Finset.disjoint_left.1 (hd i i' hi) hu hu'

/-- **Two configurations share few forbidden arrows**: at most `∑ m_i m_j` over the forbidden
pairs, with `m_i = |X i ∩ U ∩ U'|`. -/
theorem s141_card_AA (σ : S141Sig) (q : ℕ) (ω ω' : Fin 2 → Finset (Fin n)) :
    (s141A σ q ω ∩ s141A σ q ω').card ≤
      ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun ij => s141forb σ ij.1 ij.2 = true),
        (s141X q ω ij.1 ∩ (s062U ω ∩ s062U ω')).card *
          (s141X q ω ij.2 ∩ (s062U ω ∩ s062U ω')).card := by
  have hsub : s141A σ q ω ∩ s141A σ q ω' ⊆
      ((univ : Finset (Fin 3 × Fin 3)).filter fun ij => s141forb σ ij.1 ij.2 = true).biUnion
        fun ij => (s141X q ω ij.1 ∩ (s062U ω ∩ s062U ω')) ×ˢ
          (s141X q ω ij.2 ∩ (s062U ω ∩ s062U ω')) := by
    rintro ⟨u, v⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    obtain ⟨i, j, hf, hu, hv⟩ := s141_mem_A.1 h1
    obtain ⟨hu', hv'⟩ := mem_product.1 (s141_A_sub σ q ω' h2)
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_product, Prod.exists]
    exact ⟨i, j, hf, mem_inter.2 ⟨hu, mem_inter.2 ⟨s141_X_sub_U i hu, hu'⟩⟩,
      mem_inter.2 ⟨hv, mem_inter.2 ⟨s141_X_sub_U j hv, hv'⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun ij _ => card_product _ _

/-- `∑ |X i ∩ I| ≤ |I|`. -/
lemma s141_sum_m_le (hω : ω ∈ s062Cfg n ![r, q + s]) (I : Finset (Fin n)) :
    (s141X q ω 0 ∩ I).card + (s141X q ω 1 ∩ I).card + (s141X q ω 2 ∩ I).card ≤ I.card := by
  obtain ⟨-, -, -, hd, -⟩ := s141_X_facts hω
  have hsI : ∀ i, s141X q ω i ∩ I ⊆ s141X q ω i := fun i => inter_subset_left
  have d01 := (hd 0 1 (by decide)).mono (hsI 0) (hsI 1)
  have d02 := (hd 0 2 (by decide)).mono (hsI 0) (hsI 2)
  have d12 := (hd 1 2 (by decide)).mono (hsI 1) (hsI 2)
  have e1 := card_union_of_disjoint (s := s141X q ω 0 ∩ I) d01
  have e2 := card_union_of_disjoint (s := (s141X q ω 0 ∩ I) ∪ (s141X q ω 1 ∩ I))
    (t := s141X q ω 2 ∩ I) (disjoint_union_left.2 ⟨d02, d12⟩)
  have hsub : (s141X q ω 0 ∩ I) ∪ (s141X q ω 1 ∩ I) ∪ (s141X q ω 2 ∩ I) ⊆ I := by
    intro u hu
    simp only [mem_union, mem_inter] at hu
    rcases hu with (h | h) | h <;> exact h.2
  have := card_le_card hsub
  omega

end Forb

/-! ## The hits -/

section Hits

variable {σ : S141Sig} {q : ℕ} {ω : Fin 2 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s141_mem_J {ur : Fin n × Fin 2} : ur ∈ s141J σ q ω ↔ s141Req σ q ω ur.1 ur.2 := by
  classical
  unfold s141J
  simp only [mem_filter, mem_univ, true_and]

lemma s141_forb (hG : s141G σ q ω x) {u v : Fin n} {i j : Fin 3}
    (hf : s141forb σ i j = true) (hu : u ∈ s141X q ω i) (hv : v ∈ s141X q ω j) :
    x (u, v) = false :=
  hG.1 _ (s141_mem_A.2 ⟨i, j, hf, hu, hv⟩)

lemma s141_row (hG : s141G σ q ω x) {u : Fin n} {r : Fin 2} (hr : s141Req σ q ω u r) :
    ∃ v ∈ ω (s141rq r).1, x (u, v) = true := by
  obtain ⟨⟨i1, i2⟩, hi, hx⟩ := hG.2 (u, r) (s141_mem_J.2 hr)
  have hb : (s141rq r).2 = true := by fin_cases r <;> rfl
  simp only [s062H, hb, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨hi1, hi2⟩ := hi
  subst hi1
  exact ⟨i2, hi2, hx⟩

/-- (d1). -/
lemma s141_hitR (hG : s141G σ q ω x) {u : Fin n} (h1 : u ∉ s141X q ω 1)
    (h2 : σ.sr = true → u ∉ s141X q ω 2) : ∃ v ∈ s141X q ω 0, x (u, v) = true :=
  s141_row (r := 0) hG ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h (by decide)⟩

/-- (d2). -/
lemma s141_hitY (hG : s141G σ q ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    ∃ v ∈ ω 1, x (u, v) = true :=
  s141_row (r := 1) hG ⟨fun h => absurd h (by decide), fun _ => hu⟩

lemma s141_good_E (hG : s141G σ q ω x) {u : Fin n} (hu : u ∉ s062U ω) :
    s062E s141rq ω u x := by
  intro r
  have h1 : u ∉ s141X q ω 1 := fun h => hu (s141_X_sub_U 1 h)
  have h2 : u ∉ s141X q ω 2 := fun h => hu (s141_X_sub_U 2 h)
  exact hG.2 (u, r) (s141_mem_J.2 ⟨fun _ => ⟨h1, fun _ => h2⟩, fun _ => hu⟩)

end Hits

/-! ## The probability of one configuration -/

section Prob

variable {σ : S141Sig} {r q s : ℕ} {ω : Fin 2 → Finset (Fin n)}

/-- The arrows read by `G_ω`. -/
noncomputable def s141ZG (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  s141A σ q ω ∪ (s141J σ q ω).biUnion fun ur => s062H s141rq ω ur.1 ur.2

/-- The arrows read by stage (d3). -/
noncomputable def s141Z1 (σ : S141Sig) (q : ℕ) (ω : Fin 2 → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  s141srcQ σ q ω ×ˢ s141X q ω 1 ∪ s141srcS σ q ω ×ˢ s141X q ω 2

lemma s141_dep_G : DependsOn (s141G σ q ω) ↑(s141ZG σ q ω) := by
  intro x x' hxy
  unfold s141G
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun ur hur => ?_)
  · rw [hxy i (Finset.mem_coe.2 (mem_union_left _ hi))]
  · exact exists_congr fun i => and_congr_right fun hi => by
      rw [hxy i (Finset.mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨ur, hur, hi⟩)))]

lemma s141_dep_S1 : DependsOn (s141S1 σ q ω) ↑(s141Z1 σ q ω) := by
  intro x x' hxy
  unfold s141S1
  refine and_congr (forall₂_congr fun u hu => exists_congr fun v => and_congr_right
    fun hv => ?_) (forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_)
  · rw [hxy (u, v) (Finset.mem_coe.2 (mem_union_left _ (mem_product.2 ⟨hu, hv⟩)))]
  · rw [hxy (u, v) (Finset.mem_coe.2 (mem_union_right _ (mem_product.2 ⟨hu, hv⟩)))]

lemma s141_mem_srcQ {u : Fin n} : u ∈ s141srcQ σ q ω ↔
    u ∈ s141X q ω 1 ∨ (σ.sq = false ∧ u ∈ s141X q ω 2) := by
  cases h : σ.sq <;> simp [s141srcQ, h]

lemma s141_mem_srcS {u : Fin n} : u ∈ s141srcS σ q ω ↔
    (σ.rs = false ∧ u ∈ s141X q ω 0) ∨ (σ.qs = false ∧ u ∈ s141X q ω 1) := by
  cases h1 : σ.rs <;> cases h2 : σ.qs <;> simp [s141srcS, h1, h2]

/-- `s141forb` spelled out. -/
lemma s141_forb_iff (i j : Fin 3) : s141forb σ i j = true ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) ∨ (σ.sr = true ∧ i = 2 ∧ j = 0) ∨
      (σ.rs = true ∧ i = 0 ∧ j = 2) ∨ (σ.sq = true ∧ i = 2 ∧ j = 1) ∨
      (σ.qs = true ∧ i = 1 ∧ j = 2) := by
  simp only [s141forb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc,
    and_assoc]

/-- `G_ω` and stage (d3) read disjoint arrows. -/
lemma s141_ZG_disj (hω : ω ∈ s062Cfg n ![r, q + s]) :
    Disjoint (s141ZG σ q ω) (s141Z1 σ q ω) := by
  obtain ⟨-, -, -, hd, -⟩ := s141_X_facts hω
  have nd : ∀ {i j : Fin 3} {u : Fin n}, i ≠ j → u ∈ s141X q ω i → u ∉ s141X q ω j :=
    fun h hu hu' => Finset.disjoint_left.1 (hd _ _ h) hu hu'
  rw [Finset.disjoint_left]
  rintro ⟨u, v⟩ h1 h2
  -- the arrow of stage (d3)
  have h2' : (u ∈ s141srcQ σ q ω ∧ v ∈ s141X q ω 1) ∨ (u ∈ s141srcS σ q ω ∧ v ∈ s141X q ω 2) := by
    simpa [s141Z1, mem_union, mem_product] using h2
  simp only [s141ZG, mem_union, mem_biUnion] at h1
  rcases h1 with h1 | ⟨⟨u', r'⟩, hur, h1⟩
  · obtain ⟨i, j, hf, hu, hv⟩ := s141_mem_A.1 h1
    rw [s141_forb_iff] at hf
    rcases h2' with ⟨hs, hv'⟩ | ⟨hs, hv'⟩
    · rw [s141_mem_srcQ] at hs
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
          ⟨hsq, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rcases hs with h | ⟨-, h⟩
        · exact nd (by decide) hu h
        · exact nd (by decide) hu h
      · exact nd (by decide) hv hv'
      · exact nd (by decide) hv hv'
      · exact nd (by decide) hv hv'
      · exact nd (by decide) hv hv'
      · rcases hs with h | ⟨hsq', -⟩
        · exact nd (by decide) hu h
        · rw [hsq] at hsq'; exact absurd hsq' (by decide)
      · exact nd (by decide) hv hv'
    · rw [s141_mem_srcS] at hs
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨hrs, rfl, rfl⟩ |
          ⟨-, rfl, rfl⟩ | ⟨hqs, rfl, rfl⟩
      · exact nd (by decide) hv hv'
      · exact nd (by decide) hv hv'
      · rcases hs with ⟨-, h⟩ | ⟨-, h⟩
        · exact nd (by decide) hu h
        · exact nd (by decide) hu h
      · exact nd (by decide) hv hv'
      · rcases hs with ⟨hrs', -⟩ | ⟨-, h⟩
        · rw [hrs] at hrs'; exact absurd hrs' (by decide)
        · exact nd (by decide) hu h
      · exact nd (by decide) hv hv'
      · rcases hs with ⟨-, h⟩ | ⟨hqs', -⟩
        · exact nd (by decide) hu h
        · rw [hqs] at hqs'; exact absurd hqs' (by decide)
  · rw [s141_mem_J] at hur
    obtain ⟨r0, r1⟩ := hur
    have hu0 : u ∈ s062U ω := by
      rcases h2' with ⟨hs, -⟩ | ⟨hs, -⟩
      · rw [s141_mem_srcQ] at hs
        rcases hs with h | ⟨-, h⟩ <;> exact s141_X_sub_U _ h
      · rw [s141_mem_srcS] at hs
        rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> exact s141_X_sub_U _ h
    fin_cases r'
    · have h1' : v ∈ ω 0 ∧ u' = u := by simpa [s062H, s141rq] using h1
      have hv0 : v ∈ s141X q ω 0 := h1'.1
      rcases h2' with ⟨-, hv'⟩ | ⟨-, hv'⟩
      · exact nd (by decide) hv0 hv'
      · exact nd (by decide) hv0 hv'
    · have h1' : v ∈ ω 1 ∧ u' = u := by simpa [s062H, s141rq] using h1
      obtain ⟨-, rfl⟩ := h1'
      exact r1 rfl hu0

/-- `Pr(stage (d3)) ≥ (1 - 2^{-q})^t (1 - 2^{-s})^t`. -/
lemma s141_pr_S1 (hω : ω ∈ s062Cfg n ![r, q + s]) :
    (1 - (1 / 2 : ℝ) ^ q) ^ (r + q + s) * (1 - (1 / 2 : ℝ) ^ s) ^ (r + q + s) ≤
      pr (1 / 2) (s141S1 σ q ω) := by
  classical
  obtain ⟨c0, c1, c2, -, -⟩ := s141_X_facts hω
  have hU : ∀ T : Finset (Fin n), T ⊆ s062U ω → T.card ≤ r + q + s := by
    intro T hT
    have := card_le_card hT
    rw [s062_card_U hω] at this
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    omega
  have hone : ∀ (X : Finset (Fin n)) (k : ℕ), X.card = k → ∀ T : Finset (Fin n),
      T.card ≤ r + q + s → (1 - (1 / 2 : ℝ) ^ k) ^ (r + q + s) ≤
        pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ u ∈ T, ∃ v ∈ X, x (u, v) = true) := by
    intro X k hX T hT
    have h := pr_forall_finset (p := (1 / 2 : ℝ)) T
      (fun u x => ∃ v ∈ X, x (u, v) = true) (fun u => ↑({u} ×ˢ X)) ?_ ?_
    · rw [h]
      have hpu : ∀ u, pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ v ∈ X, x (u, v) = true) =
          1 - (1 / 2 : ℝ) ^ k := by
        intro u
        have := pr_someTrue (p := (1 / 2 : ℝ)) ({u} ×ˢ X)
        rw [card_product, card_singleton, one_mul, hX,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
        rw [← this]
        exact pr_congr fun x => by simp
      rw [Finset.prod_congr rfl fun u _ => hpu u, prod_const]
      have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h1 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      exact pow_le_pow_of_le_one h0 h1 hT
    · intro u _ x x' hxy
      refine exists_congr fun v => and_congr_right fun hv => ?_
      rw [hxy (u, v) (by simp [hv])]
    · intro u _ u' _ huu'
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨a', a''⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact huu' (h1.1.symm.trans h2.1)
  have hQsub : s141srcQ σ q ω ⊆ s062U ω := by
    intro u hu; rw [s141_mem_srcQ] at hu
    rcases hu with h | ⟨-, h⟩ <;> exact s141_X_sub_U _ h
  have hSsub : s141srcS σ q ω ⊆ s062U ω := by
    intro u hu; rw [s141_mem_srcS] at hu
    rcases hu with ⟨-, h⟩ | ⟨-, h⟩ <;> exact s141_X_sub_U _ h
  have hq := hone (s141X q ω 1) q c1 (s141srcQ σ q ω) (hU _ hQsub)
  have hs := hone (s141X q ω 2) s c2 (s141srcS σ q ω) (hU _ hSsub)
  have hdep1 : DependsOn (fun x : Fin n × Fin n → Bool =>
      ∀ u ∈ s141srcQ σ q ω, ∃ v ∈ s141X q ω 1, x (u, v) = true)
      ↑(s141srcQ σ q ω ×ˢ s141X q ω 1) := by
    intro x x' hxy
    refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (Finset.mem_coe.2 (mem_product.2 ⟨hu, hv⟩))]
  have hdep2 : DependsOn (fun x : Fin n × Fin n → Bool =>
      ∀ u ∈ s141srcS σ q ω, ∃ v ∈ s141X q ω 2, x (u, v) = true)
      ↑(s141srcS σ q ω ×ˢ s141X q ω 2) := by
    intro x x' hxy
    refine forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => ?_
    rw [hxy (u, v) (Finset.mem_coe.2 (mem_product.2 ⟨hu, hv⟩))]
  obtain ⟨-, -, -, hd, -⟩ := s141_X_facts hω
  have hdisj : Disjoint (↑(s141srcQ σ q ω ×ˢ s141X q ω 1) : Set (Fin n × Fin n))
      ↑(s141srcS σ q ω ×ˢ s141X q ω 2) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    exact Finset.disjoint_left.1 (hd 1 2 (by decide)) (mem_product.1 h1).2 (mem_product.1 h2).2
  have e := pr_and (p := (1 / 2 : ℝ)) hdep1 hdep2 hdisj
  unfold s141S1
  rw [e]
  have h0 : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ s) ^ (r + q + s) := by
    have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  exact mul_le_mul hq hs h0 (pr_nonneg (by norm_num) (by norm_num) _)

/-- **`Pr(Good ω)` from below.** -/
theorem s141_pr_ge (hω : ω ∈ s062Cfg n ![r, q + s]) {ε : ℝ}
    (hε : ∀ r', (1 - 1 / 2 : ℝ) ^ (![r, q + s] : Fin 2 → ℕ) (s141rq r').1 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - 1 / 2 : ℝ) ^ s141α σ r q s * (1 - ε) ^ (2 * (r + q + s)) *
      s062e0 (1 - 1 / 2) ![r, q + s] s141rq ^ (n - (r + q + s)) *
        ((1 - (1 / 2 : ℝ) ^ q) ^ (r + q + s) * (1 - (1 / 2 : ℝ) ^ s) ^ (r + q + s)) ≤
      pr (1 / 2) (s141Good σ q ω) := by
  have ht : ∑ i, (s141DG σ n r q s).s i = r + q + s := by
    simp [s141DG, Fin.sum_univ_two]; ring
  have h := s062_pr_good_ge (by norm_num) (by norm_num) (s141DG σ n r q s)
    s141_rq_inj hω
    (s141J σ q ω) ?_ ?_ ?_ (fun x => Iff.rfl) hε hε0 hε1
  · rw [ht, show (s141DG σ n r q s).A ω = s141A σ q ω from rfl, s141_card_A hω] at h
    have hind := pr_and (p := (1 / 2 : ℝ)) (s141_dep_G (σ := σ) (q := q) (ω := ω))
      (s141_dep_S1 (σ := σ) (q := q) (ω := ω)) (Finset.disjoint_coe.2 (s141_ZG_disj hω))
    unfold s141Good
    rw [hind]
    have h0 : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ q) ^ (r + q + s) * (1 - (1 / 2 : ℝ) ^ s) ^
        (r + q + s) := by
      have a1 : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a2 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    exact mul_le_mul h (s141_pr_S1 hω) h0 (pr_nonneg (by norm_num) (by norm_num) _)
  · intro u hu r'
    have h1 : u ∉ s141X q ω 1 := fun h => hu (s141_X_sub_U 1 h)
    have h2 : u ∉ s141X q ω 2 := fun h => hu (s141_X_sub_U 2 h)
    exact s141_mem_J.2 ⟨fun _ => ⟨h1, fun _ => h2⟩, fun _ => hu⟩
  · rintro ⟨u, r'⟩ - hr
    fin_cases r' <;> simp [s141DG, s141rq] at hr
  · rintro ⟨u, r'⟩ hur
    rw [s141_mem_J] at hur
    obtain ⟨r0, r1⟩ := hur
    rw [Finset.disjoint_left]
    rintro ⟨u', v'⟩ h1 h2
    have hA := s141_A_sub σ q ω h1
    obtain ⟨i, j, hf, hu, hv⟩ := s141_mem_A.1 (show (u', v') ∈ s141A σ q ω from h1)
    obtain ⟨-, -, -, hd, -⟩ := s141_X_facts hω
    fin_cases r'
    · have h2' : v' ∈ ω 0 ∧ u = u' := by simpa [s141DG, s141rq, s062H] using h2
      obtain ⟨hv0, rfl⟩ := h2'
      obtain ⟨n1, n2⟩ := r0 rfl
      rw [s141_forb_iff] at hf
      have hv0' : v' ∈ s141X q ω 0 := hv0
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hsr, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
          ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact Finset.disjoint_left.1 (hd 0 1 (by decide)) hv0' hv
      · exact n1 hu
      · exact Finset.disjoint_left.1 (hd 0 2 (by decide)) hv0' hv
      · exact n2 hsr hu
      · exact Finset.disjoint_left.1 (hd 0 2 (by decide)) hv0' hv
      · exact Finset.disjoint_left.1 (hd 0 1 (by decide)) hv0' hv
      · exact Finset.disjoint_left.1 (hd 0 2 (by decide)) hv0' hv
    · have h2' : v' ∈ ω 1 ∧ u = u' := by simpa [s141DG, s141rq, s062H] using h2
      obtain ⟨-, rfl⟩ := h2'
      exact r1 rfl (mem_product.1 hA).1

end Prob

end Modal.Random
