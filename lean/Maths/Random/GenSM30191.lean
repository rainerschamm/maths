import Maths.Random.GenSMMoment
import Maths.Statements.S077

/-!
# GenSM, part 6 (test): frame 30191 (Theorems 77 and 186), the probabilistic part

The book's configurations `ω = (S, C, P, Q, D)` (`ω 0, …, ω 4`, sizes `k, c, m, b - m, d`; the
book's `|P| = p` is `m` here) with the event `G_ω` of Theorem 77 ((g1)–(g6) and `S`
independent), written as a `GenSM` specification (`s186Spec`): absent arrows
`S×S ∪ C×S ∪ C×(P∪Q) ∪ P×D`, six requirements with exempt sets `S ∪ C`, `∅`,
`S ∪ C ∪ P ∪ Q`, `C`, `S ∪ C ∪ P ∪ D`, `P`. `W` counts the configurations whose specification
holds (`s186W`).

Verified here (every `0 ≤ p ≤ 1` unless stated):

* `s186_good77`: a configuration whose specification holds satisfies `Good77` of
  `Maths/Statements/S077.lean`, hence (with `Deg`) gives a 30191-partition.
* `s186_determined`, **`s186_mult`** (the book's (1), the obstacle "several good configurations
  per seed"): `S` and `x` determine `C`, `B = P ∪ Q` and, given `P`, also `D`; so at most
  `C(b, m)` configurations with first set `S` are good.
* `s186_pr_E`: at an outside point the six requirements have probability
  `e₀ = (1-q^k)(1-q^c)²(1-q^m)²(1-q^d)`.
* **`s186_ex_W_sq_le`** (the second moment at a fixed `n`, every range of the book at once):
  with `i = |S ∩ S'|`, the pairs with `i ≤ i₁` or `S = S'` (far pairs and the book's Lemma E)
  are bounded by the framework's pair bound `s186PB`, and the pairs with `i > i₁`, `S ≠ S'`
  by multiplicity: `C(b,m) ∑_{S'} q^{|A ∪ S'×S'|} e₀^{#(U ∪ S')ᶜ}` (`s186CB`).
* `s186_ex_W_ge`: `E[W] ≥ ∑_ω q^{|A ω|} e₀^{n-t} (1 - ∑_{v ∈ U} ∑_r q^{|H_r(v) \ A|})`.
* **`s186_present_of_bound`** (`p = 1/2` or any `p`): frame 30191 is present if the explicit
  quantity `s186Psi` (the bound of `s186_ex_W_sq_le` divided by the square of the bound of
  `s186_ex_W_ge`) tends to `1` and `n C(n,t) q^{n-t} → 0`.

**Not verified**: that `s186Psi → 1` for the book's sizes. This is the counting and real
analysis of Steps 1–3 of Theorem 77 (equivalently of Theorem 186 with `ξ = 1.5`): the first
moment (3)–(4), Lemma 78 (verified separately, `Maths/Random/S077Lam.lean`) inside the far
range, the middle ranges, Lemma D, and Lemma E's estimate of `s186PB` for two configurations
with the same seed. So Theorem 77 is still conditional, but its hypothesis is now an inequality
between explicit finite sums of explicit products, with every probabilistic step verified.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045 Modal.S077

variable {n : ℕ} {p : ℝ}

/-- The sizes `(k, c, m, b - m, d)` of `(S, C, P, Q, D)`. -/
def s186sz (k c m b d : ℕ) : Fin 5 → ℕ := ![k, c, m, b - m, d]

/-- The forbidden arrows `S×S ∪ C×S ∪ C×(P∪Q) ∪ P×D`. -/
def s186A (ω : Fin 5 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3) ∪ ω 2 ×ˢ ω 4

/-- The six requirements (g1)–(g6). -/
def s186req (ω : Fin 5 → Finset (Fin n)) : Fin 6 → Req n :=
  ![⟨true, ω 0, ω 0 ∪ ω 1⟩, ⟨true, ω 1, ∅⟩, ⟨false, ω 1, ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3⟩,
    ⟨true, ω 2, ω 1⟩, ⟨false, ω 2, ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4⟩, ⟨true, ω 4, ω 2⟩]

/-- The specification of `G_ω`. -/
def s186Spec (ω : Fin 5 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s186A ω
  R := 6
  req := s186req ω

lemma s186_valid (ω : Fin 5 → Finset (Fin n)) : (s186Spec ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    have h := s062_sub_U ω
    intro i hi
    simp only [s186Spec, s186A, mem_union, mem_product] at hi ⊢
    rcases hi with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b | b⟩) | ⟨a, b⟩ <;> exact ⟨h _ a, h _ b⟩
  X_sub r := by
    have h := s062_sub_U ω
    fin_cases r <;> simp [s186Spec, s186req, h]
  disj := disjoint_empty_left _

/-- The good event. -/
def s186G (ω : Fin 5 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s186Spec ω).Holds x

/-- `W`: the number of configurations of the given sizes whose specification holds. -/
noncomputable def s186W (k c m b d : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s186sz k c m b d)) (fun _ => 1) s186G x

/-! ## The good event gives `Good77` -/

lemma s186_out {ρ : Req n} (ho : ρ.out = true) {v : Fin n} {x : Fin n × Fin n → Bool}
    (h : ∃ i ∈ ρ.H v, x i = true) : ∃ w ∈ ρ.X, x (v, w) = true := by
  obtain ⟨⟨a, b⟩, hi, hx⟩ := h
  simp only [Req.H, ho, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨rfl, hb⟩ := hi
  exact ⟨b, hb, hx⟩

lemma s186_in {ρ : Req n} (ho : ρ.out = false) {v : Fin n} {x : Fin n × Fin n → Bool}
    (h : ∃ i ∈ ρ.H v, x i = true) : ∃ w ∈ ρ.X, x (w, v) = true := by
  obtain ⟨⟨a, b⟩, hi, hx⟩ := h
  simp only [Req.H, ho, Bool.false_eq_true, ite_false, mem_product, mem_singleton] at hi
  obtain ⟨ha, rfl⟩ := hi
  exact ⟨a, ha, hx⟩

lemma s186_req {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s186G ω x)
    (r : Fin 6) (v : Fin n) (hv : v ∉ (s186req ω r).O) :
    ∃ i ∈ (s186req ω r).H v, x i = true :=
  h.2 v r (mem_filter.2 ⟨mem_univ _, hv⟩)

lemma s186_neg {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s186G ω x)
    {u v : Fin n} (hi : (u, v) ∈ s186A ω) : x (u, v) = false :=
  h.1.2 _ hi

/-- **A good configuration satisfies (g1)–(g6) and `S` independent.** -/
theorem s186_good77 {ω : Fin 5 → Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s186G ω x) :
    Good77 (ω 0) (ω 1) (ω 2) (ω 3) (ω 4) x := by
  refine ⟨fun u hu v hv => s186_neg h (by simp [s186A, hu, hv]),
    fun u hu v hv => s186_neg h (by simp [s186A, hu, hv]),
    fun u hS hC => s186_out rfl (s186_req h 0 u (by simp [s186req, hS, hC])),
    fun u => s186_out rfl (s186_req h 1 u (by simp [s186req])),
    fun u hu v hv => s186_neg h (by simp only [s186A, mem_union, mem_product] at hv ⊢; tauto),
    fun u h0 h1 h2 h3 => s186_in rfl (s186_req h 2 u (by simp [s186req, h0, h1, h2, h3])),
    fun u hC => s186_out rfl (s186_req h 3 u (by simp [s186req, hC])),
    fun u hu v hv => s186_neg h (by simp [s186A, hu, hv]),
    fun u h0 h1 h2 h4 => s186_in rfl (s186_req h 4 u (by simp [s186req, h0, h1, h2, h4])),
    fun u hP => s186_out rfl (s186_req h 5 u (by simp [s186req, hP]))⟩

/-! ## What a seed determines: the multiplicity bound (1) -/

/-- `C(S)`: the points outside `S` without an arrow into `S`. -/
def s186Cset (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ ∀ w ∈ S, x (u, w) = false

/-- `B(S, C)`: the points outside `S ∪ C` without an arrow from `C`. -/
def s186Bset (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ ∀ w ∈ C, x (w, u) = false

/-- `D(S, C, P)`: the points outside `S ∪ C ∪ P` without an arrow from `P`. -/
def s186Dset (S C P : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ u ∉ P ∧ ∀ w ∈ P, x (w, u) = false

/-- **What a seed determines** (the book's paragraph before (1)). -/
theorem s186_determined {s : Fin 5 → ℕ} {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {x : Fin n × Fin n → Bool} (h : s186G ω x) :
    ω 1 = s186Cset (ω 0) x ∧ ω 2 ∪ ω 3 = s186Bset (ω 0) (ω 1) x ∧
      ω 4 = s186Dset (ω 0) (ω 1) (ω 2) x := by
  have hd := (s062_mem_cfg.1 hω).2
  have dj : ∀ a b : Fin 5, a ≠ b → ∀ u, u ∈ ω a → u ∉ ω b :=
    fun a b hab u hu hu' => Finset.disjoint_left.1 (hd a b hab) hu hu'
  obtain ⟨hSS, hCS, hS1, -, hCB, hC3, -, hPD, hP5, -⟩ := s186_good77 h
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [s186Cset, mem_filter, mem_univ, true_and]
    constructor
    · intro hu; exact ⟨dj 1 0 (by decide) u hu, fun w hw => hCS u hu w hw⟩
    · rintro ⟨hS, hno⟩
      by_contra hC
      obtain ⟨w, hw, hx⟩ := hS1 u hS hC
      rw [hno w hw] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s186Bset, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro (hu | hu)
      · exact ⟨dj 2 0 (by decide) u hu, dj 2 1 (by decide) u hu,
          fun w hw => hCB w hw u (mem_union_left _ hu)⟩
      · exact ⟨dj 3 0 (by decide) u hu, dj 3 1 (by decide) u hu,
          fun w hw => hCB w hw u (mem_union_right _ hu)⟩
    · rintro ⟨hS, hC, hno⟩
      by_contra hPQ
      push Not at hPQ
      obtain ⟨w, hw, hx⟩ := hC3 u hS hC hPQ.1 hPQ.2
      rw [hno w hw] at hx; exact Bool.noConfusion hx
  · ext u
    simp only [s186Dset, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      exact ⟨dj 4 0 (by decide) u hu, dj 4 1 (by decide) u hu, dj 4 2 (by decide) u hu,
        fun w hw => hPD w hw u hu⟩
    · rintro ⟨hS, hC, hP, hno⟩
      by_contra hD
      obtain ⟨w, hw, hx⟩ := hP5 u hS hC hP hD
      rw [hno w hw] at hx; exact Bool.noConfusion hx

/-- Two good configurations with the same `S` and `P` are equal. -/
theorem s186_unique {s : Fin 5 → ℕ} {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hω' : ω' ∈ s062Cfg n s) {x : Fin n × Fin n → Bool} (h : s186G ω x) (h' : s186G ω' x)
    (h0 : ω 0 = ω' 0) (h2 : ω 2 = ω' 2) : ω = ω' := by
  obtain ⟨c1, b1, d1⟩ := s186_determined hω h
  obtain ⟨c1', b1', d1'⟩ := s186_determined hω' h'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  have e3 : ω 3 = ω' 3 := by
    have hd := (s062_mem_cfg.1 hω).2 2 3 (by decide)
    have hd' := (s062_mem_cfg.1 hω').2 2 3 (by decide)
    have : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3 := by rw [b1, b1', h0, e1]
    rw [← union_sdiff_cancel_left hd, ← union_sdiff_cancel_left hd', this, h2]
  have e4 : ω 4 = ω' 4 := by rw [d1, d1', h0, e1, h2]
  funext a
  fin_cases a
  · exact h0
  · exact e1
  · exact h2
  · exact e3
  · exact e4

/-- **The multiplicity bound (1)**: at most `C(b, m)` good configurations have first set `S`. -/
theorem s186_mult {k c m b d : ℕ} (hmb : m ≤ b) (S : Finset (Fin n))
    (x : Fin n × Fin n → Bool) (T : Finset (Fin 5 → Finset (Fin n)))
    (hT : T ⊆ s062Cfg n (s186sz k c m b d)) (hTS : ∀ ω ∈ T, ω 0 = S ∧ s186G ω x) :
    T.card ≤ b.choose m := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hB : (s186Bset S (s186Cset S x) x).card = b := by
    obtain ⟨c1, b1, -⟩ := s186_determined (hT hω₀) (hTS ω₀ hω₀).2
    rw [← (hTS ω₀ hω₀).1, ← c1, ← b1, card_union_of_disjoint
      ((s062_mem_cfg.1 (hT hω₀)).2 2 3 (by decide))]
    have hc := (s062_mem_cfg.1 (hT hω₀)).1
    rw [hc 2, hc 3]; simp [s186sz]; omega
  calc T.card ≤ (powersetCard m (s186Bset S (s186Cset S x) x)).card := by
        refine card_le_card_of_injOn (fun ω => ω 2) (fun ω hω => ?_) fun ω hω ω' hω' he => ?_
        · obtain ⟨c1, b1, -⟩ := s186_determined (hT hω) (hTS ω hω).2
          rw [mem_coe, mem_powersetCard, ← (hTS ω hω).1, ← c1, ← b1]
          refine ⟨subset_union_left, ?_⟩
          rw [(s062_mem_cfg.1 (hT hω)).1 2]; rfl
        · exact s186_unique (hT hω) (hT hω') (hTS ω hω).2 (hTS ω' hω').2
            ((hTS ω hω).1.trans (hTS ω' hω').1.symm) he
    _ = b.choose m := by rw [card_powersetCard, hB]

/-! ## The outside points -/

/-- `e₀ = (1-q^k)(1-q^c)²(1-q^m)²(1-q^d)`. -/
noncomputable def s186e0 (q : ℝ) (k c m d : ℕ) : ℝ :=
  (1 - q ^ k) * (1 - q ^ c) * (1 - q ^ c) * (1 - q ^ m) * (1 - q ^ m) * (1 - q ^ d)

/-- At an outside point the six requirements are on disjoint arrows: `Pr(E_v) = e₀`. -/
theorem s186_pr_E {k c m b d : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {v : Fin n} (hv : v ∉ s062U ω) :
    pr p ((s186Spec ω).E v) = s186e0 (1 - p) k c m d := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  have hvU : ∀ a, v ∉ ω a := fun a h => hv (s062_sub_U ω a h)
  have hact : (s186Spec ω).act v = univ := by
    ext r
    simp only [Spec.act, mem_filter, mem_univ, true_and, iff_true]
    fin_cases r <;> simp [s186Spec, s186req, hvU]
  rw [gsm_pr_E_eq, hact]
  · show ∏ r : Fin 6, (1 - (1 - p) ^ (s186req ω r).X.card) = _
    rw [Fin.prod_univ_six]
    simp [s186req, hc, s186sz, s186e0]
  · intro r _ r' _ hrr'
    refine gsm_H_disj _ _ (by fin_cases r <;> simp [s186Spec, s186req, hvU]) fun ho => ?_
    fin_cases r <;> fin_cases r' <;> simp_all [s186Spec, s186req]

/-! ## The second moment at a fixed `n` -/

/-- The pair bound of the framework for two configurations. -/
noncomputable def s186PB (p : ℝ) (k c m d : ℕ) (ω ω' : Fin 5 → Finset (Fin n)) : ℝ :=
  (1 - p) ^ (s186A ω ∪ s186A ω').card *
    ∏ v ∈ univ \ (s062U ω ∪ s062U ω'), (s186e0 (1 - p) k c m d ^ 2 +
      ∑ r : Fin 6, ∑ r' : Fin 6, (1 - p) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card)

/-- The close bound: one configuration and an independent set `S'`. -/
noncomputable def s186CB (p : ℝ) (k c m d : ℕ) (ω : Fin 5 → Finset (Fin n))
    (S' : Finset (Fin n)) : ℝ :=
  (1 - p) ^ (s186A ω ∪ S' ×ˢ S').card *
    s186e0 (1 - p) k c m d ^ (univ \ (s062U ω ∪ S')).card

/-- The pairs bounded by the pair bound: `|S ∩ S'| ≤ i₁` or `S = S'`. -/
def s186Far (i₁ : ℕ) (ω ω' : Fin 5 → Finset (Fin n)) : Prop :=
  (ω 0 ∩ ω' 0).card ≤ i₁ ∨ ω 0 = ω' 0

instance s186Far_dec (i₁ : ℕ) : DecidableRel (s186Far (n := n) i₁) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma s186_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c m b d : ℕ}
    {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) :
    pr p (fun x => s186G ω x ∧ s186G ω' x) ≤ s186PB p k c m d ω ω' := by
  refine (gsm_pr_pair_le hp hp1 _ _ (s186_valid ω) (s186_valid ω')).trans (le_of_eq ?_)
  rw [gsm_pr_pre_pair _ _ (by simp [s186Spec])]
  unfold s186PB
  simp only [s186Spec, union_empty, card_empty, pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hvU' : v ∉ s062U ω' := fun h => (mem_sdiff.1 hv).2 (mem_union_right _ h)
  have e1 := s186_pr_E (p := p) hω hvU
  have e2 := s186_pr_E (p := p) hω' hvU'
  simp only [s186Spec] at e1 e2
  rw [e1, e2, sq]
  congr 1
  have hall : ∀ (ω₁ : Fin 5 → Finset (Fin n)), v ∉ s062U ω₁ →
      (s186Spec ω₁).act v = univ := fun ω₁ h => by
    have hvU : ∀ a, v ∉ ω₁ a := fun a h' => h (s062_sub_U ω₁ a h')
    ext r
    simp only [Spec.act, mem_filter, mem_univ, true_and, iff_true]
    fin_cases r <;> simp [s186Spec, s186req, hvU]
  have a1 := hall ω hvU
  have a2 := hall ω' hvU'
  simp only [s186Spec] at a1 a2
  rw [a1, a2]
  rfl

lemma s186_close_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c m b d : ℕ}
    {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (S' : Finset (Fin n)) :
    pr p (fun x => s186G ω x ∧ Ind S' x) ≤ s186CB p k c m d ω S' := by
  let σ' : Spec n := ⟨S', ∅, S' ×ˢ S', 0, Fin.elim0⟩
  have hv' : σ'.Valid := ⟨empty_subset _, subset_rfl, fun r => r.elim0, disjoint_empty_left _⟩
  have h1 := gsm_pr_holds_pre_le hp hp1 (s186Spec ω) σ' (s186_valid ω) hv'
  rw [gsm_pr_pre_pair _ _ (by simp [σ', s186Spec])] at h1
  refine (pr_mono hp hp1 fun x ⟨h, h'⟩ => ⟨h, fun i hi => absurd hi (notMem_empty i),
    h'⟩).trans (h1.trans (le_of_eq ?_))
  rw [Finset.prod_congr rfl fun v hv => s186_pr_E (p := p) hω
    (fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)), Finset.prod_const]
  simp [σ', s186Spec, s186CB]

/-- **The second moment at a fixed `n`**, every range of the book: pairs with `|S ∩ S'| ≤ i₁`
or `S = S'` by the pair bound, the others by the multiplicity bound (1). -/
theorem s186_ex_W_sq_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c m b d : ℕ} (hmb : m ≤ b) (i₁ : ℕ) :
    ex p (fun x => s186W (n := n) k c m b d x ^ 2) ≤
      ∑ ω ∈ s062Cfg n (s186sz k c m b d),
        (∑ ω' ∈ s062Cfg n (s186sz k c m b d) with s186Far i₁ ω ω', s186PB p k c m d ω ω' +
          ∑ S' ∈ powersetCard k univ with i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S',
            (b.choose m : ℝ) * s186CB p k c m d ω S') := by
  classical
  set Cf := s062Cfg n (s186sz k c m b d)
  have h := gsm_ex_W_sq_le hp hp1 Cf (fun _ => (1 : ℝ)) s186G (fun _ _ => zero_le_one)
    (fun ω ω' => ¬ s186Far i₁ ω ω')
    (fun ω => ∑ ω' ∈ Cf with s186Far i₁ ω ω', s186PB p k c m d ω ω')
    ?_ (fun ω => ω 0)
    (fun ω => (powersetCard k univ).filter fun S' => i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S')
    (fun _ => ((b.choose m : ℕ) : ℝ)) (fun S' => Ind S') ?_ ?_
  · unfold s186W
    refine h.trans (Finset.sum_le_sum fun ω hω => ?_)
    rw [one_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun S' _ => ?_)
    exact mul_le_mul_of_nonneg_left (s186_close_le hp hp1 hω S') (by positivity)
  · intro ω hω
    simp only [not_not, one_mul]
    exact Finset.sum_le_sum fun ω' hω' => s186_pair_le hp hp1 hω (mem_filter.1 hω').1
  · intro ω _ ω' hω' hcl
    simp only [s186Far, not_or, not_le] at hcl
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hcl.1, hcl.2⟩
    rw [(s062_mem_cfg.1 hω').1 0]; rfl
  · intro S' x
    exact gsm_mult_of_card Cf s186G (fun ω => ω 0) S' (Ind S') (b.choose m)
      (fun ω _ x h0 hg i hi => by
        rw [← h0] at hi
        obtain ⟨a, b⟩ := i
        simp only [mem_product] at hi
        exact s186_neg hg (by simp [s186A, hi.1, hi.2]))
      (fun x _ T hT hTS => s186_mult hmb S' x T hT hTS) x

/-! ## The first moment and the reduction -/

/-- The lower bound of the framework for one configuration. -/
noncomputable def s186Pi (p : ℝ) (k c m d : ℕ) (ω : Fin 5 → Finset (Fin n)) : ℝ :=
  (1 - p) ^ (s186A ω).card * s186e0 (1 - p) k c m d ^ (univ \ s062U ω).card *
    (1 - ∑ v ∈ s062U ω, ∑ r ∈ (s186Spec ω).act v,
      (1 - p) ^ ((s186req ω r).H v \ s186A ω).card)

theorem s186_pr_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k c m b d : ℕ} {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) : s186Pi p k c m d ω ≤ pr p (s186G ω) := by
  have h := gsm_pr_holds_ge hp hp1 (s186Spec ω) (s186_valid ω)
  rw [gsm_pr_core _ (s186_valid ω), Finset.prod_congr rfl fun v hv => s186_pr_E (p := p) hω
    (mem_sdiff.1 hv).2, Finset.prod_const] at h
  change _ ≤ pr p (s186Spec ω).Holds
  simpa [s186Pi, s186Spec] using h

/-- `E[W] ≥ ∑_ω Π(ω)`. -/
theorem s186_ex_W_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (k c m b d : ℕ) :
    ∑ ω ∈ s062Cfg n (s186sz k c m b d), s186Pi p k c m d ω ≤
      ex p (s186W (n := n) k c m b d) := by
  unfold s186W; rw [gsm_ex_W]
  exact Finset.sum_le_sum fun ω hω => by rw [one_mul]; exact s186_pr_ge hp hp1 hω

/-- The explicit ratio: the bound of `s186_ex_W_sq_le` over the square of the bound of
`s186_ex_W_ge`. -/
noncomputable def s186Psi (p : ℝ) (n k c m b d i₁ : ℕ) : ℝ :=
  (∑ ω ∈ s062Cfg n (s186sz k c m b d),
    (∑ ω' ∈ s062Cfg n (s186sz k c m b d) with s186Far i₁ ω ω', s186PB p k c m d ω ω' +
      ∑ S' ∈ powersetCard k univ with i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S',
        (b.choose m : ℝ) * s186CB p k c m d ω S')) /
  (∑ ω ∈ s062Cfg n (s186sz k c m b d), s186Pi p k c m d ω) ^ 2

/-- **Frame 30191 is present** if the explicit ratio `s186Psi` tends to `1` (with a positive
first-moment bound) and every point eventually has a successor outside every `t`-set. -/
theorem s186_present_of_bound (hp0 : 0 < p) (hp1 : p < 1) (k c m b d i₁ : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) (hmb : ∀ᶠ n in atTop, m n ≤ b n)
    (hpos : ∀ᶠ n in atTop,
      0 < ∑ ω ∈ s062Cfg n (s186sz (k n) (c n) (m n) (b n) (d n)),
        s186Pi p (k n) (c n) (m n) (d n) ω)
    (hpsi : Tendsto (fun n => s186Psi p n (k n) (c n) (m n) (b n) (d n) (i₁ n)) atTop (𝓝 1))
    (hdeg : Tendsto (fun n : ℕ => (n : ℝ) * n.choose (k n + c n + m n + d n) *
      (1 - p) ^ (n - (k n + c n + m n + d n))) atTop (𝓝 0)) :
    Modal.Present p frame30191 := by
  refine gsm_present_of_ratio frame30191 hp0 hp1
    (fun n => s186W (n := n) (k n) (c n) (m n) (b n) (d n))
    (fun n x => Deg (k n + c n + m n + d n) x) ?_ ?_
    (fun n => s186Psi p n (k n) (c n) (m n) (b n) (d n) (i₁ n)) ?_ hpsi ?_
  · filter_upwards [hk] with n hkn x hx hdg
    unfold s186W at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hc := (s062_mem_cfg.1 hω).1
    have hd := (s062_mem_cfg.1 hω).2
    have hcard : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4).card = k n + c n + m n + d n := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hc 0, hc 1,
        hc 2, hc 4]
      · rfl
      · exact hd 0 1 (by decide)
      · exact disjoint_union_left.2 ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
      · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hd 0 4 (by decide),
          hd 1 4 (by decide)⟩, hd 2 4 (by decide)⟩
    have hSne : (ω 0).Nonempty := by
      rw [← card_pos, hc 0]; exact hkn
    exact s077_mapsOnto_of_good (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 4 (by decide))
      (hd 1 2 (by decide)) (hd 1 4 (by decide)) (hd 2 4 (by decide)) hSne (s186_good77 hg)
      (hcard ▸ hdg)
  · filter_upwards [hpos] with n h
    exact h.trans_le (s186_ex_W_ge hp0.le hp1.le _ _ _ _ _)
  · filter_upwards [hmb, hpos] with n hm h
    have h1 := s186_ex_W_sq_le (n := n) (k := k n) (c := c n) (d := d n) hp0.le hp1.le hm (i₁ n)
    have h2 := s186_ex_W_ge (n := n) hp0.le hp1.le (k n) (c n) (m n) (b n) (d n)
    unfold s186Psi
    have h0 : 0 ≤ ex p (fun x => s186W (n := n) (k n) (c n) (m n) (b n) (d n) x ^ 2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp0.le hp1.le x) (sq_nonneg _)
    exact div_le_div₀ (le_trans h0 h1) h1 (by positivity) (pow_le_pow_left₀ h.le h2 2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg hp0.le hp1.le _)
      (Eventually.of_forall fun n => pr_not_deg_le hp0.le hp1.le _)

end Modal.GenSM
