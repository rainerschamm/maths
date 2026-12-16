import Maths.Random.S208Defs

/-!
# S208/S210: one marked set — `P(D)`, and `P(D ∧ ¬H) ≤ ε P(D)`

For a marked set (`|S| = k`, `w ∈ S`, `N = |Sᶜ| = n - k`), at `p = 1/2`:

* `pr_Dg`: `P(D) = 2^{-k²} β^N` (`β = 1 - 2^{-k-1}`), for every parameter `P`;
* `pr_sig`: the signature of `v ∉ S` is `σ = (c, a, b, e)` with probability
  `psig k σ = ¼ · pb(b) · pb(e)`, `pb(1) = 1 - 2^{-(k-1)}`, `pb(0) = 2^{-(k-1)}`;
* `pr_badH_le`: `P(D ∧ ¬H) ≤ P(D) ε`,
  `ε = 16 μ₀/(μ₀ - m)² + 16 n 2^{-m} + 8 k 2^{-m} + 4 n 4^{-k}`, `μ₀ = N p_min`,
  `p_min = ¼ 2^{-(k-1)} (1 - 2^{-(k-1)})`, for any natural `m < μ₀`.

The book's proof (Theorem 208, "`P(H | D) → 1`"; Theorem 210 refers to it): the clusters are
large, (h1) and (h2) by "fair coins given the clusters", (h3) by a union bound. Differences:
* **Sizes.** Instead of Chernoff for the five small sets and linear sizes for the large ones, every
  needed cluster contains the points of one *good* signature (`goodP`: `e = 1`, or `c = 0, b = 1`,
  and not the excluded `(1, aE, 0)`), and the number of points of a good signature is at least
  `m` outside an event of conditional probability `μ₀/(μ₀ - m)²` (Chebyshev restricted to `D`,
  `s207_cheb`, with the exact product formula `pr_DgX`). The smallest good signatures,
  `(0,a,1,0)`, `(1,a,0,1)`, `(0,a,0,1)`, have probability `p_min ≈ 2^{-(k+1)}`, the book's small
  sets.
* **(h2) for `Y_{ab}`.** As in the book: `j' ∈ J` has no arrow into `Y_{ab}` only if it has none
  into `{c = 0, a, b}`, which does not depend on the arrows from `J`; conditioning on the arrows
  into `S` and from `w` (`K1`).
* **(h3).** The union bound over `v` and the two signatures `(0, a, 0, 0)`: `4 n 4^{-k}` (the book's
  `4 n 2^{-2k}`).
-/

namespace Modal.S208

open Modal.Random Modal.S207 Finset

variable {n : ℕ} {P : Par} {S : Finset (Fin n)} {w j0 : Fin n}

lemma half_af (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by cases b <;> norm_num [af]

lemma pr_allEq_half (K : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Bool) :
    pr (1 / 2) (fun x : St n => ∀ i ∈ K, x i = c i) = (1 / 2) ^ K.card := by
  rw [pr_allEq, Finset.prod_congr rfl (fun i _ => half_af (c i)), prod_const]

/-! ## The arrows inside `S` -/

lemma dep_Ain' : Modal.Random.DependsOn (Ain' P S w j0) ↑(S ×ˢ S) := fun x y h => by
  simp only [Ain']
  refine forall₂_congr fun u hu => forall₂_congr fun v hv => ?_
  rw [h (u, v) (by simp [hu, hv])]

lemma pr_Ain' : pr (1 / 2) (Ain' P S w j0) = (1 / 2) ^ (S.card ^ 2) := by
  rw [pr_congr (B := fun x : St n => ∀ i ∈ S ×ˢ S, x i = pres P w j0 i.1 i.2) (fun x => by
    simp only [Ain', mem_product]
    exact ⟨fun h i hi => h _ hi.1 _ hi.2, fun h u hu v hv => h (u, v) ⟨hu, hv⟩⟩)]
  rw [pr_allEq_half, card_product, sq]

/-- The product formula with prescribed arrows inside `S`. -/
theorem pr_prodG (e : Fin n → St n → Prop)
    (he : ∀ v ∈ Sᶜ, Modal.Random.DependsOn (e v) ↑(Kfull S v)) :
    pr (1 / 2) (fun x => Ain' P S w j0 x ∧ ∀ v ∈ Sᶜ, e v x) =
      (1 / 2) ^ (S.card ^ 2) * ∏ v ∈ Sᶜ, pr (1 / 2) (e v) := by
  classical
  have hdep := DependsOn.forall_finset Sᶜ e (fun v => ↑(Kfull S v)) he
  by_cases hS : ∃ v, v ∉ S
  · obtain ⟨v0, hv0⟩ := hS
    rw [pr_and dep_Ain' hdep (disj_Ain_Kfull hv0), pr_Ain',
      pr_forall_finset Sᶜ e _ he (fun v hv v' hv' h => disj_Kfull (mem_compl.1 hv)
        (mem_compl.1 hv') h)]
  · push Not at hS
    have hc : Sᶜ = ∅ := by ext v; simp [hS v]
    simp only [hc, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.prod_empty, mul_one]
    exact pr_Ain'

/-! ## Exclusion -/

lemma dep_excl (hw : w ∈ S) (v : Fin n) : Modal.Random.DependsOn (excl P S w v) ↑(Kfull S v) := by
  intro x y h
  have h1 : x (w, v) = y (w, v) := h _ (by simp [Kfull, hw])
  have h2 : x (v, w) = y (v, w) := h _ (by simp [Kfull, hw])
  simp only [excl, h1, h2]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s hs => by
    rw [h (v, s) (by simp [Kfull, mem_of_mem_erase hs])]

lemma pr_excl (hw : w ∈ S) {v : Fin n} (hv : v ∉ S) :
    pr (1 / 2) (excl P S w v) = (1 / 2) ^ (S.card + 1) := by
  have hvw : v ≠ w := fun h => hv (h ▸ hw)
  set ce : Fin n × Fin n → Bool := fun i =>
    if i = (w, v) then true else if i = (v, w) then P.aE else false
  have hnot : (w, v) ∉ ({v} ×ˢ S : Finset (Fin n × Fin n)) := by
    simp only [mem_product, mem_singleton, not_and]; intro h; exact absurd (h ▸ hw) hv
  rw [pr_congr (B := fun x : St n => ∀ i ∈ insert (w, v) ({v} ×ˢ S), x i = ce i) (fun x => ?_),
    pr_allEq_half, card_insert_of_notMem hnot, card_product, card_singleton, one_mul]
  simp only [excl, mem_insert, mem_product, mem_singleton, forall_eq_or_imp, ce, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rintro ⟨a, b⟩ ⟨rfl, hb⟩
    by_cases hbw : b = w
    · subst hbw; simp [Prod.ext_iff, hvw, h2]
    · simp only [Prod.mk.injEq, hvw, false_and, ↓reduceIte, hbw, and_false]
      exact h3 b (mem_erase.2 ⟨hbw, hb⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, fun s hs => ?_⟩
    · have := h2 (a := (v, w)) ⟨rfl, hw⟩; simpa [Prod.ext_iff, hvw] using this
    · have := h2 (a := (v, s)) ⟨rfl, mem_of_mem_erase hs⟩
      simpa [Prod.ext_iff, hvw, ne_of_mem_erase hs] using this

lemma pr_notExcl (hw : w ∈ S) {v : Fin n} (hv : v ∉ S) :
    pr (1 / 2) (fun x => ¬ excl P S w v x) = beta S.card := by
  have := pr_add_not (p := (1 / 2 : ℝ)) (excl P S w v)
  rw [pr_excl hw hv] at this
  unfold beta; linarith

/-! ## The product formula for `D` with conditions at the points of `X` -/

/-- `P(D ∧ ∀ v ∈ X, A v) = 2^{-k²} ∏_{v ∈ X} P(A v) β^{N - |X|}`, for events `A v ⊆ ¬excl v` on
the arrows between `v` and `S`. -/
theorem pr_DgX (hw : w ∈ S) (X : Finset (Fin n)) (hX : X ⊆ Sᶜ) (A : Fin n → St n → Prop)
    (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kfull S v))
    (hAe : ∀ v ∈ X, ∀ x, A v x → ¬ excl P S w v x) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ ∀ v ∈ X, A v x) =
      (1 / 2) ^ (S.card ^ 2) * (∏ v ∈ X, pr (1 / 2) (A v)) *
        beta S.card ^ (Sᶜ.card - X.card) := by
  classical
  have hcong : ∀ x, (Dg P S w j0 x ∧ ∀ v ∈ X, A v x) ↔
      (Ain' P S w j0 x ∧ ∀ v ∈ Sᶜ,
        (fun v x => if v ∈ X then A v x else ¬ excl P S w v x) v x) := by
    intro x
    simp only [Dg]
    constructor
    · rintro ⟨⟨hA', hB⟩, hU⟩
      refine ⟨hA', fun v hv => ?_⟩
      split_ifs with h
      · exact hU v h
      · exact hB v hv
    · rintro ⟨hA', h⟩
      refine ⟨⟨hA', fun v hv => ?_⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact hAe v h' x this
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  rw [pr_congr hcong, pr_prodG _ (fun v _ => by
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact hA v
    · simp only [h, ↓reduceIte]; exact (dep_excl hw v).not)]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun v => v ∈ X)]
  have h1 : Sᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : (Sᶜ.filter (fun v => v ∉ X)).card = Sᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ Sᶜ.filter (fun v => v ∈ X),
      pr (1 / 2) (fun x => if v ∈ X then A v x else ¬ excl P S w v x) =
        ∏ v ∈ X, pr (1 / 2) (A v) := by
    rw [h1]
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [hv, ↓reduceIte]
  have e2 : ∏ v ∈ Sᶜ.filter (fun v => v ∉ X),
      pr (1 / 2) (fun x => if v ∈ X then A v x else ¬ excl P S w v x) =
        beta S.card ^ (Sᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_notExcl hw (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

/-- `P(D) = 2^{-k²} β^N`. -/
theorem pr_Dg (hw : w ∈ S) :
    pr (1 / 2) (Dg P S w j0) = (1 / 2) ^ (S.card ^ 2) * beta S.card ^ Sᶜ.card := by
  have := pr_DgX (P := P) (j0 := j0) hw ∅ (empty_subset _) (fun _ _ => True)
    (fun _ _ _ _ => Iff.rfl) (fun _ h => absurd h (Finset.notMem_empty _))
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty,
    mul_one, card_empty, Nat.sub_zero] at this
  exact this

lemma pr_Dg_one (hw : w ∈ S) (A : Fin n → St n → Prop)
    (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kfull S v)) (hAe : ∀ v x, A v x → ¬ excl P S w v x)
    {v : Fin n} (hv : v ∈ Sᶜ) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ A v x) =
      pr (1 / 2) (A v) / beta S.card * pr (1 / 2) (Dg P S w j0) := by
  have h := pr_DgX (j0 := j0) hw {v} (by simpa using hv) A hA (fun u _ => hAe u)
  rw [pr_congr (B := fun x => Dg P S w j0 x ∧ ∀ u ∈ ({v} : Finset _), A u x)
    (fun x => by simp), h, pr_Dg hw]
  have hN : 1 ≤ Sᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', Sᶜ.card = N' + 1 := ⟨Sᶜ.card - 1, by omega⟩
  rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ, prod_singleton]
  field_simp
  ring

lemma pr_Dg_two (hw : w ∈ S) (A : Fin n → St n → Prop)
    (hA : ∀ v, Modal.Random.DependsOn (A v) ↑(Kfull S v)) (hAe : ∀ v x, A v x → ¬ excl P S w v x)
    {v v' : Fin n} (hv : v ∈ Sᶜ) (hv' : v' ∈ Sᶜ) (h : v ≠ v') :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ A v x ∧ A v' x) =
      pr (1 / 2) (A v) / beta S.card * (pr (1 / 2) (A v') / beta S.card) *
        pr (1 / 2) (Dg P S w j0) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ Sᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_DgX (j0 := j0) hw {v, v'} hsub A hA (fun u _ => hAe u)
  rw [pr_congr (B := fun x => Dg P S w j0 x ∧ ∀ u ∈ ({v, v'} : Finset _), A u x)
    (fun x => by simp), h2, pr_Dg hw]
  have hN : 2 ≤ Sᶜ.card := by
    have := Finset.card_le_card hsub; rwa [card_pair h] at this
  have hb := (beta_pos S.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', Sᶜ.card = N' + 2 := ⟨Sᶜ.card - 2, by omega⟩
  rw [card_pair h, hN', Nat.add_sub_cancel, pow_add, prod_pair h]
  field_simp

/-! ## Signatures -/

/-- `pb k b`: the probability that `v` has (`b = 1`) or has not (`b = 0`) an arrow into `J`. -/
noncomputable def pb (k : ℕ) (b : Bool) : ℝ :=
  if b then 1 - (1 / 2) ^ (k - 1) else (1 / 2) ^ (k - 1)

/-- The probability of a signature. -/
noncomputable def psig (k : ℕ) (σ : Bool × Bool × Bool × Bool) : ℝ :=
  1 / 4 * pb k σ.2.2.1 * pb k σ.2.2.2

lemma pr_decide_some (K : Finset (Fin n × Fin n)) (b : Bool) :
    pr (1 / 2) (fun x : St n => decide (∃ i ∈ K, x i = true) = b) =
      if b then 1 - (1 / 2) ^ K.card else (1 / 2) ^ K.card := by
  cases b
  · simp only [decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
    rw [pr_allFalse]; norm_num
  · simp only [decide_eq_true_eq, ↓reduceIte]
    rw [pr_someTrue]; norm_num

lemma dep_sig (hw : w ∈ S) (v : Fin n) (σ : Bool × Bool × Bool × Bool) :
    Modal.Random.DependsOn (fun x => sig S w v x = σ) ↑(Kfull S v) := by
  intro x y h
  have e1 : (∃ s ∈ S.erase w, x (v, s) = true) ↔ (∃ s ∈ S.erase w, y (v, s) = true) :=
    exists_congr fun s => and_congr_right fun hs => by
      rw [h (v, s) (by simp [Kfull, mem_of_mem_erase hs])]
  have e2 : (∃ s ∈ S.erase w, x (s, v) = true) ↔ (∃ s ∈ S.erase w, y (s, v) = true) :=
    exists_congr fun s => and_congr_right fun hs => by
      rw [h (s, v) (by simp [Kfull, mem_of_mem_erase hs])]
  have hs : sig S w v x = sig S w v y := by
    simp only [sig, Prod.mk.injEq]
    exact ⟨h (w, v) (by simp [Kfull, hw]), h (v, w) (by simp [Kfull, hw]),
      decide_eq_decide.2 e1, decide_eq_decide.2 e2⟩
  show sig S w v x = σ ↔ sig S w v y = σ
  rw [hs]

theorem pr_sig (hw : w ∈ S) {v : Fin n} (hv : v ∉ S) (σ : Bool × Bool × Bool × Bool) :
    pr (1 / 2) (fun x => sig S w v x = σ) = psig S.card σ := by
  obtain ⟨c, a, b, e⟩ := σ
  have hvw : v ≠ w := fun h => hv (h ▸ hw)
  set J := S.erase w
  have hJ : J.card = S.card - 1 := card_erase_of_mem hw
  set K0 : Finset (Fin n × Fin n) := {(w, v), (v, w)}
  set c0 : Fin n × Fin n → Bool := fun i => if i = (w, v) then c else a
  have hcong : ∀ x : St n, sig S w v x = (c, a, b, e) ↔
      (∀ i ∈ K0, x i = c0 i) ∧ (decide (∃ i ∈ {v} ×ˢ J, x i = true) = b ∧
        decide (∃ i ∈ J ×ˢ {v}, x i = true) = e) := by
    intro x
    have e1 : (∃ i ∈ {v} ×ˢ J, x i = true) ↔ ∃ s ∈ J, x (v, s) = true := by
      simp only [mem_product, mem_singleton, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨b, h2, h1 ▸ h3⟩, fun ⟨s, hs, h⟩ => ⟨v, s, ⟨rfl, hs⟩, h⟩⟩
    have e2 : (∃ i ∈ J ×ˢ {v}, x i = true) ↔ ∃ s ∈ J, x (s, v) = true := by
      simp only [mem_product, mem_singleton, Prod.exists]
      exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h2 ▸ h3⟩, fun ⟨s, hs, h⟩ => ⟨s, v, ⟨hs, rfl⟩, h⟩⟩
    have hne : (v, w) ≠ (w, v) := by simp [Prod.ext_iff, hvw]
    simp only [sig, Prod.mk.injEq, K0, c0, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, ↓reduceIte, hne, e1, e2, J]
    tauto
  have d0 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ K0, x i = c0 i) ↑K0 := fun x y h => by
    exact forall₂_congr fun i hi => by rw [h i hi]
  have dB : Modal.Random.DependsOn (fun x : St n => decide (∃ i ∈ {v} ×ˢ J, x i = true) = b)
      ↑({v} ×ˢ J) :=
    fun x y h => by
      have : (∃ i ∈ {v} ×ˢ J, x i = true) ↔ (∃ i ∈ {v} ×ˢ J, y i = true) :=
        exists_congr fun i => and_congr_right fun hi => by rw [h i hi]
      exact Iff.of_eq (congrArg (· = b) (decide_eq_decide.2 this))
  have dE : Modal.Random.DependsOn (fun x : St n => decide (∃ i ∈ J ×ˢ {v}, x i = true) = e)
      ↑(J ×ˢ {v}) :=
    fun x y h => by
      have : (∃ i ∈ J ×ˢ {v}, x i = true) ↔ (∃ i ∈ J ×ˢ {v}, y i = true) :=
        exists_congr fun i => and_congr_right fun hi => by rw [h i hi]
      exact Iff.of_eq (congrArg (· = e) (decide_eq_decide.2 this))
  have hvJ : v ∉ J := fun h => hv (mem_of_mem_erase h)
  have hwJ : w ∉ J := fun h => (ne_of_mem_erase h) rfl
  have disj1 : Disjoint (↑K0 : Set (Fin n × Fin n)) (↑({v} ×ˢ J) ∪ ↑(J ×ˢ {v})) := by
    rw [Set.disjoint_union_right, Finset.disjoint_coe, Finset.disjoint_coe]
    constructor <;> rw [Finset.disjoint_left] <;> rintro ⟨p, q⟩ h1 h2 <;>
      simp only [K0, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at h1 h2 <;>
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvw h2.1.symm
    · exact hwJ h2.2
    · exact hwJ h2.1
    · exact hvJ h2.1
  have disj2 : Disjoint (↑({v} ×ˢ J) : Set (Fin n × Fin n)) ↑(J ×ˢ {v}) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hvJ (h1.1 ▸ h2.1)
  rw [pr_congr hcong, pr_and d0 (dB.and dE) disj1, pr_and dB dE disj2, pr_allEq_half,
    pr_decide_some, pr_decide_some]
  have hK0 : K0.card = 2 := by
    rw [card_pair]; simp [Prod.ext_iff, hvw]
  simp only [card_product, card_singleton, one_mul, mul_one, hJ, hK0, psig, pb]
  norm_num
  ring

/-- The good signatures: not excluded, and `e = 1` or (`c = 0`, `b = 1`). -/
def goodP (P : Par) (σ : Bool × Bool × Bool × Bool) : Prop :=
  ¬ (σ.1 = true ∧ σ.2.1 = P.aE ∧ σ.2.2.1 = false) ∧
    (σ.2.2.2 = true ∨ (σ.1 = false ∧ σ.2.2.1 = true))

instance (P : Par) : DecidablePred (goodP P) := fun σ => by unfold goodP; infer_instance

lemma sig_notExcl {σ : Bool × Bool × Bool × Bool} (hσ : goodP P σ) {v : Fin n} {x : St n}
    (h : sig S w v x = σ) : ¬ excl P S w v x := fun hx => by
  rw [excl_iff_sig, h] at hx
  exact hσ.1 hx

/-- `p_min = ¼ 2^{-(k-1)} (1 - 2^{-(k-1)})`. -/
noncomputable def pmin (k : ℕ) : ℝ := 1 / 4 * (1 / 2) ^ (k - 1) * (1 - (1 / 2) ^ (k - 1))

lemma half_pow_le (k : ℕ) (hk : 2 ≤ k) : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num

lemma psig_ge (hk : 2 ≤ k) {σ : Bool × Bool × Bool × Bool} (hσ : goodP P σ) :
    pmin k ≤ psig k σ := by
  obtain ⟨c, a, b, e⟩ := σ
  have hh := half_pow_le k hk
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ (k - 1) := by positivity
  rcases hσ.2 with he | ⟨-, hb⟩
  · simp only at he; subst he
    cases b <;> simp only [psig, pmin, pb, ↓reduceIte, Bool.false_eq_true] <;> nlinarith
  · simp only at hb; subst hb
    cases e <;> simp only [psig, pmin, pb, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

/-! ## Chebyshev for the number of points of a good signature -/

/-- The number of points outside `S` with signature `σ`. -/
def cnt (S : Finset (Fin n)) (w : Fin n) (σ : Bool × Bool × Bool × Bool) (x : St n) : ℕ :=
  (Sᶜ.filter fun v => sig S w v x = σ).card

lemma mu_ratio_mono {μ μ0 m : ℝ} (hm : m < μ0) (h : μ0 ≤ μ) (hm0 : 0 ≤ m) :
    μ / (μ - m) ^ 2 ≤ μ0 / (μ0 - m) ^ 2 := by
  have h1 : 0 < μ0 - m := by linarith
  have h2 : 0 < μ - m := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 ≤ μ - μ0 := by linarith
  nlinarith [mul_nonneg hd (mul_nonneg h1.le h1.le), mul_nonneg hd (mul_nonneg hd h1.le),
    mul_nonneg (mul_nonneg hd hd) (by linarith : (0 : ℝ) ≤ μ0), mul_nonneg hd h1.le]

theorem pr_small (hw : w ∈ S) (hk : 2 ≤ S.card) {σ : Bool × Bool × Bool × Bool}
    (hσ : goodP P σ) {m : ℕ} (hm : (m : ℝ) < Sᶜ.card * pmin S.card) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ cnt S w σ x < m) ≤
      pr (1 / 2) (Dg P S w j0) *
        ((Sᶜ.card * pmin S.card) / (Sᶜ.card * pmin S.card - m) ^ 2) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  have hb1 := beta_le_one S.card
  have hps := psig_ge (P := P) hk hσ
  have hpt : psig S.card σ ≤ psig S.card σ / beta S.card := by
    rw [le_div_iff₀ hb]
    have : 0 ≤ psig S.card σ := le_trans (by
      unfold pmin; have := half_pow_le S.card hk
      have : (0 : ℝ) ≤ (1 / 2) ^ (S.card - 1) := by positivity
      nlinarith) hps
    nlinarith
  have ht0 : 0 ≤ psig S.card σ / beta S.card := by
    have : 0 ≤ psig S.card σ := le_trans (by
      unfold pmin; have := half_pow_le S.card hk
      have : (0 : ℝ) ≤ (1 / 2) ^ (S.card - 1) := by positivity
      nlinarith) hps
    positivity
  have hA : ∀ v, Modal.Random.DependsOn (fun x => sig S w v x = σ) ↑(Kfull S v) :=
    fun v => dep_sig hw v σ
  have hAe : ∀ v x, sig S w v x = σ → ¬ excl P S w v x := fun v x h => sig_notExcl hσ h
  have hμ : (Sᶜ.card : ℝ) * pmin S.card ≤ Sᶜ.card * (psig S.card σ / beta S.card) :=
    mul_le_mul_of_nonneg_left (hps.trans hpt) (Nat.cast_nonneg _)
  have hs : 0 < (Sᶜ.card : ℝ) * (psig S.card σ / beta S.card) - m := by linarith
  have hC := s207_cheb Sᶜ (Dg P S w j0) (fun v x => sig S w v x = σ) ht0
    (fun v hv => by rw [pr_Dg_one hw _ hA hAe hv, pr_sig hw (mem_compl.1 hv)])
    (fun v hv v' hv' h => by
      rw [pr_Dg_two hw _ hA hAe hv hv' h, pr_sig hw (mem_compl.1 hv),
        pr_sig hw (mem_compl.1 hv')]; ring) hs
  refine le_trans (pr_mono hp hp1 ?_) (hC.trans ?_)
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have h1 : ((cnt S w σ x : ℕ) : ℝ) < m := by exact_mod_cast hx.2
    have h3 : ∀ y : ℝ, y = (cnt S w σ x : ℝ) →
        (Sᶜ.card : ℝ) * (psig S.card σ / beta S.card) - m ≤
          |y - Sᶜ.card * (psig S.card σ / beta S.card)| := by
      intro y hy
      rw [hy, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    exact h3 _ (by unfold cnt; congr)
  · exact mul_le_mul_of_nonneg_left (mu_ratio_mono hm hμ (Nat.cast_nonneg _))
      (pr_nonneg hp hp1 _)

/-! ## The failure events -/

/-- The sizes: every good signature has at least `m` points. -/
def SZ (P : Par) (S : Finset (Fin n)) (w : Fin n) (m : ℕ) (x : St n) : Prop :=
  ∀ σ, goodP P σ → m ≤ cnt S w σ x

lemma card_sigs : (univ : Finset (Bool × Bool × Bool × Bool)).card = 16 := rfl

theorem pr_notSZ (hw : w ∈ S) (hk : 2 ≤ S.card) {m : ℕ}
    (hm : (m : ℝ) < Sᶜ.card * pmin S.card) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ ¬ SZ P S w m x) ≤
      pr (1 / 2) (Dg P S w j0) *
        (16 * ((Sᶜ.card * pmin S.card) / (Sᶜ.card * pmin S.card - m) ^ 2)) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set B := (Sᶜ.card * pmin S.card) / (Sᶜ.card * pmin S.card - m) ^ 2
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ pmin S.card := by
      unfold pmin; have := half_pow_le S.card hk
      have : (0 : ℝ) ≤ (1 / 2) ^ (S.card - 1) := by positivity
      nlinarith
    positivity
  calc pr (1 / 2) (fun x => Dg P S w j0 x ∧ ¬ SZ P S w m x)
      ≤ pr (1 / 2) (fun x => ∃ σ ∈ univ.filter (goodP P), Dg P S w j0 x ∧ cnt S w σ x < m) :=
        pr_mono hp hp1 fun x ⟨hD, hS⟩ => by
          simp only [SZ, not_forall, not_le] at hS
          obtain ⟨σ, hσ, h⟩ := hS
          exact ⟨σ, mem_filter.2 ⟨mem_univ _, hσ⟩, hD, h⟩
    _ ≤ ∑ σ ∈ univ.filter (goodP P), pr (1 / 2) (fun x => Dg P S w j0 x ∧ cnt S w σ x < m) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _σ ∈ univ.filter (goodP P), pr (1 / 2) (Dg P S w j0) * B :=
        Finset.sum_le_sum fun σ hσ => pr_small hw hk (mem_filter.1 hσ).2 hm
    _ ≤ ∑ _σ ∈ (univ : Finset (Bool × Bool × Bool × Bool)), pr (1 / 2) (Dg P S w j0) * B :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => mul_nonneg (pr_nonneg hp hp1 _) hB
    _ = pr (1 / 2) (Dg P S w j0) * (16 * B) := by
        rw [Finset.sum_const, card_sigs, nsmul_eq_mul]; ring

/-- The arrows into `S` and from `w`. -/
def K1 (S : Finset (Fin n)) (w : Fin n) : Set (Fin n × Fin n) := {i | i.2 ∈ S ∨ i.1 = w}

lemma dep_Dg_Kin (hw : w ∈ S) : Modal.Random.DependsOn (Dg P S w j0) (Kin S) := by
  intro x y h
  simp only [Dg, Ain', excl]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v _ => by
    rw [h (u, v) (Or.inl hu)]) (forall₂_congr fun v _ => not_congr ?_)
  rw [h (w, v) (Or.inl hw), h (v, w) (Or.inr hw)]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s hs => by
    rw [h (v, s) (Or.inr (mem_of_mem_erase hs))]

lemma dep_Dg_K1 (hw : w ∈ S) : Modal.Random.DependsOn (Dg P S w j0) (K1 S w) := by
  intro x y h
  simp only [Dg, Ain', excl]
  refine and_congr (forall₂_congr fun u _ => forall₂_congr fun v hv => by
    rw [h (u, v) (Or.inl hv)]) (forall₂_congr fun v _ => not_congr ?_)
  rw [h (w, v) (Or.inr rfl), h (v, w) (Or.inl hw)]
  exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun s hs => by
    rw [h (v, s) (Or.inl (mem_of_mem_erase hs))]

lemma sig_dep_Kin (hw : w ∈ S) {x y : St n} (h : ∀ i ∈ Kin S, x i = y i) (v : Fin n) :
    sig S w v x = sig S w v y := by
  have e1 : (∃ s ∈ S.erase w, x (v, s) = true) ↔ (∃ s ∈ S.erase w, y (v, s) = true) :=
    exists_congr fun s => and_congr_right fun hs => by
      rw [h (v, s) (Or.inr (mem_of_mem_erase hs))]
  have e2 : (∃ s ∈ S.erase w, x (s, v) = true) ↔ (∃ s ∈ S.erase w, y (s, v) = true) :=
    exists_congr fun s => and_congr_right fun hs => by
      rw [h (s, v) (Or.inl (mem_of_mem_erase hs))]
  simp only [sig, Prod.mk.injEq]
  exact ⟨h (w, v) (Or.inl hw), h (v, w) (Or.inr hw), decide_eq_decide.2 e1,
    decide_eq_decide.2 e2⟩

/-- The book's sets `{c, a, b}` (no condition on `e`); they do not depend on the arrows from `J`. -/
def Rset (S : Finset (Fin n)) (w : Fin n) (x : St n) (q : Bool × Bool × Bool) : Finset (Fin n) :=
  Sᶜ.filter fun v => x (w, v) = q.1 ∧ x (v, w) = q.2.1 ∧
    decide (∃ s ∈ S.erase w, x (v, s) = true) = q.2.2

/-- (h1) fails although the sizes are right. -/
theorem pr_h1 (hw : w ∈ S) (m : ℕ) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ SZ P S w m x ∧ ¬ H1 P S w x) ≤
      pr (1 / 2) (Dg P S w j0) * (16 * (n * (1 / 2) ^ m)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let g : St n → (Bool × Bool × Bool × Bool → Finset (Fin n)) := fun x σ =>
    Sᶜ.filter fun v => sig S w v x = σ
  have hg : ∀ x y, (∀ i ∈ Kin S, x i = y i) → g x = g y := fun x y h => by
    funext σ; simp only [g]; congr 1; funext v; rw [sig_dep_Kin hw h v]
  let G : (Bool × Bool × Bool × Bool → Finset (Fin n)) → Prop := fun a =>
    ∀ σ, a σ ⊆ Sᶜ ∧ (goodP P σ → m ≤ (a σ).card)
  let F : (Bool × Bool × Bool × Bool → Finset (Fin n)) → St n → Prop := fun a x =>
    ∃ σ ∈ univ.filter (goodP P), ∃ v ∈ Sᶜ, ∀ u ∈ a σ, x (v, u) = false
  have key := s055_pr_condition_mul hp hp1 (K := Kin S) (Dg P S w j0) (dep_Dg_Kin hw) g hg G F
    (fun a ha => fun x y h => by
      simp only [F]
      exact exists_congr fun σ => and_congr_right fun _ => (dep_noArrow (a σ) (ha σ).1) x y h)
    (ε := 16 * (n * (1 / 2) ^ m)) (by positivity) (fun a ha => by
      refine (pr_exists_le hp hp1 _ _).trans ?_
      calc ∑ σ ∈ univ.filter (goodP P), pr (1 / 2) (fun x : St n =>
              ∃ v ∈ Sᶜ, ∀ u ∈ a σ, x (v, u) = false)
          ≤ ∑ _σ ∈ univ.filter (goodP P), (n * (1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum fun σ hσ => (pr_noArrow_le (a σ)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                ((ha σ).2 (mem_filter.1 hσ).2)) (by positivity))
        _ ≤ ∑ _σ ∈ (univ : Finset (Bool × Bool × Bool × Bool)), (n * (1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => by positivity
        _ = 16 * (n * (1 / 2) ^ m) := by rw [Finset.sum_const, card_sigs, nsmul_eq_mul]; ring)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  obtain ⟨hD, hSZ, h1⟩ := hx
  refine ⟨hD, fun σ => ⟨filter_subset _ _, fun hσ => hSZ σ hσ⟩, ?_⟩
  simp only [H1, not_forall, not_exists, not_and] at h1
  obtain ⟨v, hv, t, htw, htj, htex, hno⟩ := h1
  have hgood : goodP P (rep t) := by
    cases t with
    | w => exact absurd rfl htw
    | j => exact absurd rfl htj
    | u a => simp [goodP, rep]
    | o c a b =>
      refine ⟨fun h => htex ?_, Or.inl rfl⟩
      simp only [rep] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  refine ⟨rep t, mem_filter.2 ⟨mem_univ _, hgood⟩, v, hv, fun u hu => ?_⟩
  have hu' := mem_filter.1 hu
  have hf : fmap S w x u = t := by
    rw [fmap_of_notMem (mem_compl.1 hu'.1) hw, hu'.2, cls_rep t htw htj]
  simpa using hno u hf

/-- (h2) fails although the sizes are right. -/
theorem pr_h2 (hw : w ∈ S) (m : ℕ) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ SZ P S w m x ∧ ¬ H2 P S w x) ≤
      pr (1 / 2) (Dg P S w j0) * (8 * (S.card * (1 / 2) ^ m)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let g : St n → (Bool × Bool × Bool → Finset (Fin n)) := fun x q => Rset S w x q
  have hg : ∀ x y, (∀ i ∈ K1 S w, x i = y i) → g x = g y := fun x y h => by
    funext q; simp only [g, Rset]; congr 1; funext v
    rw [h (w, v) (Or.inr rfl), h (v, w) (Or.inl hw)]
    congr 2; congr 1; congr 1
    refine propext (exists_congr fun s => and_congr_right fun hs => ?_)
    rw [h (v, s) (Or.inl (mem_of_mem_erase hs))]
  let G : (Bool × Bool × Bool → Finset (Fin n)) → Prop := fun a =>
    ∀ q, a q ⊆ Sᶜ ∧ (Pt.o q.1 q.2.1 q.2.2 ≠ P.ex → m ≤ (a q).card)
  let F : (Bool × Bool × Bool → Finset (Fin n)) → St n → Prop := fun a x =>
    ∃ q ∈ univ.filter (fun q : Bool × Bool × Bool => Pt.o q.1 q.2.1 q.2.2 ≠ P.ex),
      ∃ j' ∈ S.erase w, ∀ u ∈ a q, x (j', u) = false
  have hF : ∀ a, G a → Modal.Random.DependsOn (F a) (K1 S w)ᶜ := fun a ha x y h => by
    simp only [F]
    refine exists_congr fun q => and_congr_right fun _ => exists_congr fun j' =>
      and_congr_right fun hj' => forall₂_congr fun u hu => ?_
    have : (j', u) ∈ (K1 S w)ᶜ := by
      simp only [K1, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or]
      exact ⟨mem_compl.1 ((ha q).1 hu), ne_of_mem_erase hj'⟩
    rw [h _ this]
  have hcardq : (univ : Finset (Bool × Bool × Bool)).card = 8 := rfl
  have key := s055_pr_condition_mul hp hp1 (K := K1 S w) (Dg P S w j0) (dep_Dg_K1 hw) g hg G F hF
    (ε := 8 * (S.card * (1 / 2) ^ m)) (by positivity) (fun a ha => by
      refine (pr_exists_le hp hp1 _ _).trans ?_
      have hq : ∀ q ∈ univ.filter (fun q : Bool × Bool × Bool => Pt.o q.1 q.2.1 q.2.2 ≠ P.ex),
          pr (1 / 2) (fun x : St n => ∃ j' ∈ S.erase w, ∀ u ∈ a q, x (j', u) = false) ≤
            S.card * (1 / 2) ^ m := by
        intro q hq
        refine (pr_exists_le hp hp1 _ _).trans ?_
        calc ∑ j' ∈ S.erase w, pr (1 / 2) (fun x : St n => ∀ u ∈ a q, x (j', u) = false)
            ≤ ∑ _j' ∈ S.erase w, (1 / 2 : ℝ) ^ m := Finset.sum_le_sum fun j' _ => by
              rw [s055_pr_noSee, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
                ((ha q).2 (mem_filter.1 hq).2)
          _ ≤ S.card * (1 / 2) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact erase_subset _ _
      calc ∑ q ∈ univ.filter (fun q : Bool × Bool × Bool => Pt.o q.1 q.2.1 q.2.2 ≠ P.ex),
            pr (1 / 2) (fun x : St n => ∃ j' ∈ S.erase w, ∀ u ∈ a q, x (j', u) = false)
          ≤ ∑ _q ∈ univ.filter (fun q : Bool × Bool × Bool => Pt.o q.1 q.2.1 q.2.2 ≠ P.ex),
              (S.card * (1 / 2 : ℝ) ^ m) := Finset.sum_le_sum hq
        _ ≤ ∑ _q ∈ (univ : Finset (Bool × Bool × Bool)), (S.card * (1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => by positivity
        _ = 8 * (S.card * (1 / 2) ^ m) := by rw [Finset.sum_const, hcardq, nsmul_eq_mul]; ring)
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  obtain ⟨hD, hSZ, h2⟩ := hx
  refine ⟨hD, fun q => ⟨filter_subset _ _, fun hq => ?_⟩, ?_⟩
  · -- `{c,a,b}` contains the points of signature `(c,a,b,1)`
    have hgood : goodP P (q.1, q.2.1, q.2.2, true) := by
      refine ⟨fun h => hq ?_, Or.inl rfl⟩
      obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 h3
      simp [Par.ex, h1, h2, h3]
    refine (hSZ _ hgood).trans (card_le_card fun v hv => ?_)
    have hv' := mem_filter.1 hv
    simp only [g, Rset, mem_filter]
    refine ⟨hv'.1, ?_⟩
    have := hv'.2
    simp only [sig, Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · simp only [H2, not_forall, not_exists, not_and] at h2
    obtain ⟨j', hj', c, a, b, hex, hno⟩ := h2
    refine ⟨(c, a, b), mem_filter.2 ⟨mem_univ _, hex⟩, j', hj', fun u hu => ?_⟩
    have hu' := mem_filter.1 hu
    by_contra hx
    have hx' : x (j', u) = true := by simpa using hx
    have hsig : sig S w u x = (c, a, b, true) := by
      simp only [sig, Prod.mk.injEq]
      exact ⟨hu'.2.1, hu'.2.2.1, hu'.2.2.2, by simp only [decide_eq_true_eq]; exact ⟨j', hj', hx'⟩⟩
    have hf : fmap S w x u = .o c a b := by
      rw [fmap_of_notMem (mem_compl.1 hu'.1) hw, hsig]; simp [cls]
    exact hx (by simpa using hno u hf)

/-- (h3) fails. -/
theorem pr_h3 (hw : w ∈ S) (hk : 1 ≤ S.card) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ ¬ H3 S w x) ≤
      pr (1 / 2) (Dg P S w j0) * (4 * (n * (1 / 4) ^ S.card)) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos S.card
  have hb2 := beta_ge S.card
  set Q : Finset (Bool × Bool × Bool × Bool) := {(false, false, false, false),
    (false, true, false, false)}
  have hQ : ∀ σ ∈ Q, psig S.card σ / beta S.card ≤ 2 * (1 / 4) ^ S.card := by
    intro σ hσ
    have e : psig S.card σ = (1 / 4) ^ S.card := by
      simp only [Q, mem_insert, mem_singleton] at hσ
      have e2 : (1 / 2 : ℝ) ^ (S.card - 1) * (1 / 2) ^ (S.card - 1) * (1 / 4) =
          (1 / 4) ^ S.card := by
        obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, ← mul_pow, pow_succ]; norm_num
      rcases hσ with rfl | rfl <;> simp only [psig, pb, Bool.false_eq_true, ↓reduceIte] <;>
        linarith
    rw [e, div_le_iff₀ hb]
    have : (0 : ℝ) ≤ (1 / 4) ^ S.card := by positivity
    nlinarith
  calc pr (1 / 2) (fun x => Dg P S w j0 x ∧ ¬ H3 S w x)
      ≤ pr (1 / 2) (fun x => ∃ v ∈ Sᶜ, ∃ σ ∈ Q, Dg P S w j0 x ∧ sig S w v x = σ) :=
        pr_mono hp hp1 fun x ⟨hD, h3⟩ => by
          simp only [H3, not_forall, not_not] at h3
          obtain ⟨v, hv, hc, hb', he⟩ := h3
          refine ⟨v, hv, sig S w v x, ?_, hD, rfl⟩
          generalize sig S w v x = σ at hc hb' he ⊢
          obtain ⟨c, a, b, e⟩ := σ
          simp only at hc hb' he; subst hc hb' he
          cases a <;> simp [Q]
    _ ≤ ∑ v ∈ Sᶜ, pr (1 / 2) (fun x => ∃ σ ∈ Q, Dg P S w j0 x ∧ sig S w v x = σ) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ v ∈ Sᶜ, ∑ σ ∈ Q, pr (1 / 2) (fun x => Dg P S w j0 x ∧ sig S w v x = σ) :=
        Finset.sum_le_sum fun v _ => pr_exists_le hp hp1 _ _
    _ ≤ ∑ _v ∈ Sᶜ, ∑ _σ ∈ Q, pr (1 / 2) (Dg P S w j0) * (2 * (1 / 4) ^ S.card) := by
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun σ hσ => ?_
        have hσn : ¬ (σ.1 = true ∧ σ.2.1 = P.aE ∧ σ.2.2.1 = false) := by
          simp only [Q, mem_insert, mem_singleton] at hσ; rcases hσ with rfl | rfl <;> simp
        rw [pr_Dg_one hw (fun v x => sig S w v x = σ) (fun v => dep_sig hw v σ)
          (fun v x h hx => hσn (by rw [excl_iff_sig, h] at hx; exact hx)) hv,
          pr_sig hw (mem_compl.1 hv), mul_comm]
        exact mul_le_mul_of_nonneg_left (hQ σ hσ) (pr_nonneg hp hp1 _)
    _ ≤ pr (1 / 2) (Dg P S w j0) * (4 * (n * (1 / 4) ^ S.card)) := by
        have hQc : Q.card = 2 := by simp [Q]
        rw [Finset.sum_const, Finset.sum_const, hQc, nsmul_eq_mul, nsmul_eq_mul]
        have hc : (Sᶜ.card : ℝ) ≤ n := by
          have := card_le_univ Sᶜ; simp only [Fintype.card_fin] at this; exact_mod_cast this
        have : 0 ≤ pr (1 / 2) (Dg P S w j0) * (1 / 4 : ℝ) ^ S.card :=
          mul_nonneg (pr_nonneg hp hp1 _) (by positivity)
        push_cast
        nlinarith

/-- `ε` for `H`. -/
noncomputable def epsH (n k m : ℕ) : ℝ :=
  16 * (((n - k : ℕ) * pmin k) / ((n - k : ℕ) * pmin k - m) ^ 2) + 16 * (n * (1 / 2) ^ m) +
    8 * (k * (1 / 2) ^ m) + 4 * (n * (1 / 4) ^ k)

/-- **`P(D ∧ ¬H) ≤ ε P(D)`.** -/
theorem pr_badH_le (hw : w ∈ S) (hk : 2 ≤ S.card) {m : ℕ}
    (hm : (m : ℝ) < (n - S.card : ℕ) * pmin S.card) :
    pr (1 / 2) (fun x => Dg P S w j0 x ∧ ¬ Hev P S w x) ≤
      pr (1 / 2) (Dg P S w j0) * epsH n S.card m := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hSc : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
  rw [← hSc] at hm
  have hsplit : ∀ x, (Dg P S w j0 x ∧ ¬ Hev P S w x) →
      ((Dg P S w j0 x ∧ ¬ SZ P S w m x) ∨
        (Dg P S w j0 x ∧ SZ P S w m x ∧ ¬ H1 P S w x)) ∨
      ((Dg P S w j0 x ∧ SZ P S w m x ∧ ¬ H2 P S w x) ∨
        (Dg P S w j0 x ∧ ¬ H3 S w x)) := by
    rintro x ⟨hD, hH⟩
    by_cases hS : SZ P S w m x
    · simp only [Hev, not_and_or] at hH
      rcases hH with h | h | h
      · exact Or.inl (Or.inr ⟨hD, hS, h⟩)
      · exact Or.inr (Or.inl ⟨hD, hS, h⟩)
      · exact Or.inr (Or.inr ⟨hD, h⟩)
    · exact Or.inl (Or.inl ⟨hD, hS⟩)
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_notSZ (P := P) (j0 := j0) hw hk hm)
    (pr_h1 (P := P) (j0 := j0) hw m))
  have h34 := (pr_or_le hp hp1 _ _).trans (add_le_add (pr_h2 (P := P) (j0 := j0) hw m)
    (pr_h3 (P := P) (j0 := j0) hw (by omega)))
  unfold epsH
  rw [← hSc]
  nlinarith [h12, h34]

end Modal.S208
