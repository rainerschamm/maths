import Maths.Statements.S005
import Maths.Statements.S099
import Maths.Random.S025Sum

/-!
# S25–S28 (monograph Theorems 4.26, 4.28, Corollaries 4.27, 4.29): merged hosts, critical cycles

Monograph chapter 4 (`thm:merged-hosts`, `cor:frames-93-107`, `thm:critical-cycles`,
`cor:frames-311-371`); statement files `025-merged-hosts.md` to `028-frames-311-371.md`.
Frames of `𝒞` with three non-central points are coded as in chapter 2 (`pattern3 c`: bit `3i + j`
of `c` is `y_{i+1} → y_{j+1}`, the central point is `none`). Throughout `0 < p < 1`.

## Statements verified

* **S27** (`S027`): if `ℱ` (any finite frame with a central point `x`) has distinct non-central
  `z_0, …, z_{ℓ-1}`, `ℓ ≥ 3`, with (C1) no `z_i` has a host (`s025IsHost`, Definition
  `def:host`), (C2) every point other than the `z_i` has an arrow to every `z_i`, (C3) one of
  `z_i → z_{i+1}`, `z_{i+1} → z_i` absent for every `i` (mod `ℓ`), then `ℱ` is absent.
* **S28** (`S028`): frames 311 and 371 are absent and `χ ∈ ML^as \ ML^r`; (C1)–(C3) and the
  book's lists of absent arrows are checked by `decide` (`s025_C1`, `s025_C3`,
  `pattern3_311_arrows`, `pattern3_371_arrows`).
* **S25** (`S025`, `S025_case1`, `S025_case2`, `S025_case3`): for disjoint non-empty `S`, `T`, in
  case (1) or (2) `ℱ` is absent and `χ_ℱ ∈ ML^as \ ML^r`, **unconditionally**; in case (3)
  **given S23**, i.e. given that almost surely there is no nested kernel
  (`s025NestedVanish p`, Proposition 22 type 3 as an event). The hypothesis `x ∉ S ∪ T` is not
  needed.
* **S26** (`S026_93`, `S026_107`): frame 93 is absent (case (1), `S = {y₃}`, `T = {y₂}`,
  unconditional) and frame 107 is absent given S23 (case (3), `S = {y₂}`, `T = {y₃}`), with the
  formulae `χ`. The arrow lists, the hosts the book names and the case hypotheses are checked by
  `decide`.

## Proofs (limit only; the rates of the book are not verified)

* **S25, Lemma 21**: an `ℱ`-partition makes `(P_S, P_T)` a pair of type 1, 2 or 3.
  - Case (1): `P_S` satisfies the event of S5's `k5_structure`, so the bound `k5Sum` of S5 and
    `k5_sum_tendsto_zero` apply (`s025_case1_k5`, `s025_prob_k5Ev_le`).
  - Case (2): the pair is the case `ℓ = 2` of the tuples of S27 with both directions forbidden.
    Its first moment is at most `e^{2q/p²}` times the cycle sum of `Z₂ = K₉` (S173), since
    `(1 - q^k)^k ≥ e^{-q/p²}` (`s025_gamma_le`, `s025_cycSum_two_tendsto`). This replaces the
    book's appeal to the proof of S7.
  - Case (3): reduced to the hypothesis `s025NestedVanish p` (S22 type 3 = S23, the nested-kernel
    count with Lemma 24; not proved here).
* **S27**: as in the book, the event `E_A` of Lemma 18 (`s025EA`, `s025_prob_EA`, with the
  limit `s099_tendsto_A` of S99) and its consequence (`s025_EA_or`: a cluster of a point without
  a host has at least `k₀` points); then the union bound over tuples of disjoint sets of at least
  `k₀` points with (T1), (T2), whose probability is computed exactly (`s025_pr_cyc`,
  `s025_prob_cyc_le`). The analysis (`s025_cycSum_tendsto`) differs from the book's:
  - `λ = 1 - 1/(2(ℓ+2))` (any `λ < 1` serves for `E_A`);
  - Range I (some `k_i > 2L`): the book's inequality `E ≥ (1-2ε)LD - ℓεL²` gives `E ≥ L²/2`, so
    each term is at most `e^{-(log n)²/(2c)}` and there are at most `(n+1)^ℓ` terms
    (`s025_E_ge`, `s025_tendsto_rangeI`);
  - Range II (all `k_i ≤ 2L`): each term is at most `2^ℓ` times the corresponding term of the
    cycle sum of `Z_ℓ` (`s025_term_le_cycleW`; the factors differ by `(1 - q^{k})^{-s}` with
    `s q^{k₀} ≤ 1/2`), and that sum tends to `0` by S173 (`trace_tendsto_zero`). This replaces
    the book's Poisson Facts 1 and 2.
  So S27 uses the `Z_ℓ` machinery of S173 for its first moment, but **not** a p-morphism onto
  `Z_ℓ`: frame 311 satisfies (C1)–(C3), has a sink (`pattern3_311_sink`) and so is not covered
  by S99. Frame 371 has no sink and is also absent by S99 (`S028_371_via_S099`).
* Lemma 18's condition (c) (a loop at `w`) is dropped: it follows from (d) with the
  representative of `w`'s own cluster.

## Not verified

* S23 (nested kernels, with Lemma 24): case (3) of S25 and frame 107 are conditional on it.
* Minimality ("axiom frames") in S26 and S28: no kernel, no image `K₅`, `K₉`, and the
  classification of the frames with two non-central points.
* All rates: `O((log n)³/n)`, `O(1/log n)`, `O(1/√log n)`, `P(E_A) + 2e^{ℓ/2}/(πL)^{ℓ/2}(1+o(1))`.
-/

namespace Modal

open Modal.Random Finset Filter Topology

/-! ## Frames with three non-central points, by their codes -/

/-- The frames of `𝒞` with three non-central points by their code (chapter 2): bit `3i + j` of
`c` is the arrow `y_{i+1} → y_{j+1}`; the central point is `none`. -/
def pattern3 (c : ℕ) : Option (Fin 3) → Option (Fin 3) → Prop
  | some i, some j => Nat.testBit c (3 * i.val + j.val) = true
  | _, _ => True

instance (c : ℕ) : DecidableRel (pattern3 c) := fun a b => by
  cases a <;> cases b <;> unfold pattern3 <;> infer_instance

lemma pattern3_central (c : ℕ) : IsCentral (pattern3 c) none :=
  ⟨trivial, fun u => by cases u <;> exact ⟨trivial, trivial⟩⟩

/-- A **host** for the non-central point `j` (Definition `def:host`): a non-central `c ≠ j` with
`c ↛ j` and every other arrow between `c` and the non-central points present. -/
def s025IsHost {S : Type*} (RF : S → S → Prop) (x c j : S) : Prop :=
  c ≠ x ∧ j ≠ x ∧ c ≠ j ∧ ¬ RF c j ∧ (∀ i, i ≠ x → i ≠ j → RF c i) ∧ ∀ i, i ≠ x → RF i c

/-! ## Tuples of sets around a cycle (S27, and type 2 of S22 for `ℓ = 2`) -/

section cyc

variable {n ℓ : ℕ}

/-- The arrows forbidden between `Q_i` and `Q_{i+1}`: from `Q_i` to `Q_{i+1}` if `dir i`, the
other way otherwise. -/
def s025T1 (hℓ : 0 < ℓ) (dir : Fin ℓ → Bool) (Q : Fin ℓ → Finset (Fin n)) (i : Fin ℓ) :
    Finset (Fin n × Fin n) :=
  if dir i then Q i ×ˢ Q (succIdx hℓ i) else Q (succIdx hℓ i) ×ˢ Q i

/-- The points outside all `Q_i`. -/
def s025Out (Q : Fin ℓ → Finset (Fin n)) : Finset (Fin n) := (univ.biUnion Q)ᶜ

/-- (T1) and (T2) of the proof of S27, on the arrows. -/
def s025CycEv (hℓ : 0 < ℓ) (dir : Fin ℓ → Bool) (Q : Fin ℓ → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i, ∀ e ∈ s025T1 hℓ dir Q i, x e = false) ∧
    ∀ u ∈ s025Out Q, ∀ i, ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true

/-- The weight of a size vector: `∏ q^{k_i k_{i+1}} ∏ (1 - q^{k_i})^{n - ∑ k}`. -/
noncomputable def s025g (p : ℝ) (hℓ : 0 < ℓ) (n : ℕ) (k : Fin ℓ → ℕ) : ℝ :=
  (∏ i, (1 - p) ^ (k i * k (succIdx hℓ i))) * ∏ i, (1 - (1 - p) ^ k i) ^ (n - ∑ j, k j)

/-- The first moment: `∑_{k_i ∈ [lo, n]} ∏ C(n, k_i) · s025g`. -/
noncomputable def s025CycSum (p : ℝ) (hℓ : 0 < ℓ) (n lo : ℕ) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc lo n), (∏ i, (n.choose (k i) : ℝ)) * s025g p hℓ n k

lemma s025_succ_succ_ne (hℓ : 0 < ℓ) (h3 : 3 ≤ ℓ) (j : Fin ℓ) :
    succIdx hℓ (succIdx hℓ j) ≠ j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [succIdx] at h'
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h'
    rcases Nat.lt_or_ge (j.val + 1 + 1) ℓ with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'; omega
    · rw [show j.val + 1 + 1 = ℓ by omega, Nat.mod_self] at h'; omega
  · rw [show j.val + 1 = ℓ by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'; omega

lemma s025_g_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ) (n : ℕ)
    (k : Fin ℓ → ℕ) : 0 ≤ s025g p hℓ n k := by
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold s025g
  refine mul_nonneg (prod_nonneg fun i _ => pow_nonneg hq0 _) (prod_nonneg fun i _ => ?_)
  have : (1 - p) ^ k i ≤ 1 := pow_le_one₀ hq0 (by linarith)
  exact pow_nonneg (by linarith) _

lemma s025_dep_allFalse (K : Finset (Fin n × Fin n)) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = false) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i (mem_coe.2 hi)]

lemma s025_dep_allTrue (K : Finset (Fin n × Fin n)) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool => ∀ i ∈ K, x i = true) ↑K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i (mem_coe.2 hi)]

lemma s025_dep_someTrue (K : Finset (Fin n × Fin n)) :
    Random.DependsOn (fun x : Fin n × Fin n → Bool => ∃ i ∈ K, x i = true) ↑K := fun x y h =>
  exists_congr fun i => and_congr_right fun hi => by rw [h i (mem_coe.2 hi)]

variable {p : ℝ}

/-- **The probability of (T1) and (T2)** for a tuple of pairwise disjoint sets. The forbidden
arrows of different pairs are different when `ℓ ≥ 3` or all directions are forward. -/
theorem s025_pr_cyc (hℓ : 0 < ℓ) (dir : Fin ℓ → Bool) (hdir : 3 ≤ ℓ ∨ ∀ i, dir i = true)
    (Q : Fin ℓ → Finset (Fin n)) (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) :
    pr p (s025CycEv hℓ dir Q) = s025g p hℓ n (fun i => (Q i).card) := by
  classical
  have hmem : ∀ a i j, a ∈ Q i → a ∈ Q j → i = j := fun a i j hi hj => by
    by_contra h; exact Finset.disjoint_left.1 (hQ i j h) hi hj
  -- the forbidden arrows
  have hT1 : ∀ i, ∀ e ∈ s025T1 hℓ dir Q i, (e.1 ∈ Q i ∧ e.2 ∈ Q (succIdx hℓ i) ∧ dir i = true) ∨
      (e.1 ∈ Q (succIdx hℓ i) ∧ e.2 ∈ Q i ∧ dir i = false) := by
    intro i e he
    unfold s025T1 at he
    split_ifs at he with hd
    · rw [mem_product] at he; exact Or.inl ⟨he.1, he.2, hd⟩
    · rw [mem_product] at he; exact Or.inr ⟨he.1, he.2, by simpa using hd⟩
  have hdisj1 : ∀ i ∈ (univ : Finset (Fin ℓ)), ∀ j ∈ (univ : Finset (Fin ℓ)), i ≠ j →
      Disjoint (↑(s025T1 hℓ dir Q i) : Set (Fin n × Fin n)) ↑(s025T1 hℓ dir Q j) := by
    intro i _ j _ hij
    rw [disjoint_coe, Finset.disjoint_left]
    intro e hi hj
    rcases hT1 i e hi with ⟨a1, a2, d1⟩ | ⟨a1, a2, d1⟩ <;>
      rcases hT1 j e hj with ⟨b1, b2, d2⟩ | ⟨b1, b2, d2⟩
    · exact hij (hmem _ _ _ a1 b1)
    · have h1 := hmem _ _ _ a1 b1
      have h2 := hmem _ _ _ a2 b2
      rcases hdir with h3 | h3
      · exact s025_succ_succ_ne hℓ h3 j (by rw [← h1]; exact h2)
      · rw [h3 j] at d2; exact Bool.noConfusion d2
    · have h1 := hmem _ _ _ a1 b1
      have h2 := hmem _ _ _ a2 b2
      rcases hdir with h3 | h3
      · exact s025_succ_succ_ne hℓ h3 i (by rw [h1]; exact h2.symm)
      · rw [h3 i] at d1; exact Bool.noConfusion d1
    · exact hij (succIdx_injective hℓ (hmem _ _ _ a1 b1))
  have hpr1 : pr p (fun x : Fin n × Fin n → Bool => ∀ i ∈ (univ : Finset (Fin ℓ)),
      ∀ e ∈ s025T1 hℓ dir Q i, x e = false) =
        ∏ i, (1 - p) ^ ((Q i).card * (Q (succIdx hℓ i)).card) := by
    rw [pr_forall_finset univ (fun i x => ∀ e ∈ s025T1 hℓ dir Q i, x e = false)
      (fun i => ↑(s025T1 hℓ dir Q i)) (fun i _ => s025_dep_allFalse _) hdisj1]
    refine prod_congr rfl fun i _ => ?_
    rw [pr_allFalse]
    unfold s025T1
    split_ifs <;> rw [card_product]
    ring_nf
  -- the outside points
  set O := s025Out Q
  have hOut : ∀ u ∈ O, ∀ i, u ∉ Q i := by
    intro u hu i hi
    simp only [O, s025Out, mem_compl, mem_biUnion, mem_univ, true_and, not_exists] at hu
    exact hu i hi
  have hrow : ∀ u ∈ O, pr p (fun x : Fin n × Fin n → Bool => ∀ i ∈ (univ : Finset (Fin ℓ)),
      ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true) = ∏ i, (1 - (1 - p) ^ (Q i).card) := by
    intro u _
    rw [pr_forall_finset univ (fun i x => ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true)
      (fun i => ↑(({u} : Finset (Fin n)) ×ˢ Q i)) (fun i _ => s025_dep_someTrue _)]
    · refine prod_congr rfl fun i _ => ?_
      rw [pr_someTrue, card_product, card_singleton, one_mul]
    · intro i _ j _ hij
      rw [disjoint_coe, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact hij (hmem _ _ _ h1.2 h2.2)
  have hdep2 : ∀ u ∈ O, Random.DependsOn (fun x : Fin n × Fin n → Bool =>
      ∀ i ∈ (univ : Finset (Fin ℓ)), ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true)
      (⋃ i ∈ (univ : Finset (Fin ℓ)), ↑(({u} : Finset (Fin n)) ×ˢ Q i)) := fun u _ =>
    DependsOn.forall_finset _ _ _ fun i _ => s025_dep_someTrue _
  have hdisj2 : ∀ u ∈ O, ∀ u' ∈ O, u ≠ u' →
      Disjoint (⋃ i ∈ (univ : Finset (Fin ℓ)), (↑(({u} : Finset (Fin n)) ×ˢ Q i) :
        Set (Fin n × Fin n)))
        (⋃ i ∈ (univ : Finset (Fin ℓ)), ↑(({u'} : Finset (Fin n)) ×ˢ Q i)) := by
    intro u _ u' _ huu
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [Set.mem_iUnion, mem_coe, mem_product, mem_singleton, mem_univ,
      exists_true_left] at h1 h2
    obtain ⟨_, h1, _⟩ := h1
    obtain ⟨_, h2, _⟩ := h2
    exact huu (h1.symm.trans h2)
  have hpr2 : pr p (fun x : Fin n × Fin n → Bool => ∀ u ∈ O, ∀ i ∈ (univ : Finset (Fin ℓ)),
      ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true) =
      ∏ i, (1 - (1 - p) ^ (Q i).card) ^ (n - ∑ j, (Q j).card) := by
    rw [pr_forall_finset O _ _ hdep2 hdisj2, prod_congr rfl hrow, prod_const, ← prod_pow]
    congr 1
    have hcard : (univ.biUnion Q).card = ∑ j, (Q j).card :=
      card_biUnion fun i _ j _ hij => hQ i j hij
    simp only [O, s025Out, card_compl, Fintype.card_fin, hcard]
  -- independence of the two parts
  have hdisj12 : Disjoint (⋃ i ∈ (univ : Finset (Fin ℓ)),
      (↑(s025T1 hℓ dir Q i) : Set (Fin n × Fin n)))
      (⋃ u ∈ O, ⋃ i ∈ (univ : Finset (Fin ℓ)), ↑(({u} : Finset (Fin n)) ×ˢ Q i)) := by
    rw [Set.disjoint_left]
    intro e h1 h2
    simp only [Set.mem_iUnion, mem_coe, mem_univ, exists_true_left] at h1 h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨u, hu, j, hj⟩ := h2
    simp only [mem_product, mem_singleton] at hj
    rcases hT1 i e hi with ⟨a1, -, -⟩ | ⟨a1, -, -⟩
    · exact hOut u hu i (hj.1 ▸ a1)
    · exact hOut u hu _ (hj.1 ▸ a1)
  have hfin : pr p (s025CycEv hℓ dir Q) = pr p (fun x : Fin n × Fin n → Bool =>
      (∀ i ∈ (univ : Finset (Fin ℓ)), ∀ e ∈ s025T1 hℓ dir Q i, x e = false) ∧
      ∀ u ∈ O, ∀ i ∈ (univ : Finset (Fin ℓ)),
        ∃ e ∈ ({u} : Finset (Fin n)) ×ˢ Q i, x e = true) :=
    pr_congr fun x => by simp [s025CycEv, O]
  rw [hfin, pr_and (DependsOn.forall_finset _ _ _ fun i _ => s025_dep_allFalse _)
    (DependsOn.forall_finset _ _ _ hdep2) hdisj12, hpr1, hpr2]
  rfl

/-- The first moment, grouped by sizes. -/
theorem s025_prob_cyc_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ) (dir : Fin ℓ → Bool)
    (hdir : 3 ≤ ℓ ∨ ∀ i, dir i = true) (lo : ℕ) :
    prob p (fun E : Config n => ∃ Q : Fin ℓ → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ (∀ i, lo ≤ (Q i).card) ∧
        s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) ≤ s025CycSum p hℓ n lo := by
  classical
  set T : Finset (Fin ℓ → Finset (Fin n)) := univ.filter fun Q =>
    (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ ∀ i, lo ≤ (Q i).card
  set g : (Fin ℓ → ℕ) → ℝ := s025g p hℓ n
  have hg0 : ∀ k, 0 ≤ g k := s025_g_nonneg hp hp1 hℓ n
  have step1 : prob p (fun E : Config n => ∃ Q : Fin ℓ → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ (∀ i, lo ≤ (Q i).card) ∧
        s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) ≤
      ∑ Q ∈ T, g (fun i => (Q i).card) := by
    calc _ ≤ prob p (fun E : Config n => ∃ Q ∈ T,
            s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) :=
          prob_mono hp hp1 fun E ⟨Q, h1, h2, h3⟩ =>
            ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, h3⟩
      _ ≤ ∑ Q ∈ T, prob p (fun E : Config n => s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) :=
          prob_exists_le hp hp1 _ _
      _ = ∑ Q ∈ T, g (fun i => (Q i).card) := by
          refine Finset.sum_congr rfl fun Q hQ => ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
          rw [prob_eq_pr]
          exact s025_pr_cyc hℓ dir hdir Q hQ.1
  refine step1.trans ?_
  set T' : Finset (Fin ℓ → Finset (Fin n)) :=
    Fintype.piFinset fun _ => univ.filter fun D : Finset (Fin n) => lo ≤ D.card
  have step2 : ∑ Q ∈ T, g (fun i => (Q i).card) ≤ ∑ Q ∈ T', g (fun i => (Q i).card) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) (fun Q _ _ => hg0 _)
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    simp [T', Fintype.mem_piFinset, hQ.2]
  refine step2.trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q : Fin ℓ → Finset (Fin n) =>
      fun i => (Q i).card) (t := Fintype.piFinset fun _ : Fin ℓ => Icc lo n) (fun Q hQ => by
      simp only [T', Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      simp only [Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨hQ i, by simpa using Finset.card_le_univ (Q i)⟩)]
  unfold s025CycSum
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hk
  have hfib : T'.filter (fun Q => (fun i => (Q i).card) = k) =
      Fintype.piFinset fun i => powersetCard (k i) (univ : Finset (Fin n)) := by
    ext Q
    simp only [T', Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ, funext_iff]
    exact ⟨fun h i => h.2 i, fun h => ⟨fun i => by rw [h i]; exact (hk i).1, h⟩⟩
  rw [hfib]
  have hconst : ∀ Q ∈ Fintype.piFinset fun i => powersetCard (k i) (univ : Finset (Fin n)),
      g (fun i => (Q i).card) = g k := by
    intro Q hQ
    simp only [Fintype.mem_piFinset, Finset.mem_powersetCard] at hQ
    congr 1; funext i; exact (hQ i).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

end cyc

/-! ## The first moments tend to zero: comparison with the trace of S173 -/

section limits

variable {ℓ : ℕ} {p : ℝ}

/-- `succIdx` as a permutation. -/
noncomputable def s025Succ (hℓ : 0 < ℓ) : Fin ℓ ≃ Fin ℓ :=
  Equiv.ofBijective (succIdx hℓ) (Finite.injective_iff_bijective.1 (succIdx_injective hℓ))

/-- **Comparison with `Z_ℓ`**: if `(1 - q^{k_{i+1}})^{s - k_i} ≥ β > 0` for every `i`, then the
term of `s025CycSum` is at most `β^{-ℓ}` times the cycle weight of S173. -/
lemma s025_term_le_cycleW (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ) (n : ℕ) (k : Fin ℓ → ℕ)
    {β : ℝ} (hβ : 0 < β)
    (hb : ∀ i, β ≤ (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (∑ j, k j - k i)) :
    (∏ i, (n.choose (k i) : ℝ)) * s025g p hℓ n k ≤ (β ^ ℓ)⁻¹ * cycleW p hℓ n k := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hx : ∀ i, 0 ≤ 1 - (1 - p) ^ k i := fun i => by
    have : (1 - p) ^ k i ≤ 1 := pow_le_one₀ hq0 (by linarith)
    linarith
  set s := ∑ j, k j
  have hreidx : ∏ i, (1 - (1 - p) ^ k i) ^ (n - s) =
      ∏ i, (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - s) :=
    (Equiv.prod_comp (s025Succ hℓ) (fun i => (1 - (1 - p) ^ k i) ^ (n - s))).symm
  rw [le_inv_mul_iff₀ (by positivity), s025g, hreidx, cycleW]
  have hβℓ : β ^ ℓ = ∏ _i : Fin ℓ, β := by rw [prod_const, card_univ, Fintype.card_fin]
  rw [hβℓ, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by
    have := hx (succIdx hℓ i)
    positivity) fun i _ => ?_
  have hki : k i ≤ s := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hpow : β * (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - s) ≤
      (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - k i) := by
    calc β * (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - s)
        ≤ (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (s - k i) *
          (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - s) :=
          mul_le_mul_of_nonneg_right (hb i) (pow_nonneg (hx _) _)
      _ = (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (s - k i + (n - s)) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_of_le_one (hx _) (by
          have : (1 - p) ^ k (succIdx hℓ i) ≥ 0 := pow_nonneg hq0 _
          linarith) (by omega)
  calc _ = (n.choose (k i) : ℝ) * (1 - p) ^ (k i * k (succIdx hℓ i)) *
        (β * (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - s)) := by ring
    _ ≤ (n.choose (k i) : ℝ) * (1 - p) ^ (k i * k (succIdx hℓ i)) *
        (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (n - k i) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The sum of the cycle weights of S173 tends to `0` (`trace_tendsto_zero`). -/
lemma s025_cycleW_tendsto (hp0 : 0 < p) (hp1 : p < 1) (hℓ : 0 < ℓ) :
    Tendsto (fun n => ∑ s ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc 1 n), cycleW p hℓ n s)
      atTop (𝓝 0) := by
  have h := trace_tendsto_zero (q := 1 - p) (by linarith) (by linarith) ℓ hℓ
  simp_rw [cycle_sum_eq_trace hℓ p]
  exact h

lemma s025_cycleW_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hℓ : 0 < ℓ) (n : ℕ) (k : Fin ℓ → ℕ) :
    0 ≤ cycleW p hℓ n k := by
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold cycleW
  refine prod_nonneg fun i _ => ?_
  have : (1 - p) ^ k (succIdx hℓ i) ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have : 0 ≤ 1 - (1 - p) ^ k (succIdx hℓ i) := by linarith
  positivity

/-- **Type 2 of S22** (`ℓ = 2`, sizes at least `1`): the first moment tends to `0`. -/
theorem s025_cycSum_two_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => s025CycSum p (show 0 < 2 by norm_num) n 1) atTop (𝓝 0) := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  set γ := Real.exp (-((1 - p) / (1 - (1 - p)) ^ 2)) with hγ
  have hγ0 : 0 < γ := Real.exp_pos _
  have hs0 : succIdx h2 0 = 1 := rfl
  have hs1 : succIdx h2 1 = 0 := rfl
  have hle : ∀ n, s025CycSum p h2 n 1 ≤ (γ ^ 2)⁻¹ *
      ∑ s ∈ Fintype.piFinset (fun _ : Fin 2 => Icc 1 n), cycleW p h2 n s := by
    intro n
    unfold s025CycSum
    rw [mul_sum]
    refine sum_le_sum fun k hk => s025_term_le_cycleW hp0.le hp1.le h2 n k hγ0 fun i => ?_
    simp only [Fintype.mem_piFinset, mem_Icc] at hk
    have hsum : ∑ j, k j = k 0 + k 1 := Fin.sum_univ_two k
    fin_cases i
    · simp only [Fin.zero_eta, hs0, hsum, Nat.add_sub_cancel_left]
      exact s025_gamma_le (q := 1 - p) (by linarith) (by linarith) (hk 1).1
    · simp only [Fin.mk_one, hs1, hsum, Nat.add_sub_cancel]
      exact s025_gamma_le (q := 1 - p) (by linarith) (by linarith) (hk 0).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (s025_cycleW_tendsto hp0 hp1 h2).const_mul (γ ^ 2)⁻¹)
    (fun n => sum_nonneg fun k _ => mul_nonneg (prod_nonneg fun i _ => Nat.cast_nonneg _)
      (s025_g_nonneg hp0.le hp1.le h2 n k)) hle

/-- `λ = 1 - 1/(2(ℓ + 2))`: then `(ℓ + 2)(1 - λ) = 1/2`, which is what Range I needs. -/
noncomputable def s025lam (ℓ : ℕ) : ℝ := 1 - 1 / (2 * ((ℓ : ℝ) + 2))

/-- `k₀ = ⌈λ log n / log(1/q)⌉`. -/
noncomputable def s025k0 (p : ℝ) (ℓ n : ℕ) : ℕ :=
  ⌈s025lam ℓ * Real.log (n : ℝ) / (-Real.log (1 - p))⌉₊

lemma s025_lam_pos (ℓ : ℕ) : 0 < s025lam ℓ := by
  unfold s025lam
  have : 1 / (2 * ((ℓ : ℝ) + 2)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  linarith

lemma s025_lam_lt_one (ℓ : ℕ) : s025lam ℓ < 1 := by
  unfold s025lam; have : 0 < 1 / (2 * ((ℓ : ℝ) + 2)) := by positivity
  linarith

lemma s025_k0_hi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ℓ n : ℕ) :
    (s025k0 p ℓ n : ℝ) ≤ s025lam ℓ * Real.log (n : ℝ) / (-Real.log (1 - p)) + 1 := by
  have hc : 0 < -Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hx : 0 ≤ s025lam ℓ * Real.log (n : ℝ) / (-Real.log (1 - p)) :=
    div_nonneg (mul_nonneg (s025_lam_pos ℓ).le (Real.log_natCast_nonneg n)) hc.le
  exact (Nat.ceil_lt_add_one hx).le

/-- **Range I and Range II**: the first moment of S27 tends to `0`. -/
theorem s025_cycSum_tendsto (hp0 : 0 < p) (hp1 : p < 1) (hℓ : 0 < ℓ) :
    Tendsto (fun n => s025CycSum p hℓ n (s025k0 p ℓ n)) atTop (𝓝 0) := by
  set c := -Real.log (1 - p) with hc
  have hq0 : 0 < 1 - p := by linarith
  have hc0 : 0 < c := by
    have : Real.log (1 - p) < 0 := Real.log_neg hq0 (by linarith)
    linarith
  have hqexp : ∀ m : ℕ, (1 - p) ^ m = Real.exp (-(c * m)) := fun m => by
    rw [s025_pow_eq_exp hq0, hc]; ring_nf
  set lam := s025lam ℓ
  have hlam0 := s025_lam_pos ℓ
  set ε : ℝ := 1 / (2 * ((ℓ : ℝ) + 2)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hlamε : lam = 1 - ε := rfl
  have hε2 : 2 * ε ≤ 1 := by
    rw [hε, mul_one_div, div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ)]
  have hεℓ : 1 - ((ℓ : ℝ) + 2) * ε = 1 / 2 := by
    rw [hε]; field_simp; ring
  have hU := (s025_tendsto_rangeI hc0 ℓ).add
    ((s025_cycleW_tendsto hp0 hp1 hℓ).const_mul ((1 / 2 : ℝ) ^ ℓ)⁻¹)
  rw [mul_zero, add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun n => sum_nonneg fun k _ => mul_nonneg
      (prod_nonneg fun i _ => Nat.cast_nonneg _) (s025_g_nonneg hp0.le hp1.le hℓ n k)) ?_
  filter_upwards [eventually_ge_atTop 2, s025_eventually_small hc0 hlam0 ℓ] with n hn hsmall
  set t := Real.log (n : ℝ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 < t := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set L := t / c with hL
  have hL0 : 0 ≤ L := div_nonneg ht.le hc0.le
  set k0 := s025k0 p ℓ n
  have hk0 : lam * t / c ≤ k0 := Nat.le_ceil _
  have hk01 : 1 ≤ k0 := by
    have : (0 : ℝ) < k0 := lt_of_lt_of_le (by positivity) hk0
    exact_mod_cast this
  -- the pointwise bound
  have hpt : ∀ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc k0 n),
      (∏ i, (n.choose (k i) : ℝ)) * s025g p hℓ n k ≤
        Real.exp (-(t ^ 2 / (2 * c))) + ((1 / 2 : ℝ) ^ ℓ)⁻¹ * cycleW p hℓ n k := by
    intro k hk
    simp only [Fintype.mem_piFinset, mem_Icc] at hk
    have hkL : ∀ i, (1 - ε) * L ≤ (k i : ℝ) := fun i => by
      have : (k0 : ℝ) ≤ k i := by exact_mod_cast (hk i).1
      rw [← hlamε, hL, mul_div_assoc'] ; linarith
    have hcyc0 := s025_cycleW_nonneg hp0.le hp1.le hℓ n k
    by_cases hbig : ∃ i0, 2 * L < (k i0 : ℝ)
    · -- Range I
      obtain ⟨i0, hi0⟩ := hbig
      have hE := s025_E_ge (s025Succ hℓ) (fun i => (k i : ℝ)) hL0 hε0 hε2 hkL i0 hi0
      rw [hεℓ] at hE
      have hA : (∏ i, (n.choose (k i) : ℝ)) ≤ ∏ i, (n : ℝ) ^ k i :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by
          exact_mod_cast Nat.choose_le_pow n (k i)
      have hB : s025g p hℓ n k ≤ ∏ i, (1 - p) ^ (k i * k (succIdx hℓ i)) := by
        unfold s025g
        refine mul_le_of_le_one_right (prod_nonneg fun i _ => pow_nonneg hq0.le _)
          (prod_le_one₀ (fun i _ => ?_) fun i _ => ?_)
        · have : (1 - p) ^ k i ≤ 1 := pow_le_one₀ hq0.le (by linarith)
          exact pow_nonneg (by linarith) _
        · have : 0 ≤ (1 - p) ^ k i := pow_nonneg hq0.le _
          have : (1 - p) ^ k i ≤ 1 := pow_le_one₀ hq0.le (by linarith)
          exact pow_le_one₀ (by linarith) (by linarith)
      have hprod : (∏ i, (n : ℝ) ^ k i) * ∏ i, (1 - p) ^ (k i * k (succIdx hℓ i)) =
          Real.exp (-(c * (∑ i, (k i : ℝ) * (k (s025Succ hℓ i) : ℝ) - L * ∑ i, (k i : ℝ)))) := by
        have h1 : ∏ i, (n : ℝ) ^ k i = Real.exp (t * ∑ i, (k i : ℝ)) := by
          rw [mul_sum, Real.exp_sum]
          refine prod_congr rfl fun i _ => ?_
          rw [s025_pow_eq_exp hn0, mul_comm]
        have h2 : ∏ i, (1 - p) ^ (k i * k (succIdx hℓ i)) =
            Real.exp (-(c * ∑ i, (k i : ℝ) * (k (s025Succ hℓ i) : ℝ))) := by
          rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
          refine prod_congr rfl fun i _ => ?_
          rw [hqexp]; push_cast; rfl
        rw [h1, h2, ← Real.exp_add]
        congr 1
        rw [hL, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hc0.ne']; ring
      calc (∏ i, (n.choose (k i) : ℝ)) * s025g p hℓ n k
          ≤ (∏ i, (n : ℝ) ^ k i) * ∏ i, (1 - p) ^ (k i * k (succIdx hℓ i)) :=
            mul_le_mul hA hB (s025_g_nonneg hp0.le hp1.le hℓ n k)
              (prod_nonneg fun i _ => by positivity)
        _ = _ := hprod
        _ ≤ Real.exp (-(t ^ 2 / (2 * c))) := by
            refine Real.exp_le_exp.2 ?_
            have : t ^ 2 / (2 * c) = c * (1 / 2 * L ^ 2) := by
              rw [hL]; field_simp
            rw [this]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hE hc0.le)
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by positivity) hcyc0)
    · -- Range II
      push Not at hbig
      have hs : ((∑ j, k j : ℕ) : ℝ) ≤ 2 * ℓ * L := by
        push_cast
        calc ∑ j, (k j : ℝ) ≤ ∑ _j : Fin ℓ, 2 * L := sum_le_sum fun j _ => hbig j
          _ = 2 * ℓ * L := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hb : ∀ i, (1 / 2 : ℝ) ≤ (1 - (1 - p) ^ k (succIdx hℓ i)) ^ (∑ j, k j - k i) := by
        intro i
        set x := (1 - p) ^ k (succIdx hℓ i)
        have hx0 : 0 ≤ x := pow_nonneg hq0.le _
        have hxle : x ≤ Real.exp (-(lam * t)) := by
          simp only [x]
          rw [hqexp]
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have : (k0 : ℝ) ≤ k (succIdx hℓ i) := by exact_mod_cast (hk _).1
          have h1 : lam * t ≤ c * k0 := by
            rw [div_le_iff₀ hc0] at hk0; linarith
          nlinarith
        have hm : ((∑ j, k j - k i : ℕ) : ℝ) ≤ 2 * ℓ * L :=
          le_trans (by exact_mod_cast Nat.sub_le _ _) hs
        have hmx : ((∑ j, k j - k i : ℕ) : ℝ) * x ≤ 1 / 2 := by
          calc ((∑ j, k j - k i : ℕ) : ℝ) * x ≤ (2 * ℓ * L) * Real.exp (-(lam * t)) :=
                mul_le_mul hm hxle hx0 (by positivity)
            _ ≤ 1 / 2 := by
                have : 4 * ℓ * L * Real.exp (-(lam * t)) ≤ 1 := hsmall
                nlinarith
        have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by
          have : x ≤ 1 := pow_le_one₀ hq0.le (by linarith)
          linarith) (∑ j, k j - k i)
        rw [← sub_eq_add_neg] at hbern
        nlinarith
      have := s025_term_le_cycleW hp0.le hp1.le hℓ n k (by norm_num : (0 : ℝ) < 1 / 2) hb
      exact this.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  -- summing
  unfold s025CycSum
  calc ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc k0 n),
        (∏ i, (n.choose (k i) : ℝ)) * s025g p hℓ n k
      ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc k0 n),
        (Real.exp (-(t ^ 2 / (2 * c))) + ((1 / 2 : ℝ) ^ ℓ)⁻¹ * cycleW p hℓ n k) :=
        sum_le_sum hpt
    _ = (Fintype.piFinset (fun _ : Fin ℓ => Icc k0 n)).card * Real.exp (-(t ^ 2 / (2 * c))) +
        ((1 / 2 : ℝ) ^ ℓ)⁻¹ * ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc k0 n),
          cycleW p hℓ n k := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ ((n : ℝ) + 1) ^ ℓ * Real.exp (-(t ^ 2 / (2 * c))) +
        ((1 / 2 : ℝ) ^ ℓ)⁻¹ * ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ => Icc 1 n),
          cycleW p hℓ n k := by
        gcongr ?_ * _ + _ * ?_
        · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.card_Icc]
          push_cast
          gcongr
          have : ((n + 1 - k0 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.sub_le _ _
          exact this
        · refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            fun k _ _ => s025_cycleW_nonneg hp0.le hp1.le hℓ n k
          simp only [Fintype.mem_piFinset, mem_Icc] at hk ⊢
          exact fun i => ⟨hk01.trans (hk i).1, (hk i).2⟩

end limits

/-! ## Lemma 18 (S18): small clusters force a host -/

section EA

variable {p : ℝ} {n : ℕ}

/-- The event `E_A` of Lemma 18, in the form used here: for some `1 ≤ k < k₀`, points
`a : Fin k → Fin n` and `r : ι → Fin n` (no `a` equal to an `r`), no other point `w` has (a) no
arrow into the `a`'s, (b) an arrow from some `a`, (d) arrows to and from every `r`. (The book's
condition (c), a loop at `w`, is implied by (d) in the proof and is dropped.) -/
def s025EA (ι : Type*) (k0 : ℕ) (E : Config n) : Prop :=
  ∃ k, 1 ≤ k ∧ k < k0 ∧ ∃ a : Fin k → Fin n, ∃ r : ι → Fin n, (∀ i l, a i ≠ r l) ∧
    ∀ w, w ∉ Set.range a → w ∉ Set.range r →
      ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
        ∀ l, E w (r l) = true ∧ E (r l) w = true)

/-- The good event for `w`, on the arrows. -/
def s025Good (A R : Finset (Fin n)) (w : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ((∀ e ∈ ({w} : Finset (Fin n)) ×ˢ A, x e = false) ∧
    (∃ e ∈ A ×ˢ ({w} : Finset (Fin n)), x e = true)) ∧
    ∀ e ∈ ({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ ({w} : Finset (Fin n)), x e = true

lemma s025_good_dep (A R : Finset (Fin n)) (w : Fin n) :
    Random.DependsOn (s025Good A R w)
      ↑(({w} : Finset (Fin n)) ×ˢ (A ∪ R) ∪ (A ∪ R) ×ˢ ({w} : Finset (Fin n))) := by
  refine (((s025_dep_allFalse _).and (s025_dep_someTrue _)).and (s025_dep_allTrue _)).mono ?_
  intro e he
  simp only [Set.mem_union, mem_coe, mem_product, mem_singleton, mem_union] at he ⊢
  tauto

lemma s025_pr_good (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k0 K : ℕ} (A R : Finset (Fin n)) (w : Fin n)
    (hw : w ∉ A ∧ w ∉ R) (hAR : Disjoint A R) (hA1 : 1 ≤ A.card) (hA : A.card ≤ k0)
    (hR : R.card ≤ K) :
    (1 - p) ^ k0 * p ^ (2 * K + 1) ≤ pr p (s025Good A R w) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hd1 : Disjoint (↑(({w} : Finset (Fin n)) ×ˢ A) : Set (Fin n × Fin n))
      ↑(A ×ˢ ({w} : Finset (Fin n))) := by
    rw [disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hw.1 (h1.1 ▸ h2.1)
  have hd2 : Disjoint (↑(({w} : Finset (Fin n)) ×ˢ A) ∪ ↑(A ×ˢ ({w} : Finset (Fin n))) :
      Set (Fin n × Fin n)) ↑(({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ ({w} : Finset (Fin n))) := by
    rw [Set.disjoint_union_left]
    constructor <;> rw [disjoint_coe, Finset.disjoint_left] <;> rintro ⟨u, v⟩ h1 h2 <;>
      simp only [mem_product, mem_singleton, mem_union] at h1 h2
    · rcases h2 with ⟨-, h2⟩ | ⟨h2, rfl⟩
      · exact Finset.disjoint_left.1 hAR h1.2 h2
      · exact hw.2 (h1.1 ▸ h2)
    · rcases h2 with ⟨rfl, h2⟩ | ⟨h2, -⟩
      · exact hw.1 h1.1
      · exact Finset.disjoint_left.1 hAR h1.1 h2
  have heq : pr p (s025Good A R w) = (1 - p) ^ A.card * (1 - (1 - p) ^ A.card) *
      p ^ (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ ({w} : Finset (Fin n))).card := by
    unfold s025Good
    rw [pr_and ((s025_dep_allFalse _).and (s025_dep_someTrue _)) (s025_dep_allTrue _) hd2,
      pr_and (s025_dep_allFalse _) (s025_dep_someTrue _) hd1, pr_allFalse, pr_someTrue,
      pr_allTrue, card_product, card_product, card_singleton, one_mul, mul_one]
  rw [heq]
  have hU : (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ ({w} : Finset (Fin n))).card ≤ 2 * K := by
    refine (card_union_le _ _).trans ?_
    rw [card_product, card_product, card_singleton]; omega
  have h1 : (1 - p) ^ k0 ≤ (1 - p) ^ A.card := pow_le_pow_of_le_one hq0 (by linarith) hA
  have h2 : p ≤ 1 - (1 - p) ^ A.card := by
    have : (1 - p) ^ A.card ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one hq0 (by linarith) hA1
    rw [pow_one] at this; linarith
  have h3 : p ^ (2 * K) ≤ p ^ (({w} : Finset (Fin n)) ×ˢ R ∪ R ×ˢ ({w} : Finset (Fin n))).card :=
    pow_le_pow_of_le_one hp0 hp1 hU
  rw [pow_succ]
  calc (1 - p) ^ k0 * (p ^ (2 * K) * p) = (1 - p) ^ k0 * p * p ^ (2 * K) := by ring
    _ ≤ (1 - p) ^ A.card * (1 - (1 - p) ^ A.card) * p ^ (({w} : Finset (Fin n)) ×ˢ R ∪
          R ×ˢ ({w} : Finset (Fin n))).card := by
        gcongr
        · have : (1 - p) ^ A.card ≤ 1 := pow_le_one₀ hq0 (by linarith)
          exact mul_nonneg (pow_nonneg hq0 _) (by linarith)

/-- The bound for one choice of `a` and `r`. -/
lemma s025_prob_EA_term (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ι : Type*} [Fintype ι] {k0 k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ k0) (a : Fin k → Fin n) (r : ι → Fin n) (har : ∀ i l, a i ≠ r l) :
    prob p (fun E : Config n => ∀ w, w ∉ Set.range a → w ∉ Set.range r →
      ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
        ∀ l, E w (r l) = true ∧ E (r l) w = true)) ≤
      (1 - (1 - p) ^ k0 * p ^ (2 * Fintype.card ι + 1)) ^
        (n - k0 - (2 * Fintype.card ι + 1)) := by
  classical
  set A : Finset (Fin n) := univ.image a
  set R : Finset (Fin n) := univ.image r
  set W' : Finset (Fin n) := univ.filter fun w => w ∉ A ∧ w ∉ R
  have hconv : ∀ x : Fin n × Fin n → Bool,
      (∀ w, w ∉ Set.range a → w ∉ Set.range r →
        ¬ ((∀ i, x (w, a i) = false) ∧ (∃ i, x (a i, w) = true) ∧
          ∀ l, x (w, r l) = true ∧ x (r l, w) = true)) ↔
      ∀ w ∈ W', ¬ s025Good A R w x := by
    intro x
    constructor
    · intro h w hw hg
      simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨⟨h1, ⟨⟨u, v⟩, he, h2⟩⟩, h3⟩ := hg
      simp only [mem_product, mem_singleton] at he
      obtain ⟨hu, hvw⟩ := he
      rw [hvw] at h2
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨i, rfl⟩ := hu
      refine h w (fun ⟨j, hj⟩ => hw.1 (hj ▸ (by simp [A] : a j ∈ A)))
        (fun ⟨l, hl⟩ => hw.2 (hl ▸ (by simp [R] : r l ∈ R)))
        ⟨fun j => h1 _ (by simp [A]), ⟨i, h2⟩, fun l => ⟨h3 _ (by simp [R]), h3 _ (by simp [R])⟩⟩
    · intro h w hwa hwr ⟨h1, ⟨i, h2⟩, h3⟩
      have hw : w ∈ W' := by
        simp only [W', A, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          not_exists]
        exact ⟨fun j hj => hwa ⟨j, hj⟩, fun l hl => hwr ⟨l, hl⟩⟩
      refine h w hw ⟨⟨?_, ⟨(a i, w), by simp [A], h2⟩⟩, ?_⟩
      · rintro ⟨u, v⟩ he
        simp only [mem_product, mem_singleton, A, Finset.mem_image, Finset.mem_univ,
          true_and] at he
        obtain ⟨rfl, j, rfl⟩ := he
        exact h1 j
      · rintro ⟨u, v⟩ he
        simp only [mem_union, mem_product, mem_singleton, R, Finset.mem_image, Finset.mem_univ,
          true_and] at he
        rcases he with ⟨rfl, l, rfl⟩ | ⟨⟨l, rfl⟩, rfl⟩
        · exact (h3 l).1
        · exact (h3 l).2
  have hAR : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [A, R, Finset.mem_image, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨l, hl⟩ := hu'
    exact har i l hl.symm
  have hA1 : 1 ≤ A.card := by
    have : A.Nonempty := ⟨a ⟨0, by omega⟩, by simp [A]⟩
    exact this.card_pos
  have hA : A.card ≤ k0 := (Finset.card_image_le.trans (by simp)).trans hk
  have hR : R.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
  set c := (1 - p) ^ k0 * p ^ (2 * Fintype.card ι + 1)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hc0 : 0 ≤ c := by positivity
  have hcard : n - k0 - (2 * Fintype.card ι + 1) ≤ W'.card := by
    have h1 : W' = univ \ (A ∪ R) := by ext w; simp [W', not_or]
    have h2 : (univ \ (A ∪ R)).card = n - (A ∪ R).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h3 : (A ∪ R).card ≤ A.card + R.card := Finset.card_union_le _ _
    rw [h1, h2]; omega
  rw [prob_eq_pr, pr_congr hconv,
    pr_forall_finset W' (fun w x => ¬ s025Good A R w x) _ (fun w _ => (s025_good_dep A R w).not)]
  · calc ∏ w ∈ W', pr p (fun x => ¬ s025Good A R w x)
        ≤ ∏ _w ∈ W', (1 - c) := Finset.prod_le_prod₀
            (fun w _ => by
              have := pr_add_not (p := p) (s025Good A R w)
              have h0 : 0 ≤ pr p (s025Good A R w) := by
                unfold pr; exact sum_nonneg fun x _ => by
                  split_ifs
                  · exact prod_nonneg fun i _ => af_nonneg hp0 hp1 _
                  · exact le_refl _
              have h1 : pr p (s025Good A R w) ≤ 1 := by
                have h2 : 0 ≤ pr p (fun x => ¬ s025Good A R w x) := by
                  unfold pr; exact sum_nonneg fun x _ => by
                    split_ifs
                    · exact prod_nonneg fun i _ => af_nonneg hp0 hp1 _
                    · exact le_refl _
                linarith
              linarith)
            (fun w hw => by
              simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have := pr_add_not (p := p) (s025Good A R w)
              have := s025_pr_good hp0 hp1 A R w hw hAR hA1 hA hR
              linarith)
      _ = (1 - c) ^ W'.card := Finset.prod_const _
      _ ≤ (1 - c) ^ (n - k0 - (2 * Fintype.card ι + 1)) :=
          pow_le_pow_of_le_one (by
            have : c ≤ 1 := by
              have h1 : (1 - p) ^ k0 ≤ 1 := pow_le_one₀ hq0 (by linarith)
              have h2 : p ^ (2 * Fintype.card ι + 1) ≤ 1 := pow_le_one₀ hp0 hp1
              nlinarith [pow_nonneg hp0 (2 * Fintype.card ι + 1)]
            linarith) (by linarith) hcard
  · intro w hw w' hw' hne
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    rw [disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_union] at h1 h2
    rcases h1 with ⟨rfl, h1⟩ | ⟨h1, rfl⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact hne h2
    · rcases h2 with h2 | h2
      · exact hw.1 h2
      · exact hw.2 h2
    · rcases h1 with h1 | h1
      · exact hw'.1 (h2 ▸ h1)
      · exact hw'.2 (h2 ▸ h1)
    · exact hne h2'

/-- `Pr(E_A) ≤ k₀ n^{k₀} n^M (1 - q^{k₀} p^M)^{n - k₀ - M}` with `M = 2|ι| + 1`. -/
lemma s025_prob_EA (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : Type*) [Fintype ι] (k0 : ℕ) (hn : 1 ≤ n) :
    prob p (fun E : Config n => s025EA ι k0 E) ≤
      k0 * ((n : ℝ) ^ k0 * (n : ℝ) ^ (2 * Fintype.card ι + 1)) *
        (1 - (1 - p) ^ k0 * p ^ (2 * Fintype.card ι + 1)) ^
          (n - k0 - (2 * Fintype.card ι + 1)) := by
  classical
  set M := 2 * Fintype.card ι + 1
  set B := (1 - (1 - p) ^ k0 * p ^ M) ^ (n - k0 - M)
  have hq0 : 0 ≤ 1 - p := by linarith
  have hB0 : 0 ≤ B := by
    have : (1 - p) ^ k0 * p ^ M ≤ 1 := by
      have h1 : (1 - p) ^ k0 ≤ 1 := pow_le_one₀ hq0 (by linarith)
      have h2 : p ^ M ≤ 1 := pow_le_one₀ hp0 hp1
      nlinarith [pow_nonneg hp0 M]
    exact pow_nonneg (by linarith) _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set K := (range k0).filter (1 ≤ ·)
  calc prob p (fun E : Config n => s025EA ι k0 E)
      ≤ prob p (fun E : Config n => ∃ k ∈ K, (fun k E => ∃ a ∈ (univ : Finset
          (Fin k → Fin n)), ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
            ∀ w, w ∉ Set.range a → w ∉ Set.range r →
              ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
                ∀ l, E w (r l) = true ∧ E (r l) w = true)) k E) :=
        prob_mono hp0 hp1 fun E ⟨k, hk1, hk, a, r, har, h⟩ =>
          ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hk1⟩, a, Finset.mem_univ _, r,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, har⟩, h⟩
    _ ≤ ∑ k ∈ K, prob p (fun E : Config n => ∃ a ∈ (univ : Finset (Fin k → Fin n)),
          ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
            ∀ w, w ∉ Set.range a → w ∉ Set.range r →
              ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
                ∀ l, E w (r l) = true ∧ E (r l) w = true)) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ _k ∈ K, (n : ℝ) ^ k0 * (n : ℝ) ^ M * B := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [K, Finset.mem_filter, Finset.mem_range] at hk
        calc _ ≤ ∑ a ∈ (univ : Finset (Fin k → Fin n)), prob p (fun E : Config n =>
                ∃ r ∈ (univ.filter fun r : ι → Fin n => ∀ i l, a i ≠ r l),
                  ∀ w, w ∉ Set.range a → w ∉ Set.range r →
                    ¬ ((∀ i, E w (a i) = false) ∧ (∃ i, E (a i) w = true) ∧
                      ∀ l, E w (r l) = true ∧ E (r l) w = true)) :=
              prob_exists_le hp0 hp1 _ _
          _ ≤ ∑ _a ∈ (univ : Finset (Fin k → Fin n)), ∑ _r ∈ (univ : Finset (ι → Fin n)), B :=
              Finset.sum_le_sum fun a _ => (prob_exists_le hp0 hp1 _ _).trans
                ((Finset.sum_le_sum fun r hr => s025_prob_EA_term hp0 hp1 hk.2 hk.1.le a r
                  (Finset.mem_filter.1 hr).2).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => hB0))
          _ = (n : ℝ) ^ k * (n : ℝ) ^ Fintype.card ι * B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast; ring
          _ ≤ (n : ℝ) ^ k0 * (n : ℝ) ^ M * B := by
              gcongr
              · exact hk.1.le
              · omega
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (K.card : ℝ) ≤ k0 := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have : 0 ≤ (n : ℝ) ^ k0 * (n : ℝ) ^ M * B := by positivity
        nlinarith

/-- **Lemma 18, the consequence** (S18): in an `ℱ`-partition of a frame outside `E_A`, the
cluster of a non-central point `y` without a host has at least `k₀` points. -/
lemma s025_EA_or {S : Type*} [DecidableEq S] {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) {E : Config n} {f : Fin n → S} (hs : Function.Surjective f)
    (hf : IsPMorphism (rel E) RF f) (k0 : ℕ) {y : S} (hy : y ≠ x)
    (hhost : ∀ c, ¬ s025IsHost RF x c y) :
    s025EA {y // y ≠ x} k0 E ∨ k0 ≤ (univ.filter fun u => f u = y).card := by
  classical
  by_cases hsmall : (univ.filter fun u => f u = y).card < k0
  · left
    set P := univ.filter fun u => f u = y
    obtain ⟨u0, hu0⟩ := hs y
    have hk1 : 1 ≤ P.card := Finset.card_pos.2 ⟨u0, by simp [P, hu0]⟩
    let a : Fin P.card → Fin n := fun i => (P.equivFin.symm i).val
    have ha : ∀ i, f (a i) = y := fun i =>
      (Finset.mem_filter.1 (P.equivFin.symm i).property).2
    have hPa : ∀ v, f v = y → v ∈ Set.range a := by
      intro v hv
      have hvP : v ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      exact ⟨P.equivFin ⟨v, hvP⟩, by simp [a]⟩
    let rep : S → Fin n := fun z => Classical.choose (hs z)
    have hrep : ∀ z, f (rep z) = z := fun z => Classical.choose_spec (hs z)
    let r : {y // y ≠ x} → Fin n := fun l => if l.val = y then rep x else rep l.val
    have hr : ∀ l : {y // y ≠ x}, l.val ≠ y → f (r l) = l.val := by
      intro l hl; simp only [r, hl, ↓reduceIte, hrep]
    have hry : ∀ l, f (r l) ≠ y := by
      intro l
      by_cases hl : l.val = y
      · simp only [r, hl, ↓reduceIte, hrep]; exact hy.symm
      · rw [hr l hl]; exact hl
    refine ⟨P.card, hk1, hsmall, a, r, fun i l h => hry l (h ▸ ha i),
      fun w hwa _ ⟨h1, h2, h3⟩ => ?_⟩
    have hfwy : f w ≠ y := fun h => hwa (hPa w h)
    have hnot : ¬ RF (f w) y := by
      intro h
      obtain ⟨v, hv, hfv⟩ := hf.back w _ h
      obtain ⟨i, rfl⟩ := hPa v hfv
      have : E w (a i) = true := hv
      rw [h1 i] at this
      exact Bool.false_ne_true this
    have hfwx : f w ≠ x := fun h => hnot (h ▸ (hx.2 y).1)
    refine hhost (f w) ⟨hfwx, hy, hfwy, hnot, fun i hix hiy => ?_, fun i hix => ?_⟩
    · have := hf.forth w (r ⟨i, hix⟩) (h3 ⟨i, hix⟩).1
      rwa [hr ⟨i, hix⟩ hiy] at this
    · by_cases hiy : i = y
      · obtain ⟨j, hj⟩ := h2
        have := hf.forth (a j) w hj
        rwa [ha j, ← hiy] at this
      · have := hf.forth (r ⟨i, hix⟩) w (h3 ⟨i, hix⟩).2
        rwa [hr ⟨i, hix⟩ hiy] at this
  · right; push Not at hsmall; exact hsmall

end EA

/-! ## S27 (Theorem 4.28): critical cycles are absent -/

/-- **S27** (monograph Theorem 4.28, `thm:critical-cycles`). Let `ℱ` have a central point `x`,
and let `z_0, …, z_{ℓ-1}` (`ℓ ≥ 3`) be distinct non-central points with (C1) no `z_i` has a host,
(C2) every point other than the `z_i` has an arrow to every `z_i`, (C3) for every `i` one of the
arrows `z_i → z_{i+1}`, `z_{i+1} → z_i` is absent (indices mod `ℓ`). Then `ℱ` is absent, for
every `0 < p < 1`. -/
theorem S027 {S : Type*} [Fintype S] [DecidableEq S] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓ3 : 3 ≤ ℓ)
    (z : Fin ℓ → S) (hz : Function.Injective z) (hzx : ∀ i, z i ≠ x)
    (hC1 : ∀ i c, ¬ s025IsHost RF x c (z i))
    (hC2 : ∀ u, (∀ i, z i ≠ u) → ∀ i, RF u (z i))
    (hC3 : ∀ i, ¬ RF (z i) (z (succIdx hℓ i)) ∨ ¬ RF (z (succIdx hℓ i)) (z i)) :
    Absent p RF := by
  classical
  set Y := {y // y ≠ x}
  set M := 2 * Fintype.card Y + 1
  let dir : Fin ℓ → Bool := fun i => decide (¬ RF (z i) (z (succIdx hℓ i)))
  have hA := s099_tendsto_A hp0 hp1 M (s025_lam_pos ℓ).le (s025_lam_lt_one ℓ)
    (s025k0 p ℓ) (s025_k0_hi hp0 hp1 ℓ)
  have hB := s025_cycSum_tendsto hp0 hp1 hℓ (p := p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hA.add hB) (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  set k0 := s025k0 p ℓ n
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => s025EA Y k0 E ∨ ∃ Q : Fin ℓ → Finset (Fin n),
          (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ (∀ i, k0 ≤ (Q i).card) ∧
            s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ => ?_
        by_cases hea : s025EA Y k0 E
        · exact Or.inl hea
        right
        have hbig : ∀ i, k0 ≤ (univ.filter fun u => f u = z i).card := fun i =>
          (s025_EA_or hx hs hf k0 (hzx i) (hC1 i)).resolve_left hea
        refine ⟨fun i => univ.filter fun u => f u = z i, fun i j hij => ?_, hbig, ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro u hu hu'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
          exact hij (hz (hu.symm.trans hu'))
        · intro i e he
          unfold s025T1 at he
          by_contra hne
          have he' : E e.1 e.2 = true := by simpa using hne
          have hfe := hf.forth _ _ he'
          split_ifs at he with hd
          · simp only [mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rw [he.1, he.2] at hfe
            simp only [dir, decide_eq_true_eq] at hd
            exact hd hfe
          · simp only [mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rw [he.1, he.2] at hfe
            simp only [dir, decide_eq_true_eq, not_not] at hd
            exact (hC3 i).resolve_left (not_not.2 hd) hfe
        · intro u hu i
          simp only [s025Out, mem_compl, mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_filter, not_exists] at hu
          have hzu : ∀ j, z j ≠ f u := fun j h => hu j h.symm
          obtain ⟨v, hv, hfv⟩ := hf.back u _ (hC2 (f u) hzu i)
          exact ⟨(u, v), by simp [hfv], hv⟩
    _ ≤ prob p (fun E : Config n => s025EA Y k0 E) + prob p (fun E : Config n =>
          ∃ Q : Fin ℓ → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
            (∀ i, k0 ≤ (Q i).card) ∧ s025CycEv hℓ dir Q (fun uv => E uv.1 uv.2)) :=
        prob_or_le hp0.le hp1.le _ _
    _ ≤ _ := add_le_add (s025_prob_EA hp0.le hp1.le Y k0 hn)
        (s025_prob_cyc_le hp0.le hp1.le hℓ dir (Or.inl hℓ3) k0)

/-! ## S25 (Theorem 4.26): merged hosts -/

section merged

variable {α : Type*}

/-- Case (1) of S25: `S` independent, no arrows between `S` and `T`, every point of `R` (all
points outside `S ∪ T`) has an arrow into `S`. -/
def s025Case1 (RF : α → α → Prop) (S T : Finset α) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ¬ RF a b) ∧ (∀ a ∈ S, ∀ b ∈ T, ¬ RF a b ∧ ¬ RF b a) ∧
    ∀ r, r ∉ S → r ∉ T → ∃ s ∈ S, RF r s

/-- Case (2) of S25: no arrows between `S` and `T`, every point of `R` has an arrow into `S` and
an arrow into `T`. -/
def s025Case2 (RF : α → α → Prop) (S T : Finset α) : Prop :=
  (∀ a ∈ S, ∀ b ∈ T, ¬ RF a b ∧ ¬ RF b a) ∧
    ∀ r, r ∉ S → r ∉ T → (∃ s ∈ S, RF r s) ∧ ∃ t ∈ T, RF r t

/-- Case (3) of S25: `S`, `T` independent, no arrow from `T` to `S`, every point of `S` has an
arrow into `T`, every point of `R` has an arrow into `S`. -/
def s025Case3 (RF : α → α → Prop) (S T : Finset α) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ¬ RF a b) ∧ (∀ a ∈ T, ∀ b ∈ T, ¬ RF a b) ∧ (∀ a ∈ S, ∀ b ∈ T, ¬ RF b a) ∧
    (∀ a ∈ S, ∃ b ∈ T, RF a b) ∧ ∀ r, r ∉ S → r ∉ T → ∃ s ∈ S, RF r s

/-- Type 3 of S22 (a *nested kernel*, the configuration of S23) in the random frame. -/
def s025NestedKernel {n : ℕ} (E : Config n) : Prop :=
  ∃ U W : Finset (Fin n), U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧
    (∀ u ∈ U, ∀ v ∈ U, ¬ rel E u v) ∧ (∀ u ∈ W, ∀ v ∈ W, ¬ rel E u v) ∧
    (∀ u ∈ U, ∀ v ∈ W, ¬ rel E v u) ∧ (∀ u ∈ U, ∃ v ∈ W, rel E u v) ∧
    ∀ v, v ∉ U → v ∉ W → ∃ u ∈ U, rel E v u

/-- S22, type 3 (S23): almost surely there is no nested kernel. **Not proved here**; it is the
hypothesis of case (3). -/
def s025NestedVanish (p : ℝ) : Prop :=
  Tendsto (fun n => prob p (fun E : Config n => s025NestedKernel E)) atTop (𝓝 0)

variable {p : ℝ} {n : ℕ}

/-- The union bound of S5, for the event of `k5_structure` alone. -/
lemma s025_prob_k5Ev_le (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob p (fun E : Config n => ∃ t : Finset (Fin n), t.Nonempty ∧
      k5Ev t (fun uv => E uv.1 uv.2)) ≤ k5Sum p n := by
  classical
  set s : Finset (Finset (Fin n)) := univ.filter fun t => t.Nonempty
  set f : ℕ → ℝ := fun k => (1 - p) ^ (k ^ 2) * (1 - (1 - p) ^ k * (1 - (1 - p) ^ k)) ^ (n - k)
  calc prob p (fun E : Config n => ∃ t : Finset (Fin n), t.Nonempty ∧
        k5Ev t (fun uv => E uv.1 uv.2))
      ≤ prob p (fun E : Config n => ∃ t ∈ s, k5Ev t (fun uv => E uv.1 uv.2)) :=
        prob_mono hp hp1 fun E ⟨t, ht, h⟩ => ⟨t, by simpa [s] using ht, h⟩
    _ ≤ ∑ t ∈ s, prob p (fun E : Config n => k5Ev t (fun uv => E uv.1 uv.2)) :=
        prob_exists_le hp hp1 _ _
    _ = ∑ t ∈ s, f t.card := by
        refine sum_congr rfl fun t _ => ?_
        rw [prob_eq_pr]
        exact k5_pr_ev t
    _ = ∑ k ∈ Icc 1 n, ∑ t ∈ s.filter (fun t => t.card = k), f t.card := by
        refine (sum_fiberwise_of_maps_to (fun t ht => ?_) _).symm
        have hne : t.Nonempty := by simpa [s] using ht
        have : t.card ≤ n := by simpa using card_le_univ t
        simp only [mem_Icc]
        exact ⟨card_pos.2 hne, this⟩
    _ = ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * f k := by
        refine sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
        congr 1
        have : s.filter (fun t => t.card = k) = powersetCard k (univ : Finset (Fin n)) := by
          ext t
          simp only [s, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨card_pos.1 (by omega), h⟩⟩
        rw [this, card_powersetCard, card_univ, Fintype.card_fin]
    _ = k5Sum p n := by
        unfold k5Sum
        refine sum_congr rfl fun k _ => ?_
        simp only [f]
        ring

variable [DecidableEq α]

/-- The cluster of a set of points of `ℱ`. -/
def s025P (f : Fin n → α) (S : Finset α) : Finset (Fin n) := univ.filter fun u => f u ∈ S

lemma s025_P_nonempty {f : Fin n → α} (hs : Function.Surjective f) {S : Finset α}
    (hS : S.Nonempty) : (s025P f S).Nonempty := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨u, hu⟩ := hs a
  exact ⟨u, by simp [s025P, hu, ha]⟩

lemma s025_mem_P {f : Fin n → α} {S : Finset α} {u : Fin n} : u ∈ s025P f S ↔ f u ∈ S := by
  simp [s025P]

/-- **Lemma 21 for case (1)**: `P_S` satisfies the event of `k5_structure`. -/
lemma s025_case1_k5 {RF : α → α → Prop} {S T : Finset α} (h : s025Case1 RF S T)
    {E : Config n} {f : Fin n → α} (hf : IsPMorphism (rel E) RF f) :
    k5Ev (s025P f S) (fun uv => E uv.1 uv.2) := by
  refine ⟨?_, fun u hu => ?_⟩
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, s025_mem_P] at hab
    by_contra hne
    have : rel E a b := by simpa [rel] using hne
    exact h.1 _ hab.1 _ hab.2 (hf.forth _ _ this)
  · rw [mem_compl, s025_mem_P] at hu
    rintro ⟨h1, ⟨a, b⟩, hab, hx⟩
    simp only [mem_product, mem_singleton, s025_mem_P] at hab
    obtain ⟨ha, rfl⟩ := hab
    by_cases huT : f b ∈ T
    · exact (h.2.1 _ ha _ huT).1 (hf.forth _ _ hx)
    · obtain ⟨s, hsS, hrs⟩ := h.2.2 (f b) hu huT
      obtain ⟨v, hv, hfv⟩ := hf.back b s hrs
      have := h1 (b, v) (by simp [s025_mem_P, hfv, hsS])
      simp only [rel] at hv
      simp only [hv] at this
      exact Bool.noConfusion this

/-- **S25, case (1)**: `ℱ` is absent. -/
theorem S025_case1 (hp0 : 0 < p) (hp1 : p < 1) {RF : α → α → Prop} {S T : Finset α}
    (hS : S.Nonempty) (h : s025Case1 RF S T) : Absent p RF := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (k5_sum_tendsto_zero hp0 hp1) (fun _ => prob_nonneg hp0.le hp1.le _) fun n => ?_
  refine le_trans (prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ => ?_)
    (s025_prob_k5Ev_le hp0.le hp1.le)
  exact ⟨s025P f S, s025_P_nonempty hs hS, s025_case1_k5 h hf⟩

/-- **S25, case (2)**: `ℱ` is absent (the pair `(P_S, P_T)` is a pair of type 2 of S22, whose
first moment is at most `e^{2q/p²}` times the trace of S173 with `ℓ = 2`). -/
theorem S025_case2 (hp0 : 0 < p) (hp1 : p < 1) {RF : α → α → Prop} {S T : Finset α}
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) (h : s025Case2 RF S T) :
    Absent p RF := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s025_cycSum_two_tendsto hp0 hp1) (fun _ => prob_nonneg hp0.le hp1.le _) fun n => ?_
  refine le_trans (prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ => ?_)
    (s025_prob_cyc_le hp0.le hp1.le h2 (fun _ => true) (Or.inr fun _ => rfl) 1)
  have hQ0 : ∀ u, u ∈ (![s025P f S, s025P f T] : Fin 2 → Finset (Fin n)) 0 ↔ f u ∈ S :=
    fun u => s025_mem_P
  have hQ1 : ∀ u, u ∈ (![s025P f S, s025P f T] : Fin 2 → Finset (Fin n)) 1 ↔ f u ∈ T :=
    fun u => s025_mem_P
  have hs0 : succIdx h2 0 = 1 := rfl
  have hs1 : succIdx h2 1 = 0 := rfl
  refine ⟨![s025P f S, s025P f T], fun i j hij => ?_, fun i => ?_, ?_, ?_⟩
  · have hd : Disjoint (s025P f S) (s025P f T) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      rw [s025_mem_P] at hu hu'
      exact Finset.disjoint_left.1 hST hu hu'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · fin_cases i
    · exact (s025_P_nonempty hs hS).card_pos
    · exact (s025_P_nonempty hs hT).card_pos
  · intro i e he
    unfold s025T1 at he
    simp only [↓reduceIte] at he
    by_contra hne
    have he' : rel E e.1 e.2 := by simpa [rel] using hne
    have hfe := hf.forth _ _ he'
    rw [mem_product] at he
    fin_cases i
    · simp only [Fin.zero_eta, hs0, hQ0, hQ1] at he
      exact (h.1 _ he.1 _ he.2).1 hfe
    · simp only [Fin.mk_one, hs1, hQ0, hQ1] at he
      exact (h.1 _ he.2 _ he.1).2 hfe
  · intro u hu i
    simp only [s025Out, mem_compl, mem_biUnion, Finset.mem_univ, true_and, not_exists] at hu
    have huS : f u ∉ S := fun h' => hu 0 ((hQ0 u).2 h')
    have huT : f u ∉ T := fun h' => hu 1 ((hQ1 u).2 h')
    obtain ⟨⟨s, hsS, hrs⟩, ⟨t, htT, hrt⟩⟩ := h.2 (f u) huS huT
    fin_cases i
    · obtain ⟨v, hv, hfv⟩ := hf.back u s hrs
      exact ⟨(u, v), by simp only [mem_product, mem_singleton, Fin.zero_eta, hQ0, hfv]; simpa
        using hsS, hv⟩
    · obtain ⟨v, hv, hfv⟩ := hf.back u t hrt
      exact ⟨(u, v), by simp only [mem_product, mem_singleton, Fin.mk_one, hQ1, hfv]; simpa
        using htT, hv⟩

/-- **S25, case (3)**, given S23 (`s025NestedVanish`): `ℱ` is absent. -/
theorem S025_case3 {RF : α → α → Prop} {S T : Finset α} (hp0 : 0 < p) (hp1 : p < 1)
    (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T) (h : s025Case3 RF S T)
    (h23 : s025NestedVanish p) : Absent p RF := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h23
    (fun _ => prob_nonneg hp0.le hp1.le _) fun n =>
      prob_mono hp0.le hp1.le fun E ⟨f, hs, hf⟩ => ?_
  refine ⟨s025P f S, s025P f T, s025_P_nonempty hs hS, s025_P_nonempty hs hT, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hu'
    rw [s025_mem_P] at hu hu'
    exact Finset.disjoint_left.1 hST hu hu'
  · intro u hu v hv huv
    rw [s025_mem_P] at hu hv
    exact h.1 _ hu _ hv (hf.forth _ _ huv)
  · intro u hu v hv huv
    rw [s025_mem_P] at hu hv
    exact h.2.1 _ hu _ hv (hf.forth _ _ huv)
  · intro u hu v hv hvu
    rw [s025_mem_P] at hu hv
    exact h.2.2.1 _ hu _ hv (hf.forth _ _ hvu)
  · intro u hu
    rw [s025_mem_P] at hu
    obtain ⟨b, hb, hub⟩ := h.2.2.2.1 _ hu
    obtain ⟨v, hv, hfv⟩ := hf.back u b hub
    exact ⟨v, by rw [s025_mem_P, hfv]; exact hb, hv⟩
  · intro v hvS hvT
    rw [s025_mem_P] at hvS hvT
    obtain ⟨b, hb, hvb⟩ := h.2.2.2.2 _ hvS hvT
    obtain ⟨u, hu, hfu⟩ := hf.back v b hvb
    exact ⟨u, by rw [s025_mem_P, hfu]; exact hb, hu⟩

/-- **S25** (monograph Theorem 4.26, `thm:merged-hosts`): if `S`, `T` are disjoint non-empty sets
of non-central points of `ℱ` in case (1), (2), or (3) (the last together with S23), then `ℱ` is
absent and `χ_ℱ ∈ ML^as \ ML^r`. (`x ∉ S ∪ T` is not needed for absence.) -/
theorem S025 [Fintype α] {RF : α → α → Prop} {x : α} (hx : IsCentral RF x) {S T : Finset α}
    (hp0 : 0 < p) (hp1 : p < 1) (hS : S.Nonempty) (hT : T.Nonempty) (hST : Disjoint S T)
    (h : s025Case1 RF S T ∨ s025Case2 RF S T ∨ (s025Case3 RF S T ∧ s025NestedVanish p)) :
    Absent p RF ∧ chi RF ∈ MLas p α ∧ chi RF ∉ MLr α := by
  have hab : Absent p RF := by
    rcases h with h | h | ⟨h, h23⟩
    · exact S025_case1 hp0 hp1 hS h
    · exact S025_case2 hp0 hp1 hS hT hST h
    · exact S025_case3 hp0 hp1 hS hT hST h h23
  exact ⟨hab, (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 hab, (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

end merged

/-! ## S26 and S28: frames 93, 107, 311, 371 -/

section frames

/-- The absent arrows among `y₁, y₂, y₃` as listed in the book, and the hosts it names. -/
lemma pattern3_93_arrows : ∀ i j : Fin 3, ¬ pattern3 93 (some i) (some j) ↔
    (i, j) ∈ ({(0, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) := by decide

lemma pattern3_107_arrows : ∀ i j : Fin 3, ¬ pattern3 107 (some i) (some j) ↔
    (i, j) ∈ ({(0, 2), (2, 1), (1, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) := by decide

lemma pattern3_311_arrows : ∀ i j : Fin 3, ¬ pattern3 311 (some i) (some j) ↔
    (i, j) ∈ ({(1, 0), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by decide

lemma pattern3_371_arrows : ∀ i j : Fin 3, ¬ pattern3 371 (some i) (some j) ↔
    (i, j) ∈ ({(0, 2), (1, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by decide

/-- In frame 93, `y₁` is a host for `y₂`; in frame 107, `y₁` is a host for `y₃` (as the book
says). -/
lemma pattern3_93_host : s025IsHost (pattern3 93) none (some 0) (some 1) := by
  unfold s025IsHost; decide

lemma pattern3_107_host : s025IsHost (pattern3 107) none (some 0) (some 2) := by
  unfold s025IsHost; decide

/-- Frame 93 is in case (1) with `S = {y₃}`, `T = {y₂}`. -/
lemma pattern3_93_case1 : s025Case1 (pattern3 93) {some 2} {some 1} :=
  ⟨by decide, by decide, by decide⟩

/-- Frame 107 is in case (3) with `S = {y₂}`, `T = {y₃}`. -/
lemma pattern3_107_case3 : s025Case3 (pattern3 107) {some 1} {some 2} :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

variable {p : ℝ}

/-- **S26, frame 93** (absence and the formula; minimality is not formalised). -/
theorem S026_93 (hp0 : 0 < p) (hp1 : p < 1) : Absent p (pattern3 93) ∧
    chi (pattern3 93) ∈ MLas p (Option (Fin 3)) ∧ chi (pattern3 93) ∉ MLr (Option (Fin 3)) :=
  S025 (pattern3_central 93) hp0 hp1 (by decide) (by decide) (by decide)
    (Or.inl pattern3_93_case1)

/-- **S26, frame 107**, given S23 (absence and the formula; minimality is not formalised). -/
theorem S026_107 (hp0 : 0 < p) (hp1 : p < 1) (h23 : s025NestedVanish p) :
    Absent p (pattern3 107) ∧ chi (pattern3 107) ∈ MLas p (Option (Fin 3)) ∧
      chi (pattern3 107) ∉ MLr (Option (Fin 3)) :=
  S025 (pattern3_central 107) hp0 hp1 (by decide) (by decide) (by decide)
    (Or.inr (Or.inr ⟨pattern3_107_case3, h23⟩))

/-- The hypotheses (C1)–(C3) of S27 for frames 311 and 371, with `z_i = y_{i+1}`, `ℓ = 3`. -/
lemma s025_C1 (c : ℕ) (hc : c = 311 ∨ c = 371) :
    ∀ (i : Fin 3) (d : Option (Fin 3)), ¬ s025IsHost (pattern3 c) none d (some i) := by
  unfold s025IsHost; rcases hc with rfl | rfl <;> decide

lemma s025_C2 (c : ℕ) : ∀ u : Option (Fin 3), (∀ i : Fin 3, some i ≠ u) →
    ∀ i : Fin 3, pattern3 c u (some i) := by
  intro u hu i
  cases u with
  | none => trivial
  | some j => exact absurd rfl (hu j)

lemma s025_C3 (c : ℕ) (hc : c = 311 ∨ c = 371) : ∀ i : Fin 3,
    ¬ pattern3 c (some i) (some (succIdx (by norm_num) i)) ∨
      ¬ pattern3 c (some (succIdx (by norm_num) i)) (some i) := by
  rcases hc with rfl | rfl <;> decide

/-- **S28** (Corollary 4.29): frames 311 and 371 are absent, and `χ ∈ ML^as \ ML^r` (minimality
is not formalised). -/
theorem S028 (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) (hc : c = 311 ∨ c = 371) :
    Absent p (pattern3 c) ∧ chi (pattern3 c) ∈ MLas p (Option (Fin 3)) ∧
      chi (pattern3 c) ∉ MLr (Option (Fin 3)) := by
  have hab : Absent p (pattern3 c) :=
    S027 hp0 hp1 (pattern3_central c) (by norm_num) le_rfl (fun i => some i)
      (fun i j h => Option.some_injective _ h) (fun i => Option.some_ne_none i) (s025_C1 c hc)
      (s025_C2 c) (s025_C3 c hc)
  exact ⟨hab, (chi_mem_MLas_iff_absent hp0 hp1.le _).2 hab,
    (chi_notMem_MLr_iff _).2 ⟨none, pattern3_central c⟩⟩

/-- Frame 311 has a sink (`y₃`), so S99 does not apply to it; frame 371 has none. -/
lemma pattern3_311_sink : IsSink (pattern3 311) none (some 2) := by
  unfold IsSink; decide

lemma pattern3_371_no_sink : ∀ s, ¬ IsSink (pattern3 371) none s := by
  unfold IsSink; decide

/-- Frame 371 is also absent by S99 (no sink; it maps onto `Z₃`), independently of S27. -/
theorem S028_371_via_S099 (hp0 : 0 < p) (hp1 : p < 1) : Absent p (pattern3 371) :=
  S099 hp0 hp1 (pattern3_central 371) ⟨some 0, by decide⟩ pattern3_371_no_sink

end frames

end Modal
