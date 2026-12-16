import Maths.Random.CycleFrameSum
import Maths.Random.AlmostSure
import Maths.Random.Indep
import Maths.Statements.S001
import Maths.Statements.S009
import Maths.Statements.S171.Paths

/-!
# S14, S15, S16 (monograph §4, "Cycle frames"): the cycle frames `C_m`

Source: `thesis/monograph/chapters/04-absence-by-structure.tex`, `thm:cycle-frames` (S14),
`thm:cycle-images` (S15), `cor:cycle-axioms` (S16); statement files `014-*.md` to `016-*.md`.

`C_m` (`CycleFrame m`, on `Option (Fin m)`, `none` central) has the arrows to and from the central
point and, among `y_1, …, y_m`, only `y_i → y_{i+1}` (indices mod `m`). It is **not** `Z_m` of
S171/S173: `Z_m` has every arrow except `y_i → y_{i+1}`, i.e. the complement of the cycle among the
`y`'s (with loops), so S14 is not a case of `Modal.S173`; its proof adapts the block/union-bound
method instead.

**S14** (`S014`). Let `ℱ` have a central point `x` and at least three other points, none with a
loop, and between two different ones at most one arrow (`S014Hyp`). Then `ℱ` is absent, for every
`0 < p < 1`. In particular `C_m` is absent for `m ≥ 3` (`cycleFrame_hyp`).
Proof (`s014_prob_le`): an `ℱ`-partition with non-central clusters `P_y` of total size `s` forces
at least `s²/2` absent arrows inside `⋃ P_y` (`s014_card_X`) and an arrow from every outside point
into the smallest cluster, of size `≤ s/3` (`s014_small_cluster`); these events depend on
disjoint arrows, and the union bound over the tuples of clusters (at most `C(n,s) (2^{|S|})^s` of
them, `s014_card_T`) gives
`Pr(𝒢_n ↠ ℱ) ≤ ∑_s C(n,s) c^s r^{s²}(1 - r^{2⌊s/3⌋})^{n-s}`, `c = 2^{|S|}`, `r = √(1-p)`, which
tends to `0` (`Maths/Random/CycleFrameSum.lean`, `s014_sum_tendsto`). The book counts the tuples by
`C(n,s) m^s` and keeps `q^{s²/2}`; the cruder constant `c` changes nothing.
**Not verified:** the explicit bound of the book (`(5/2)L (mn)^{(5/2)L} e^{-n^{1/6}/2} + …`) and
"faster than any power of `n`"; only the limit `0` is proved.

**S15** (`S015`). For `m ≥ 1`, `C_m ↠ ℱ` iff `ℱ` is isomorphic (`s014Iso`, a bijection preserving
and reflecting arrows) to the reflexive point (`PointFrame`), to `C_d` for some `d ∣ m`, or, only
for even `m`, to `K₂`. Any target frame, finite or not. The book's case analysis, step by step.

**S16** (`S016a`, `S016b`, `S016c`), for `0 < p < 1` and an odd prime `r`:
* (a) `C_r` is absent, the reflexive point and `C_1` are present (`C_1 = P_1`, `Pk_present` of
  S171), and every image of `C_r` is isomorphic to one of the reflexive point, `C_1`, `C_r`.
* (b) `χ_{C_r} ∈ ML^as \ ML^r`; `C_r` validates `ML^r`, every `χ_{C_{r'}}` (`r' ≠ r` an odd prime)
  and `χ_{K₂}`, and refutes `χ_{C_r}`, so `χ_{C_r}` is not derivable from these (`gammaC`; formulae
  renamed into the variables `ℕ`). More generally (`S016_valid_chi`) `C_r` validates `χ_ℱ` for
  every finite `ℱ` not isomorphic to the reflexive point, `C_1` or `C_r`; this gives the book's
  addition of `χ_{K₅}`, `χ_{K₉}`, `χ_{20}` once one checks that these 4-point frames are not
  isomorphic to `C_r` (only `r = 3` needs a check). **Not formalised:** `K₅`, `K₉`, frame 20 are
  not defined here, so that addition is not stated for them.
* (c) for `m ≥ 2`, `χ_{C_m} ∈ ML^as`; for even `m` it is derivable in `K` from a substitution
  instance of `χ_{K₂}`, and for a prime `r ∣ m` from one of `χ_{C_r}` (S9). The book's
  "redundant" is read as this derivability.
-/

namespace Modal

open Modal.Random Finset Filter Topology

/-! ## S14: frames without loops and two-way arrows among the non-central points -/

section S14

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The hypotheses of S14: a central point `x`, no loops at the other points, at most one of the
two arrows between two different non-central points, and at least three non-central points. -/
structure S014Hyp (RF : S → S → Prop) (x : S) : Prop where
  central : IsCentral RF x
  noLoop : ∀ y, y ≠ x → ¬ RF y y
  oneWay : ∀ y z, y ≠ x → z ≠ x → y ≠ z → RF y z → ¬ RF z y
  card : 4 ≤ Fintype.card S

variable {RF : S → S → Prop} {x : S} {n : ℕ}

/-- The union of the non-central clusters. -/
def s014U (x : S) (B : S → Finset (Fin n)) : Finset (Fin n) := (univ.erase x).biUnion B

open Classical in
/-- The arrows that a partition with clusters `B` forces to be absent. -/
noncomputable def s014X (RF : S → S → Prop) (x : S) (B : S → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (((univ.erase x) ×ˢ (univ.erase x)).filter fun yz : S × S => ¬ RF yz.1 yz.2).biUnion
    fun yz => B yz.1 ×ˢ B yz.2

/-- The admissible tuples of clusters. -/
def s014T (x : S) (n : ℕ) : Finset (S → Finset (Fin n)) :=
  univ.filter fun B => B x = ∅ ∧ (∀ y ∈ univ.erase x, (B y).Nonempty) ∧
    ∀ y ∈ univ.erase x, ∀ z ∈ univ.erase x, y ≠ z → Disjoint (B y) (B z)

/-- The event for the clusters `B`: the forced arrows are absent, and every point outside the
clusters has an arrow into each cluster. -/
def s014Ev (RF : S → S → Prop) (x : S) (B : S → Finset (Fin n)) (e : Fin n × Fin n → Bool) :
    Prop :=
  (∀ i ∈ s014X RF x B, e i = false) ∧
    ∀ y ∈ univ.erase x, ∀ u ∈ univ.filter (· ∉ s014U x B), ∃ i ∈ ({u} : Finset _) ×ˢ B y,
      e i = true

/-- Every `ℱ`-partition gives admissible clusters whose event holds. -/
lemma s014_cover (h : S014Hyp RF x) {E : Random.Config n} (hm : MapsOnto (rel E) RF) :
    ∃ B ∈ s014T x n, s014Ev RF x B (fun uv => E uv.1 uv.2) := by
  obtain ⟨f, hs, hf⟩ := hm
  let B : S → Finset (Fin n) := fun y => if y = x then ∅ else univ.filter fun u => f u = y
  have hB : ∀ y, y ≠ x → ∀ u, u ∈ B y ↔ f u = y := fun y hy u => by simp [B, hy]
  refine ⟨B, ?_, ?_, ?_⟩
  · simp only [s014T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    refine ⟨by simp [B], fun y ⟨hy, _⟩ => ?_, fun y ⟨hy, _⟩ z ⟨hz, _⟩ hyz => ?_⟩
    · obtain ⟨u, hu⟩ := hs y
      exact ⟨u, (hB y hy u).2 hu⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact hyz (((hB y hy u).1 h1).symm.trans ((hB z hz u).1 h2))
  · rintro ⟨u, v⟩ hi
    simp only [s014X, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase] at hi
    obtain ⟨⟨y, z⟩, ⟨⟨⟨hy, _⟩, ⟨hz, _⟩⟩, hyz⟩, hu, hv⟩ := hi
    by_contra hE
    have : rel E u v := by simpa [rel] using hE
    have := hf.forth u v this
    rw [(hB y hy u).1 hu, (hB z hz v).1 hv] at this
    exact hyz this
  · intro y hy u hu
    have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
    have hux : f u = x := by
      by_contra hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s014U, Finset.mem_biUnion,
        not_exists, not_and] at hu
      exact hu (f u) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) ((hB _ hne u).2 rfl)
    have : RF (f u) y := by rw [hux]; exact (h.central.2 y).1
    obtain ⟨v, huv, hv⟩ := hf.back u y this
    exact ⟨(u, v), by simp [(hB y hyx v).2 hv], by simpa [rel] using huv⟩

/-- `s² ≤ 2|X|`: of the two arrows between two points of the clusters at least one is forced to
be absent, and every loop is. -/
lemma s014_card_X (h : S014Hyp RF x) {B : S → Finset (Fin n)} :
    (s014U x B).card ^ 2 ≤ 2 * (s014X RF x B).card := by
  set U := s014U x B
  set X := s014X RF x B
  have hsub : U ×ˢ U ⊆ X ∪ X.image Prod.swap := by
    rintro ⟨u, v⟩ huv
    simp only [Finset.mem_product, U, s014U, Finset.mem_biUnion] at huv
    obtain ⟨⟨y, hy, hu⟩, ⟨z, hz, hv⟩⟩ := huv
    have hyx := (Finset.mem_erase.1 hy).1
    have hzx := (Finset.mem_erase.1 hz).1
    by_cases hyz : RF y z
    · have hzy : ¬ RF z y := by
        by_cases he : y = z
        · subst he; exact absurd hyz (h.noLoop y hyx)
        · exact h.oneWay y z hyx hzx he hyz
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, u), ?_, rfl⟩)
      simp only [X, s014X, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      exact ⟨(z, y), ⟨⟨hz, hy⟩, hzy⟩, hv, hu⟩
    · refine Finset.mem_union_left _ ?_
      simp only [X, s014X, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      exact ⟨(y, z), ⟨⟨hy, hz⟩, hyz⟩, hu, hv⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product] at this
  have h2 := Finset.card_union_le X (X.image Prod.swap)
  have h3 := Finset.card_image_le (s := X) (f := Prod.swap)
  rw [sq]; omega

/-- The smallest cluster has at most a third of the clustered points. -/
lemma s014_small_cluster (h : S014Hyp RF x) {B : S → Finset (Fin n)} (hB : B ∈ s014T x n) :
    ∃ y ∈ univ.erase x, 3 * (B y).card ≤ (s014U x B).card := by
  simp only [s014T, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  have hY : (univ.erase x).card = Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hne : (univ.erase x).Nonempty := by
    rw [← Finset.card_pos, hY]; have := h.card; omega
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (univ.erase x) (fun y => (B y).card) hne
  refine ⟨y, hy, ?_⟩
  have hU : (s014U x B).card = ∑ z ∈ univ.erase x, (B z).card :=
    Finset.card_biUnion fun a ha b hb hab => hB.2.2 a ha b hb hab
  have : ∑ _z ∈ univ.erase x, (B y).card ≤ ∑ z ∈ univ.erase x, (B z).card :=
    Finset.sum_le_sum fun z hz => hmin z hz
  rw [Finset.sum_const, hY, smul_eq_mul] at this
  have h4 := h.card
  rw [hU]
  calc 3 * (B y).card ≤ (Fintype.card S - 1) * (B y).card :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := this

variable {p : ℝ}

/-- The probability of the event of one tuple of clusters. -/
lemma s014_pr_ev (h : S014Hyp RF x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {B : S → Finset (Fin n)}
    (hB : B ∈ s014T x n) :
    pr p (s014Ev RF x B) ≤ Real.sqrt (1 - p) ^ ((s014U x B).card ^ 2) *
      (1 - Real.sqrt (1 - p) ^ (2 * ((s014U x B).card / 3))) ^ (n - (s014U x B).card) := by
  classical
  set U := s014U x B
  set X := s014X RF x B
  set r := Real.sqrt (1 - p)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hq : 1 - p = r ^ 2 := (Real.sq_sqrt (by linarith)).symm
  obtain ⟨y, hy, hk⟩ := s014_small_cluster h hB
  set k := (B y).card
  set A := univ.filter (· ∉ U)
  let E1 : (Fin n × Fin n → Bool) → Prop := fun e => ∀ i ∈ X, e i = false
  let F : Fin n → (Fin n × Fin n → Bool) → Prop := fun u e =>
    ∃ i ∈ ({u} : Finset _) ×ˢ B y, e i = true
  let Ks : Fin n → Set (Fin n × Fin n) := fun u => ↑(({u} : Finset _) ×ˢ B y)
  have hdepF : ∀ u ∈ A, Random.DependsOn (F u) (Ks u) := fun u _ e e' he => by
    simp only [F]
    exact exists_congr fun i => and_congr_right fun hi => by rw [he i (Finset.mem_coe.2 hi)]
  have hdisjF : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' → Disjoint (Ks u) (Ks u') := by
    intro u _ u' _ huu'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)
  have hdep1 : Random.DependsOn E1 ↑X := fun e e' he => by
    simp only [E1]
    exact forall₂_congr fun i hi => by rw [he i (Finset.mem_coe.2 hi)]
  have hXU : ∀ i ∈ X, i.1 ∈ U := by
    rintro ⟨u, v⟩ hi
    simp only [X, s014X, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product] at hi
    obtain ⟨⟨a, b⟩, ⟨⟨ha, _⟩, _⟩, hu, _⟩ := hi
    exact Finset.mem_biUnion.2 ⟨a, ha, hu⟩
  have hdisj : Disjoint (↑X : Set (Fin n × Fin n)) (⋃ u ∈ A, Ks u) := by
    rw [Set.disjoint_left]
    intro i hi hi'
    simp only [Set.mem_iUnion, Ks, Finset.coe_product, Set.mem_prod, Finset.coe_singleton,
      Set.mem_singleton_iff] at hi'
    obtain ⟨u, hu, hiu, _⟩ := hi'
    have := hXU i hi
    rw [hiu] at this
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact hu this
  have hAcard : A.card = n - U.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ U)
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin] at this
    simp only [A]
    omega
  have hpr2 : pr p (fun e => ∀ u ∈ A, F u e) = (1 - (1 - p) ^ k) ^ (n - U.card) := by
    rw [pr_forall_finset A F Ks hdepF hdisjF]
    have : ∀ u ∈ A, pr p (F u) = 1 - (1 - p) ^ k := fun u _ => by
      rw [pr_someTrue, Finset.card_product, Finset.card_singleton, one_mul]
    rw [Finset.prod_congr rfl this, Finset.prod_const, hAcard]
  have hstep : pr p (s014Ev RF x B) ≤ pr p (fun e => E1 e ∧ ∀ u ∈ A, F u e) :=
    pr_mono hp0 hp1 fun e he => ⟨he.1, he.2 y hy⟩
  rw [pr_and hdep1 (DependsOn.forall_finset A F Ks hdepF) hdisj, pr_allFalse, hpr2] at hstep
  refine hstep.trans ?_
  have hX := s014_card_X h (B := B)
  have hqk : r ^ (2 * (U.card / 3)) ≤ (1 - p) ^ k := by
    rw [hq, ← pow_mul]
    have hk' : 3 * k ≤ U.card := hk
    exact pow_le_pow_of_le_one hr0 hr1 (by omega)
  have hqk1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  apply mul_le_mul _ _ (pow_nonneg (by linarith) _) (pow_nonneg hr0 _)
  · rw [hq, ← pow_mul]
    exact pow_le_pow_of_le_one hr0 hr1 hX
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- Counting the tuples of clusters with `s` clustered points: at most `C(n, s) (2^{|S|})^s`. -/
lemma s014_card_T (n s : ℕ) :
    ((s014T x n).filter fun B => (s014U x B).card = s).card ≤
      n.choose s * (2 ^ Fintype.card S) ^ s := by
  classical
  have hsub : (s014T x n).filter (fun B => (s014U x B).card = s) ⊆
      (powersetCard s (univ : Finset (Fin n))).biUnion
        fun U => Fintype.piFinset fun _ : S => U.powerset := by
    intro B hB
    simp only [Finset.mem_filter, s014T, Finset.mem_univ, true_and] at hB
    refine Finset.mem_biUnion.2 ⟨s014U x B, Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, hB.2⟩, Fintype.mem_piFinset.2 fun y => ?_⟩
    rw [Finset.mem_powerset]
    by_cases hy : y = x
    · rw [hy, hB.1.1]; exact Finset.empty_subset _
    · exact Finset.subset_biUnion_of_mem B (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have : ∀ U ∈ powersetCard s (univ : Finset (Fin n)),
      (Fintype.piFinset fun _ : S => U.powerset).card = (2 ^ Fintype.card S) ^ s := by
    intro U hU
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_powerset,
      (Finset.mem_powersetCard.1 hU).2, Finset.card_univ, ← pow_mul, ← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

omit [DecidableEq S] in
/-- **S14, the first moment**: `Pr(𝒢_n ↠ ℱ) ≤ ∑_{s=0}^{n} C(n,s) c^s r^{s²}(1-r^{2⌊s/3⌋})^{n-s}`
with `c = 2^{|S|}` and `r = √(1-p)`. -/
theorem s014_prob_le (h : S014Hyp RF x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob p (fun E : Random.Config n => MapsOnto (rel E) RF) ≤
      ∑ s ∈ range (n + 1), s014Term (2 ^ Fintype.card S) (Real.sqrt (1 - p)) n s := by
  classical
  set r := Real.sqrt (1 - p)
  set g : ℕ → ℝ := fun s => r ^ (s ^ 2) * (1 - r ^ (2 * (s / 3))) ^ (n - s)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    have : r ^ (2 * (s / 3)) ≤ 1 := pow_le_one₀ hr0 hr1
    have : 0 ≤ 1 - r ^ (2 * (s / 3)) := by linarith
    positivity
  set T := s014T x n
  calc prob p (fun E : Random.Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Random.Config n => ∃ B ∈ T, s014Ev RF x B (fun uv => E uv.1 uv.2)) :=
        prob_mono hp0 hp1 fun E hm => s014_cover h hm
    _ ≤ ∑ B ∈ T, prob p (fun E : Random.Config n => s014Ev RF x B (fun uv => E uv.1 uv.2)) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ B ∈ T, g (s014U x B).card := by
        refine Finset.sum_le_sum fun B hB => ?_
        rw [prob_eq_pr]
        exact s014_pr_ev h hp0 hp1 hB
    _ = ∑ s ∈ range (n + 1), ∑ B ∈ T.filter (fun B => (s014U x B).card = s),
          g (s014U x B).card := by
        refine (Finset.sum_fiberwise_of_maps_to (fun B _ => ?_) _).symm
        have : (s014U x B).card ≤ n := by simpa using Finset.card_le_univ (s014U x B)
        exact Finset.mem_range.2 (by omega)
    _ = ∑ s ∈ range (n + 1), ((T.filter (fun B => (s014U x B).card = s)).card : ℝ) * g s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_filter.1 hB).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ range (n + 1), ((n.choose s : ℝ) * (2 ^ Fintype.card S) ^ s) * g s := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hg0 s)
        exact_mod_cast s014_card_T (x := x) n s
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [s014Term, g]; ring

omit [DecidableEq S] in
/-- **S14** (monograph Theorem 4.11): a frame of `𝒞` with at least three non-central points, no
loops at them, and at most one arrow between any two of them is absent, for every `0 < p < 1`. -/
theorem S014 (h : S014Hyp RF x) (hp0 : 0 < p) (hp1 : p < 1) : Absent p RF := by
  classical
  have hr0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.2 (by linarith)
  have hr1 : Real.sqrt (1 - p) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hc : (1 : ℝ) ≤ 2 ^ Fintype.card S := one_le_pow₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (s014_sum_tendsto hr0 hr1 hc) (fun n => prob_nonneg hp0.le hp1.le _)
    (s014_prob_le h hp0.le hp1.le)

end S14

/-! ## S15: the p-morphic images of the cycle frames -/

section S15

/-- The cycle frame `C_m` on `Option (Fin m)`: `none` is the central point `x`, `some i` is
`y_{i+1}`, and the only arrows among the `y`'s are `y_i → y_{i+1}` (indices mod `m`). So `C_1` is
the complete frame with two points, and for `m ≥ 2` no `y_i` has a loop. -/
def CycleFrame (m : ℕ) : Option (Fin m) → Option (Fin m) → Prop
  | some i, some j => j.val = (i.val + 1) % m
  | _, _ => True

/-- The one-point reflexive frame. -/
def PointFrame : Unit → Unit → Prop := fun _ _ => True

/-- `RF` is isomorphic to `R₀`. -/
def s014Iso {F₀ W : Type*} (R₀ : F₀ → F₀ → Prop) (RF : W → W → Prop) : Prop :=
  ∃ e : F₀ ≃ W, FrameIso R₀ RF e

variable {W : Type*} {RF : W → W → Prop}

lemma s014Iso.mapsOnto {F₀ : Type*} {R₀ : F₀ → F₀ → Prop} (h : s014Iso R₀ RF) :
    MapsOnto R₀ RF := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, e.surjective, fun u v huv => (he u v).1 huv, fun u t ht => ⟨e.symm t, ?_, by simp⟩⟩
  rw [he]; simpa using ht

lemma cycleFrame_central (m : ℕ) : IsCentral (CycleFrame m) none :=
  ⟨trivial, fun u => ⟨trivial, by cases u <;> trivial⟩⟩

/-- **S15, forward direction**: every p-morphic image of `C_m` is the reflexive point, some `C_d`
with `d ∣ m`, or `K₂` with `m` even. -/
theorem S015_images {m : ℕ} (hm : 1 ≤ m) (hon : MapsOnto (CycleFrame m) RF) :
    s014Iso PointFrame RF ∨ (∃ d, d ∣ m ∧ s014Iso (CycleFrame d) RF) ∨
      (Even m ∧ s014Iso K2 RF) := by
  classical
  obtain ⟨h, hs, hp⟩ := hon
  set c := h none with hc_def
  let y : ℕ → W := fun i => h (some ⟨i % m, Nat.mod_lt _ hm⟩)
  have hcen : IsCentral RF c := (cycleFrame_central m).image hp hs
  have hstep : ∀ i, RF (y i) (y (i + 1)) := fun i =>
    hp.forth _ _ (show (i + 1) % m = (i % m + 1) % m from (Nat.mod_add_mod i m 1).symm)
  have hback : ∀ i w, RF (y i) w → w = c ∨ w = y (i + 1) := by
    intro i w hw
    obtain ⟨v, hv, rfl⟩ := hp.back _ w hw
    cases v with
    | none => exact Or.inl rfl
    | some j =>
      right
      have hj : j.val = (i % m + 1) % m := hv
      rw [Nat.mod_add_mod] at hj
      simp only [y]
      congr 2
      exact Fin.ext hj
  have harr : ∀ i w, RF (y i) w ↔ w = c ∨ w = y (i + 1) := fun i w =>
    ⟨hback i w, fun h' => h'.elim (fun e => e ▸ (hcen.2 _).2) (fun e => e ▸ hstep i)⟩
  have hsurj : ∀ w, w = c ∨ ∃ i, w = y i := by
    intro w
    obtain ⟨v, rfl⟩ := hs w
    cases v with
    | none => exact Or.inl rfl
    | some j =>
      refine Or.inr ⟨j.val, ?_⟩
      simp only [y]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt).symm
  have hper : ∀ i, y (i + m) = y i := fun i => by
    simp only [y, Nat.add_mod_right]
  by_cases hcase : ∃ i, y i = c
  · obtain ⟨i, hi⟩ := hcase
    set d := y (i + 1) with hd_def
    have hall : ∀ w, w = c ∨ w = d := fun w => by
      have := (hcen.2 w).1
      rw [← hi] at this
      exact hback i w this
    by_cases hdc : d = c
    · -- the reflexive point
      left
      have hall' : ∀ w, w = c := fun w => (hall w).elim id (fun e => e.trans hdc)
      refine ⟨⟨fun _ => c, fun _ => (), fun _ => rfl, fun w => (hall' w).symm⟩, ?_⟩
      intro _ _
      simp only [PointFrame, Equiv.coe_fn_mk, true_iff]
      exact hcen.1
    by_cases hdd : RF d d
    · -- `C_1`
      right; left
      refine ⟨1, one_dvd m, ⟨⟨fun a => a.elim c fun _ => d,
        fun w => if w = c then none else some 0, ?_, ?_⟩, ?_⟩⟩
      · intro a
        cases a with
        | none => simp
        | some j => simp [hdc, Fin.fin_one_eq_zero j]
      · intro w
        rcases hall w with rfl | rfl
        · simp
        · simp [hdc]
      · have hallR : ∀ u v, RF u v := by
          intro u v
          rcases hall u with rfl | rfl
          · exact (hcen.2 v).1
          · rcases hall v with rfl | rfl
            · exact (hcen.2 _).2
            · exact hdd
        intro a b
        simp only [Equiv.coe_fn_mk, hallR, iff_true]
        cases a <;> cases b <;> simp [CycleFrame]
    · -- `K₂`, and `m` is even
      right; right
      have halt : ∀ t, (y (i + t) = c ↔ Even t) := by
        intro t
        induction t with
        | zero => simpa using hi
        | succ t ih =>
          rw [Nat.even_add_one, ← ih, ← add_assoc]
          constructor
          · intro h1 h2
            -- `y (i+t) = c`, so `y (i+t+1) = d ≠ c`
            have := hback (i + t) d (by rw [h2]; exact (hcen.2 d).1)
            rcases this with h3 | h3
            · exact hdc h3
            · exact hdc (h3.trans h1)
          · intro h2
            have hd' : y (i + t) = d := (hall _).resolve_left h2
            rcases hall (y (i + t + 1)) with h3 | h3
            · exact h3
            · have := hstep (i + t)
              rw [hd', h3] at this
              exact absurd this hdd
      refine ⟨(halt m).1 (by rw [hper]; exact hi), ?_⟩
      refine ⟨⟨fun b => if b then c else d, fun w => decide (w = c), ?_, ?_⟩, ?_⟩
      · intro b; cases b <;> simp [hdc]
      · intro w
        rcases hall w with rfl | rfl
        · simp
        · simp [hdc]
      · intro a b
        cases a <;> cases b <;> simp [K2, hdd, (hcen.2 _).1, (hcen.2 _).2]
  · -- no `y_i` is sent to `c`
    push Not at hcase
    right; left
    have hshift : ∀ a b, y a = y b → y (a + 1) = y (b + 1) := by
      intro a b hab
      have := hstep a
      rw [hab] at this
      exact (hback b _ this).resolve_left (hcase _)
    have hshiftk : ∀ a b j, y a = y b → y (a + j) = y (b + j) := by
      intro a b j hab
      induction j with
      | zero => simpa using hab
      | succ j ih => rw [← add_assoc, ← add_assoc]; exact hshift _ _ ih
    have hex : ∃ t, 0 < t ∧ y t = y 0 := ⟨m, hm, by simpa using hper 0⟩
    set d := Nat.find hex with hd_def
    have hd : 0 < d ∧ y d = y 0 := Nat.find_spec hex
    have hmin : ∀ t, t < d → ¬ (0 < t ∧ y t = y 0) := fun t ht => Nat.find_min hex ht
    have hperd : ∀ i, y (i + d) = y i := fun i => by
      have := hshiftk d 0 i hd.2
      rwa [add_comm d i, zero_add] at this
    have hmul : ∀ q r, y (r + d * q) = y r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, hperd, ih]
    have hmod : ∀ i, y i = y (i % d) := fun i => by
      conv_lhs => rw [← Nat.mod_add_div i d]
      exact hmul _ _
    have hdvd : d ∣ m := by
      apply Nat.dvd_of_mod_eq_zero
      by_contra hne
      apply hmin (m % d) (Nat.mod_lt _ hd.1) ⟨Nat.pos_of_ne_zero hne, ?_⟩
      rw [← hmod m]
      simpa using hper 0
    have hinj : ∀ a b, a < d → b < d → y a = y b → a = b := by
      have key : ∀ a b, a < b → b < d → y a = y b → False := by
        intro a b hab hbd he
        have := hshiftk a b (d - b) he
        rw [show b + (d - b) = d by omega, hd.2] at this
        exact hmin (a + (d - b)) (by omega) ⟨by omega, this⟩
      intro a b ha hb he
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact (key a b h1 hb he).elim
      · exact h1
      · exact (key b a h1 ha he.symm).elim
    let e : Option (Fin d) → W := fun a => a.elim c fun j => y j.val
    have he_inj : Function.Injective e := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact absurd hab.symm (hcase _)
      | some i =>
        cases b with
        | none => exact absurd hab (hcase _)
        | some j => exact congrArg some (Fin.ext (hinj _ _ i.isLt j.isLt hab))
    have he_surj : Function.Surjective e := by
      intro w
      rcases hsurj w with rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i % d, Nat.mod_lt _ hd.1⟩, (hmod i).symm⟩
    have hbij : Function.Bijective e := ⟨he_inj, he_surj⟩
    refine ⟨d, hdvd, Equiv.ofBijective e hbij, ?_⟩
    intro a b
    simp only [Equiv.ofBijective_apply]
    cases a with
    | none => simp only [CycleFrame, true_iff]; exact (hcen.2 _).1
    | some i =>
      cases b with
      | none => simp only [CycleFrame, true_iff]; exact (hcen.2 _).2
      | some j =>
        simp only [CycleFrame, e, Option.elim_some]
        rw [harr]
        constructor
        · intro hj
          right
          rw [hj, ← hmod]
        · rintro (h1 | h1)
          · exact absurd h1 (hcase _)
          · rw [hmod (i.val + 1)] at h1
            exact hinj _ _ j.isLt (Nat.mod_lt _ hd.1) h1

/-- `C_m ↠` the reflexive point. -/
lemma cycleFrame_mapsOnto_point (m : ℕ) : MapsOnto (CycleFrame m) PointFrame :=
  ⟨fun _ => (), fun _ => ⟨none, rfl⟩, fun _ _ _ => trivial,
    fun u _ _ => ⟨none, by cases u <;> trivial, rfl⟩⟩

/-- `C_m ↠ C_d` for `d ∣ m`. -/
lemma cycleFrame_mapsOnto_dvd {m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) :
    MapsOnto (CycleFrame m) (CycleFrame d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hdm : d ≤ m := Nat.le_of_dvd hm hd
  let f : Option (Fin m) → Option (Fin d) := fun a => a.map fun i => ⟨i.val % d, Nat.mod_lt _ hd0⟩
  refine ⟨f, fun t => ?_, fun u v huv => ?_, fun u t ht => ?_⟩
  · cases t with
    | none => exact ⟨none, rfl⟩
    | some j => exact ⟨some ⟨j.val, by omega⟩, by simp [f, Nat.mod_eq_of_lt j.isLt]⟩
  · cases u with
    | none => cases v <;> trivial
    | some i =>
      cases v with
      | none => trivial
      | some j =>
        have hj : j.val = (i.val + 1) % m := huv
        change j.val % d = (i.val % d + 1) % d
        rw [hj, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]
  · cases u with
    | none =>
      cases t with
      | none => exact ⟨none, trivial, rfl⟩
      | some j =>
        exact ⟨some ⟨j.val, by omega⟩, trivial, by simp [f, Nat.mod_eq_of_lt j.isLt]⟩
    | some i =>
      cases t with
      | none => exact ⟨none, trivial, rfl⟩
      | some j =>
        have hj : j.val = (i.val % d + 1) % d := ht
        refine ⟨some ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩, rfl, ?_⟩
        simp only [f, Option.map_some, Option.some.injEq]
        apply Fin.ext
        simp only
        rw [hj, Nat.mod_mod_of_dvd _ hd, Nat.mod_add_mod]

/-- `C_m ↠ K₂` for even `m`. -/
lemma cycleFrame_mapsOnto_K2 {m : ℕ} (hm : 1 ≤ m) (he : Even m) :
    MapsOnto (CycleFrame m) K2 := by
  have h2 : 2 ∣ m := even_iff_two_dvd.1 he
  have hm2 : 2 ≤ m := Nat.le_of_dvd hm h2
  let f : Option (Fin m) → Bool := fun a => a.elim true fun i => decide (i.val % 2 = 1)
  refine ⟨f, fun t => ?_, fun u v huv => ?_, fun u t ht => ?_⟩
  · cases t
    · exact ⟨some ⟨0, by omega⟩, by simp [f]⟩
    · exact ⟨none, rfl⟩
  · cases u with
    | none => exact Or.inl rfl
    | some i =>
      cases v with
      | none => exact Or.inr rfl
      | some j =>
        have hj : j.val = (i.val + 1) % m := huv
        have : j.val % 2 = (i.val + 1) % 2 := by rw [hj, Nat.mod_mod_of_dvd _ h2]
        simp only [K2, f, Option.elim_some, decide_eq_true_eq]
        omega
  · cases t with
    | true => exact ⟨none, by cases u <;> trivial, rfl⟩
    | false =>
      cases u with
      | none => exact ⟨some ⟨0, by omega⟩, trivial, by simp [f]⟩
      | some i =>
        have hi : i.val % 2 = 1 := by simpa [K2, f] using ht
        refine ⟨some ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩, rfl, ?_⟩
        have : (i.val + 1) % m % 2 = (i.val + 1) % 2 := Nat.mod_mod_of_dvd _ h2
        simp only [f, Option.elim_some, decide_eq_false_iff_not]
        omega

/-- **S15** (monograph Theorem 4.12): for `m ≥ 1`, a frame is a p-morphic image of `C_m` iff it is
isomorphic to the reflexive point, to `C_d` for a divisor `d` of `m`, or (for even `m` only) to
`K₂`. -/
theorem S015 {m : ℕ} (hm : 1 ≤ m) :
    MapsOnto (CycleFrame m) RF ↔ s014Iso PointFrame RF ∨ (∃ d, d ∣ m ∧ s014Iso (CycleFrame d) RF) ∨
      (Even m ∧ s014Iso K2 RF) := by
  refine ⟨S015_images hm, fun h => ?_⟩
  rcases h with h | ⟨d, hd, h⟩ | ⟨he, h⟩
  · exact (cycleFrame_mapsOnto_point m).trans h.mapsOnto
  · exact (cycleFrame_mapsOnto_dvd hm hd).trans h.mapsOnto
  · exact (cycleFrame_mapsOnto_K2 hm he).trans h.mapsOnto

end S15

/-! ## S16: the cycle frames `C_r`, `r` an odd prime, give independent axioms -/

section S16

universe u

open Formula

lemma s014_mod_succ {m i : ℕ} (hi : i < m) : (i + 1) % m = if i + 1 < m then i + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = m by omega, Nat.mod_self]

/-- `C_m` satisfies the hypotheses of S14 for `m ≥ 3`. -/
lemma cycleFrame_hyp {m : ℕ} (hm : 3 ≤ m) : S014Hyp (CycleFrame m) none where
  central := cycleFrame_central m
  noLoop := by
    rintro (_ | i) h
    · exact absurd rfl h
    · intro hi
      have hi' : i.val = (i.val + 1) % m := hi
      rw [s014_mod_succ i.isLt] at hi'
      split_ifs at hi' <;> omega
  oneWay := by
    rintro (_ | i) (_ | j) h1 h2 hij hy hz
    · exact h1 rfl
    · exact h1 rfl
    · exact h2 rfl
    · have hj : j.val = (i.val + 1) % m := hy
      have hi : i.val = (j.val + 1) % m := hz
      rw [s014_mod_succ i.isLt] at hj
      rw [s014_mod_succ j.isLt] at hi
      split_ifs at hj hi <;> omega
  card := by simp; omega

lemma cycleFrame_one_eq_Pk : CycleFrame 1 = Pk 1 := by
  funext a b
  cases a with
  | none => cases b <;> rfl
  | some i =>
    cases b with
    | none => rfl
    | some j =>
      have := i.isLt; have := j.isLt
      simp only [CycleFrame, Pk, Nat.mod_one, eq_iff_iff]
      omega

/-- Frames of different sizes are not isomorphic. -/
lemma s014Iso.card_eq {F₀ W : Type*} [Fintype F₀] [Fintype W] {R₀ : F₀ → F₀ → Prop}
    {RF : W → W → Prop} (h : s014Iso R₀ RF) : Fintype.card F₀ = Fintype.card W := by
  obtain ⟨e, _⟩ := h
  exact Fintype.card_congr e

/-- `K₂` is not `C_1` (its non-central point has no loop). -/
lemma not_iso_cycleFrame_one_K2 : ¬ s014Iso (CycleFrame 1) K2 := by
  rintro ⟨e, he⟩
  have h := (he (e.symm false) (e.symm false)).1 (by
    cases e.symm false with
    | none => trivial
    | some i => change i.val = (i.val + 1) % 1; have := i.isLt; omega)
  simp [K2] at h

variable {p : ℝ}

/-- **S16(a)** (monograph Corollary 4.13(a)): for an odd prime `r`, `C_r` is an axiom frame: it is
absent, its p-morphic images are the reflexive point, `C_1` and `C_r` (up to isomorphism), and the
two smaller ones are present. -/
theorem S016a {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp0 : 0 < p) (hp1 : p < 1) :
    Absent p (CycleFrame r) ∧ Present p PointFrame ∧ Present p (CycleFrame 1) ∧
      ∀ {W : Type u} (RF : W → W → Prop), MapsOnto (CycleFrame r) RF →
        s014Iso PointFrame RF ∨ s014Iso (CycleFrame 1) RF ∨ s014Iso (CycleFrame r) RF := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hC1 : Present p (CycleFrame 1) := by
    rw [cycleFrame_one_eq_Pk]; exact Pk_present hp0 hp1 1 le_rfl
  refine ⟨S014 (cycleFrame_hyp hr3) hp0 hp1, ?_, hC1, fun RF h => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hC1 tendsto_const_nhds (fun n => ?_)
      (fun n => prob_le_one hp0.le hp1.le _)
    exact prob_mono hp0.le hp1.le fun E hE => hE.trans (cycleFrame_mapsOnto_point 1)
  · rcases S015_images hr.one_lt.le h with hi | ⟨d, hd, hi⟩ | ⟨he, _⟩
    · exact Or.inl hi
    · rcases hr.eq_one_or_self_of_dvd d hd with h1 | h1
      · subst h1; exact Or.inr (Or.inl hi)
      · subst h1; exact Or.inr (Or.inr hi)
    · exact absurd ((Nat.Prime.even_iff hr).1 he) hr2

/-- The criterion behind S16(b): `C_r` validates `χ_ℱ` for every finite frame `ℱ` that is not
isomorphic to the reflexive point, `C_1` or `C_r`. -/
theorem S016_valid_chi {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) {S' : Type u} [Fintype S']
    (RF' : S' → S' → Prop) (h1 : ¬ s014Iso PointFrame RF') (h2 : ¬ s014Iso (CycleFrame 1) RF')
    (h3 : ¬ s014Iso (CycleFrame r) RF') : ValidOn (CycleFrame r) (chi RF') := by
  by_contra hnv
  have hon := (lemma_2_2 (CycleFrame r) (cycleFrame_central r).twoStepComplete RF').1 hnv
  rcases (S016a.{u} (p := 1 / 2) hr hr2 (by norm_num) (by norm_num)).2.2.2 RF' hon with
    h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- An injective coding of the points of `C_r` by natural numbers. -/
def s014enc (r : ℕ) : Option (Fin r) → ℕ := fun a => a.elim 0 fun i => i.val + 1

lemma s014enc_injective (r : ℕ) : Function.Injective (s014enc r) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h (by simp [s014enc])
  · exact absurd h (by simp [s014enc])
  · exact congrArg some (Fin.ext (by simpa [s014enc] using h))

/-- `χ_{C_r}` with its variables renamed into `ℕ`. -/
noncomputable def chiC (r : ℕ) : Formula ℕ := (chi (CycleFrame r)).subst (var ∘ s014enc r)

/-- `χ_{K₂}` with its variables renamed into `ℕ`. -/
noncomputable def chiK2 : Formula ℕ := (chi K2).subst (var ∘ Bool.toNat)

lemma s014_toNat_injective : Function.Injective Bool.toNat := by
  rintro (_ | _) (_ | _) h <;> simp_all

/-- The set `ML^r ∪ (Φ_C \ {χ_{C_r}}) ∪ {χ_{K₂}}` of S16(b), over the variables `ℕ`. -/
noncomputable def gammaC (r : ℕ) : Set (Formula ℕ) :=
  MLr ℕ ∪ {φ | ∃ r', r'.Prime ∧ r' ≠ 2 ∧ r' ≠ r ∧ φ = chiC r'} ∪ {chiK2}

/-- **S16(b)** (monograph Corollary 4.13(b)): for an odd prime `r`, `χ_{C_r} ∈ ML^as \ ML^r`, and
`C_r` validates `ML^r`, every `χ_{C_{r'}}` for an odd prime `r' ≠ r`, and `χ_{K₂}`, but refutes
`χ_{C_r}`; so `χ_{C_r}` is not derivable from them. -/
theorem S016b {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hp0 : 0 < p) (hp1 : p < 1) :
    chiC r ∈ MLas p ℕ ∧ chiC r ∉ MLr ℕ ∧ (∀ ψ ∈ gammaC r, ValidOn (CycleFrame r) ψ) ∧
      ¬ ValidOn (CycleFrame r) (chiC r) ∧ ¬ Derives (gammaC r) (chiC r) := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hnv : ¬ ValidOn (CycleFrame r) (chiC r) := by
    rw [chiC, validOn_subst_var_iff (s014enc_injective r)]
    exact (lemma_2_2 (CycleFrame r) (cycleFrame_central r).twoStepComplete _).2
      ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  have hval : ∀ ψ ∈ gammaC r, ValidOn (CycleFrame r) ψ := by
    rintro ψ ((hψ | ⟨r', hr', hr'2, hr'r, rfl⟩) | hψ)
    · exact validOn_MLr (cycleFrame_central r) hψ
    · have hr'3 : 3 ≤ r' := by have := hr'.two_le; omega
      rw [chiC, validOn_subst_var_iff (s014enc_injective r')]
      refine S016_valid_chi hr hr2 _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
      · have := h.card_eq; simp at this; omega
      · have := h.card_eq; simp at this; omega
      · have := h.card_eq; simp at this; omega
    · rw [Set.mem_singleton_iff] at hψ
      subst hψ
      rw [chiK2, validOn_subst_var_iff s014_toNat_injective]
      refine S016_valid_chi hr hr2 _ (fun h => ?_) not_iso_cycleFrame_one_K2 (fun h => ?_)
      · have := h.card_eq; simp at this
      · have := h.card_eq; simp at this; omega
  refine ⟨?_, fun h => hnv (validOn_MLr (cycleFrame_central r) h), hval, hnv,
    fun h => hnv (Derives.sound hval h)⟩
  rw [chiC, mem_MLas_subst_var_iff (s014enc_injective r)]
  exact (chi_mem_MLas_iff_absent hp0 hp1.le _).2 (S014 (cycleFrame_hyp hr3) hp0 hp1)

/-- **S16(c)** (monograph Corollary 4.13(c)): for `m ≥ 2`, `χ_{C_m} ∈ ML^as`; for even `m` it is
derivable in `K` from a substitution instance of `χ_{K₂}`, and for every prime `r ∣ m` from a
substitution instance of `χ_{C_r}` (S9). -/
theorem S016c {m : ℕ} (hm : 2 ≤ m) (hp0 : 0 < p) (hp1 : p < 1) :
    chi (CycleFrame m) ∈ MLas p (Option (Fin m)) ∧
      (Even m → ∃ h : Option (Fin m) → Bool,
        Derives {(chi K2).subst (fibreSubst h)} (chi (CycleFrame m))) ∧
      ∀ r, r.Prime → r ∣ m → ∃ h : Option (Fin m) → Option (Fin r),
        Derives {(chi (CycleFrame r)).subst (fibreSubst h)} (chi (CycleFrame m)) := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨?_, fun he => ?_, fun r _ hrm => ?_⟩
  · by_cases h2 : m = 2
    · subst h2
      obtain ⟨C, hC⟩ := (mapsOnto_K2_iff (cycleFrame_central 2).twoStepComplete).1
        (cycleFrame_mapsOnto_K2 hm1 even_two)
      exact (Random.S003 hp0 hp1 hC).2
    · exact (chi_mem_MLas_iff_absent hp0 hp1.le _).2
        (S014 (cycleFrame_hyp (by omega)) hp0 hp1)
  · obtain ⟨h, hs, hp⟩ := cycleFrame_mapsOnto_K2 hm1 he
    exact ⟨h, S009 _ _ h hs hp⟩
  · obtain ⟨h, hs, hp⟩ := cycleFrame_mapsOnto_dvd hm1 hrm
    exact ⟨h, S009 _ _ h hs hp⟩

end S16

end Modal
