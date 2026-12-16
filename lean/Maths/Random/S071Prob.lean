import Maths.Random.S200Rows

/-!
# S071, part 1: the union bound of Theorem 71

Monograph, chapter 8, `thm:almost-absent` (statement file `071-almost-absent.md`), at `p = 1/2`.

`ℱ` has points `s, c, y` with `N_s = {s, c, y}` (in particular `s` has no loop), `N_c = ∅` and
`c ↛ y` (`S071Hyp`). In an `ℱ`-partition with fibres `S, C, Y` of `s, c, y`: `S` is independent,
its class `Z(S) \ S` is `C ∪ Y`, no point of `C` sends an arrow into `Y`, the arrows from `S` into
`Y` follow the pattern of `s → y` (every point of `S` has one, or none has any), and every point
sends an arrow into `C` (`s071_structure`).

The union bound (`s071_prob_le`): either some set of fewer than `m₀` points receives an arrow
from every point (the event `D`), or there are `S, Z, Y` with `S` independent, `Z(S) \ S = Z`,
`Y ⊆ Z`, `|Z \ Y| ≥ m₀`, no arrow from `Z \ Y` into `Y` and the pattern from `S` into `Y`. Given
`S, Z, Y` the probability is exactly a product (independence of the arrows into `S` and into
`Y`): `2^{-k²} 2^{-kz} (1-2^{-k})^{n-k-z} · 2^{-(z-y)y} · Pr(pattern)`, and
`Pr(pattern) ≤ (1-2^{-y})^k` in both cases. Grouping by the sizes gives an explicit triple sum.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## The hypotheses and the structure of a partition -/

/-- The hypotheses of Theorem 71: distinct points `s, c, y` with `N_s = {s, c, y}` (the points
without an arrow to `s`), `N_c = ∅` and `c ↛ y`. -/
structure S071Hyp {X : Type*} (RF : X → X → Prop) (s c y : X) : Prop where
  hsc : s ≠ c
  hsy : s ≠ y
  hcy : c ≠ y
  hN : ∀ t, ¬ RF t s ↔ (t = s ∨ t = c ∨ t = y)
  hc : ∀ t, RF t c
  hcy' : ¬ RF c y

/-- No arrow from `A` into `Y`. -/
def s071No (A Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∈ A, ∀ v ∈ Y, x (u, v) = false

/-- The pattern of the arrows from `S` into `Y`: if `P` (that is, `s → y`), every point of `S`
sends an arrow into `Y`; otherwise none does. -/
def s071Pat (P : Prop) (S Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (P → ∀ u ∈ S, ∃ v ∈ Y, x (u, v) = true) ∧ (¬ P → ∀ u ∈ S, ∀ v ∈ Y, x (u, v) = false)

/-- What an `ℱ`-partition gives, for the fibres `S` of `s` and `Y` of `y`. -/
def s071Ev (P : Prop) (S Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ Y ⊆ s055cls x S ∧ Y.Nonempty ∧ s071No (s055cls x S \ Y) Y x ∧
    s071Pat P S Y x ∧ ∀ u, ∃ v ∈ s055cls x S \ Y, x (u, v) = true

/-- **The structure of a partition** (from `lem:set-equations`). -/
theorem s071_structure {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y)
    {x : Fin n × Fin n → Bool} (hE : MapsOnto (fun u v => x (u, v) = true) RF) :
    ∃ S Y, s071Ev (RF s y) S Y x := by
  classical
  obtain ⟨f, hsurj, hf⟩ := hE
  have hno : ∀ u v, ¬ RF (f u) (f v) → x (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa using h'))
  have hyes : ∀ u t, RF (f u) t → ∃ v, f v = t ∧ x (u, v) = true := fun u t h => by
    obtain ⟨v, huv, hv⟩ := hf.back u t h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s with hSdef
  set Y := univ.filter fun u => f u = y with hYdef
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mY : ∀ u, u ∈ Y ↔ f u = y := fun u => by simp [Y]
  have hcls : ∀ u, u ∈ s055cls x S ↔ (f u = c ∨ f u = y) := by
    intro u
    rw [s055_mem_cls, s055_mem_Z, mS]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      push Not at h3
      have hR : RF (f u) s := by
        by_contra hR
        rcases (H.hN (f u)).1 hR with h | h | h
        · exact h2 h
        · exact h3.1 h
        · exact h3.2 h
      obtain ⟨v, hv, hx⟩ := hyes u s hR
      rw [h1 v ((mS v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro h
      have hR : ¬ RF (f u) s := (H.hN (f u)).2 (Or.inr h)
      refine ⟨fun v hv => hno u v (by rw [(mS v).1 hv]; exact hR), ?_⟩
      rcases h with h | h
      · rw [h]; exact H.hsc.symm
      · rw [h]; exact H.hsy.symm
  have hC : ∀ u, u ∈ s055cls x S \ Y ↔ f u = c := by
    intro u
    rw [mem_sdiff, hcls, mY]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      exact ⟨Or.inl h, fun h' => H.hcy (h.symm.trans h')⟩
  refine ⟨S, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
  · intro u hu v hv
    exact hno u v (by rw [(mS u).1 hu, (mS v).1 hv]; exact (H.hN s).2 (Or.inl rfl))
  · intro u hu
    exact (hcls u).2 (Or.inr ((mY u).1 hu))
  · obtain ⟨u, hu⟩ := hsurj y; exact ⟨u, (mY u).2 hu⟩
  · intro u hu v hv
    exact hno u v (by rw [(hC u).1 hu, (mY v).1 hv]; exact H.hcy')
  · refine ⟨fun hP u hu => ?_, fun hP u hu v hv => ?_⟩
    · obtain ⟨v, hv, hx⟩ := hyes u y (by rw [(mS u).1 hu]; exact hP)
      exact ⟨v, (mY v).2 hv, hx⟩
    · exact hno u v (by rw [(mS u).1 hu, (mY v).1 hv]; exact hP)
  · intro u
    obtain ⟨v, hv, hx⟩ := hyes u c (H.hc (f u))
    exact ⟨v, (hC v).2 hv, hx⟩

/-! ## The union bound -/

/-- The event for a triple `(S, Z, Y)`. -/
def s071Ev3 (P : Prop) (m0 : ℕ) (S Z Y : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  S.Nonempty ∧ Y.Nonempty ∧ Y ⊆ Z ∧ m0 ≤ (Z \ Y).card ∧
    (s055Ind S x ∧ s055cls x S = Z) ∧ (s071No (Z \ Y) Y x ∧ s071Pat P S Y x)

/-- Some set of fewer than `m₀` points receives an arrow from every point. -/
def s071D (m0 : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ C ∈ (univ : Finset (Fin n)).powerset.filter (fun C => C.card < m0),
    ∀ u, ∃ v ∈ C, x (u, v) = true

lemma s071_ev_sub {P : Prop} (m0 : ℕ) {S Y : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s071Ev P S Y x) :
    s071D m0 x ∨ ∃ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
      (univ : Finset (Fin n)).powerset, s071Ev3 P m0 T.1 T.2.1 T.2.2 x := by
  obtain ⟨hS, hI, hYZ, hY, hNo, hPat, hall⟩ := h
  by_cases hm : (s055cls x S \ Y).card < m0
  · exact Or.inl ⟨s055cls x S \ Y, by simp [hm], hall⟩
  · exact Or.inr ⟨(S, s055cls x S, Y), by simp, hS, hY, hYZ, Nat.le_of_not_lt hm, ⟨hI, rfl⟩, hNo,
      hPat⟩

/-- The union bound for `pr`. -/
lemma s071_pr_exists_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : Finset κ)
    (A : κ → (ι → Bool) → Prop) :
    pr (1 / 2 : ℝ) (fun x => ∃ i ∈ s, A i x) ≤ ∑ i ∈ s, pr (1 / 2 : ℝ) (A i) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt (1 / 2 : ℝ) x :=
    Finset.prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
  by_cases h : ∃ i ∈ s, A i x
  · obtain ⟨i, hi, hA⟩ := h
    have h' : ∃ i ∈ s, A i x := ⟨i, hi, hA⟩
    simp only [h', ↓reduceIte]
    calc wt (1 / 2 : ℝ) x = (if A i x then wt (1 / 2 : ℝ) x else 0) := by
          simp only [hA, ↓reduceIte]
      _ ≤ ∑ j ∈ s, (if A j x then wt (1 / 2 : ℝ) x else 0) :=
          Finset.single_le_sum (f := fun j => if A j x then wt (1 / 2 : ℝ) x else 0)
            (fun j _ => by split_ifs <;> first | exact hw | exact le_rfl) hi
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact hw | exact le_rfl

lemma s071_pr_false {ι : Type*} [Fintype ι] [DecidableEq ι] {A : (ι → Bool) → Prop}
    (h : ∀ x, ¬ A x) : pr (1 / 2 : ℝ) A = 0 := by
  classical
  unfold pr
  exact Finset.sum_eq_zero fun x _ => by simp [h x]

lemma s071_pr_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : (ι → Bool) → Prop) :
    pr (1 / 2 : ℝ) A ≤ 1 := by
  exact (pr_mono (by norm_num) (by norm_num) fun _ _ => trivial).trans
    (le_of_eq (pr_true (p := (1 / 2 : ℝ)) (ι := ι)))

/-! ### The probability of `D` -/

lemma s071_pr_hitAll (C : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ u, ∃ v ∈ C, x (u, v) = true) =
      (1 - (1 / 2 : ℝ) ^ C.card) ^ n := by
  classical
  have e : ∀ x : Fin n × Fin n → Bool, (∀ u, ∃ v ∈ C, x (u, v) = true) ↔
      ∀ u ∈ (univ : Finset (Fin n)), ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ C, x i = true := by
    intro x
    constructor
    · intro h u _
      obtain ⟨v, hv, hx⟩ := h u
      exact ⟨(u, v), by simp [hv], hx⟩
    · intro h u
      obtain ⟨⟨u', v⟩, hi, hx⟩ := h u (mem_univ _)
      simp only [mem_product, mem_singleton] at hi
      obtain ⟨rfl, hv⟩ := hi
      exact ⟨v, hv, hx⟩
  rw [pr_congr e, pr_forall_finset univ
    (fun u x => ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ C, x i = true)
    (fun u => (({u} : Finset (Fin n)) ×ˢ C : Set (Fin n × Fin n)))]
  · simp only [pr_someTrue, card_product, card_singleton, one_mul, prod_const, card_univ,
      Fintype.card_fin]
    norm_num
  · intro u _ x x' h
    beta_reduce
    constructor <;> rintro ⟨i, hi, hx⟩ <;> refine ⟨i, hi, ?_⟩
    · rw [← h i (Set.mem_prod.2 ⟨mem_coe.2 (mem_product.1 hi).1,
        mem_coe.2 (mem_product.1 hi).2⟩)]; exact hx
    · rw [h i (Set.mem_prod.2 ⟨mem_coe.2 (mem_product.1 hi).1,
        mem_coe.2 (mem_product.1 hi).2⟩)]; exact hx
  · intro u _ u' _ huu'
    rw [Set.disjoint_left]
    intro i h1 h2
    simp only [coe_singleton, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
    exact huu' (h1.1.symm.trans h2.1)

lemma s071_pr_D_le (m0 : ℕ) :
    pr (1 / 2 : ℝ) (s071D (n := n) m0) ≤
      ∑ j ∈ range m0, (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n := by
  classical
  refine (s071_pr_exists_le _ _).trans ?_
  simp only [s071_pr_hitAll]
  rw [Finset.sum_filter]
  have e := Finset.sum_powerset_apply_card
    (fun j => if j < m0 then (1 - (1 / 2 : ℝ) ^ j) ^ n else 0) (x := (univ : Finset (Fin n)))
  rw [e, card_univ, Fintype.card_fin]
  have hnn : ∀ j, (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := by
    intro j
    have := pow_le_one₀ (n := j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact pow_nonneg (by linarith) n
  calc ∑ m ∈ range (n + 1), n.choose m • (if m < m0 then (1 - (1 / 2 : ℝ) ^ m) ^ n else 0)
      = ∑ m ∈ range (n + 1), (if m < m0 then (n.choose m : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ^ n
          else 0) := Finset.sum_congr rfl fun m _ => by
        split_ifs <;> simp [nsmul_eq_mul]
    _ = ∑ m ∈ (range (n + 1)).filter (· < m0), (n.choose m : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ^ n :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ j ∈ range m0, (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (hnn j)
        simp only [mem_filter, mem_range] at hm ⊢
        exact hm.2

/-! ### The probability of the event for one triple -/

/-- The bound for one triple, by the sizes `k = |S|`, `z = |Z|`, `y = |Y|`. -/
noncomputable def s071g (n m0 k z y : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ y ∧ y ≤ z ∧ m0 ≤ z - y then
    (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
      ((1 / 2 : ℝ) ^ ((z - y) * y) * (1 - (1 / 2 : ℝ) ^ y) ^ k)
  else 0

lemma s071_dep_IC (S Z : Finset (Fin n)) :
    DependsOn (fun x => s055Ind S x ∧ s055cls x S = Z) {i : Fin n × Fin n | i.2 ∈ S} :=
  fun x x' h => by
    beta_reduce
    rw [s055_dep_cls S h]; exact and_congr (s055_dep_ind S x x' h) Iff.rfl

lemma s071_pr_No (A Y : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s071No A Y) = (1 / 2 : ℝ) ^ (A.card * Y.card) := by
  have e : ∀ x : Fin n × Fin n → Bool, s071No A Y x ↔ ∀ i ∈ A ×ˢ Y, x i = false := fun x => by
    constructor
    · rintro h ⟨u, v⟩ hi
      rw [mem_product] at hi
      exact h u hi.1 v hi.2
    · intro h u hu v hv
      exact h (u, v) (mem_product.2 ⟨hu, hv⟩)
  rw [pr_congr e, pr_allFalse, card_product]
  norm_num

lemma s071_pr_Pat_le (P : Prop) (S Y : Finset (Fin n)) (hY : 1 ≤ Y.card) :
    pr (1 / 2 : ℝ) (s071Pat P S Y) ≤ (1 - (1 / 2 : ℝ) ^ Y.card) ^ S.card := by
  classical
  by_cases hP : P
  · have e : ∀ x : Fin n × Fin n → Bool, s071Pat P S Y x ↔
        ∀ u ∈ S, ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ Y, x i = true := by
      intro x
      simp only [s071Pat, hP, not_true_eq_false, IsEmpty.forall_iff, and_true, true_implies]
      constructor
      · intro h u hu
        obtain ⟨v, hv, hx⟩ := h u hu
        exact ⟨(u, v), by simp [hv], hx⟩
      · intro h u hu
        obtain ⟨⟨u', v⟩, hi, hx⟩ := h u hu
        simp only [mem_product, mem_singleton] at hi
        obtain ⟨rfl, hv⟩ := hi
        exact ⟨v, hv, hx⟩
    rw [pr_congr e, pr_forall_finset S
      (fun u x => ∃ i ∈ ({u} : Finset (Fin n)) ×ˢ Y, x i = true)
      (fun u => (({u} : Finset (Fin n)) ×ˢ Y : Set (Fin n × Fin n)))]
    · simp only [pr_someTrue, card_product, card_singleton, one_mul, prod_const]
      norm_num
    · intro u _ x x' h
      beta_reduce
      constructor <;> rintro ⟨i, hi, hx⟩ <;> refine ⟨i, hi, ?_⟩
      · rw [← h i (Set.mem_prod.2 ⟨mem_coe.2 (mem_product.1 hi).1,
          mem_coe.2 (mem_product.1 hi).2⟩)]; exact hx
      · rw [h i (Set.mem_prod.2 ⟨mem_coe.2 (mem_product.1 hi).1,
          mem_coe.2 (mem_product.1 hi).2⟩)]; exact hx
    · intro u _ u' _ huu'
      rw [Set.disjoint_left]
      intro i h1 h2
      simp only [coe_singleton, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      exact huu' (h1.1.symm.trans h2.1)
  · have e : ∀ x : Fin n × Fin n → Bool, s071Pat P S Y x ↔ s071No S Y x := by
      intro x
      simp only [s071Pat, hP, IsEmpty.forall_iff, not_false_eq_true, true_implies, true_and,
        s071No]
    rw [pr_congr e, s071_pr_No]
    have h1 : (1 / 2 : ℝ) ^ Y.card ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ Y.card ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hY
        _ = 1 / 2 := by norm_num
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma s071_pr_ev3 (P : Prop) (m0 : ℕ) (S Z Y : Finset (Fin n)) :
    pr (1 / 2 : ℝ) (s071Ev3 P m0 S Z Y) ≤
      if Z ⊆ Sᶜ ∧ Y ⊆ Z then s071g n m0 S.card Z.card Y.card else 0 := by
  classical
  by_cases hZ : Z ⊆ Sᶜ ∧ Y ⊆ Z
  · simp only [hZ, and_self, ↓reduceIte]
    unfold s071g
    by_cases hc : 1 ≤ S.card ∧ 1 ≤ Y.card ∧ Y.card ≤ Z.card ∧ m0 ≤ Z.card - Y.card
    · simp only [hc, and_self, ↓reduceIte]
      have hZS : Disjoint Z S := Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (hZ.1 hu) hS
      have hYS : Disjoint Y S := Finset.disjoint_of_subset_left hZ.2 hZS
      calc pr (1 / 2 : ℝ) (s071Ev3 P m0 S Z Y)
          ≤ pr (1 / 2 : ℝ) (fun x => (s055Ind S x ∧ s055cls x S = Z) ∧
              (s071No (Z \ Y) Y x ∧ s071Pat P S Y x)) :=
            pr_mono (by norm_num) (by norm_num) fun x h => h.2.2.2.2
        _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = Z) *
            (pr (1 / 2 : ℝ) (s071No (Z \ Y) Y) * pr (1 / 2 : ℝ) (s071Pat P S Y)) := by
            have hNo : DependsOn (s071No (Z \ Y) Y)
                {i : Fin n × Fin n | i.1 ∈ Z \ Y ∧ i.2 ∈ Y} := by
              intro x x' h
              unfold s071No
              exact forall₂_congr fun u hu => forall₂_congr fun v hv => by
                rw [h (u, v) ⟨hu, hv⟩]
            have hPat : DependsOn (s071Pat P S Y) {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Y} := by
              intro x x' h
              unfold s071Pat
              exact and_congr (imp_congr_right fun _ => forall₂_congr fun u hu =>
                exists_congr fun v => and_congr_right fun hv => by rw [h (u, v) ⟨hu, hv⟩])
                (imp_congr_right fun _ => forall₂_congr fun u hu =>
                forall₂_congr fun v hv => by rw [h (u, v) ⟨hu, hv⟩])
            have hB : DependsOn (fun x => s071No (Z \ Y) Y x ∧ s071Pat P S Y x)
                {i : Fin n × Fin n | i.2 ∈ Y} :=
              (hNo.and hPat).mono fun i hi => by rcases hi with hi | hi <;> exact hi.2
            have hd1 : Disjoint {i : Fin n × Fin n | i.2 ∈ S} {i : Fin n × Fin n | i.2 ∈ Y} := by
              rw [Set.disjoint_left]
              intro i h1 h2
              exact Finset.disjoint_left.1 hYS h2 h1
            have hd2 : Disjoint {i : Fin n × Fin n | i.1 ∈ Z \ Y ∧ i.2 ∈ Y}
                {i : Fin n × Fin n | i.1 ∈ S ∧ i.2 ∈ Y} := by
              rw [Set.disjoint_left]
              intro i h1 h2
              exact Finset.disjoint_left.1 hZS (mem_sdiff.1 h1.1).1 h2.1
            calc _ = pr (1 / 2 : ℝ) (fun x => s055Ind S x ∧ s055cls x S = Z) *
                  pr (1 / 2 : ℝ) (fun x => s071No (Z \ Y) Y x ∧ s071Pat P S Y x) :=
                  pr_and (s071_dep_IC S Z) hB hd1
              _ = _ := by rw [pr_and hNo hPat hd2]
        _ ≤ _ := by
            have e1 := s200_pr_one (p := (1 / 2 : ℝ)) (rfl : S.card = S.card) hZS
            rw [e1, s071_pr_No, card_sdiff_of_subset hZ.2]
            have hpat := s071_pr_Pat_le P S Y hc.2.1
            have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((Z.card - Y.card) * Y.card) := by positivity
            have h2 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ (S.card ^ 2) * ((1 - 1 / 2 : ℝ) ^ S.card) ^
                Z.card * (1 - (1 - 1 / 2 : ℝ) ^ S.card) ^ (n - S.card - Z.card) := by
              have : (1 - 1 / 2 : ℝ) ^ S.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have : (0 : ℝ) ≤ 1 - (1 - 1 / 2 : ℝ) ^ S.card := by linarith
              positivity
            norm_num at h2 ⊢
            refine mul_le_mul_of_nonneg_left ?_ h2
            exact mul_le_mul_of_nonneg_left (by simpa using hpat) (by simp)
    · simp only [hc, ↓reduceIte]
      refine le_of_eq (s071_pr_false fun x h => hc ?_)
      obtain ⟨hS, hY, hYZ, hm, _, _⟩ := h
      refine ⟨card_pos.2 hS, card_pos.2 hY, card_le_card hYZ, ?_⟩
      rw [← card_sdiff_of_subset hYZ]; exact hm
  · simp only [hZ, ↓reduceIte]
    refine le_of_eq (s071_pr_false fun x h => hZ ⟨?_, h.2.2.1⟩)
    rw [← h.2.2.2.2.1.2]
    exact s200_cls_sub x S

/-! ### The triple sum by sizes -/

/-- The triple sum: `∑_k C(n,k) ∑_z C(n-k,z) ∑_y C(z,y) g(k,z,y)`. -/
noncomputable def s071Triple (n m0 : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
    ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y

lemma s071g_nonneg (n m0 k z y : ℕ) : 0 ≤ s071g n m0 k z y := by
  unfold s071g
  split_ifs
  · have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    have : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
    positivity
  · exact le_rfl

lemma s071_sum_triples (m0 : ℕ) (P : Prop) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
      (univ : Finset (Fin n)).powerset, pr (1 / 2 : ℝ) (s071Ev3 P m0 T.1 T.2.1 T.2.2) ≤
      s071Triple n m0 := by
  classical
  refine (Finset.sum_le_sum fun T _ => s071_pr_ev3 P m0 T.1 T.2.1 T.2.2).trans (le_of_eq ?_)
  rw [Finset.sum_product]
  -- the inner sums, for a fixed `S`
  have hinner : ∀ S : Finset (Fin n),
      ∑ T ∈ (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
        (if T.1 ⊆ Sᶜ ∧ T.2 ⊆ T.1 then s071g n m0 S.card T.1.card T.2.card else 0) =
      ∑ z ∈ range (n - S.card + 1), ((n - S.card).choose z : ℝ) *
        ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 S.card z y := by
    intro S
    rw [Finset.sum_product]
    have hZ : ∀ Z : Finset (Fin n), ∑ Y ∈ (univ : Finset (Fin n)).powerset,
        (if Z ⊆ Sᶜ ∧ Y ⊆ Z then s071g n m0 S.card Z.card Y.card else 0) =
        if Z ⊆ Sᶜ then ∑ y ∈ range (Z.card + 1), (Z.card.choose y : ℝ) *
          s071g n m0 S.card Z.card y else 0 := by
      intro Z
      split_ifs with hZS
      · have e1 : ∑ Y ∈ (univ : Finset (Fin n)).powerset,
            (if Z ⊆ Sᶜ ∧ Y ⊆ Z then s071g n m0 S.card Z.card Y.card else 0) =
            ∑ Y ∈ Z.powerset, s071g n m0 S.card Z.card Y.card := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext Y; simp [hZS]
        rw [e1, Finset.sum_powerset_apply_card (fun y => s071g n m0 S.card Z.card y)]
        simp [nsmul_eq_mul]
      · exact Finset.sum_eq_zero fun Y _ => by simp [hZS]
    rw [Finset.sum_congr rfl fun Z _ => hZ Z, ← Finset.sum_filter]
    have e2 : (univ : Finset (Fin n)).powerset.filter (fun Z => Z ⊆ Sᶜ) = Sᶜ.powerset := by
      ext Z; simp
    rw [e2, Finset.sum_powerset_apply_card
      (fun z => ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 S.card z y)]
    rw [card_compl, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S _ => hinner S]
  rw [Finset.sum_powerset_apply_card (fun k => ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) *
      ∑ y ∈ range (z + 1), (z.choose y : ℝ) * s071g n m0 k z y) (x := (univ : Finset (Fin n)))]
  rw [card_univ, Fintype.card_fin]
  unfold s071Triple
  simp [nsmul_eq_mul]

/-- **The first-moment bound of Theorem 71**, as an explicit sum (for every `m₀`). -/
theorem s071_prob_le {X : Type*} {RF : X → X → Prop} {s c y : X} (H : S071Hyp RF s c y)
    (m0 n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      (∑ j ∈ range m0, (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n) + s071Triple n m0 := by
  classical
  rw [prob_eq_pr]
  calc pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => MapsOnto (rel fun u v => x (u, v)) RF)
      ≤ pr (1 / 2 : ℝ) (fun x => s071D m0 x ∨ ∃ T ∈ (univ : Finset (Fin n)).powerset ×ˢ
          (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
          s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x) :=
        pr_mono (by norm_num) (by norm_num) fun x hx => by
          obtain ⟨S, Y, h⟩ := s071_structure H hx
          exact s071_ev_sub m0 h
    _ ≤ pr (1 / 2 : ℝ) (s071D m0) + pr (1 / 2 : ℝ) (fun x => ∃ T ∈
          (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset ×ˢ
          (univ : Finset (Fin n)).powerset, s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x) := by
        have := s071_pr_exists_le (Finset.univ : Finset Bool)
          (fun b x => if b then s071D m0 x else ∃ T ∈ (univ : Finset (Fin n)).powerset ×ˢ
            (univ : Finset (Fin n)).powerset ×ˢ (univ : Finset (Fin n)).powerset,
            s071Ev3 (RF s y) m0 T.1 T.2.1 T.2.2 x)
        simp only [Fintype.univ_bool, mem_insert, mem_singleton, exists_eq_or_imp,
          exists_eq_left, Bool.false_eq_true, ↓reduceIte, sum_insert (by decide : true ∉ {false}),
          sum_singleton] at this
        exact this.trans (le_of_eq (by ring))
    _ ≤ _ := add_le_add (s071_pr_D_le m0)
        ((s071_pr_exists_le _ _).trans (s071_sum_triples m0 (RF s y)))

end Modal.Random
