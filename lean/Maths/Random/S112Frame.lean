import Maths.Random.S059Tools

/-!
# S112, part 1: the frames, the construction and the partition

The setting of Theorem 112 (book: Theorem A.1, appendix A1; repository statement 112). Frames are
relations `RF` on `Option (Fin m)` with the central point `none`; the points `s, c` and the
further points `T` (all other `some t`); `f` the point of (T5) and `r` the optional point of
(T4). `S112Hyp RF P` is (T1)–(T5) together with the bits `P.tc t = [t → c]`, `P.fc t = [c → t]`.

**The construction** (given the configuration `x`, the seed `S`, its class `a = Z(S) \ S`, and
`z = Z(a) \ (S ∪ a)`, the points outside `S ∪ a` without an arrow into `a`). Differs from the
book's (see the module docstring of `Maths/Statements/S112.lean`):

* `T'` (`s112T'`): the further points other than `f` and `r`. Each `t ∈ T'` owns the block
  `W_t = [t w, (t+1) w)` of indices (`s112W`); the rest `[m w, n)` is the big block (`s112Big`).
* the pool of `t ∈ T'` (`s112pool`): the points `u` of `W_t \ (S ∪ a)` with `u ∈ z` iff
  `t ↛ c`, and, if `c ↛ t`, without an arrow from `a`; the whole pool is the cluster `P_t`;
* `P_r` (`s112Pr`, only if there is a point `r`): the points of the big block outside
  `S ∪ a ∪ z` that receive no arrow from `S`;
* `P_f = z` minus the pools (`s112Pf`); the cluster of the central point `A` (`s112A`): the
  points outside `S ∪ a ∪ z`, the pools and `P_r`.

`s112Fail`: the failure event (stage 0: the points of `S ∪ a` see `a`; the deviation events of
the counts used later; the required arrows into `P_f`, the pools, `P_r` and `A`).
`s112_mapsOnto`: if `S` is a non-empty independent set with non-empty class `a` and the failure
event does not hold, the clusters form a partition onto the frame (Lemma 38).
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

/-- The data of the construction: `s`, `c`, `f`, the optional `r`, and for each point the bits
`[t → c]` and `[c → t]`. -/
structure S112D (m : ℕ) where
  s : Fin m
  c : Fin m
  f : Fin m
  r : Option (Fin m)
  tc : Fin m → Bool
  fc : Fin m → Bool

/-- **(T1)–(T5)** for the frame `RF` with central point `none`, with the type bits. -/
structure S112Hyp (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S112D m) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  sc : P.s ≠ P.c
  fs : P.f ≠ P.s
  fcne : P.f ≠ P.c
  rf : P.r ≠ some P.f
  rs : P.r ≠ some P.s
  rc : P.r ≠ some P.c
  t1s : ¬ RF (some P.s) (some P.s)
  t1c : ¬ RF (some P.c) (some P.s)
  t1T : ∀ t, t ≠ P.s → t ≠ P.c → RF (some t) (some P.s)
  t2c : RF (some P.c) (some P.c)
  t2s : RF (some P.s) (some P.c)
  t3 : ∀ t u, t ≠ P.s → t ≠ P.c → u ≠ P.s → u ≠ P.c → RF (some t) (some u)
  t4 : ∀ t, t ≠ P.s → t ≠ P.c → (RF (some P.s) (some t) ↔ P.r ≠ some t)
  t4r : ∀ t, P.r = some t → RF (some t) (some P.c) ∧ RF (some P.c) (some t)
  t5t : ¬ RF (some P.f) (some P.c)
  t5f : RF (some P.c) (some P.f)
  tc_iff : ∀ t, P.tc t = true ↔ RF (some t) (some P.c)
  fc_iff : ∀ t, P.fc t = true ↔ RF (some P.c) (some t)

variable (P : S112D m)

/-- The further points other than `f` and `r`. -/
def s112T' : Finset (Fin m) :=
  univ.filter fun t => t ≠ P.s ∧ t ≠ P.c ∧ t ≠ P.f ∧ P.r ≠ some t

variable {n : ℕ}

/-- The block `[t w, (t+1) w)`. -/
def s112W (w : ℕ) (t : Fin m) : Finset (Fin n) :=
  univ.filter fun u => t.val * w ≤ u.val ∧ u.val < (t.val + 1) * w

/-- The big block `[m w, n)`. -/
def s112Big (m w : ℕ) : Finset (Fin n) := univ.filter fun u => m * w ≤ u.val

/-- The block of `t` outside `S ∪ a`. -/
def s112R (w : ℕ) (S a : Finset (Fin n)) (t : Fin m) : Finset (Fin n) := s112W w t \ (S ∪ a)

/-- The big block outside `S ∪ a`. -/
def s112R0 (m w : ℕ) (S a : Finset (Fin n)) : Finset (Fin n) := s112Big m w \ (S ∪ a)

/-- The points of the block of `t` that are in `z` (`t ↛ c`) or not in `z` (`t → c`). -/
def s112base (w : ℕ) (S a z : Finset (Fin n)) (t : Fin m) : Finset (Fin n) :=
  if P.tc t then s112R w S a t \ z else s112R w S a t ∩ z

/-- The points that receive no arrow from `a`. -/
def s112NF (x : Fin n × Fin n → Bool) (a : Finset (Fin n)) (u : Fin n) : Prop :=
  ∀ v ∈ a, x (v, u) = false

instance (x : Fin n × Fin n → Bool) (a : Finset (Fin n)) : DecidablePred (s112NF x a) :=
  fun _ => inferInstanceAs (Decidable (∀ v ∈ a, _))

/-- The pool (and cluster) of `t ∈ T'`. -/
def s112pool (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) (t : Fin m) :
    Finset (Fin n) :=
  if P.fc t then s112base P w S a z t else (s112base P w S a z t).filter (s112NF x a)

/-- The points of the big block outside `S ∪ a ∪ z` that receive no arrow from `S`. -/
def s112Rs (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s112R0 m w S a \ z).filter fun u => ∀ v ∈ S, x (v, u) = false

/-- `P_r`: `Rs` if there is a point `r`, else empty. -/
def s112Pr (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  if P.r.isSome then s112Rs (m := m) w S a z x else ∅

/-- The union of the pools. -/
def s112U (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s112T' P).biUnion (s112pool P w S a z x)

/-- `P_f`. -/
def s112Pf (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  z \ s112U P w S a z x

/-- `A`, the cluster of the central point. -/
def s112A (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (((S ∪ a)ᶜ \ z) \ s112U P w S a z x) \ s112Pr P w S a z x

/-- The clusters of the non-central points. -/
def s112X (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) (i : Fin m) :
    Finset (Fin n) :=
  if i = P.s then S else if i = P.c then a else if i = P.f then s112Pf P w S a z x
    else if P.r = some i then s112Pr P w S a z x else s112pool P w S a z x i

/-! ## The failure event -/

/-- Stage 2: the required arrows into the pools (`β`), `P_r` and `A`, given `z` and the set
`ρ = Rs`. -/
def s112F2 (w : ℕ) (S a z : Finset (Fin n)) (β : Fin m → Finset (Fin n)) (ρ : Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (∃ t ∈ s112T' P, ∃ u ∈ (if P.fc t then univ else aᶜ), ¬ s055Sees x u (β t)) ∨
    (P.r.isSome = true ∧ ∃ u ∈ Sᶜ, ¬ s055Sees x u ρ) ∨
    (∃ u ∈ Sᶜ, ¬ s055Sees x u ((s112R0 m w S a \ z) \ (if P.r.isSome then ρ else ∅)))

/-- The value of stage 2: the pools and `Rs`. -/
def s112g2 (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (Fin m → Finset (Fin n)) × Finset (Fin n) :=
  (s112pool P w S a z x, s112Rs (m := m) w S a z x)

/-- Stage 1, given `z`. -/
def s112F1 (w : ℕ) (S a z : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u (s112R0 m w S a ∩ z)) ∨
    (∃ u ∈ S, ¬ s055Sees x u (s112R0 m w S a \ z)) ∨
    (∃ t ∈ (s112T' P).filter (fun t => P.fc t = false),
      1 / 2 * ((s112base P w S a z t).card * (1 - 1 / 2 : ℝ) ^ a.card) ≤
        |(((s112base P w S a z t).filter fun v => ∀ u ∈ a, x (u, v) = false).card : ℝ) -
          (s112base P w S a z t).card * (1 - 1 / 2 : ℝ) ^ a.card|) ∨
    (P.r.isSome = true ∧
      1 / 12 * ((s112R0 m w S a \ z).card * (1 - 1 / 2 : ℝ) ^ S.card) ≤
        |(((s112R0 m w S a \ z).filter fun v => ∀ u ∈ S, x (u, v) = false).card : ℝ) -
          (s112R0 m w S a \ z).card * (1 - 1 / 2 : ℝ) ^ S.card|) ∨
    s112F2 P w S a z (s112g2 P w S a z x).1 (s112g2 P w S a z x).2 x

/-- The deviation of the number of points of `R` without an arrow into `a`. -/
def s112Dev (R a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  1 / 2 * (R.card * (1 - 1 / 2 : ℝ) ^ a.card) ≤
    |((R.filter fun u => ∀ v ∈ a, x (u, v) = false).card : ℝ) - R.card * (1 - 1 / 2 : ℝ) ^ a.card|

/-- **The failure event**, given `S` and its class `a`. -/
def s112Fail (w : ℕ) (S a : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ u ∈ S ∪ a, ¬ s055Sees x u a) ∨
    (∃ t ∈ s112T' P, s112Dev (s112R w S a t) a x) ∨ s112Dev (s112R0 m w S a) a x ∨
    s112F1 P w S a (s055Qa S a x) x

/-! ## Membership -/

section Mem

variable {P} {w : ℕ} {S a z : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s112_mem_T' {t : Fin m} :
    t ∈ s112T' P ↔ t ≠ P.s ∧ t ≠ P.c ∧ t ≠ P.f ∧ P.r ≠ some t := by
  simp [s112T']

lemma s112_mem_W {t : Fin m} {u : Fin n} :
    u ∈ s112W w t ↔ t.val * w ≤ u.val ∧ u.val < (t.val + 1) * w := by
  simp [s112W]

lemma s112_mem_Big {u : Fin n} : u ∈ s112Big m w ↔ m * w ≤ u.val := by simp [s112Big]

lemma s112_W_disj {t t' : Fin m} (h : t ≠ t') :
    Disjoint (s112W (n := n) w t) (s112W w t') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [s112_mem_W] at hu hu'
  have hne : t.val ≠ t'.val := fun e => h (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (t.val + 1) * w ≤ t'.val * w := Nat.mul_le_mul_right _ hl
    omega
  · have : (t'.val + 1) * w ≤ t.val * w := Nat.mul_le_mul_right _ hl
    omega

lemma s112_W_Big_disj (t : Fin m) : Disjoint (s112W (n := n) w t) (s112Big m w) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [s112_mem_W] at hu
  rw [s112_mem_Big] at hu'
  have : (t.val + 1) * w ≤ m * w := Nat.mul_le_mul_right _ t.isLt
  omega

lemma s112_R_sub (t : Fin m) : s112R w S a t ⊆ (S ∪ a)ᶜ := fun u hu => by
  simp only [s112R, mem_sdiff] at hu; exact mem_compl.2 hu.2

lemma s112_R0_sub : s112R0 m w S a ⊆ (S ∪ a)ᶜ := fun u hu => by
  simp only [s112R0, mem_sdiff] at hu; exact mem_compl.2 hu.2

lemma s112_base_sub (t : Fin m) : s112base P w S a z t ⊆ s112R w S a t := by
  unfold s112base; split_ifs
  · exact sdiff_subset
  · exact inter_subset_left

lemma s112_pool_sub_base (t : Fin m) : s112pool P w S a z x t ⊆ s112base P w S a z t := by
  unfold s112pool; split_ifs
  · exact Subset.rfl
  · exact filter_subset _ _

lemma s112_pool_sub (t : Fin m) : s112pool P w S a z x t ⊆ s112W w t := fun _ hu =>
  (mem_sdiff.1 (s112_base_sub t (s112_pool_sub_base t hu))).1

lemma s112_pool_sub_compl (t : Fin m) : s112pool P w S a z x t ⊆ (S ∪ a)ᶜ := fun _ hu =>
  s112_R_sub t (s112_base_sub t (s112_pool_sub_base t hu))

/-- A point of a pool is in `z` iff `t ↛ c`. -/
lemma s112_pool_z {t : Fin m} {u : Fin n} (hu : u ∈ s112pool P w S a z x t) :
    (u ∈ z ↔ P.tc t = false) := by
  have hb := s112_pool_sub_base t hu
  unfold s112base at hb
  split_ifs at hb with h
  · simp only [mem_sdiff] at hb; simp [hb.2, h]
  · simp only [mem_inter] at hb; simp only [hb.2, true_iff]; simpa using h

/-- A point of the pool of `t` with `c ↛ t` receives no arrow from `a`. -/
lemma s112_pool_NF {t : Fin m} (ht : P.fc t = false) {u : Fin n}
    (hu : u ∈ s112pool P w S a z x t) : s112NF x a u := by
  unfold s112pool at hu
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at hu
  exact (mem_filter.1 hu).2

lemma s112_Pr_sub : s112Pr P w S a z x ⊆ s112R0 m w S a \ z := by
  unfold s112Pr s112Rs; split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

lemma s112_Pr_noS {u v : Fin n} (hu : u ∈ S) (hv : v ∈ s112Pr P w S a z x) :
    x (u, v) = false := by
  unfold s112Pr s112Rs at hv; split_ifs at hv
  · exact (mem_filter.1 hv).2 u hu
  · simp at hv

lemma s112_Pr_eq (hr : P.r.isSome = true) : s112Pr P w S a z x = s112Rs (m := m) w S a z x := by
  unfold s112Pr; simp [hr]

lemma s112_mem_U {u : Fin n} :
    u ∈ s112U P w S a z x ↔ ∃ t ∈ s112T' P, u ∈ s112pool P w S a z x t := by
  simp [s112U]

lemma s112_U_Big_disj {u : Fin n} (hu : u ∈ s112U P w S a z x) : u ∉ s112Big m w := by
  obtain ⟨t, -, ht⟩ := s112_mem_U.1 hu
  exact Finset.disjoint_left.1 (s112_W_Big_disj t) (s112_pool_sub t ht)

lemma s112_mem_A {u : Fin n} :
    u ∈ s112A P w S a z x ↔ u ∉ S ∪ a ∧ u ∉ z ∧ u ∉ s112U P w S a z x ∧
      u ∉ s112Pr P w S a z x := by
  simp only [s112A, mem_sdiff, mem_compl]; tauto

lemma s112_mem_Pf {u : Fin n} :
    u ∈ s112Pf P w S a z x ↔ u ∈ z ∧ u ∉ s112U P w S a z x := by
  simp [s112Pf]

/-- `R0 \ z \ P_r ⊆ A`. -/
lemma s112_R0_sub_A : (s112R0 m w S a \ z) \ s112Pr P w S a z x ⊆ s112A P w S a z x := by
  intro u hu
  simp only [mem_sdiff] at hu
  obtain ⟨⟨hR, hz⟩, hP⟩ := hu
  refine s112_mem_A.2 ⟨mem_compl.1 (s112_R0_sub hR), hz, fun hU => ?_, hP⟩
  exact s112_U_Big_disj hU (mem_sdiff.1 hR).1

/-- `R0 ∩ z ⊆ P_f`. -/
lemma s112_R0z_sub_Pf : s112R0 m w S a ∩ z ⊆ s112Pf P w S a z x := by
  intro u hu
  rw [mem_inter] at hu
  refine s112_mem_Pf.2 ⟨hu.2, fun hU => s112_U_Big_disj hU (mem_sdiff.1 hu.1).1⟩

end Mem

/-! ## The clusters -/

section Clusters

variable {P} {w : ℕ} {S a z : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s112_cases (h : S112D m) (i : Fin m) :
    i = h.s ∨ i = h.c ∨ i = h.f ∨ h.r = some i ∨ i ∈ s112T' h := by
  by_cases h1 : i = h.s; · exact Or.inl h1
  by_cases h2 : i = h.c; · exact Or.inr (Or.inl h2)
  by_cases h3 : i = h.f; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : h.r = some i; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (s112_mem_T'.2 ⟨h1, h2, h3, h4⟩))))

variable {RF : Option (Fin m) → Option (Fin m) → Prop}

lemma s112_X_s : s112X P w S a z x P.s = S := by simp [s112X]

lemma s112_X_c (H : S112Hyp RF P) : s112X P w S a z x P.c = a := by
  simp [s112X, H.sc.symm]

lemma s112_X_f (H : S112Hyp RF P) : s112X P w S a z x P.f = s112Pf P w S a z x := by
  simp [s112X, H.fs, H.fcne]

lemma s112_X_r (H : S112Hyp RF P) {i : Fin m} (hi : P.r = some i) :
    s112X P w S a z x i = s112Pr P w S a z x := by
  have h1 : i ≠ P.s := fun e => H.rs (e ▸ hi)
  have h2 : i ≠ P.c := fun e => H.rc (e ▸ hi)
  have h3 : i ≠ P.f := fun e => H.rf (e ▸ hi)
  simp [s112X, h1, h2, h3, hi]

lemma s112_X_T {i : Fin m} (hi : i ∈ s112T' P) :
    s112X P w S a z x i = s112pool P w S a z x i := by
  obtain ⟨h1, h2, h3, h4⟩ := s112_mem_T'.1 hi
  simp [s112X, h1, h2, h3, h4]

/-- The clusters are pairwise disjoint (given `S ∩ a = ∅` and `z ⊆ (S ∪ a)ᶜ`). -/
lemma s112_X_disj (H : S112Hyp RF P) (hSa : Disjoint S a) (hz : z ⊆ (S ∪ a)ᶜ) :
    ∀ i j, i ≠ j → Disjoint (s112X P w S a z x i) (s112X P w S a z x j) := by
  -- each cluster with a "kind"
  have hPf : s112Pf P w S a z x ⊆ (S ∪ a)ᶜ := fun u hu => hz (s112_mem_Pf.1 hu).1
  have hPr : s112Pr P w S a z x ⊆ (S ∪ a)ᶜ := fun u hu =>
    s112_R0_sub (mem_sdiff.1 (s112_Pr_sub hu)).1
  have dS : ∀ B : Finset (Fin n), B ⊆ (S ∪ a)ᶜ → Disjoint S B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => mem_compl.1 (hB hB') (mem_union_left _ hu)
  have da : ∀ B : Finset (Fin n), B ⊆ (S ∪ a)ᶜ → Disjoint a B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => mem_compl.1 (hB hB') (mem_union_right _ hu)
  have dfr : Disjoint (s112Pf P w S a z x) (s112Pr P w S a z x) :=
    Finset.disjoint_left.2 fun u hu hr => (mem_sdiff.1 (s112_Pr_sub hr)).2 (s112_mem_Pf.1 hu).1
  have dfp : ∀ t ∈ s112T' P, Disjoint (s112Pf P w S a z x) (s112pool P w S a z x t) :=
    fun t ht => Finset.disjoint_left.2 fun _ hu hp =>
      (s112_mem_Pf.1 hu).2 (s112_mem_U.2 ⟨t, ht, hp⟩)
  have drp : ∀ t, Disjoint (s112Pr P w S a z x) (s112pool P w S a z x t) :=
    fun t => Finset.disjoint_left.2 fun _ hr hp =>
      Finset.disjoint_left.1 (s112_W_Big_disj t) (s112_pool_sub t hp)
        (mem_sdiff.1 (mem_sdiff.1 (s112_Pr_sub hr)).1).1
  have dpp : ∀ t t', t ≠ t' →
      Disjoint (s112pool P w S a z x t) (s112pool P w S a z x t') := fun t t' h =>
    (s112_W_disj h).mono (s112_pool_sub t) (s112_pool_sub t')
  -- the kinds of the indices
  have key : ∀ i j, i ≠ j → Disjoint (s112X P w S a z x i) (s112X P w S a z x j) ∨
      Disjoint (s112X P w S a z x j) (s112X P w S a z x i) := by
    intro i j hij
    rcases s112_cases P i with hi | hi | hi | hi | hi <;>
    rcases s112_cases P j with hj | hj | hj | hj | hj
    all_goals try (exact absurd (hi.trans hj.symm) hij)
    -- i = s
    · subst hi hj; left; rw [s112_X_s, s112_X_c H]; exact hSa
    · subst hi hj; left; rw [s112_X_s, s112_X_f H]; exact dS _ hPf
    · subst hi; left; rw [s112_X_s, s112_X_r H hj]; exact dS _ hPr
    · subst hi; left; rw [s112_X_s, s112_X_T hj]; exact dS _ (s112_pool_sub_compl j)
    -- i = c
    · subst hi hj; right; rw [s112_X_s, s112_X_c H]; exact hSa
    · subst hi hj; left; rw [s112_X_c H, s112_X_f H]; exact da _ hPf
    · subst hi; left; rw [s112_X_c H, s112_X_r H hj]; exact da _ hPr
    · subst hi; left; rw [s112_X_c H, s112_X_T hj]; exact da _ (s112_pool_sub_compl j)
    -- i = f
    · subst hi hj; right; rw [s112_X_s, s112_X_f H]; exact dS _ hPf
    · subst hi hj; right; rw [s112_X_c H, s112_X_f H]; exact da _ hPf
    · subst hi; left; rw [s112_X_f H, s112_X_r H hj]; exact dfr
    · subst hi; left; rw [s112_X_f H, s112_X_T hj]; exact dfp _ hj
    -- i = r
    · subst hj; right; rw [s112_X_s, s112_X_r H hi]; exact dS _ hPr
    · subst hj; right; rw [s112_X_c H, s112_X_r H hi]; exact da _ hPr
    · subst hj; right; rw [s112_X_f H, s112_X_r H hi]; exact dfr
    · exact absurd (Option.some_injective _ (hi.symm.trans hj)) hij
    · left; rw [s112_X_r H hi, s112_X_T hj]; exact drp _
    -- i ∈ T'
    · subst hj; right; rw [s112_X_s, s112_X_T hi]; exact dS _ (s112_pool_sub_compl i)
    · subst hj; right; rw [s112_X_c H, s112_X_T hi]; exact da _ (s112_pool_sub_compl i)
    · subst hj; right; rw [s112_X_f H, s112_X_T hi]; exact dfp _ hi
    · right; rw [s112_X_r H hj, s112_X_T hi]; exact drp _
    · left; rw [s112_X_T hi, s112_X_T hj]; exact dpp _ _ hij
  intro i j hij
  rcases key i j hij with h | h
  · exact h
  · exact h.symm

end Clusters

end Modal.Random
