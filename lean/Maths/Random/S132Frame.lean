import Maths.Random.S062A15831

/-!
# S132, part 1: the frames, the clusters and the partition

The setting of Theorem 132 (monograph Theorem A.22, appendix A1; repository statement 132).
Frames are relations `RF` on `Option (Fin m)` with the central point `none`; the points `s, c, t`
and the further points (all other `some r`), among them `f` of (R5). `S132Hyp RF P` is
(R1)–(R5) with the bits `P.tl = [t → t]`, `P.rt r = [r → t]`, `P.tr r = [t → r]` (the type of
`r`: Z = `(false, true)`, B = `(false, false)`, D = `(true, false)`, N = `(true, true)`).

**The construction**, given the configuration `x` and disjoint sets `S, C, T` (the book's
step 3, with fixed blocks of indices and whole pools as clusters):

* `O`: the points outside `S ∪ C ∪ T`; the blocks `W_j = [j w, (j+1) w)` of indices, `j ≤ m`;
* the pool of a further point `r ≠ f` (`s132pool`): the points `v ∈ W_r ∩ O` that send an arrow
  into `T` iff `r → t`, and, if `t ↛ r`, receive no arrow from `T` (`s132Ok`); the whole pool is
  the cluster `P_r` (the book: its first `⌈2L⌉` points for types B, D, N);
* `P_f` (`s132Pf`): the points of `O` that send no arrow into `T`, minus the pools (the book's
  `P_{f₁}`; here `f` is a fixed point of type Z and every other point of type Z has its pool);
* `A` (`s132A`): the points of `O` that send an arrow into `T`, minus the pools.

`s132Ev m w y M`: for every `y`-set `T`, every point `u`, every block `j ≤ m` and every pair of
bits `(a, b)` (with `u ∉ T` if `b = false`), `u` has more than `M` successors `v ∈ W_j \ T` with
`s132Ok x T a b v`. This replaces the book's conditioning on `G_ω` (as `s059E15831` does for
frame 15831): it is an event about `x` alone.

`s132_mapsOnto`: if `S, C, T` are disjoint and non-empty, `|T| = y`, `|S| + |C| ≤ M`, the
forbidden arrows `S → S`, `C → S`, `T → C` (and `T → T` if `t` has no loop) are absent, the
requirements (d1)–(d3) hold (and (d4), "every point of `T` sends an arrow into `T`", if `t` has
a loop), and `s132Ev` holds, then the clusters give a surjective p-morphism onto the frame
(Lemma 38, in the form `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

/-- The data: `s`, `c`, `t`, `f`, the loop bit of `t` and the type bits `[r → t]`, `[t → r]`. -/
structure S132D (m : ℕ) where
  s : Fin m
  c : Fin m
  t : Fin m
  f : Fin m
  tl : Bool
  rt : Fin m → Bool
  tr : Fin m → Bool

/-- **(R1)–(R5)** for the frame `RF` with central point `none`, with the bits. A further point
is a point other than `s`, `c`, `t`. -/
structure S132Hyp (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S132D m) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  sc : P.s ≠ P.c
  st : P.s ≠ P.t
  ct : P.c ≠ P.t
  fs : P.f ≠ P.s
  fc : P.f ≠ P.c
  ft : P.f ≠ P.t
  r1s : ¬ RF (some P.s) (some P.s)
  r1c : ¬ RF (some P.c) (some P.s)
  r1t : RF (some P.t) (some P.s)
  r1R : ∀ r, r ≠ P.s → r ≠ P.c → r ≠ P.t → RF (some r) (some P.s)
  r2c : RF (some P.c) (some P.c)
  r2s : RF (some P.s) (some P.c)
  r2t : ¬ RF (some P.t) (some P.c)
  r2R : ∀ r, r ≠ P.s → r ≠ P.c → r ≠ P.t → RF (some r) (some P.c)
  r3s : RF (some P.s) (some P.t)
  r3c : RF (some P.c) (some P.t)
  r4 : ∀ r r', r ≠ P.s → r ≠ P.c → r ≠ P.t → r' ≠ P.s → r' ≠ P.c → r' ≠ P.t →
    RF (some r) (some r')
  r4s : ∀ r, r ≠ P.s → r ≠ P.c → r ≠ P.t → RF (some P.s) (some r)
  r4c : ∀ r, r ≠ P.s → r ≠ P.c → r ≠ P.t → RF (some P.c) (some r)
  r5t : ¬ RF (some P.f) (some P.t)
  r5f : RF (some P.t) (some P.f)
  tl_iff : P.tl = true ↔ RF (some P.t) (some P.t)
  rt_iff : ∀ r, P.rt r = true ↔ RF (some r) (some P.t)
  tr_iff : ∀ r, P.tr r = true ↔ RF (some P.t) (some r)

variable (P : S132D m)

/-- The further points other than `f`. -/
def s132R' : Finset (Fin m) :=
  univ.filter fun r => r ≠ P.s ∧ r ≠ P.c ∧ r ≠ P.t ∧ r ≠ P.f

variable {n : ℕ}

/-- The block `[j w, (j+1) w)`. -/
def s132W (w j : ℕ) : Finset (Fin n) :=
  univ.filter fun u => j * w ≤ u.val ∧ u.val < (j + 1) * w

/-- The points outside `S ∪ C ∪ T`. -/
def s132O (S C T : Finset (Fin n)) : Finset (Fin n) := (S ∪ C ∪ T)ᶜ

/-- The condition of a pool: `v` sends an arrow into `T` iff `a`, and receives none from `T`
if `b = false`. -/
def s132Ok (x : Fin n × Fin n → Bool) (T : Finset (Fin n)) (a b : Bool) (v : Fin n) : Prop :=
  ((∀ w ∈ T, x (v, w) = false) ↔ a = false) ∧ (b = false → ∀ w ∈ T, x (w, v) = false)

instance (x : Fin n × Fin n → Bool) (T : Finset (Fin n)) (a b : Bool) :
    DecidablePred (s132Ok x T a b) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The points that send no arrow into `T`. -/
def s132NoT (x : Fin n × Fin n → Bool) (T : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ w ∈ T, x (v, w) = false

instance (x : Fin n × Fin n → Bool) (T : Finset (Fin n)) : DecidablePred (s132NoT x T) :=
  fun _ => inferInstanceAs (Decidable (∀ w ∈ T, _))

/-- The pool (and cluster) of a further point `r ≠ f`. -/
def s132pool (w : ℕ) (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) (r : Fin m) :
    Finset (Fin n) :=
  (s132W w r.val ∩ s132O S C T).filter (s132Ok x T (P.rt r) (P.tr r))

/-- The union of the pools. -/
def s132U (w : ℕ) (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s132R' P).biUnion (s132pool P w S C T x)

/-- `P_f`. -/
def s132Pf (w : ℕ) (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s132O S C T).filter (s132NoT x T) \ s132U P w S C T x

/-- `A`, the cluster of the central point. -/
def s132A (w : ℕ) (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s132O S C T).filter (fun v => ¬ s132NoT x T v) \ s132U P w S C T x

/-- The clusters of the non-central points. -/
def s132X (w : ℕ) (S C T : Finset (Fin n)) (x : Fin n × Fin n → Bool) (i : Fin m) :
    Finset (Fin n) :=
  if i = P.s then S else if i = P.c then C else if i = P.t then T else
    if i = P.f then s132Pf P w S C T x else s132pool P w S C T x i

/-- **The event of step 3.** -/
def s132Ev (m w y M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ T : Finset (Fin n), T.card = y → ∀ u : Fin n, ∀ j : Fin (m + 1), ∀ a b : Bool,
    (b = false → u ∉ T) →
    M < ((s132W w j.val \ T).filter fun v => s132Ok x T a b v ∧ x (u, v) = true).card

/-! ## Membership -/

section Mem

variable {P} {w : ℕ} {S C T : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s132_mem_R' {r : Fin m} :
    r ∈ s132R' P ↔ r ≠ P.s ∧ r ≠ P.c ∧ r ≠ P.t ∧ r ≠ P.f := by
  simp [s132R']

lemma s132_mem_W {j : ℕ} {u : Fin n} :
    u ∈ s132W w j ↔ j * w ≤ u.val ∧ u.val < (j + 1) * w := by
  simp [s132W]

lemma s132_W_disj {j j' : ℕ} (h : j ≠ j') : Disjoint (s132W (n := n) w j) (s132W w j') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [s132_mem_W] at hu hu'
  rcases Nat.lt_or_gt_of_ne h with hl | hl
  · have : (j + 1) * w ≤ j' * w := Nat.mul_le_mul_right _ hl
    omega
  · have : (j' + 1) * w ≤ j * w := Nat.mul_le_mul_right _ hl
    omega

lemma s132_mem_O {u : Fin n} : u ∈ s132O S C T ↔ u ∉ S ∧ u ∉ C ∧ u ∉ T := by
  simp [s132O]

lemma s132_mem_pool {r : Fin m} {u : Fin n} :
    u ∈ s132pool P w S C T x r ↔
      u ∈ s132W w r.val ∧ u ∈ s132O S C T ∧ s132Ok x T (P.rt r) (P.tr r) u := by
  simp [s132pool, and_assoc]

lemma s132_mem_U {u : Fin n} :
    u ∈ s132U P w S C T x ↔ ∃ r ∈ s132R' P, u ∈ s132pool P w S C T x r := by
  simp [s132U]

lemma s132_mem_Pf {u : Fin n} :
    u ∈ s132Pf P w S C T x ↔ u ∈ s132O S C T ∧ s132NoT x T u ∧ u ∉ s132U P w S C T x := by
  simp [s132Pf, and_assoc]

lemma s132_mem_A {u : Fin n} :
    u ∈ s132A P w S C T x ↔ u ∈ s132O S C T ∧ ¬ s132NoT x T u ∧ u ∉ s132U P w S C T x := by
  simp [s132A, and_assoc]

/-- A point of block `j` that is not the block of a further point `r ≠ f` is in no pool. -/
lemma s132_not_U {j : ℕ} {u : Fin n} (hu : u ∈ s132W w j) (hj : ∀ r ∈ s132R' P, r.val ≠ j) :
    u ∉ s132U P w S C T x := by
  intro hU
  obtain ⟨r, hr, hp⟩ := s132_mem_U.1 hU
  exact Finset.disjoint_left.1 (s132_W_disj (hj r hr)) (s132_mem_pool.1 hp).1 hu

end Mem

/-! ## The clusters -/

section Clusters

variable {P} {w : ℕ} {S C T : Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s132_cases (i : Fin m) : i = P.s ∨ i = P.c ∨ i = P.t ∨ i = P.f ∨ i ∈ s132R' P := by
  by_cases h1 : i = P.s; · exact Or.inl h1
  by_cases h2 : i = P.c; · exact Or.inr (Or.inl h2)
  by_cases h3 : i = P.t; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : i = P.f; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (s132_mem_R'.2 ⟨h1, h2, h3, h4⟩))))

variable {RF : Option (Fin m) → Option (Fin m) → Prop}

lemma s132_X_s : s132X P w S C T x P.s = S := by simp [s132X]

lemma s132_X_c (H : S132Hyp RF P) : s132X P w S C T x P.c = C := by
  simp [s132X, H.sc.symm]

lemma s132_X_t (H : S132Hyp RF P) : s132X P w S C T x P.t = T := by
  simp [s132X, H.st.symm, H.ct.symm]

lemma s132_X_f (H : S132Hyp RF P) : s132X P w S C T x P.f = s132Pf P w S C T x := by
  simp [s132X, H.fs, H.fc, H.ft]

lemma s132_X_R {i : Fin m} (hi : i ∈ s132R' P) :
    s132X P w S C T x i = s132pool P w S C T x i := by
  obtain ⟨h1, h2, h3, h4⟩ := s132_mem_R'.1 hi
  simp [s132X, h1, h2, h3, h4]

/-- The clusters are pairwise disjoint. -/
lemma s132_X_disj (H : S132Hyp RF P) (hSC : Disjoint S C) (hST : Disjoint S T)
    (hCT : Disjoint C T) :
    ∀ i j, i ≠ j → Disjoint (s132X P w S C T x i) (s132X P w S C T x j) := by
  have hPf : s132Pf P w S C T x ⊆ s132O S C T := fun u hu => (s132_mem_Pf.1 hu).1
  have hpo : ∀ r, s132pool P w S C T x r ⊆ s132O S C T := fun r u hu =>
    (s132_mem_pool.1 hu).2.1
  have dS : ∀ B : Finset (Fin n), B ⊆ s132O S C T → Disjoint S B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).1 hu
  have dC : ∀ B : Finset (Fin n), B ⊆ s132O S C T → Disjoint C B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).2.1 hu
  have dT : ∀ B : Finset (Fin n), B ⊆ s132O S C T → Disjoint T B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).2.2 hu
  have dfp : ∀ r ∈ s132R' P, Disjoint (s132Pf P w S C T x) (s132pool P w S C T x r) :=
    fun r hr => Finset.disjoint_left.2 fun _ hu hp =>
      (s132_mem_Pf.1 hu).2.2 (s132_mem_U.2 ⟨r, hr, hp⟩)
  have dpp : ∀ r r', r ≠ r' →
      Disjoint (s132pool P w S C T x r) (s132pool P w S C T x r') := fun r r' h =>
    (s132_W_disj (fun e => h (Fin.ext e))).mono (fun u hu => (s132_mem_pool.1 hu).1)
      (fun u hu => (s132_mem_pool.1 hu).1)
  have key : ∀ i j, i ≠ j → Disjoint (s132X P w S C T x i) (s132X P w S C T x j) ∨
      Disjoint (s132X P w S C T x j) (s132X P w S C T x i) := by
    intro i j hij
    rcases s132_cases (P := P) i with hi | hi | hi | hi | hi <;>
    rcases s132_cases (P := P) j with hj | hj | hj | hj | hj
    all_goals try (exact absurd (hi.trans hj.symm) hij)
    -- i = s
    · subst hi hj; left; rw [s132_X_s, s132_X_c H]; exact hSC
    · subst hi hj; left; rw [s132_X_s, s132_X_t H]; exact hST
    · subst hi hj; left; rw [s132_X_s, s132_X_f H]; exact dS _ hPf
    · subst hi; left; rw [s132_X_s, s132_X_R hj]; exact dS _ (hpo j)
    -- i = c
    · subst hi hj; right; rw [s132_X_s, s132_X_c H]; exact hSC
    · subst hi hj; left; rw [s132_X_c H, s132_X_t H]; exact hCT
    · subst hi hj; left; rw [s132_X_c H, s132_X_f H]; exact dC _ hPf
    · subst hi; left; rw [s132_X_c H, s132_X_R hj]; exact dC _ (hpo j)
    -- i = t
    · subst hi hj; right; rw [s132_X_s, s132_X_t H]; exact hST
    · subst hi hj; right; rw [s132_X_c H, s132_X_t H]; exact hCT
    · subst hi hj; left; rw [s132_X_t H, s132_X_f H]; exact dT _ hPf
    · subst hi; left; rw [s132_X_t H, s132_X_R hj]; exact dT _ (hpo j)
    -- i = f
    · subst hi hj; right; rw [s132_X_s, s132_X_f H]; exact dS _ hPf
    · subst hi hj; right; rw [s132_X_c H, s132_X_f H]; exact dC _ hPf
    · subst hi hj; right; rw [s132_X_t H, s132_X_f H]; exact dT _ hPf
    · subst hi; left; rw [s132_X_f H, s132_X_R hj]; exact dfp _ hj
    -- i ∈ R'
    · subst hj; right; rw [s132_X_s, s132_X_R hi]; exact dS _ (hpo i)
    · subst hj; right; rw [s132_X_c H, s132_X_R hi]; exact dC _ (hpo i)
    · subst hj; right; rw [s132_X_t H, s132_X_R hi]; exact dT _ (hpo i)
    · subst hj; right; rw [s132_X_f H, s132_X_R hi]; exact dfp _ hi
    · left; rw [s132_X_R hi, s132_X_R hj]; exact dpp _ _ hij
  intro i j hij
  rcases key i j hij with h | h
  · exact h
  · exact h.symm

end Clusters

/-! ## The event gives successors -/

/-- From the event: a successor `v ∈ W_j ∩ O` with `s132Ok x T a b v`. -/
lemma s132_ev_get {m w y M : ℕ} {x : Fin n × Fin n → Bool} {S C T : Finset (Fin n)}
    (hE : s132Ev m w y M x) (hTy : T.card = y) (hM : S.card + C.card ≤ M) (u : Fin n)
    (j : Fin (m + 1)) (a b : Bool) (hb : b = false → u ∉ T) :
    ∃ v ∈ s132W w j.val, v ∈ s132O S C T ∧ s132Ok x T a b v ∧ x (u, v) = true := by
  have h := hE T hTy u j a b hb
  by_contra hno
  push Not at hno
  have hsub : ((s132W w j.val \ T).filter fun v => s132Ok x T a b v ∧ x (u, v) = true) ⊆
      S ∪ C := by
    intro v hv
    simp only [mem_filter, mem_sdiff] at hv
    by_contra hvSC
    simp only [mem_union, not_or] at hvSC
    exact hno v hv.1.1 (s132_mem_O.2 ⟨hvSC.1, hvSC.2, hv.1.2⟩) hv.2.1 hv.2.2
  have := (card_le_card hsub).trans (card_union_le S C)
  omega

/-! ## The partition -/

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {P}

/-- **A good configuration gives a partition** (Lemma 38). -/
theorem s132_mapsOnto (H : S132Hyp RF P) {w y M : ℕ} {x : Fin n × Fin n → Bool}
    {S C T : Finset (Fin n)} (hSC : Disjoint S C) (hST : Disjoint S T) (hCT : Disjoint C T)
    (hS : S.Nonempty) (hC : C.Nonempty) (hT : T.Nonempty) (hTy : T.card = y)
    (hM : S.card + C.card ≤ M)
    (hSS : ∀ u ∈ S, ∀ v ∈ S, x (u, v) = false) (hCS : ∀ u ∈ C, ∀ v ∈ S, x (u, v) = false)
    (hTC : ∀ u ∈ T, ∀ v ∈ C, x (u, v) = false)
    (hTT : P.tl = false → ∀ u ∈ T, ∀ v ∈ T, x (u, v) = false)
    (hd1 : ∀ u, u ∉ S ∪ C → s055Sees x u S) (hd2 : ∀ u, u ∉ T → s055Sees x u C)
    (hd3 : ∀ u ∈ S ∪ C, s055Sees x u T) (hd4 : P.tl = true → ∀ u ∈ T, s055Sees x u T)
    (hE : s132Ev m w y M x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  have get := fun u j a b hb => s132_ev_get (S := S) (C := C) hE hTy hM u j a b hb
  set X := s132X P w S C T x with hXdef
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := s132_X_disj (w := w) (x := x) H hSC hST hCT
  set Q : Option (Fin m) → Finset (Fin n) := fun o => Option.elim o (s132A P w S C T x) X
    with hQdef
  have hXs : X P.s = S := s132_X_s
  have hXc : X P.c = C := s132_X_c H
  have hXt : X P.t = T := s132_X_t H
  have hXf : X P.f = s132Pf P w S C T x := s132_X_f H
  have hXR : ∀ i ∈ s132R' P, X i = s132pool P w S C T x i := fun i hi => s132_X_R hi
  have hAiff : ∀ v, v ∈ s132A P w S C T x ↔ ∀ i, v ∉ X i := by
    intro v
    rw [s132_mem_A]
    constructor
    · rintro ⟨h1, h2, h3⟩ i hi
      obtain ⟨o1, o2, o3⟩ := s132_mem_O.1 h1
      rcases s132_cases (P := P) i with e | e | e | e | e
      · rw [e, hXs] at hi; exact o1 hi
      · rw [e, hXc] at hi; exact o2 hi
      · rw [e, hXt] at hi; exact o3 hi
      · rw [e, hXf] at hi; exact h2 (s132_mem_Pf.1 hi).2.1
      · rw [hXR i e] at hi; exact h3 (s132_mem_U.2 ⟨i, e, hi⟩)
    · intro h
      have n1 : v ∉ S := fun hv => h P.s (by rw [hXs]; exact hv)
      have n2 : v ∉ C := fun hv => h P.c (by rw [hXc]; exact hv)
      have n3 : v ∉ T := fun hv => h P.t (by rw [hXt]; exact hv)
      have hO : v ∈ s132O S C T := s132_mem_O.2 ⟨n1, n2, n3⟩
      have n4 : v ∉ s132U P w S C T x := fun hv => by
        obtain ⟨r, hr, hv⟩ := s132_mem_U.1 hv
        exact h r (by rw [hXR r hr]; exact hv)
      refine ⟨hO, fun hz => h P.f ?_, n4⟩
      rw [hXf]; exact s132_mem_Pf.2 ⟨hO, hz, n4⟩
  have hf' : ∀ v o, s059toF X v = o ↔ v ∈ Q o := by
    intro v o
    rcases o with _ | i
    · rw [s059toF_eq_none hX]; exact (hAiff v).symm
    · exact s059toF_eq_some hX v i
  -- the cluster of a point is unique
  have hQX : ∀ o i u, u ∈ Q o → u ∈ X i → o = some i := by
    intro o i u hu hi
    rcases o with _ | i'
    · exact absurd hi ((hAiff u).1 hu i)
    · by_contra hne
      have hne' : i' ≠ i := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX i' i hne') hu hi
  -- indices
  have hm : ∀ r : Fin m, r.val < m + 1 := fun r => by have := r.isLt; omega
  have hRf : ∀ r ∈ s132R' P, r.val ≠ P.f.val := fun r hr e =>
    (s132_mem_R'.1 hr).2.2.2 (Fin.ext e)
  have hRm : ∀ r ∈ s132R' P, r.val ≠ m := fun r _ e => by have := r.isLt; omega
  -- the three kinds of successors
  have gPf : ∀ u, ∃ v ∈ s132Pf P w S C T x, x (u, v) = true := by
    intro u
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨P.f.val, hm P.f⟩ false true (by simp)
    refine ⟨v, s132_mem_Pf.2 ⟨hO, ?_, s132_not_U hW hRf⟩, hx⟩
    exact hok.1.2 rfl
  have gA : ∀ u, ∃ v ∈ s132A P w S C T x, x (u, v) = true := by
    intro u
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨m, by omega⟩ true true (by simp)
    refine ⟨v, s132_mem_A.2 ⟨hO, ?_, s132_not_U hW hRm⟩, hx⟩
    intro h; exact absurd (hok.1.1 h) (by simp)
  have gR : ∀ r ∈ s132R' P, ∀ u, (P.tr r = false → u ∉ T) →
      ∃ v ∈ s132pool P w S C T x r, x (u, v) = true := by
    intro r _ u hu
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨r.val, hm r⟩ (P.rt r) (P.tr r) hu
    exact ⟨v, s132_mem_pool.2 ⟨hW, hO, hok⟩, hx⟩
  -- the further points
  have fur : ∀ r ∈ s132R' P, r ≠ P.s ∧ r ≠ P.c ∧ r ≠ P.t := fun r hr => by
    obtain ⟨h1, h2, h3, -⟩ := s132_mem_R'.1 hr; exact ⟨h1, h2, h3⟩
  have fs := H.fs
  have fc := H.fc
  have ft := H.ft
  refine s059_mapsOnto RF x (s059toF X) Q hf' ?_ ?_ ?_
  · -- non-empty
    intro o
    obtain ⟨s0, hs0⟩ := hS
    rcases o with _ | i
    · obtain ⟨v, hv, -⟩ := gA s0; exact ⟨v, hv⟩
    · change (X i).Nonempty
      rcases s132_cases (P := P) i with e | e | e | e | e
      · rw [e, hXs]; exact ⟨s0, hs0⟩
      · rw [e, hXc]; exact hC
      · rw [e, hXt]; exact hT
      · rw [e, hXf]; obtain ⟨v, hv, -⟩ := gPf s0; exact ⟨v, hv⟩
      · rw [hXR i e]
        obtain ⟨v, hv, -⟩ := gR i e s0 (fun _ h => Finset.disjoint_left.1 hST hs0 h)
        exact ⟨v, hv⟩
  · -- no arrows for the absent arrows
    intro o o' hno u hu v hv
    rcases o' with _ | j
    · exact absurd (H.cen_in o) hno
    rcases o with _ | i
    · exact absurd (H.cen_out _) hno
    change u ∈ X i at hu
    change v ∈ X j at hv
    rcases s132_cases (P := P) j with ej | ej | ej | ej | ej
    · -- into `S`
      subst ej
      rw [hXs] at hv
      rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; rw [hXs] at hu; exact hSS u hu v hv
      · subst ei; rw [hXc] at hu; exact hCS u hu v hv
      · subst ei; exact absurd H.r1t hno
      · subst ei; exact absurd (H.r1R _ fs fc ft) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.r1R i h1 h2 h3) hno
    · -- into `C`
      subst ej
      rw [hXc] at hv
      rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd H.r2s hno
      · subst ei; exact absurd H.r2c hno
      · subst ei; rw [hXt] at hu; exact hTC u hu v hv
      · subst ei; exact absurd (H.r2R _ fs fc ft) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.r2R i h1 h2 h3) hno
    · -- into `T`
      subst ej
      rw [hXt] at hv
      rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd H.r3s hno
      · subst ei; exact absurd H.r3c hno
      · subst ei
        rw [hXt] at hu
        have : P.tl = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno (H.tl_iff.1 h)
        exact hTT this u hu v hv
      · subst ei; rw [hXf] at hu; exact (s132_mem_Pf.1 hu).2.1 v hv
      · rw [hXR i ei] at hu
        have hrt : P.rt i = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.rt_iff i).1 h)
        exact ((s132_mem_pool.1 hu).2.2.1.2 hrt) v hv
    · -- into `P_f`: impossible
      subst ej
      exfalso
      rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact hno (H.r4s _ fs fc ft)
      · subst ei; exact hno (H.r4c _ fs fc ft)
      · subst ei; exact hno H.r5f
      · subst ei; exact hno (H.r4 _ _ fs fc ft fs fc ft)
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact hno (H.r4 _ _ h1 h2 h3 fs fc ft)
    · -- into a pool
      rw [hXR j ej] at hv
      obtain ⟨hj1, hj2, hj3⟩ := fur j ej
      rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd (H.r4s _ hj1 hj2 hj3) hno
      · subst ei; exact absurd (H.r4c _ hj1 hj2 hj3) hno
      · subst ei
        rw [hXt] at hu
        have htr : P.tr j = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.tr_iff j).1 h)
        exact ((s132_mem_pool.1 hv).2.2.2 htr) u hu
      · subst ei; exact absurd (H.r4 _ _ fs fc ft hj1 hj2 hj3) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.r4 _ _ h1 h2 h3 hj1 hj2 hj3) hno
  · -- the arrows that must be present
    intro o o' hyes u hu
    rcases o' with _ | j
    · obtain ⟨v, hv, hx⟩ := gA u; exact ⟨v, hv, hx⟩
    · change ∃ v ∈ X j, x (u, v) = true
      rcases s132_cases (P := P) j with ej | ej | ej | ej | ej
      · -- into `S`
        subst ej
        rw [hXs]
        have huS : u ∉ S := fun h => by
          have := hQX o _ u hu (by rw [hXs]; exact h); subst this; exact H.r1s hyes
        have huC : u ∉ C := fun h => by
          have := hQX o _ u hu (by rw [hXc]; exact h); subst this; exact H.r1c hyes
        exact hd1 u (by simp [huS, huC])
      · -- into `C`
        subst ej
        rw [hXc]
        have huT : u ∉ T := fun h => by
          have := hQX o _ u hu (by rw [hXt]; exact h); subst this; exact H.r2t hyes
        exact hd2 u huT
      · -- into `T`
        subst ej
        rw [hXt]
        rcases o with _ | i
        · have := ((s132_mem_A.1 hu).2.1)
          simp only [s132NoT, not_forall, Bool.not_eq_false, exists_prop] at this
          exact this
        change u ∈ X i at hu
        rcases s132_cases (P := P) i with ei | ei | ei | ei | ei
        · subst ei; rw [hXs] at hu; exact hd3 u (mem_union_left _ hu)
        · subst ei; rw [hXc] at hu; exact hd3 u (mem_union_right _ hu)
        · subst ei; rw [hXt] at hu; exact hd4 (H.tl_iff.2 hyes) u hu
        · subst ei; exact absurd hyes H.r5t
        · rw [hXR i ei] at hu
          have hrt : P.rt i = true := (H.rt_iff i).2 hyes
          have h := (s132_mem_pool.1 hu).2.2.1.1
          rw [hrt] at h
          by_contra hno
          have : ∀ w ∈ T, x (u, w) = false := by
            intro w hw
            by_contra h'
            simp only [Bool.not_eq_false] at h'
            exact hno ⟨w, hw, h'⟩
          exact absurd (h this) (by simp)
      · -- into `P_f`
        subst ej
        rw [hXf]
        exact gPf u
      · -- into a pool
        rw [hXR j ej]
        refine gR j ej u fun htr huT => ?_
        have := hQX o _ u hu (by rw [hXt]; exact huT); subst this
        have := (H.tr_iff j).2 hyes
        rw [htr] at this; exact Bool.false_ne_true this

end Modal.Random
