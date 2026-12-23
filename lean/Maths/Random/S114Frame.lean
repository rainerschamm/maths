import Maths.Random.S112Lim
import Maths.Statements.S113

/-!
# S114, part 1: the frames, the construction and the failure event

The setting of Theorem 114 (book: Theorem A.3, appendix A1; repository statement 114). Frames are
relations `RF` on `Option (Fin m)` with the central point `none`; the points `s, c` and the
further points `T` (all other `some t`), among them `a`, `b` (the absent arrow `a ↛ b`) and `f`
(the point of (P4)). `S114Hyp RF P` is (P1)–(P4) with the bits `P.tc t = [t → c]`,
`P.fc t = [c → t]`.

**The construction** reuses that of Theorem 112 (`Maths/Random/S112Frame.lean`) with the data
`P.toP` (no point `r`): the blocks `W_t` and the pools `Π_t` of the further points `t ≠ f`
(`s114pool`, which is `s112pool`). Then, as in the book:

* `Q = Π_a`, `D = Π_b`, `M = Qᶜ` if `c → b` and `M = (Q ∪ C)ᶜ` otherwise (`s114M`);
* `P_b` (`s114Pb`): a set `R ⊆ D` of `ρ` points that every point of `M` sends an arrow into and
  exactly `τ` points of `Q` send none (`s114Good`), chosen by `Classical.choose` (any fixed rule
  that reads only the arrows from `M ∪ Q` into `D` would do); `P_a` (`s114Pa`) the points of `Q`
  that send no arrow into `P_b`;
* the clusters `Y t` of the further points `t ≠ f` (`s114Y`): `P_a`, `P_b`, or the whole pool;
  `P_f = z` minus them, `A` the rest outside `S ∪ C ∪ z` (the book: `P_{f₁}` and `A`).

**The failure event** (`s114Fail`): the failure event of Theorem 112 for `P.toP` (which asks,
harmlessly, that every point sees the whole pools of `a` and `b` as well), or the pools of `a`
and `b` are large (`≥ n^{151/200}`) and no set `R` as above exists (Lemma 113), or `|P_a| ≥ 2L`
and some point that must see `P_a` does not.
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

/-- The data: `s`, `c`, `f`, `a`, `b` and the bits `[t → c]`, `[c → t]`. -/
structure S114D (m : ℕ) where
  s : Fin m
  c : Fin m
  f : Fin m
  a : Fin m
  b : Fin m
  tc : Fin m → Bool
  fc : Fin m → Bool

/-- The data of Theorem 112's construction (no point `r`). -/
def S114D.toP (P : S114D m) : S112D m := ⟨P.s, P.c, P.f, none, P.tc, P.fc⟩

/-- **(P1)–(P4)** for the frame `RF` with central point `none`, with the type bits. -/
structure S114Hyp (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S114D m) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  sc : P.s ≠ P.c
  fs : P.f ≠ P.s
  fcne : P.f ≠ P.c
  as : P.a ≠ P.s
  ac : P.a ≠ P.c
  af : P.a ≠ P.f
  bs : P.b ≠ P.s
  bc : P.b ≠ P.c
  bf : P.b ≠ P.f
  ab : P.a ≠ P.b
  t1s : ¬ RF (some P.s) (some P.s)
  t1c : ¬ RF (some P.c) (some P.s)
  t1T : ∀ t, t ≠ P.s → t ≠ P.c → RF (some t) (some P.s)
  t2c : RF (some P.c) (some P.c)
  t2s : RF (some P.s) (some P.c)
  t2T : ∀ t, t ≠ P.s → t ≠ P.c → RF (some P.s) (some t)
  t3 : ∀ t u, t ≠ P.s → t ≠ P.c → u ≠ P.s → u ≠ P.c →
    (RF (some t) (some u) ↔ ¬ (t = P.a ∧ u = P.b))
  t5t : ¬ RF (some P.f) (some P.c)
  t5f : RF (some P.c) (some P.f)
  tc_iff : ∀ t, P.tc t = true ↔ RF (some t) (some P.c)
  fc_iff : ∀ t, P.fc t = true ↔ RF (some P.c) (some t)

variable (P : S114D m) {n : ℕ}

/-- The pool of `t` (Theorem 112's). -/
def s114pool (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) (t : Fin m) :
    Finset (Fin n) :=
  s112pool P.toP w S C (s055Qa S C x) x t

/-- `M`: the points that must send an arrow into `P_b` (given `Q`). -/
def s114M (C Q : Finset (Fin n)) : Finset (Fin n) :=
  if P.fc P.b then Qᶜ else (Q ∪ C)ᶜ

/-- A good set for Lemma 113 (the condition of `s113Event`). -/
def s114Good (M Q D : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool)
    (R : Finset (Fin n)) : Prop :=
  R ⊆ D ∧ R.card = ρ ∧ (∀ u ∈ M, ∃ v ∈ R, x (u, v) = true) ∧
    (Q.filter fun u => ∀ v ∈ R, x (u, v) = false).card = τ

open Classical in
/-- A choice of a set with a property (empty if there is none). -/
noncomputable def s114sel (A : Finset (Fin n) → Prop) : Finset (Fin n) :=
  if h : ∃ R, A R then Classical.choose h else ∅

/-- `P_b`. -/
noncomputable def s114Pb (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  s114sel (s114Good (s114M P C (s114pool P w S C x P.a)) (s114pool P w S C x P.a)
    (s114pool P w S C x P.b) ρ τ x)

/-- `P_a`: the points of `Q` without an arrow into `P_b`. -/
noncomputable def s114Pa (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  (s114pool P w S C x P.a).filter fun u => ∀ v ∈ s114Pb P w S C ρ τ x, x (u, v) = false

/-- The cluster of a further point `t ≠ f`. -/
noncomputable def s114Y (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool)
    (t : Fin m) : Finset (Fin n) :=
  if t = P.a then s114Pa P w S C ρ τ x else if t = P.b then s114Pb P w S C ρ τ x
    else s114pool P w S C x t

/-- The union of the clusters `Y t`. -/
noncomputable def s114U (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  (s112T' P.toP).biUnion (s114Y P w S C ρ τ x)

/-- `P_f`. -/
noncomputable def s114Pf (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  s055Qa S C x \ s114U P w S C ρ τ x

/-- `A`, the cluster of the central point. -/
noncomputable def s114A (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  ((S ∪ C)ᶜ \ s055Qa S C x) \ s114U P w S C ρ τ x

/-- The clusters of the non-central points. -/
noncomputable def s114X (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool)
    (i : Fin m) : Finset (Fin n) :=
  if i = P.s then S else if i = P.c then C else if i = P.f then s114Pf P w S C ρ τ x
    else s114Y P w S C ρ τ x i

/-! ## The failure event -/

/-- The pools of `a` and `b`. -/
def s114g2 (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) × Finset (Fin n) :=
  (s114pool P w S C x P.a, s114pool P w S C x P.b)

/-- The pools are large and in their blocks. -/
def s114G2 (w : ℕ) (S C : Finset (Fin n)) (v : Finset (Fin n) × Finset (Fin n)) : Prop :=
  (n : ℝ) ^ (151 / 200 : ℝ) ≤ v.1.card ∧ (n : ℝ) ^ (151 / 200 : ℝ) ≤ v.2.card ∧
    v.1 ⊆ s112R w S C P.a ∧ v.2 ⊆ s112R w S C P.b

/-- Lemma 113 fails. -/
def s114F2 (C : Finset (Fin n)) (ρ τ : ℕ) (v : Finset (Fin n) × Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ∃ R, s114Good (s114M P C v.1) v.1 v.2 ρ τ x R

/-- `P_a` is large and in its block. -/
def s114G3 (w : ℕ) (S C : Finset (Fin n)) (v : Finset (Fin n)) : Prop :=
  2 * s059L n ≤ v.card ∧ v ⊆ s112R w S C P.a

/-- Some point that must see `P_a` does not. -/
def s114F3 (C : Finset (Fin n)) (v : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ u ∈ (if P.fc P.a then univ else Cᶜ), ¬ s055Sees x u v

/-- **The failure event**, given `S` and its class `C`. -/
def s114Fail (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  s112Fail P.toP w S C x ∨
    (s114G2 P w S C (s114g2 P w S C x) ∧ s114F2 P C ρ τ (s114g2 P w S C x) x) ∨
    (s114G3 P w S C (s114Pa P w S C ρ τ x) ∧ s114F3 P C (s114Pa P w S C ρ τ x) x)

/-! ## Basic facts -/

section Basic

variable {P} {w : ℕ} {S C : Finset (Fin n)} {ρ τ : ℕ} {x y : Fin n × Fin n → Bool}

lemma s114_toP_s : P.toP.s = P.s := rfl
lemma s114_toP_c : P.toP.c = P.c := rfl
lemma s114_toP_f : P.toP.f = P.f := rfl
lemma s114_toP_r : P.toP.r = none := rfl
lemma s114_toP_fc : P.toP.fc = P.fc := rfl
lemma s114_toP_tc : P.toP.tc = P.tc := rfl

lemma s114_mem_T' {t : Fin m} : t ∈ s112T' P.toP ↔ t ≠ P.s ∧ t ≠ P.c ∧ t ≠ P.f := by
  rw [s112_mem_T']
  simp [s114_toP_s, s114_toP_c, s114_toP_f, s114_toP_r]

lemma s114_sel_spec {A : Finset (Fin n) → Prop} (h : ∃ R, A R) : A (s114sel A) := by
  classical
  unfold s114sel
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

lemma s114_sel_congr {A B : Finset (Fin n) → Prop} (h : ∀ R, A R ↔ B R) :
    s114sel A = s114sel B := by
  have : A = B := funext fun R => propext (h R)
  rw [this]

lemma s114_pool_sub_R (t : Fin m) : s114pool P w S C x t ⊆ s112R w S C t := fun _ hu =>
  s112_base_sub t (s112_pool_sub_base t hu)

lemma s114_R_sub_W (t : Fin m) : s112R (n := n) w S C t ⊆ s112W w t := fun _ hu =>
  (mem_sdiff.1 hu).1

lemma s114_R_disj {t t' : Fin m} (h : t ≠ t') :
    Disjoint (s112R (n := n) w S C t) (s112R w S C t') :=
  (s112_W_disj h).mono (s114_R_sub_W t) (s114_R_sub_W t')

lemma s114_R_notC {t : Fin m} {u : Fin n} (hu : u ∈ s112R w S C t) : u ∉ C := fun h =>
  mem_compl.1 (s112_R_sub t hu) (mem_union_right _ h)

lemma s114_R_notS {t : Fin m} {u : Fin n} (hu : u ∈ s112R w S C t) : u ∉ S := fun h =>
  mem_compl.1 (s112_R_sub t hu) (mem_union_left _ h)

/-- Good sets lie in `D`. -/
lemma s114_Pb_sub : s114Pb P w S C ρ τ x ⊆ s114pool P w S C x P.b := by
  classical
  unfold s114Pb s114sel
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact empty_subset _

lemma s114_Pa_sub : s114Pa P w S C ρ τ x ⊆ s114pool P w S C x P.a := filter_subset _ _

lemma s114_Y_sub (t : Fin m) : s114Y P w S C ρ τ x t ⊆ s114pool P w S C x t := by
  unfold s114Y
  split_ifs with h1 h2
  · subst h1; exact s114_Pa_sub
  · subst h2; exact s114_Pb_sub
  · exact Subset.rfl

lemma s114_Y_sub_R (t : Fin m) : s114Y P w S C ρ τ x t ⊆ s112R w S C t :=
  (s114_Y_sub t).trans (s114_pool_sub_R t)

/-! ## Dependencies -/

/-- The coordinates read by the pools: the arrows into `C`, and from `C` into the blocks of
the points `t` with `c ↛ t`. -/
def s114K2 (P : S114D m) (w : ℕ) (S C : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | i.2 ∈ C ∨ (i.1 ∈ C ∧ ∃ t, P.fc t = false ∧ i.2 ∈ s112R w S C t)}

/-- With them, the arrows into the block of `b`. -/
def s114K3 (P : S114D m) (w : ℕ) (S C : Finset (Fin n)) : Set (Fin n × Fin n) :=
  s114K2 P w S C ∪ {i | i.2 ∈ s112R w S C P.b}

lemma s114_dep_z (h : ∀ i ∈ s114K2 P w S C, x i = y i) : s055Qa S C x = s055Qa S C y :=
  s055_dep_Qa S C fun i hi => h i (Or.inl hi)

lemma s114_dep_pool (h : ∀ i ∈ s114K2 P w S C, x i = y i) (t : Fin m) :
    s114pool P w S C x t = s114pool P w S C y t := by
  unfold s114pool
  rw [s114_dep_z h]
  unfold s112pool
  split_ifs with hf
  · rfl
  · refine filter_congr fun u hu => ?_
    simp only [s112NF]
    exact forall₂_congr fun v hv => by
      rw [h (v, u) (Or.inr ⟨hv, t, by simpa [s114_toP_fc] using hf,
        s112_base_sub t hu⟩)]

lemma s114_dep_g2 (h : ∀ i ∈ s114K2 P w S C, x i = y i) :
    s114g2 P w S C x = s114g2 P w S C y := by
  unfold s114g2; rw [s114_dep_pool h, s114_dep_pool h]

/-- A good set reads only the arrows from `M ∪ Q` into `D`. -/
lemma s114_good_congr {M Q D R : Finset (Fin n)}
    (h : ∀ u v, (u ∈ M ∨ u ∈ Q) → v ∈ D → x (u, v) = y (u, v)) :
    s114Good M Q D ρ τ x R ↔ s114Good M Q D ρ τ y R := by
  unfold s114Good
  refine and_congr_right fun hR => and_congr_right fun _ => and_congr ?_ ?_
  · exact forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => by
      rw [h u v (Or.inl hu) (hR hv)]
  · rw [filter_congr (s := Q) (q := fun u => ∀ v ∈ R, y (u, v) = false)
      fun u hu => forall₂_congr fun v hv => by rw [h u v (Or.inr hu) (hR hv)]]

lemma s114_dep_Pb (h : ∀ i ∈ s114K3 P w S C, x i = y i) :
    s114Pb P w S C ρ τ x = s114Pb P w S C ρ τ y := by
  have h2 : ∀ i ∈ s114K2 P w S C, x i = y i := fun i hi => h i (Or.inl hi)
  unfold s114Pb
  rw [s114_dep_pool h2 P.a, s114_dep_pool h2 P.b]
  refine s114_sel_congr fun R => s114_good_congr fun u v _ hv => ?_
  exact h (u, v) (Or.inr (s114_pool_sub_R P.b hv))

lemma s114_dep_Pa (h : ∀ i ∈ s114K3 P w S C, x i = y i) :
    s114Pa P w S C ρ τ x = s114Pa P w S C ρ τ y := by
  have h2 : ∀ i ∈ s114K2 P w S C, x i = y i := fun i hi => h i (Or.inl hi)
  unfold s114Pa
  rw [s114_dep_Pb h, s114_dep_pool h2 P.a]
  refine filter_congr fun u _ => forall₂_congr fun v hv => ?_
  rw [h (u, v) (Or.inr (s114_pool_sub_R P.b (s114_Pb_sub hv)))]

lemma s114_K3_notS {i : Fin n × Fin n} (hSC : Disjoint C S) (hi : i ∈ s114K3 P w S C) :
    i.2 ∉ S := by
  rcases hi with (h | ⟨-, t, -, h⟩) | h
  · exact Finset.disjoint_left.1 hSC h
  · exact s114_R_notS h
  · exact s114_R_notS h

/-- The failure event does not read the arrows into `S`. -/
lemma s114_dep_Fail (w : ℕ) (S C : Finset (Fin n)) (ρ τ : ℕ) (hCS : Disjoint C S) :
    DependsOn (s114Fail P w S C ρ τ) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have h3 : ∀ i ∈ s114K3 P w S C, x i = y i := fun i hi => h i (s114_K3_notS hCS hi)
  have h2 : ∀ i ∈ s114K2 P w S C, x i = y i := fun i hi => h3 i (Or.inl hi)
  unfold s114Fail
  rw [s114_dep_g2 h2, s114_dep_Pa h3]
  refine or_congr (s112_dep_Fail w S C hCS x y h) (or_congr ?_ ?_)
  · refine and_congr_right fun hG => not_congr (exists_congr fun R => s114_good_congr ?_)
    intro u v _ hv
    exact h (u, v) (s114_R_notS (hG.2.2.2 hv))
  · refine and_congr_right fun hG => ?_
    exact s059_dep_exNoSee _ _ x y fun i hi => h i (s114_R_notS (hG.2 hi.2))

end Basic

end Modal.Random
