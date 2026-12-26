import Maths.Statements.S165Base
import Maths.Statements.S112
import Maths.Statements.S114
import Maths.Statements.S118
import Maths.Statements.S130
import Maths.Statements.S132

/-!
# S165 (Corollary 165 = Corollary 7.48), the rows "(own)": Theorems 112, 114, 118, 130, 132

**Statement (these rows).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies the hypotheses of
Theorem 112 ((T1)–(T5)), 114 ((P1)–(P4)), 118 ((M1)–(M3)), 130 ((S1)–(S4), in the Lean form
without a point `r`) or 132 ((R1)–(R5)), then `ℱ^{+r}` (`s081Plus RF r`, `ℱ` with `r` further
complete points) is present.

**Proof (the book's route "(own)").** `ℱ^{+r}`, written on `Option (Fin (m + r))`
(`s165Lift`, `Maths/Statements/S165Base.lean`), satisfies the hypotheses of the same theorem:
the new points are further points (Theorem 112: of type N, `tc = fc = true`; Theorem 114: of
type N, distinct from `a` and `b`; Theorem 118: further points with `rt = tr = true`;
Theorem 130: further points with `P_u = R_u = ∅`, weight `0`, and `fr` read on the old points;
Theorem 132: further points with `rt = tr = true`). So the Lean theorem applies to it, and the
isomorphism `s165_present_of_lift` gives presence of `s081Plus RF r`.

* `S165_112`, `S165_114`, `S165_118`, `S165_130`, `S165_132`; the lifted hypotheses
  `s165_hyp112` etc.

**Not formalised.** Theorem 130 with a point `r` (not in Lean). Nothing else for these rows.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {m r : ℕ}

/-- Extend a function on the old points by a constant on the new points. -/
def s165ext {α : Type*} (g : Fin m → α) (b : α) : Fin (m + r) → α :=
  Fin.addCases g (fun _ => b)

@[simp] lemma s165ext_castAdd {α : Type*} (g : Fin m → α) (b : α) (a : Fin m) :
    s165ext (r := r) g b (Fin.castAdd r a) = g a := by simp [s165ext]

@[simp] lemma s165ext_natAdd {α : Type*} (g : Fin m → α) (b : α) (j : Fin r) :
    s165ext (r := r) g b (Fin.natAdd m j) = b := by simp [s165ext]

@[simp] lemma s165_castAdd_inj {a b : Fin m} : Fin.castAdd r a = Fin.castAdd r b ↔ a = b :=
  Fin.castAdd_inj

/-! ## Theorem 112 -/

/-- The data of Theorem 112 for `ℱ^{+r}`. -/
def s165P112 (P : S112D m) (r : ℕ) : S112D (m + r) where
  s := Fin.castAdd r P.s
  c := Fin.castAdd r P.c
  f := Fin.castAdd r P.f
  r := P.r.map (Fin.castAdd r)
  tc := s165ext P.tc true
  fc := s165ext P.fc true

lemma s165_hyp112 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S112D m}
    (H : S112Hyp RF P) (r : ℕ) : S112Hyp (s165Lift RF r) (s165P112 P r) := by
  have hrc : ∀ a : Fin m, P.r.map (Fin.castAdd r) = some (Fin.castAdd r a) ↔ P.r = some a := by
    intro a; rcases P.r with _ | b <;> simp
  have hrn : ∀ j : Fin r, P.r.map (Fin.castAdd r) ≠ some (Fin.natAdd m j) := by
    intro j; rcases P.r with _ | b <;> simp
  refine
    { cen_out := fun a => ?_, cen_in := fun a => ?_, sc := ?_, fs := ?_, fcne := ?_, rf := ?_,
      rs := ?_, rc := ?_, t1s := ?_, t1c := ?_, t1T := fun t => ?_, t2c := ?_, t2s := ?_,
      t3 := fun t u => ?_, t4 := fun t => ?_, t4r := fun t => ?_, t5t := ?_, t5f := ?_,
      tc_iff := fun t => ?_, fc_iff := fun t => ?_ } <;> (try simp only [s165P112])
  · rcases a with _ | a
    · exact H.cen_out none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_out]
  · rcases a with _ | a
    · exact H.cen_in none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_in]
  · simpa using H.sc
  · simpa using H.fs
  · simpa using H.fcne
  · rw [Ne, hrc]; exact H.rf
  · rw [Ne, hrc]; exact H.rs
  · rw [Ne, hrc]; exact H.rc
  · simpa using H.t1s
  · simpa using H.t1c
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.t1T a
    · simp
  · simpa using H.t2c
  · simpa using H.t2s
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases s165_cases u with ⟨b, rfl⟩ | ⟨k, rfl⟩
    · simpa using H.t3 a b
    all_goals simp
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simp only [s165_castAdd_inj, s165Lift_old_old, Ne, hrc]
      exact H.t4 a
    · simp [hrn]
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · rw [hrc]; intro h; simpa using H.t4r a h
    · intro h; exact absurd h (hrn j)
  · simpa using H.t5t
  · simpa using H.t5f
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.tc_iff a
    · simp
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.fc_iff a
    · simp

/-- **Corollary 165, rows 112** (the general Theorem 112, class "(own)"): `ℱ` with (T1)–(T5)
and `r` further complete points is present at `p = 1/2`. -/
theorem S165_112 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S112D m}
    (H : S112Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  s165_present_of_lift (S112 (s165_hyp112 H r))

/-! ## Theorem 114 -/

/-- The data of Theorem 114 for `ℱ^{+r}`. -/
def s165P114 (P : S114D m) (r : ℕ) : S114D (m + r) where
  s := Fin.castAdd r P.s
  c := Fin.castAdd r P.c
  f := Fin.castAdd r P.f
  a := Fin.castAdd r P.a
  b := Fin.castAdd r P.b
  tc := s165ext P.tc true
  fc := s165ext P.fc true

lemma s165_hyp114 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S114D m}
    (H : S114Hyp RF P) (r : ℕ) : S114Hyp (s165Lift RF r) (s165P114 P r) := by
  refine
    { cen_out := fun a => ?_, cen_in := fun a => ?_, sc := ?_, fs := ?_, fcne := ?_, as := ?_,
      ac := ?_, af := ?_, bs := ?_, bc := ?_, bf := ?_, ab := ?_, t1s := ?_, t1c := ?_,
      t1T := fun t => ?_, t2c := ?_, t2s := ?_, t2T := fun t => ?_, t3 := fun t u => ?_,
      t5t := ?_, t5f := ?_, tc_iff := fun t => ?_, fc_iff := fun t => ?_ } <;>
    (try simp only [s165P114])
  · rcases a with _ | a
    · exact H.cen_out none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_out]
  · rcases a with _ | a
    · exact H.cen_in none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_in]
  · simpa using H.sc
  · simpa using H.fs
  · simpa using H.fcne
  · simpa using H.as
  · simpa using H.ac
  · simpa using H.af
  · simpa using H.bs
  · simpa using H.bc
  · simpa using H.bf
  · simpa using H.ab
  · simpa using H.t1s
  · simpa using H.t1c
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.t1T a
    · simp
  · simpa using H.t2c
  · simpa using H.t2s
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.t2T a
    · simp
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases s165_cases u with ⟨b, rfl⟩ | ⟨k, rfl⟩
    · simpa using H.t3 a b
    all_goals simp
  · simpa using H.t5t
  · simpa using H.t5f
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.tc_iff a
    · simp
  · rcases s165_cases t with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.fc_iff a
    · simp

/-- **Corollary 165, row 114** (the general Theorem 114, class "(own)"): `ℱ` with (P1)–(P4)
and `r` further complete points is present at `p = 1/2`. -/
theorem S165_114 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S114D m}
    (H : S114Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  s165_present_of_lift (S114 (s165_hyp114 H r))

/-! ## Theorem 118 -/

/-- The data of Theorem 118 for `ℱ^{+r}`. -/
def s165P118 (P : S118D m) (r : ℕ) : S118D (m + r) where
  r := Fin.castAdd r P.r
  q := Fin.castAdd r P.q
  t := Fin.castAdd r P.t
  f := Fin.castAdd r P.f
  rt := s165ext P.rt true
  tr := s165ext P.tr true

lemma s165_hyp118 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S118D m}
    (H : S118Hyp RF P) (r : ℕ) : S118Hyp (s165Lift RF r) (s165P118 P r) := by
  refine
    { cen_out := fun a => ?_, cen_in := fun a => ?_, rq := ?_, rt' := ?_, qt := ?_, fr := ?_,
      fq := ?_, ft := ?_, m1rq := ?_, m1qr := ?_, m1tq := ?_, rr := ?_, qq := ?_, tt := ?_,
      rtt := ?_, qtt := ?_, trr := ?_, yr := fun u => ?_, yq := fun u => ?_,
      ry := fun u => ?_, qy := fun u => ?_, yy := fun u u' => ?_, m3t := ?_, m3f := ?_,
      rt_iff := fun u => ?_, tr_iff := fun u => ?_ } <;>
    (try simp only [s165P118])
  · rcases a with _ | a
    · exact H.cen_out none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_out]
  · rcases a with _ | a
    · exact H.cen_in none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_in]
  · simpa using H.rq
  · simpa using H.rt'
  · simpa using H.qt
  · simpa using H.fr
  · simpa using H.fq
  · simpa using H.ft
  · simpa using H.m1rq
  · simpa using H.m1qr
  · simpa using H.m1tq
  · simpa using H.rr
  · simpa using H.qq
  · simpa using H.tt
  · simpa using H.rtt
  · simpa using H.qtt
  · simpa using H.trr
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.yr a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.yq a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.ry a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.qy a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases s165_cases u' with ⟨b, rfl⟩ | ⟨k, rfl⟩
    · simpa using H.yy a b
    all_goals simp
  · simpa using H.m3t
  · simpa using H.m3f
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.rt_iff a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.tr_iff a
    · simp

/-- **Corollary 165, row 118** (the general Theorem 118, class "(own)"): `ℱ` with (M1)–(M3)
and `r` further complete points is present at `p = 1/2`. -/
theorem S165_118 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S118D m}
    (H : S118Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  s165_present_of_lift (S118 (s165_hyp118 H r))

/-! ## Theorem 132 -/

/-- The data of Theorem 132 for `ℱ^{+r}`. -/
def s165P132 (P : S132D m) (r : ℕ) : S132D (m + r) where
  s := Fin.castAdd r P.s
  c := Fin.castAdd r P.c
  t := Fin.castAdd r P.t
  f := Fin.castAdd r P.f
  tl := P.tl
  rt := s165ext P.rt true
  tr := s165ext P.tr true

lemma s165_hyp132 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S132D m}
    (H : S132Hyp RF P) (r : ℕ) : S132Hyp (s165Lift RF r) (s165P132 P r) := by
  refine
    { cen_out := fun a => ?_, cen_in := fun a => ?_, sc := ?_, st := ?_, ct := ?_, fs := ?_,
      fc := ?_, ft := ?_, r1s := ?_, r1c := ?_, r1t := ?_, r1R := fun u => ?_, r2c := ?_,
      r2s := ?_, r2t := ?_, r2R := fun u => ?_, r3s := ?_, r3c := ?_, r4 := fun u u' => ?_,
      r4s := fun u => ?_, r4c := fun u => ?_, r5t := ?_, r5f := ?_, tl_iff := ?_,
      rt_iff := fun u => ?_, tr_iff := fun u => ?_ } <;>
    (try simp only [s165P132])
  · rcases a with _ | a
    · exact H.cen_out none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_out]
  · rcases a with _ | a
    · exact H.cen_in none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_in]
  · simpa using H.sc
  · simpa using H.st
  · simpa using H.ct
  · simpa using H.fs
  · simpa using H.fc
  · simpa using H.ft
  · simpa using H.r1s
  · simpa using H.r1c
  · simpa using H.r1t
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.r1R a
    · simp
  · simpa using H.r2c
  · simpa using H.r2s
  · simpa using H.r2t
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.r2R a
    · simp
  · simpa using H.r3s
  · simpa using H.r3c
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases s165_cases u' with ⟨b, rfl⟩ | ⟨k, rfl⟩
    · simpa using H.r4 a b
    all_goals simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.r4s a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.r4c a
    · simp
  · simpa using H.r5t
  · simpa using H.r5f
  · simpa using H.tl_iff
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.rt_iff a
    · simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa using H.tr_iff a
    · simp

/-- **Corollary 165, row 132** (the general Theorem 132, class "(own)"): `ℱ` with (R1)–(R5)
and `r` further complete points is present at `p = 1/2`. -/
theorem S165_132 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S132D m}
    (H : S132Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  s165_present_of_lift (S132 (s165_hyp132 H r))

/-! ## Theorem 130 -/

/-- The data of Theorem 130 for `ℱ^{+r}`: the new points are further points with weight `0`,
arrows to and from every point; the free point of a set of class points is read on the old
points. -/
noncomputable def s165P130 (P : S130D m) (r : ℕ) : S130D (m + r) where
  s := Fin.castAdd r P.s
  K := P.K.map (Fin.castAddEmb r)
  θ := s165ext P.θ 0
  fr := fun X => Fin.castAdd r (P.fr (s165pre X))
  arr := fun i j => s165ext (fun a => s165ext (P.arr a) true j) true i

section S130

variable {P : S130D m}

@[simp] lemma s165_130_arr_old (a b : Fin m) :
    (s165P130 P r).arr (Fin.castAdd r a) (Fin.castAdd r b) = P.arr a b := by
  simp [s165P130]

@[simp] lemma s165_130_arr_newl (j : Fin r) (b : Fin (m + r)) :
    (s165P130 P r).arr (Fin.natAdd m j) b = true := by
  simp [s165P130]

@[simp] lemma s165_130_arr_newr (a : Fin (m + r)) (j : Fin r) :
    (s165P130 P r).arr a (Fin.natAdd m j) = true := by
  rcases s165_cases a with ⟨a, rfl⟩ | ⟨k, rfl⟩ <;> simp [s165P130]

lemma s165_130_pat_old (a : Fin m) :
    (s165P130 P r).pat (Fin.castAdd r a) = (P.pat a).map (Fin.castAddEmb r) := by
  ext t
  rcases s165_cases t with ⟨b, rfl⟩ | ⟨j, rfl⟩ <;> simp [S130D.pat, s165P130]

lemma s165_130_rpat_old (a : Fin m) :
    (s165P130 P r).rpat (Fin.castAdd r a) = (P.rpat a).map (Fin.castAddEmb r) := by
  ext t
  rcases s165_cases t with ⟨b, rfl⟩ | ⟨j, rfl⟩ <;> simp [S130D.rpat, s165P130]

lemma s165_130_pat_new (j : Fin r) : (s165P130 P r).pat (Fin.natAdd m j) = ∅ := by
  ext t; simp [S130D.pat]

lemma s165_130_rpat_new (j : Fin r) : (s165P130 P r).rpat (Fin.natAdd m j) = ∅ := by
  ext t; simp [S130D.rpat]

lemma s165_130_th_map (X : Finset (Fin m)) :
    (s165P130 P r).th (X.map (Fin.castAddEmb r)) = P.th X := by
  simp [S130D.th, s165P130]

lemma s165_130_mem_K {t : Fin (m + r)} :
    t ∈ (s165P130 P r).K ↔ ∃ a ∈ P.K, Fin.castAdd r a = t := by
  simp [s165P130]

lemma s165_130_Y_old (a : Fin m) : Fin.castAdd r a ∈ (s165P130 P r).Y ↔ a ∈ P.Y := by
  simp [S130D.Y, s165P130]

lemma s165_130_Y_new (j : Fin r) : Fin.natAdd m j ∈ (s165P130 P r).Y := by
  simp [S130D.Y, s165P130]

lemma s165_130_sub {X : Finset (Fin (m + r))} (hX : X ⊆ (s165P130 P r).K) :
    X = (s165pre X).map (Fin.castAddEmb r) ∧ s165pre X ⊆ P.K := by
  refine ⟨s165_eq_map_pre hX, fun a ha => ?_⟩
  obtain ⟨b, hb, he⟩ := s165_130_mem_K.1 (hX (s165_mem_pre.1 ha))
  rw [Fin.castAdd_inj] at he
  exact he ▸ hb

end S130

lemma s165_hyp130 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) (r : ℕ) : S130Hyp (s165Lift RF r) (s165P130 P r) := by
  have hK : (s165P130 P r).K = P.K.map (Fin.castAddEmb r) := rfl
  refine
    { cen_out := fun a => ?_, cen_in := fun a => ?_, arr_iff := fun i j => ?_, Kne := ?_,
      sK := ?_, s1s := ?_, s1K := fun c hc => ?_, s1Y := fun u hu => ?_,
      s2 := fun c hc d hd => ?_, s2s := fun c hc => ?_, s3 := fun u hu v hv => ?_,
      s3s := fun u hu => ?_, θpos := fun c hc => ?_, χlo := ?_, χhi := ?_,
      s4a := fun X hX => ?_, s4b := fun X hX hne hlt => ?_, s4c := fun u hu => ?_ }
  · rcases a with _ | a
    · exact H.cen_out none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_out]
  · rcases a with _ | a
    · exact H.cen_in none
    · rcases s165_cases a with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;> simp [H.cen_in]
  · rcases s165_cases i with ⟨a, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases s165_cases j with ⟨b, rfl⟩ | ⟨l, rfl⟩
    · simpa using H.arr_iff a b
    all_goals simp
  · rw [hK]; exact H.Kne.map
  · simpa [s165P130] using H.sK
  · simpa [s165P130] using H.s1s
  · obtain ⟨c, hc', rfl⟩ := s165_130_mem_K.1 hc
    simpa [s165P130] using H.s1K c hc'
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa [s165P130] using H.s1Y a ((s165_130_Y_old a).1 hu)
    · simp
  · obtain ⟨c, hc', rfl⟩ := s165_130_mem_K.1 hc
    obtain ⟨d, hd', rfl⟩ := s165_130_mem_K.1 hd
    simpa using H.s2 c hc' d hd'
  · obtain ⟨c, hc', rfl⟩ := s165_130_mem_K.1 hc
    simpa [s165P130] using H.s2s c hc'
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases s165_cases v with ⟨b, rfl⟩ | ⟨k, rfl⟩
    · simpa using H.s3 a ((s165_130_Y_old a).1 hu) b ((s165_130_Y_old b).1 hv)
    all_goals simp
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · simpa [s165P130] using H.s3s a ((s165_130_Y_old a).1 hu)
    · simp
  · obtain ⟨c, hc', rfl⟩ := s165_130_mem_K.1 hc
    simpa [s165P130] using H.θpos c hc'
  · rw [hK, s165_130_th_map]; exact H.χlo
  · rw [hK, s165_130_th_map]; exact H.χhi
  · obtain ⟨he, hsub⟩ := s165_130_sub hX
    rw [he, s165_130_th_map]; exact H.s4a _ hsub
  · obtain ⟨he, hsub⟩ := s165_130_sub hX
    have hne' : (s165pre X).Nonempty := by
      obtain ⟨t, ht⟩ := hne
      rw [he] at ht
      obtain ⟨a, ha, -⟩ := mem_map.1 ht
      exact ⟨a, ha⟩
    have hlt' : P.th (s165pre X) < 1 := by rw [he, s165_130_th_map] at hlt; exact hlt
    obtain ⟨h1, h2, h3⟩ := H.s4b _ hsub hne' hlt'
    refine ⟨(s165_130_Y_old _).2 h1, ?_, ?_⟩
    · change (s165P130 P r).pat (Fin.castAdd r (P.fr (s165pre X))) = X
      rw [s165_130_pat_old, h2, ← he]
    · change (s165P130 P r).rpat (Fin.castAdd r (P.fr (s165pre X))) = ∅
      rw [s165_130_rpat_old, h3, map_empty]
  · rcases s165_cases u with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · rw [s165_130_pat_old, s165_130_rpat_old, s165_130_th_map, s165_130_th_map]
      exact H.s4c a ((s165_130_Y_old a).1 hu)
    · rw [s165_130_pat_new, s165_130_rpat_new]
      simp [S130D.th]

/-- **Corollary 165, row 130** (the general Theorem 130 as in Lean, without a point `r`; class
"(own)"): `ℱ` with (S1)–(S4) and `r` further complete points is present at `p = 1/2`. -/
theorem S165_130 {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) (r : ℕ) : Modal.Present (1 / 2) (Modal.s081Plus RF r) :=
  s165_present_of_lift (S130 (s165_hyp130 H r))

end Modal.Random
