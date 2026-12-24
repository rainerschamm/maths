import Maths.Random.S132Frame

/-!
# S118, part 1: the frames, the clusters and the partition

The setting of Theorem 118 (monograph Theorem A.55, appendix A1; repository statement 118).
Frames are relations `RF` on `Option (Fin m)` with the central point `none`; the points `r`, `q'`,
`t` and the further points (all other `some u`), among them `f` of (M3). `S118Hyp RF P` is
(M1)–(M3) (with all loops present), with the bits `P.rt u = [u → t]`, `P.tr u = [t → u]` (the type
of `u`: Z = `(false, true)`, B = `(false, false)`, D = `(true, false)`, N = `(true, true)`).

**The construction** is that of Theorem 132 (`S132Frame.lean`), reused as it stands: given the
configuration `x` and disjoint sets `R, Q, T`, the blocks `W_j = [j w, (j+1) w)` of indices, the
pool of a further point `u ≠ f` (the points `v ∈ W_u` outside `R ∪ Q ∪ T` that send an arrow into
`T` iff `u → t`, and, if `t ↛ u`, receive none from `T`; the whole pool is the cluster `P_u`),
`P_f` (the points outside `R ∪ Q ∪ T` that send no arrow into `T`, minus the pools) and `A` (those
that send one, minus the pools). The data are passed to S132's definitions through
`s118P P : S132D m` (`s := r`, `c := q'`; the roles of `s, c` there play no part in the pools).

`s118_mapsOnto`: if `R, Q, T` are disjoint and non-empty, `|T| = y`, `|R| + |Q| ≤ M`, the
forbidden arrows `R → Q`, `Q → R`, `T → Q` are absent, the requirements (d1) (every point outside
`Q` sends an arrow into `R`), (d2) (every point outside `R ∪ T` into `Q`) and the book's stage 0
(every point of `R ∪ Q ∪ T` into `T`) hold, and `s132Ev m w y M` holds, then the clusters give a
surjective p-morphism onto the frame (Lemma 38, in the form `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

/-- The data: `r`, `q'`, `t`, `f` and the type bits `[u → t]`, `[t → u]`. -/
structure S118D (m : ℕ) where
  r : Fin m
  q : Fin m
  t : Fin m
  f : Fin m
  rt : Fin m → Bool
  tr : Fin m → Bool

/-- **(M1)–(M3)** for the frame `RF` with central point `none` (all points with loops), with the
bits. A further point is a point other than `r`, `q'`, `t`. -/
structure S118Hyp (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S118D m) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  rq : P.r ≠ P.q
  rt' : P.r ≠ P.t
  qt : P.q ≠ P.t
  fr : P.f ≠ P.r
  fq : P.f ≠ P.q
  ft : P.f ≠ P.t
  /-- (M1): no arrows between `r` and `q'`, none from `t` to `q'`. -/
  m1rq : ¬ RF (some P.r) (some P.q)
  m1qr : ¬ RF (some P.q) (some P.r)
  m1tq : ¬ RF (some P.t) (some P.q)
  /-- (M2): every other arrow among `r, q', t` is present (loops included). -/
  rr : RF (some P.r) (some P.r)
  qq : RF (some P.q) (some P.q)
  tt : RF (some P.t) (some P.t)
  rtt : RF (some P.r) (some P.t)
  qtt : RF (some P.q) (some P.t)
  trr : RF (some P.t) (some P.r)
  /-- (M2): all arrows between `{r, q'}` and the further points, and among the further points. -/
  yr : ∀ u, u ≠ P.r → u ≠ P.q → u ≠ P.t → RF (some u) (some P.r)
  yq : ∀ u, u ≠ P.r → u ≠ P.q → u ≠ P.t → RF (some u) (some P.q)
  ry : ∀ u, u ≠ P.r → u ≠ P.q → u ≠ P.t → RF (some P.r) (some u)
  qy : ∀ u, u ≠ P.r → u ≠ P.q → u ≠ P.t → RF (some P.q) (some u)
  yy : ∀ u u', u ≠ P.r → u ≠ P.q → u ≠ P.t → u' ≠ P.r → u' ≠ P.q → u' ≠ P.t →
    RF (some u) (some u')
  /-- (M3): `f ↛ t` and `t → f`. -/
  m3t : ¬ RF (some P.f) (some P.t)
  m3f : RF (some P.t) (some P.f)
  rt_iff : ∀ u, P.rt u = true ↔ RF (some u) (some P.t)
  tr_iff : ∀ u, P.tr u = true ↔ RF (some P.t) (some u)

/-- The data passed to S132's pools: `s := r`, `c := q'`. -/
def s118P (P : S118D m) : S132D m where
  s := P.r
  c := P.q
  t := P.t
  f := P.f
  tl := true
  rt := P.rt
  tr := P.tr

variable {n : ℕ}

/-- The clusters of the non-central points. -/
def s118X (P : S118D m) (w : ℕ) (R Q T : Finset (Fin n)) (x : Fin n × Fin n → Bool) (i : Fin m) :
    Finset (Fin n) :=
  if i = P.r then R else if i = P.q then Q else if i = P.t then T else
    if i = P.f then s132Pf (s118P P) w R Q T x else s132pool (s118P P) w R Q T x i

section Clusters

variable {P : S118D m} {w : ℕ} {R Q T : Finset (Fin n)} {x : Fin n × Fin n → Bool}
variable {RF : Option (Fin m) → Option (Fin m) → Prop}

lemma s118_cases (i : Fin m) :
    i = P.r ∨ i = P.q ∨ i = P.t ∨ i = P.f ∨ i ∈ s132R' (s118P P) :=
  s132_cases (P := s118P P) i

lemma s118_X_r : s118X P w R Q T x P.r = R := by simp [s118X]

lemma s118_X_q (H : S118Hyp RF P) : s118X P w R Q T x P.q = Q := by
  simp [s118X, H.rq.symm]

lemma s118_X_t (H : S118Hyp RF P) : s118X P w R Q T x P.t = T := by
  simp [s118X, H.rt'.symm, H.qt.symm]

lemma s118_X_f (H : S118Hyp RF P) : s118X P w R Q T x P.f = s132Pf (s118P P) w R Q T x := by
  simp [s118X, H.fr, H.fq, H.ft]

lemma s118_X_R {i : Fin m} (hi : i ∈ s132R' (s118P P)) :
    s118X P w R Q T x i = s132pool (s118P P) w R Q T x i := by
  obtain ⟨h1, h2, h3, h4⟩ := s132_mem_R'.1 hi
  simp only [s118P] at h1 h2 h3 h4
  simp [s118X, h1, h2, h3, h4]

/-- The clusters are pairwise disjoint. -/
lemma s118_X_disj (H : S118Hyp RF P) (hRQ : Disjoint R Q) (hRT : Disjoint R T)
    (hQT : Disjoint Q T) :
    ∀ i j, i ≠ j → Disjoint (s118X P w R Q T x i) (s118X P w R Q T x j) := by
  set P' := s118P P
  have hPf : s132Pf P' w R Q T x ⊆ s132O R Q T := fun u hu => (s132_mem_Pf.1 hu).1
  have hpo : ∀ r, s132pool P' w R Q T x r ⊆ s132O R Q T := fun r u hu =>
    (s132_mem_pool.1 hu).2.1
  have dS : ∀ B : Finset (Fin n), B ⊆ s132O R Q T → Disjoint R B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).1 hu
  have dC : ∀ B : Finset (Fin n), B ⊆ s132O R Q T → Disjoint Q B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).2.1 hu
  have dT : ∀ B : Finset (Fin n), B ⊆ s132O R Q T → Disjoint T B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => (s132_mem_O.1 (hB hB')).2.2 hu
  have dfp : ∀ r ∈ s132R' P', Disjoint (s132Pf P' w R Q T x) (s132pool P' w R Q T x r) :=
    fun r hr => Finset.disjoint_left.2 fun _ hu hp =>
      (s132_mem_Pf.1 hu).2.2 (s132_mem_U.2 ⟨r, hr, hp⟩)
  have dpp : ∀ r r', r ≠ r' →
      Disjoint (s132pool P' w R Q T x r) (s132pool P' w R Q T x r') := fun r r' h =>
    (s132_W_disj (fun e => h (Fin.ext e))).mono (fun u hu => (s132_mem_pool.1 hu).1)
      (fun u hu => (s132_mem_pool.1 hu).1)
  have key : ∀ i j, i ≠ j → Disjoint (s118X P w R Q T x i) (s118X P w R Q T x j) ∨
      Disjoint (s118X P w R Q T x j) (s118X P w R Q T x i) := by
    intro i j hij
    rcases s118_cases (P := P) i with hi | hi | hi | hi | hi <;>
    rcases s118_cases (P := P) j with hj | hj | hj | hj | hj
    all_goals try (exact absurd (hi.trans hj.symm) hij)
    · subst hi hj; left; rw [s118_X_r, s118_X_q H]; exact hRQ
    · subst hi hj; left; rw [s118_X_r, s118_X_t H]; exact hRT
    · subst hi hj; left; rw [s118_X_r, s118_X_f H]; exact dS _ hPf
    · subst hi; left; rw [s118_X_r, s118_X_R hj]; exact dS _ (hpo j)
    · subst hi hj; right; rw [s118_X_r, s118_X_q H]; exact hRQ
    · subst hi hj; left; rw [s118_X_q H, s118_X_t H]; exact hQT
    · subst hi hj; left; rw [s118_X_q H, s118_X_f H]; exact dC _ hPf
    · subst hi; left; rw [s118_X_q H, s118_X_R hj]; exact dC _ (hpo j)
    · subst hi hj; right; rw [s118_X_r, s118_X_t H]; exact hRT
    · subst hi hj; right; rw [s118_X_q H, s118_X_t H]; exact hQT
    · subst hi hj; left; rw [s118_X_t H, s118_X_f H]; exact dT _ hPf
    · subst hi; left; rw [s118_X_t H, s118_X_R hj]; exact dT _ (hpo j)
    · subst hi hj; right; rw [s118_X_r, s118_X_f H]; exact dS _ hPf
    · subst hi hj; right; rw [s118_X_q H, s118_X_f H]; exact dC _ hPf
    · subst hi hj; right; rw [s118_X_t H, s118_X_f H]; exact dT _ hPf
    · subst hi; left; rw [s118_X_f H, s118_X_R hj]; exact dfp _ hj
    · subst hj; right; rw [s118_X_r, s118_X_R hi]; exact dS _ (hpo i)
    · subst hj; right; rw [s118_X_q H, s118_X_R hi]; exact dC _ (hpo i)
    · subst hj; right; rw [s118_X_t H, s118_X_R hi]; exact dT _ (hpo i)
    · subst hj; right; rw [s118_X_f H, s118_X_R hi]; exact dfp _ hi
    · left; rw [s118_X_R hi, s118_X_R hj]; exact dpp _ _ hij
  intro i j hij
  rcases key i j hij with h | h
  · exact h
  · exact h.symm

end Clusters

/-! ## The partition -/

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S118D m}

/-- **A good triple and the event of step 3 give a partition** (Lemma 38). -/
theorem s118_mapsOnto (H : S118Hyp RF P) {w y M : ℕ} {x : Fin n × Fin n → Bool}
    {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q) (hRT : Disjoint R T) (hQT : Disjoint Q T)
    (hR : R.Nonempty) (hQ : Q.Nonempty) (hT : T.Nonempty) (hTy : T.card = y)
    (hM : R.card + Q.card ≤ M)
    (hRQf : ∀ u ∈ R, ∀ v ∈ Q, x (u, v) = false) (hQRf : ∀ u ∈ Q, ∀ v ∈ R, x (u, v) = false)
    (hTQf : ∀ u ∈ T, ∀ v ∈ Q, x (u, v) = false)
    (hd1 : ∀ u, u ∉ Q → s055Sees x u R) (hd2 : ∀ u, u ∉ R → u ∉ T → s055Sees x u Q)
    (hd3 : ∀ u, u ∈ R ∨ u ∈ Q ∨ u ∈ T → s055Sees x u T)
    (hE : s132Ev m w y M x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  set P' := s118P P with hP'
  have get := fun u j a b hb => s132_ev_get (S := R) (C := Q) hE hTy hM u j a b hb
  set X := s118X P w R Q T x with hXdef
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := s118_X_disj (w := w) (x := x) H hRQ hRT hQT
  set Qo : Option (Fin m) → Finset (Fin n) := fun o => Option.elim o (s132A P' w R Q T x) X
    with hQdef
  have hXr : X P.r = R := s118_X_r
  have hXq : X P.q = Q := s118_X_q H
  have hXt : X P.t = T := s118_X_t H
  have hXf : X P.f = s132Pf P' w R Q T x := s118_X_f H
  have hXR : ∀ i ∈ s132R' P', X i = s132pool P' w R Q T x i := fun i hi => s118_X_R hi
  have hAiff : ∀ v, v ∈ s132A P' w R Q T x ↔ ∀ i, v ∉ X i := by
    intro v
    rw [s132_mem_A]
    constructor
    · rintro ⟨h1, h2, h3⟩ i hi
      obtain ⟨o1, o2, o3⟩ := s132_mem_O.1 h1
      rcases s118_cases (P := P) i with e | e | e | e | e
      · rw [e, hXr] at hi; exact o1 hi
      · rw [e, hXq] at hi; exact o2 hi
      · rw [e, hXt] at hi; exact o3 hi
      · rw [e, hXf] at hi; exact h2 (s132_mem_Pf.1 hi).2.1
      · rw [hXR i e] at hi; exact h3 (s132_mem_U.2 ⟨i, e, hi⟩)
    · intro h
      have n1 : v ∉ R := fun hv => h P.r (by rw [hXr]; exact hv)
      have n2 : v ∉ Q := fun hv => h P.q (by rw [hXq]; exact hv)
      have n3 : v ∉ T := fun hv => h P.t (by rw [hXt]; exact hv)
      have hO : v ∈ s132O R Q T := s132_mem_O.2 ⟨n1, n2, n3⟩
      have n4 : v ∉ s132U P' w R Q T x := fun hv => by
        obtain ⟨r, hr, hv⟩ := s132_mem_U.1 hv
        exact h r (by rw [hXR r hr]; exact hv)
      refine ⟨hO, fun hz => h P.f ?_, n4⟩
      rw [hXf]; exact s132_mem_Pf.2 ⟨hO, hz, n4⟩
  have hf' : ∀ v o, s059toF X v = o ↔ v ∈ Qo o := by
    intro v o
    rcases o with _ | i
    · rw [s059toF_eq_none hX]; exact (hAiff v).symm
    · exact s059toF_eq_some hX v i
  have hQX : ∀ o i u, u ∈ Qo o → u ∈ X i → o = some i := by
    intro o i u hu hi
    rcases o with _ | i'
    · exact absurd hi ((hAiff u).1 hu i)
    · by_contra hne
      have hne' : i' ≠ i := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX i' i hne') hu hi
  have hm : ∀ r : Fin m, r.val < m + 1 := fun r => by have := r.isLt; omega
  have hRf : ∀ r ∈ s132R' P', r.val ≠ P'.f.val := fun r hr e =>
    (s132_mem_R'.1 hr).2.2.2 (Fin.ext e)
  have hRm : ∀ r ∈ s132R' P', r.val ≠ m := fun r _ e => by have := r.isLt; omega
  have gPf : ∀ u, ∃ v ∈ s132Pf P' w R Q T x, x (u, v) = true := by
    intro u
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨P'.f.val, hm P'.f⟩ false true (by simp)
    refine ⟨v, s132_mem_Pf.2 ⟨hO, ?_, s132_not_U hW hRf⟩, hx⟩
    exact hok.1.2 rfl
  have gA : ∀ u, ∃ v ∈ s132A P' w R Q T x, x (u, v) = true := by
    intro u
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨m, by omega⟩ true true (by simp)
    refine ⟨v, s132_mem_A.2 ⟨hO, ?_, s132_not_U hW hRm⟩, hx⟩
    intro h; exact absurd (hok.1.1 h) (by simp)
  have gR : ∀ r ∈ s132R' P', ∀ u, (P'.tr r = false → u ∉ T) →
      ∃ v ∈ s132pool P' w R Q T x r, x (u, v) = true := by
    intro r _ u hu
    obtain ⟨v, hW, hO, hok, hx⟩ := get u ⟨r.val, hm r⟩ (P'.rt r) (P'.tr r) hu
    exact ⟨v, s132_mem_pool.2 ⟨hW, hO, hok⟩, hx⟩
  have fur : ∀ r ∈ s132R' P', r ≠ P.r ∧ r ≠ P.q ∧ r ≠ P.t := fun r hr => by
    obtain ⟨h1, h2, h3, -⟩ := s132_mem_R'.1 hr; exact ⟨h1, h2, h3⟩
  have fr := H.fr
  have fq := H.fq
  have ft := H.ft
  refine s059_mapsOnto RF x (s059toF X) Qo hf' ?_ ?_ ?_
  · -- non-empty
    intro o
    obtain ⟨s0, hs0⟩ := hR
    rcases o with _ | i
    · obtain ⟨v, hv, -⟩ := gA s0; exact ⟨v, hv⟩
    · change (X i).Nonempty
      rcases s118_cases (P := P) i with e | e | e | e | e
      · rw [e, hXr]; exact ⟨s0, hs0⟩
      · rw [e, hXq]; exact hQ
      · rw [e, hXt]; exact hT
      · rw [e, hXf]; obtain ⟨v, hv, -⟩ := gPf s0; exact ⟨v, hv⟩
      · rw [hXR i e]
        obtain ⟨v, hv, -⟩ := gR i e s0 (fun _ h => Finset.disjoint_left.1 hRT hs0 h)
        exact ⟨v, hv⟩
  · -- no arrows for the absent arrows
    intro o o' hno u hu v hv
    rcases o' with _ | j
    · exact absurd (H.cen_in o) hno
    rcases o with _ | i
    · exact absurd (H.cen_out _) hno
    change u ∈ X i at hu
    change v ∈ X j at hv
    rcases s118_cases (P := P) j with ej | ej | ej | ej | ej
    · -- into `R`
      subst ej
      rw [hXr] at hv
      rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd H.rr hno
      · subst ei; rw [hXq] at hu; exact hQRf u hu v hv
      · subst ei; exact absurd H.trr hno
      · subst ei; exact absurd (H.yr _ fr fq ft) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.yr i h1 h2 h3) hno
    · -- into `Q`
      subst ej
      rw [hXq] at hv
      rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; rw [hXr] at hu; exact hRQf u hu v hv
      · subst ei; exact absurd H.qq hno
      · subst ei; rw [hXt] at hu; exact hTQf u hu v hv
      · subst ei; exact absurd (H.yq _ fr fq ft) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.yq i h1 h2 h3) hno
    · -- into `T`
      subst ej
      rw [hXt] at hv
      rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd H.rtt hno
      · subst ei; exact absurd H.qtt hno
      · subst ei; exact absurd H.tt hno
      · subst ei; rw [hXf] at hu; exact (s132_mem_Pf.1 hu).2.1 v hv
      · rw [hXR i ei] at hu
        have hrt : P'.rt i = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.rt_iff i).1 h)
        exact ((s132_mem_pool.1 hu).2.2.1.2 hrt) v hv
    · -- into `P_f`: impossible
      subst ej
      exfalso
      rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact hno (H.ry _ fr fq ft)
      · subst ei; exact hno (H.qy _ fr fq ft)
      · subst ei; exact hno H.m3f
      · subst ei; exact hno (H.yy _ _ fr fq ft fr fq ft)
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact hno (H.yy _ _ h1 h2 h3 fr fq ft)
    · -- into a pool
      rw [hXR j ej] at hv
      obtain ⟨hj1, hj2, hj3⟩ := fur j ej
      rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
      · subst ei; exact absurd (H.ry _ hj1 hj2 hj3) hno
      · subst ei; exact absurd (H.qy _ hj1 hj2 hj3) hno
      · subst ei
        rw [hXt] at hu
        have htr : P'.tr j = false := by
          by_contra h; simp only [Bool.not_eq_false] at h; exact hno ((H.tr_iff j).1 h)
        exact ((s132_mem_pool.1 hv).2.2.2 htr) u hu
      · subst ei; exact absurd (H.yy _ _ fr fq ft hj1 hj2 hj3) hno
      · obtain ⟨h1, h2, h3⟩ := fur i ei; exact absurd (H.yy _ _ h1 h2 h3 hj1 hj2 hj3) hno
  · -- the arrows that must be present
    intro o o' hyes u hu
    rcases o' with _ | j
    · obtain ⟨v, hv, hx⟩ := gA u; exact ⟨v, hv, hx⟩
    · change ∃ v ∈ X j, x (u, v) = true
      rcases s118_cases (P := P) j with ej | ej | ej | ej | ej
      · -- into `R`
        subst ej
        rw [hXr]
        have huQ : u ∉ Q := fun h => by
          have := hQX o _ u hu (by rw [hXq]; exact h); subst this; exact H.m1qr hyes
        exact hd1 u huQ
      · -- into `Q`
        subst ej
        rw [hXq]
        have huR : u ∉ R := fun h => by
          have := hQX o _ u hu (by rw [hXr]; exact h); subst this; exact H.m1rq hyes
        have huT : u ∉ T := fun h => by
          have := hQX o _ u hu (by rw [hXt]; exact h); subst this; exact H.m1tq hyes
        exact hd2 u huR huT
      · -- into `T`
        subst ej
        rw [hXt]
        rcases o with _ | i
        · have := ((s132_mem_A.1 hu).2.1)
          simp only [s132NoT, not_forall, Bool.not_eq_false, exists_prop] at this
          exact this
        change u ∈ X i at hu
        rcases s118_cases (P := P) i with ei | ei | ei | ei | ei
        · subst ei; rw [hXr] at hu; exact hd3 u (Or.inl hu)
        · subst ei; rw [hXq] at hu; exact hd3 u (Or.inr (Or.inl hu))
        · subst ei; rw [hXt] at hu; exact hd3 u (Or.inr (Or.inr hu))
        · subst ei; exact absurd hyes H.m3t
        · rw [hXR i ei] at hu
          have hrt : P'.rt i = true := (H.rt_iff i).2 hyes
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
        change P.tr j = false at htr
        rw [htr] at this; exact Bool.false_ne_true this

end Modal.Random
