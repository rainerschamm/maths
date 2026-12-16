import Maths.Random.S184Asym

/-!
# S184, part 1: plain determined schemes and their configurations

Monograph chapter 6 (`\stno{184}`), statement file `184-plain-determined-schemes.md`.

A frame `RF` on `Option (Fin m)` with central point `none`; all non-central points are small
(`K = Fin m`, `G = ∅`: the large points of the book are not treated, see `S184.lean`). A
*scheme* is a seed `s`, for every other point a kind `zk t` (`true`: `Z`, `false`: `D`) and a
source `par t`, and a depth `dep` witnessing that following the sources leads to `s`.
`S184IsScheme` is the book's (S1)–(S4) (decidable).

Configurations: `ω : Fin m → Finset (Fin n)`; the forbidden arrows are `P_a × P_b` for every
absent arrow `a ↛ b` of the frame (by (S4) the loop of `s` and the own pairs); the requirements
are (R2) for every `t` (an arrow into `P_t`) and (R3) for every `Y` with a D-child (an arrow from
`P_Y`), for every point to which they apply.

Here: the data `s184D`, its validity (`s184_valid`: Lemma A(a), uniqueness given the seed set,
by induction on the depth), and the partition (`s184_mapsOnto`: Lemma A(b) with `G = ∅`).
-/

namespace Modal.Random

open Finset

/-- A plain determined scheme on the points `Fin m`. -/
structure S184Scheme (m : ℕ) where
  s : Fin m
  zk : Fin m → Bool
  par : Fin m → Fin m
  dep : Fin m → ℕ

variable {m : ℕ}

namespace S184Scheme

variable (sc : S184Scheme m)

/-- `t` has a Z-child. -/
def HasZ (t : Fin m) : Prop := ∃ u, u ≠ sc.s ∧ sc.par u = t ∧ sc.zk u = true
/-- `t` has a D-child. -/
def HasD (t : Fin m) : Prop := ∃ u, u ≠ sc.s ∧ sc.par u = t ∧ sc.zk u = false
/-- `t` is critical: the seed or a point with a child. -/
def Crit (t : Fin m) : Prop := t = sc.s ∨ ∃ u, u ≠ sc.s ∧ sc.par u = t

instance : DecidablePred sc.HasZ := fun t => by unfold HasZ; infer_instance
instance : DecidablePred sc.HasD := fun t => by unfold HasD; infer_instance
instance : DecidablePred sc.Crit := fun t => by unfold Crit; infer_instance

end S184Scheme

/-- **The book's (S1)–(S4)** for a frame on `Option (Fin m)` with all non-central points small. -/
def S184IsScheme (RF : Option (Fin m) → Option (Fin m) → Prop) (sc : S184Scheme m) : Prop :=
  (∀ a, RF none a ∧ RF a none) ∧
  ¬ RF (some sc.s) (some sc.s) ∧
  (∀ t, t ≠ sc.s → RF (some t) (some t)) ∧
  (∀ t, t ≠ sc.s → sc.dep (sc.par t) < sc.dep t) ∧
  (∀ t, t ≠ sc.s → (sc.zk t = true → ¬ RF (some t) (some (sc.par t))) ∧
    (sc.zk t = false → ¬ RF (some (sc.par t)) (some t))) ∧
  (∀ t u, t ≠ sc.s → u ≠ sc.s → sc.par t = sc.par u → sc.zk t = sc.zk u → t = u) ∧
  (∀ a b, ¬ RF (some a) (some b) → (a = sc.s ∧ b = sc.s) ∨
    (b ≠ sc.s ∧ sc.zk b = false ∧ sc.par b = a) ∨ (a ≠ sc.s ∧ sc.zk a = true ∧ sc.par a = b))

instance (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (sc : S184Scheme m) :
    Decidable (S184IsScheme RF sc) := by
  unfold S184IsScheme
  repeat' (first | exact inferInstance | refine @instDecidableAnd _ _ ?_ ?_)

section scheme

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {sc : S184Scheme m}

lemma S184IsScheme.central (h : S184IsScheme RF sc) (a) : RF none a ∧ RF a none := h.1 a
lemma S184IsScheme.seed (h : S184IsScheme RF sc) : ¬ RF (some sc.s) (some sc.s) := h.2.1
lemma S184IsScheme.loop (h : S184IsScheme RF sc) {t} (ht : t ≠ sc.s) : RF (some t) (some t) :=
  h.2.2.1 t ht
lemma S184IsScheme.dep_lt (h : S184IsScheme RF sc) {t} (ht : t ≠ sc.s) :
    sc.dep (sc.par t) < sc.dep t := h.2.2.2.1 t ht
lemma S184IsScheme.ownZ (h : S184IsScheme RF sc) {t} (ht : t ≠ sc.s) (hz : sc.zk t = true) :
    ¬ RF (some t) (some (sc.par t)) := (h.2.2.2.2.1 t ht).1 hz
lemma S184IsScheme.ownD (h : S184IsScheme RF sc) {t} (ht : t ≠ sc.s) (hz : sc.zk t = false) :
    ¬ RF (some (sc.par t)) (some t) := (h.2.2.2.2.1 t ht).2 hz
lemma S184IsScheme.uniq (h : S184IsScheme RF sc) {t u} (ht : t ≠ sc.s) (hu : u ≠ sc.s)
    (hp : sc.par t = sc.par u) (hz : sc.zk t = sc.zk u) : t = u := h.2.2.2.2.2.1 t u ht hu hp hz
lemma S184IsScheme.absent (h : S184IsScheme RF sc) {a b} (hab : ¬ RF (some a) (some b)) :
    (a = sc.s ∧ b = sc.s) ∨ (b ≠ sc.s ∧ sc.zk b = false ∧ sc.par b = a) ∨
      (a ≠ sc.s ∧ sc.zk a = true ∧ sc.par a = b) := h.2.2.2.2.2.2 a b hab

end scheme

/-! ## The configuration data -/

/-- The absent arrows among the small points. -/
def s184F (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] :
    Finset (Fin m × Fin m) :=
  univ.filter fun ab => ¬ RF (some ab.1) (some ab.2)

variable {n : ℕ}

/-- The forbidden arrows of a configuration: `P_a × P_b` for `a ↛ b`. -/
def s184A (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ω : Fin m → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s184F RF).biUnion fun ab => ω ab.1 ×ˢ ω ab.2

/-- The requirements: `(t, true)` for every `t` (R2), `(Y, false)` for `Y` with a D-child (R3). -/
def S184Req (sc : S184Scheme m) : Type := {tb : Fin m × Bool // tb.2 = true ∨ sc.HasD tb.1}

instance (sc : S184Scheme m) : Fintype (S184Req sc) := by unfold S184Req; infer_instance
instance (sc : S184Scheme m) : DecidableEq (S184Req sc) := by unfold S184Req; infer_instance

/-- The number of requirements. -/
noncomputable def s184R (sc : S184Scheme m) : ℕ := Fintype.card (S184Req sc)

/-- The requirements, enumerated. -/
noncomputable def s184rq (sc : S184Scheme m) (r : Fin (s184R sc)) : Fin m × Bool :=
  ((Fintype.equivFin (S184Req sc)).symm r).1

lemma s184_rq_inj (sc : S184Scheme m) : Function.Injective (s184rq sc) := by
  intro a b h
  exact (Fintype.equivFin (S184Req sc)).symm.injective (Subtype.ext h)

lemma s184_rq_surj (sc : S184Scheme m) {tb : Fin m × Bool} (h : tb.2 = true ∨ sc.HasD tb.1) :
    ∃ r, s184rq sc r = tb :=
  ⟨Fintype.equivFin (S184Req sc) ⟨tb, h⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩

lemma s184_rq_mem (sc : S184Scheme m) (r : Fin (s184R sc)) :
    (s184rq sc r).2 = true ∨ sc.HasD (s184rq sc r).1 :=
  ((Fintype.equivFin (S184Req sc)).symm r).2

/-- The requirement `tb` applies to the point `u` (it lies in no cluster `c` with `c ↛ t`,
resp. `Y ↛ c`). -/
def s184App (RF : Option (Fin m) → Option (Fin m) → Prop) (ω : Fin m → Finset (Fin n))
    (u : Fin n) (tb : Fin m × Bool) : Prop :=
  ∀ c, u ∈ ω c → if tb.2 then RF (some c) (some tb.1) else RF (some tb.1) (some c)

/-- **The event `G_ω`**: (R1) and every requirement where it applies. -/
def s184Good (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (sc : S184Scheme m)
    (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s184A RF ω, x i = false) ∧
    ∀ u (r : Fin (s184R sc)), s184App RF ω u (s184rq sc r) →
      ∃ i ∈ s062H (s184rq sc) ω u r, x i = true

/-- **The data of Theorem 184** with sizes `k`. -/
noncomputable def s184D (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (sc : S184Scheme m) (n : ℕ) (k : Fin m → ℕ) : S062Data n m (s184R sc) where
  s := k
  a0 := sc.s
  rq := s184rq sc
  A := s184A RF
  Good := s184Good RF sc

section valid

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

lemma s184_mem_A {ω : Fin m → Finset (Fin n)} {u v : Fin n} :
    (u, v) ∈ s184A RF ω ↔ ∃ a b, ¬ RF (some a) (some b) ∧ u ∈ ω a ∧ v ∈ ω b := by
  simp [s184A, s184F, mem_biUnion, mem_product]

lemma s184_eq_of_mem {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {u : Fin n} {a b : Fin m} (ha : u ∈ ω a) (hb : u ∈ ω b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b h) ha hb

/-- The points that send no arrow into `P_t` are the clusters of `N_t`. -/
lemma s184_Z_iff {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s184Good RF sc ω x) (t : Fin m) (u : Fin n) :
    (∀ v ∈ ω t, x (u, v) = false) ↔ ∃ c, ¬ RF (some c) (some t) ∧ u ∈ ω c := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := s184_rq_surj sc (tb := (t, true)) (Or.inl rfl)
    have happ : s184App RF ω u (s184rq sc r) := by
      intro c hc'; rw [hr]; simp only [↓reduceIte]
      by_contra hn; exact hc c hn hc'
    obtain ⟨i, hi, hx⟩ := hG.2 u r happ
    simp only [s062H, hr, ↓reduceIte, mem_product, mem_singleton] at hi
    have := h i.2 hi.2
    rw [show i = (u, i.2) from Prod.ext hi.1 rfl, this] at hx
    exact Bool.false_ne_true hx
  · rintro ⟨c, hc, hu⟩ v hv
    exact hG.1 _ (s184_mem_A.2 ⟨c, t, hc, hu, hv⟩)

/-- The points that receive no arrow from `P_Y` (`Y` with a D-child). -/
lemma s184_D_iff {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s184Good RF sc ω x) {Y : Fin m} (hY : sc.HasD Y)
    (u : Fin n) :
    (∀ v ∈ ω Y, x (v, u) = false) ↔ ∃ c, ¬ RF (some Y) (some c) ∧ u ∈ ω c := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨r, hr⟩ := s184_rq_surj sc (tb := (Y, false)) (Or.inr hY)
    have happ : s184App RF ω u (s184rq sc r) := by
      intro c hc'; rw [hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hn; exact hc c hn hc'
    obtain ⟨i, hi, hx⟩ := hG.2 u r happ
    simp only [s062H, hr, Bool.false_eq_true, ↓reduceIte, mem_product, mem_singleton] at hi
    have := h i.1 hi.1
    rw [show i = (i.1, u) from Prod.ext rfl hi.2, this] at hx
    exact Bool.false_ne_true hx
  · rintro ⟨c, hc, hu⟩ v hv
    exact hG.1 _ (s184_mem_A.2 ⟨Y, c, hc, hv, hu⟩)

/-- **Lemma A(a)**: a good configuration is determined by its seed set. -/
theorem s184_uniq (hsc : S184IsScheme RF sc) {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) {x : Fin n × Fin n → Bool}
    (hG : s184Good RF sc ω x) (hG' : s184Good RF sc ω' x) (hs : ω sc.s = ω' sc.s) :
    ω = ω' := by
  classical
  funext t
  induction h : sc.dep t using Nat.strong_induction_on generalizing t with
  | _ d ih =>
  by_cases ht : t = sc.s
  · rw [ht]; exact hs
  have IH : ∀ c, (c = sc.s ∨ sc.dep c < sc.dep t) → ω c = ω' c := by
    rintro c (rfl | hc)
    · exact hs
    · exact ih _ (h ▸ hc) c rfl
  set Y := sc.par t with hYdef
  have hY : ω Y = ω' Y := IH Y (Or.inr (hsc.dep_lt ht))
  cases hz : sc.zk t
  · -- `t` is the D-child of `Y`
    have hD : sc.HasD Y := ⟨t, ht, rfl, hz⟩
    -- the other clusters `c` with `Y ↛ c` agree
    have hoth : ∀ c, c ≠ t → ¬ RF (some Y) (some c) → ω c = ω' c := by
      intro c hct hc
      rcases hsc.absent hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact IH c (Or.inl h2)
      · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct
      · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
        rw [h3]
    have key : ∀ (ω₀ : Fin m → Finset (Fin n)), ω₀ ∈ s062Cfg n k → s184Good RF sc ω₀ x →
        ω₀ t = univ.filter fun u => (∀ v ∈ ω₀ Y, x (v, u) = false) ∧
          ∀ c, c ≠ t → ¬ RF (some Y) (some c) → u ∉ ω₀ c := by
      intro ω₀ h₀ hG₀
      ext u
      simp only [mem_filter, mem_univ, true_and]
      rw [s184_D_iff h₀ hG₀ hD]
      constructor
      · intro hu
        refine ⟨⟨t, hsc.ownD ht hz, hu⟩, fun c hct _ hc => hct ?_⟩
        exact s184_eq_of_mem h₀ hc hu
      · rintro ⟨⟨c, hc, hu⟩, hno⟩
        by_cases hct : c = t
        · exact hct ▸ hu
        · exact absurd hu (hno c hct hc)
    rw [key ω hω hG, key ω' hω' hG', hY]
    congr 1; ext u
    refine and_congr_right fun _ => forall_congr' fun c => ?_
    refine forall_congr' fun hct => forall_congr' fun hc => ?_
    rw [hoth c hct hc]
  · -- `t` is the Z-child of `Y`
    have hoth : ∀ c, c ≠ t → ¬ RF (some c) (some Y) → ω c = ω' c := by
      intro c hct hc
      rcases hsc.absent hc with ⟨h1, -⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact IH c (Or.inl h1)
      · refine IH c (Or.inr ((hsc.dep_lt h1).trans_eq' ?_ |>.trans (hsc.dep_lt ht)))
        rw [h3]
      · exact absurd (hsc.uniq h1 ht (h3.trans hYdef) (h2.trans hz.symm)) hct
    have key : ∀ (ω₀ : Fin m → Finset (Fin n)), ω₀ ∈ s062Cfg n k → s184Good RF sc ω₀ x →
        ω₀ t = univ.filter fun u => (∀ v ∈ ω₀ Y, x (u, v) = false) ∧
          ∀ c, c ≠ t → ¬ RF (some c) (some Y) → u ∉ ω₀ c := by
      intro ω₀ h₀ hG₀
      ext u
      simp only [mem_filter, mem_univ, true_and]
      rw [s184_Z_iff h₀ hG₀ Y]
      constructor
      · intro hu
        refine ⟨⟨t, hsc.ownZ ht hz, hu⟩, fun c hct _ hc => hct ?_⟩
        exact s184_eq_of_mem h₀ hc hu
      · rintro ⟨⟨c, hc, hu⟩, hno⟩
        by_cases hct : c = t
        · exact hct ▸ hu
        · exact absurd hu (hno c hct hc)
    rw [key ω hω hG, key ω' hω' hG', hY]
    congr 1; ext u
    refine and_congr_right fun _ => forall_congr' fun c => ?_
    refine forall_congr' fun hct => forall_congr' fun hc => ?_
    rw [hoth c hct hc]

/-- **The configuration of a scheme is valid** (in the sense of `S062Data.Valid`). -/
theorem s184_valid (hsc : S184IsScheme RF sc) (n : ℕ) (k : Fin m → ℕ) :
    (s184D RF sc n k).Valid where
  rq_inj := s184_rq_inj sc
  A_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 hi
    exact mem_product.2 ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩
  ind_sub := by
    intro ω _ i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨hu, hv⟩ := mem_product.1 hi
    exact s184_mem_A.2 ⟨sc.s, sc.s, hsc.seed, hu, hv⟩
  good_A := fun ω _ x hG => hG.1
  good_E := by
    intro ω _ x hG v hv r
    refine hG.2 v r fun c hc => absurd (s062_sub_U ω c hc) hv
  uniq := fun ω hω ω' hω' x hG hG' hs => s184_uniq hsc hω hω' hG hG' hs
  close := by
    intro ω hω u hu w hw
    refine ⟨fun hU => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · obtain ⟨a, b, -, ha, -⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω a ha)
    · obtain ⟨a, b, -, -, hb⟩ := s184_mem_A.1 h
      exact hU (s062_sub_U ω b hb)
    · by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨a, b, hab, ha, hb⟩ := s184_mem_A.1 h1
      obtain ⟨a', b', hab', ha', hb'⟩ := s184_mem_A.1 h2
      have eb : b = sc.s := s184_eq_of_mem hω hb hw
      have ea' : a' = sc.s := s184_eq_of_mem hω ha' hw
      have eab : b' = a := s184_eq_of_mem hω hb' ha
      subst eb ea' eab
      have has : b' ≠ sc.s := fun h => hu (by rw [h] at ha; exact ha)
      rcases hsc.absent hab with ⟨h3, -⟩ | ⟨h3, -, -⟩ | ⟨-, h4, -⟩
      · exact has h3
      · exact h3 rfl
      rcases hsc.absent hab' with ⟨-, h5⟩ | ⟨-, h6, -⟩ | ⟨h7, -, -⟩
      · exact has h5
      · rw [h4] at h6; exact Bool.noConfusion h6
      · exact h7 rfl

/-- **Lemma A(b)** (with `G = ∅`): a good configuration with nonempty clusters gives a
partition, when every point has a successor outside the configuration and some point lies
outside it. -/
theorem s184_mapsOnto (hsc : S184IsScheme RF sc) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {x : Fin n × Fin n → Bool} (hG : s184Good RF sc ω x)
    (hne : ∀ t, (ω t).Nonempty) (hA : ∃ v, v ∉ s062U ω)
    (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  have hX : ∀ i j, i ≠ j → Disjoint (ω i) (ω j) := (s062_mem_cfg.1 hω).2
  have hnone : ∀ v, v ∉ s062U ω → s059toF ω v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω i hi)
  refine s059_mapsOnto_toF RF x ω hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hA
    exact ⟨v, fun i hi => hv (s062_sub_U ω i hi)⟩
  · intro u v h
    rcases hu : s059toF ω u with _ | a
    · rw [hu] at h; exact absurd (hsc.central _).1 h
    rcases hv : s059toF ω v with _ | b
    · rw [hv] at h; exact absurd (hsc.central _).2 h
    rw [hu, hv] at h
    exact hG.1 _ (s184_mem_A.2 ⟨a, b, h, (s059toF_eq_some hX u a).1 hu,
      (s059toF_eq_some hX v b).1 hv⟩)
  · intro u t ht
    rcases t with _ | c
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · obtain ⟨r, hr⟩ := s184_rq_surj sc (tb := (c, true)) (Or.inl rfl)
      have happ : s184App RF ω u (s184rq sc r) := by
        intro a ha
        rw [hr]
        rw [s059toF_some hX ha] at ht
        exact ht
      obtain ⟨i, hi, hx⟩ := hG.2 u r happ
      simp only [s062H, hr, ↓reduceIte, mem_product, mem_singleton] at hi
      refine ⟨i.2, s059toF_some hX hi.2, ?_⟩
      rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx

end valid

end Modal.Random
