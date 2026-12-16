import Maths.Random.GenSM30191
import Maths.Random.S184Defs

/-!
# S186 (general), part 1: schemes with one choice and their configurations

Monograph chapter 6 (`\stno{186}`), statement file `186-determined-schemes-with-one-choice.md`.

A *scheme with one choice* (`S186gScheme`) is a plain determined scheme (`S184Scheme`: seed `s`,
kinds `zk`, sources `par`, depth `dep`) with one exception to uniqueness: the chosen point `c`
and, if `u = some u₀`, the remainder leaf `u₀` are both children of the same kind of
`Y = par c` (the book's `r = 1`); if `u = none` the kind is `D` and the rest of `D(P_Y)` is a
set `Q` of points of the bulk (the book's `r = 0`, as in Theorem 77). The children of `c` are
leaves. Leaf groups (`r ≥ 2`, or groups elsewhere) are **not** covered.

Configurations: `ω : Fin (m+1) → Finset (Fin n)`, the cluster of the frame point `t` being
`ω t.castSucc` and `Q = ω (Fin.last m)` (empty when `u ≠ none`). The forbidden arrows are those
of the extended frame `s186gRF` (the frame on `Fin (m+1)` with the only extra absent arrow
`Y ↛ Q` when `u = none`); the requirements are (R2) for every frame point `t` and (R3) for every
`t` with a `D`-child, where they apply (no requirement into `Q`). `s186gSpec` is the `GenSM`
specification, `s186gG` its good event, `s186gW` the number of good configurations.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}

/-- **A scheme with one choice.** -/
structure S186gScheme (m : ℕ) where
  sc : S184Scheme m
  c : Fin m
  u : Option (Fin m)

namespace S186gScheme

variable (ch : S186gScheme m)

/-- The source of the chosen point. -/
def Y : Fin m := ch.sc.par ch.c

/-- `t` is a child of `c`. -/
def ChildC (t : Fin m) : Prop := t ≠ ch.sc.s ∧ ch.sc.par t = ch.c

/-- `t` is in the part that the choice of `c` decides: `c`, its children, the remainder leaf. -/
def InSub (t : Fin m) : Prop := t = ch.c ∨ ch.ChildC t ∨ ch.u = some t

instance : DecidablePred ch.ChildC := fun t => by unfold ChildC; infer_instance
instance : DecidablePred ch.InSub := fun t => by unfold InSub; infer_instance

end S186gScheme

/-- The condition on the remainder. -/
def S186gRem (ch : S186gScheme m) : Prop :=
  match ch.u with
  | none => ch.sc.zk ch.c = false
  | some u₀ => u₀ ≠ ch.sc.s ∧ u₀ ≠ ch.c ∧ ch.sc.par u₀ = ch.sc.par ch.c ∧
      ch.sc.zk u₀ = ch.sc.zk ch.c ∧ ∀ w, w ≠ ch.sc.s → ch.sc.par w ≠ u₀

instance (ch : S186gScheme m) : Decidable (S186gRem ch) := by
  unfold S186gRem; split <;> infer_instance

/-- **The conditions on a scheme with one choice** (the book's definition, without groups). -/
def S186gIs (RF : Option (Fin m) → Option (Fin m) → Prop) (ch : S186gScheme m) : Prop :=
  (∀ a, RF none a ∧ RF a none) ∧
  ¬ RF (some ch.sc.s) (some ch.sc.s) ∧
  (∀ t, t ≠ ch.sc.s → RF (some t) (some t)) ∧
  (∀ t, t ≠ ch.sc.s → ch.sc.dep (ch.sc.par t) < ch.sc.dep t) ∧
  (∀ t, t ≠ ch.sc.s → (ch.sc.zk t = true → ¬ RF (some t) (some (ch.sc.par t))) ∧
    (ch.sc.zk t = false → ¬ RF (some (ch.sc.par t)) (some t))) ∧
  (∀ t w, t ≠ ch.sc.s → w ≠ ch.sc.s → ch.sc.par t = ch.sc.par w → ch.sc.zk t = ch.sc.zk w →
    t = w ∨ (t = ch.c ∧ ch.u = some w) ∨ (ch.u = some t ∧ w = ch.c)) ∧
  (∀ a b, ¬ RF (some a) (some b) → (a = ch.sc.s ∧ b = ch.sc.s) ∨
    (b ≠ ch.sc.s ∧ ch.sc.zk b = false ∧ ch.sc.par b = a) ∨
    (a ≠ ch.sc.s ∧ ch.sc.zk a = true ∧ ch.sc.par a = b)) ∧
  ch.c ≠ ch.sc.s ∧
  (∀ t w, t ≠ ch.sc.s → ch.sc.par t = ch.c → w ≠ ch.sc.s → ch.sc.par w ≠ t) ∧
  S186gRem ch

instance (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (ch : S186gScheme m) :
    Decidable (S186gIs RF ch) := by
  unfold S186gIs
  repeat' (first | exact inferInstance | refine @instDecidableAnd _ _ ?_ ?_)

section scheme

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m}

lemma S186gIs.central (h : S186gIs RF ch) (a) : RF none a ∧ RF a none := h.1 a
lemma S186gIs.seed (h : S186gIs RF ch) : ¬ RF (some ch.sc.s) (some ch.sc.s) := h.2.1
lemma S186gIs.dep_lt (h : S186gIs RF ch) {t} (ht : t ≠ ch.sc.s) :
    ch.sc.dep (ch.sc.par t) < ch.sc.dep t := h.2.2.2.1 t ht
lemma S186gIs.ownZ (h : S186gIs RF ch) {t} (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = true) :
    ¬ RF (some t) (some (ch.sc.par t)) := (h.2.2.2.2.1 t ht).1 hz
lemma S186gIs.ownD (h : S186gIs RF ch) {t} (ht : t ≠ ch.sc.s) (hz : ch.sc.zk t = false) :
    ¬ RF (some (ch.sc.par t)) (some t) := (h.2.2.2.2.1 t ht).2 hz
lemma S186gIs.uniq (h : S186gIs RF ch) {t w} (ht : t ≠ ch.sc.s) (hw : w ≠ ch.sc.s)
    (hp : ch.sc.par t = ch.sc.par w) (hz : ch.sc.zk t = ch.sc.zk w) :
    t = w ∨ (t = ch.c ∧ ch.u = some w) ∨ (ch.u = some t ∧ w = ch.c) :=
  h.2.2.2.2.2.1 t w ht hw hp hz
lemma S186gIs.absent (h : S186gIs RF ch) {a b} (hab : ¬ RF (some a) (some b)) :
    (a = ch.sc.s ∧ b = ch.sc.s) ∨ (b ≠ ch.sc.s ∧ ch.sc.zk b = false ∧ ch.sc.par b = a) ∨
      (a ≠ ch.sc.s ∧ ch.sc.zk a = true ∧ ch.sc.par a = b) := h.2.2.2.2.2.2.1 a b hab
lemma S186gIs.c_ne (h : S186gIs RF ch) : ch.c ≠ ch.sc.s := h.2.2.2.2.2.2.2.1
lemma S186gIs.leafC (h : S186gIs RF ch) {t w} (ht : t ≠ ch.sc.s) (hpt : ch.sc.par t = ch.c)
    (hw : w ≠ ch.sc.s) : ch.sc.par w ≠ t := h.2.2.2.2.2.2.2.2.1 t w ht hpt hw
lemma S186gIs.rem (h : S186gIs RF ch) : S186gRem ch := h.2.2.2.2.2.2.2.2.2

lemma S186gIs.zk_none (h : S186gIs RF ch) (hu : ch.u = none) : ch.sc.zk ch.c = false := by
  have := h.rem; unfold S186gRem at this; rw [hu] at this; exact this

lemma S186gIs.rem_some (h : S186gIs RF ch) {u₀ : Fin m} (hu : ch.u = some u₀) :
    u₀ ≠ ch.sc.s ∧ u₀ ≠ ch.c ∧ ch.sc.par u₀ = ch.sc.par ch.c ∧
      ch.sc.zk u₀ = ch.sc.zk ch.c ∧ ∀ w, w ≠ ch.sc.s → ch.sc.par w ≠ u₀ := by
  have := h.rem; unfold S186gRem at this; rw [hu] at this; exact this

lemma S186gIs.Y_ne_c (h : S186gIs RF ch) : ch.Y ≠ ch.c := fun e => by
  have := h.dep_lt h.c_ne
  unfold S186gScheme.Y at e; rw [e] at this; exact lt_irrefl _ this

end scheme

/-! ## Cluster indices and the extended frame -/

/-- The frame point of a cluster index (`none` for `Q`). -/
def s186gLift (a : Fin (m + 1)) : Option (Fin m) :=
  if h : (a : ℕ) < m then some ⟨a, h⟩ else none

@[simp] lemma s186g_lift_cs (t : Fin m) : s186gLift t.castSucc = some t := by
  simp [s186gLift]

@[simp] lemma s186g_lift_last : s186gLift (Fin.last m) = none := by
  simp [s186gLift]

lemma s186g_cases (a : Fin (m + 1)) : (∃ t : Fin m, a = t.castSucc) ∨ a = Fin.last m := by
  by_cases h : (a : ℕ) < m
  · exact Or.inl ⟨⟨a, h⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by have := a.2; simp; omega))

lemma s186g_cs_ne_last (t : Fin m) : t.castSucc ≠ Fin.last m := Fin.castSucc_ne_last t

/-- **The extended frame**: the frame on the clusters, with `Y ↛ Q` when `u = none`. -/
def s186gRF (RF : Option (Fin m) → Option (Fin m) → Prop) (ch : S186gScheme m) :
    Option (Fin (m + 1)) → Option (Fin (m + 1)) → Prop
  | some a, some b =>
      match s186gLift a, s186gLift b with
      | some a', some b' => RF (some a') (some b')
      | some a', none => ¬ (ch.u = none ∧ a' = ch.Y)
      | none, _ => True
  | _, _ => True

instance (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (ch : S186gScheme m) :
    DecidableRel (s186gRF RF ch) := fun a b => by
  unfold s186gRF
  split
  · split <;> infer_instance
  · infer_instance

section rf

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {ch : S186gScheme m}

@[simp] lemma s186g_rf_cs (a b : Fin m) :
    s186gRF RF ch (some a.castSucc) (some b.castSucc) ↔ RF (some a) (some b) := by
  simp [s186gRF]

@[simp] lemma s186g_rf_csQ (a : Fin m) :
    s186gRF RF ch (some a.castSucc) (some (Fin.last m)) ↔ ¬ (ch.u = none ∧ a = ch.Y) := by
  simp [s186gRF]

@[simp] lemma s186g_rf_Q (b : Fin (m + 1)) : s186gRF RF ch (some (Fin.last m)) (some b) := by
  simp only [s186gRF, s186g_lift_last]

/-- The absent arrows of the extended frame. -/
lemma s186g_absent {a b : Fin (m + 1)}
    (hab : ¬ s186gRF RF ch (some a) (some b)) :
    (∃ a' b', a = a'.castSucc ∧ b = b'.castSucc ∧ ¬ RF (some a') (some b')) ∨
      (ch.u = none ∧ a = ch.Y.castSucc ∧ b = Fin.last m) := by
  rcases s186g_cases a with ⟨a', rfl⟩ | rfl
  · rcases s186g_cases b with ⟨b', rfl⟩ | rfl
    · exact Or.inl ⟨a', b', rfl, rfl, by simpa using hab⟩
    · simp only [s186g_rf_csQ, not_not] at hab
      exact Or.inr ⟨hab.1, by rw [hab.2], rfl⟩
  · exact absurd (s186g_rf_Q b) hab

end rf

/-! ## Configurations: forbidden arrows, requirements, the good event -/

/-- The cluster of the remainder: `u₀` or `Q`. -/
def s186gRi (ch : S186gScheme m) : Fin (m + 1) :=
  match ch.u with
  | some u₀ => u₀.castSucc
  | none => Fin.last m

/-- The source set `X = c ∪ remainder ∪ Q`. -/
def s186gX (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) : Finset (Fin n) :=
  ω ch.c.castSucc ∪ ω (s186gRi ch) ∪ ω (Fin.last m)

/-- The forbidden arrows of a configuration. -/
abbrev s186gA (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  s184A (s186gRF RF ch) ω

/-- The exempt set of (R2) for `t`: the clusters `a ↛ t`. -/
def s186gNin (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) (t : Fin m) : Finset (Fin n) :=
  (univ.filter fun a : Fin (m + 1) => ¬ s186gRF RF ch (some a) (some t.castSucc)).biUnion ω

/-- The exempt set of (R3) for `t`: the clusters `t ↛ a`. -/
def s186gNout (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) (t : Fin m) : Finset (Fin n) :=
  (univ.filter fun a : Fin (m + 1) => ¬ s186gRF RF ch (some t.castSucc) (some a)).biUnion ω

/-- The requirements: `inl t` is (R2) for `t`, `inr t` is (R3) for `t` (vacuous, exempt set
`univ`, if `t` has no `D`-child). -/
def s186gReq (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) : Fin m ⊕ Fin m → Req n
  | .inl t => ⟨true, ω t.castSucc, s186gNin RF ch ω t⟩
  | .inr t => ⟨false, ω t.castSucc, if ch.sc.HasD t then s186gNout RF ch ω t else univ⟩

/-- **The specification of `G_ω`.** -/
def s186gSpec (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s186gA RF ch ω
  R := m + m
  req r := s186gReq RF ch ω (finSumFinEquiv.symm r)

lemma s186g_valid (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) : (s186gSpec RF ch ω).Valid where
  pos_sub := empty_subset _
  neg_sub := by
    intro i hi
    obtain ⟨u, v⟩ := i
    obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 hi
    exact mem_product.2 ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩
  X_sub r := by
    simp only [s186gSpec]
    rcases finSumFinEquiv.symm r with t | t <;> exact s062_sub_U ω _
  disj := disjoint_empty_left _

/-- **The good event.** -/
def s186gG (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s186gSpec RF ch ω).Holds x

/-- **`W`**: the number of good configurations with sizes `k`. -/
noncomputable def s186gW (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n k) (fun _ => 1) (s186gG RF ch) x

section good

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-- A good configuration has no forbidden arrow. -/
lemma s186g_neg {ω : Fin (m + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s186gG RF ch ω x) {i : Fin n × Fin n} (hi : i ∈ s186gA RF ch ω) : x i = false :=
  h.1.2 i hi

/-- (R2) at a point outside the exempt set. -/
lemma s186g_R2 {ω : Fin (m + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s186gG RF ch ω x) (t : Fin m) (u : Fin n) (hu : u ∉ s186gNin RF ch ω t) :
    ∃ w ∈ ω t.castSucc, x (u, w) = true := by
  have := h.2 u (finSumFinEquiv (.inl t)) (mem_filter.2 ⟨mem_univ _, by
    simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq]; exact hu⟩)
  simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq] at this
  obtain ⟨⟨a, b⟩, hi, hx⟩ := this
  simp only [Req.H, ite_true, mem_product, mem_singleton] at hi
  obtain ⟨rfl, hb⟩ := hi
  exact ⟨b, hb, hx⟩

/-- (R3) at a point outside the exempt set. -/
lemma s186g_R3 {ω : Fin (m + 1) → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : s186gG RF ch ω x) {t : Fin m} (ht : ch.sc.HasD t) (u : Fin n)
    (hu : u ∉ s186gNout RF ch ω t) : ∃ w ∈ ω t.castSucc, x (w, u) = true := by
  have := h.2 u (finSumFinEquiv (.inr t)) (mem_filter.2 ⟨mem_univ _, by
    simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq, ht, ite_true]; exact hu⟩)
  simp only [s186gSpec, Equiv.symm_apply_apply, s186gReq] at this
  obtain ⟨⟨a, b⟩, hi, hx⟩ := this
  simp only [Req.H, Bool.false_eq_true, ite_false, mem_product, mem_singleton] at hi
  obtain ⟨ha, rfl⟩ := hi
  exact ⟨a, ha, hx⟩

lemma s186g_mem_Nin {ω : Fin (m + 1) → Finset (Fin n)} {t : Fin m} {u : Fin n} :
    u ∈ s186gNin RF ch ω t ↔ ∃ a, ¬ s186gRF RF ch (some a) (some t.castSucc) ∧ u ∈ ω a := by
  simp [s186gNin]

lemma s186g_mem_Nout {ω : Fin (m + 1) → Finset (Fin n)} {t : Fin m} {u : Fin n} :
    u ∈ s186gNout RF ch ω t ↔ ∃ a, ¬ s186gRF RF ch (some t.castSucc) (some a) ∧ u ∈ ω a := by
  simp [s186gNout]

lemma s186g_eq_of_mem {k : Fin (m + 1) → ℕ} {ω : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {u : Fin n} {a b : Fin (m + 1)} (ha : u ∈ ω a) (hb : u ∈ ω b) :
    a = b := by
  by_contra h
  exact Finset.disjoint_left.1 ((s062_mem_cfg.1 hω).2 a b h) ha hb

/-- The points that send no arrow into `P_t` are the clusters `a ↛ t`. -/
lemma s186g_Z_iff {ω : Fin (m + 1) → Finset (Fin n)}
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) (t : Fin m) (u : Fin n) :
    (∀ v ∈ ω t.castSucc, x (u, v) = false) ↔
      ∃ a, ¬ s186gRF RF ch (some a) (some t.castSucc) ∧ u ∈ ω a := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨w, hw, hx⟩ := s186g_R2 hG t u (fun hu => hc (s186g_mem_Nin.1 hu))
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  · rintro ⟨a, ha, hu⟩ v hv
    exact s186g_neg hG (s184_mem_A.2 ⟨a, t.castSucc, ha, hu, hv⟩)

/-- The points that receive no arrow from `P_t` (`t` with a `D`-child). -/
lemma s186g_D_iff {ω : Fin (m + 1) → Finset (Fin n)}
    {x : Fin n × Fin n → Bool} (hG : s186gG RF ch ω x) {t : Fin m} (ht : ch.sc.HasD t)
    (u : Fin n) :
    (∀ v ∈ ω t.castSucc, x (v, u) = false) ↔
      ∃ a, ¬ s186gRF RF ch (some t.castSucc) (some a) ∧ u ∈ ω a := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨w, hw, hx⟩ := s186g_R3 hG ht u (fun hu => hc (s186g_mem_Nout.1 hu))
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  · rintro ⟨a, ha, hu⟩ v hv
    exact s186g_neg hG (s184_mem_A.2 ⟨t.castSucc, a, ha, hv, hu⟩)

end good

end Modal.GenSM
