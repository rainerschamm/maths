import Maths.Random.S207Lim

/-!
# S208/S210: the frames `F(E, λ, α, g)`, the marked sets, and the partition lemma

Source: `thesis/statements/208-a-frame-that-realises-t.md` (Lemma 2) and
`thesis/statements/210-sixteen-frames-by-an-independent-set.md` (the lemma), monograph chapter 12.

**The frames.** A parameter `P : Par` is `(aE, λ, α, g)`, with `aE = false` for `E = x₀₀` and
`aE = true` for `E = x₁₀`. The points of `Pt` are `w`, `j`, `u a` (`u₁, u₀`) and `o c a b`
(`o 1 a b = x_{ab}`, `o 0 a b = y_{ab}`; `o 1 1 1` is the central point `x = x₁₁`). The frame
`F(P)` (`RF P`) lives on the ten non-central points and `x`, i.e. on `Pt` minus the excluded point
`o 1 aE 0` (`E`). Its arrows (`rb`), as in the book:
* `w → w` iff `λ`, `w → j` iff `g`, `w ↛ u`, `w → o c a b` iff `c = 1`;
* `j → w` iff `α`, `j ↛ j, u`, `j → o`;
* every other point sees all of `u, o`; `u a → w` iff `a`, `o c a b → w` iff `a`; `u a → j`,
  `o c a b → j` iff `b`.
`F(aE = 0, λ = α = g = 0)` is the book's `𝓕_t` (19 absent arrows, checked in
`Maths/Statements/S208.lean`).

**The configuration.** For a set `S`, `w ∈ S`, `J = S \ {w}` and (if `g`) `j₀ ∈ J`, the event
`D` (`Dg`): the `k²` arrows inside `S` are as prescribed (`pres`: none inside `J`; `J → w` iff `α`;
`w → w` iff `λ`; `w → j₀` iff `g`, no other arrow from `w` into `J`), and no `v ∉ S` is excluded
(`excl`: `w → v`, `v → w` iff `aE`, and no arrow from `v` into `J`). For `P = 𝓕_t`'s parameters this
is the book's `D_{S,w}` of Theorem 207.

For `v ∉ S` the signature `sig v = (c, a, b, e)`: `w → v`; `v → w`; `v` has an arrow into `J`;
`v` receives an arrow from `J`. The clusters: `w`, `J`, and `cls (sig v)` (`U_a` if `c = e = 0`,
else `X_{ab}`/`Y_{ab}` as `o c a b`). `H` (`Hev`): (h1) every `v ∉ S` sees each of the nine
outside clusters; (h2) every point of `J` sees each cluster `o c a b`; (h3) every `v ∉ S` with
`c = e = 0` has an arrow into `J`.

`partition`: **the book's Lemma 2 / the lemma of Theorem 210**: on `D ∧ H`, with `|S| ≥ 2` and a
point outside `S`, the clusters are an `F(P)`-partition (a surjective p-morphism).
-/

namespace Modal.S208

open Modal.Random Modal.S207 Finset

/-- The parameters `(aE, λ, α, g)`; `aE = false` is `E = x₀₀`, `aE = true` is `E = x₁₀`. -/
structure Par where
  aE : Bool
  lam : Bool
  al : Bool
  g : Bool
  deriving DecidableEq

/-- The twelve labels; the frame uses eleven of them. -/
inductive Pt
  | w
  | j
  | u (a : Bool)
  | o (c a b : Bool)
  deriving DecidableEq, Fintype

/-- The arrows of `F(P)` on the labels. -/
def rb (P : Par) : Pt → Pt → Bool
  | .w, .w => P.lam
  | .w, .j => P.g
  | .w, .u _ => false
  | .w, .o c _ _ => c
  | .j, .w => P.al
  | .j, .j => false
  | .j, .u _ => false
  | .j, .o _ _ _ => true
  | .u a, .w => a
  | .u _, .j => true
  | .u _, .u _ => true
  | .u _, .o _ _ _ => true
  | .o _ a _, .w => a
  | .o _ _ b, .j => b
  | .o _ _ _, .u _ => true
  | .o _ _ _, .o _ _ _ => true

/-- The excluded label `E = o 1 aE 0`. -/
def Par.ex (P : Par) : Pt := .o true P.aE false

/-- The points of `F(P)`. -/
abbrev FPt (P : Par) := {p : Pt // p ≠ P.ex}

/-- The frame `F(P)`. -/
def RF (P : Par) (p q : FPt P) : Prop := rb P p.1 q.1 = true

instance (P : Par) : DecidableRel (RF P) := fun p q => by unfold RF; infer_instance

/-- The class of a signature `(c, a, b, e)`. -/
def cls (σ : Bool × Bool × Bool × Bool) : Pt :=
  if σ.1 = false ∧ σ.2.2.2 = false then .u σ.2.1 else .o σ.1 σ.2.1 σ.2.2.1

lemma rb_cls_w (P : Par) (σ : Bool × Bool × Bool × Bool) : rb P (cls σ) .w = σ.2.1 := by
  obtain ⟨c, a, b, e⟩ := σ; cases c <;> cases e <;> rfl

lemma rb_cls_j (P : Par) (σ : Bool × Bool × Bool × Bool) :
    rb P (cls σ) .j = (if σ.1 = false ∧ σ.2.2.2 = false then true else σ.2.2.1) := by
  obtain ⟨c, a, b, e⟩ := σ; cases c <;> cases e <;> rfl

lemma rb_cls_cls (P : Par) (σ τ : Bool × Bool × Bool × Bool) : rb P (cls σ) (cls τ) = true := by
  obtain ⟨c, a, b, e⟩ := σ; obtain ⟨c', a', b', e'⟩ := τ
  cases c <;> cases e <;> cases c' <;> cases e' <;> rfl

lemma cls_ne_w (σ : Bool × Bool × Bool × Bool) : cls σ ≠ .w := by
  obtain ⟨c, a, b, e⟩ := σ; cases c <;> cases e <;> simp [cls]

lemma cls_ne_j (σ : Bool × Bool × Bool × Bool) : cls σ ≠ .j := by
  obtain ⟨c, a, b, e⟩ := σ; cases c <;> cases e <;> simp [cls]

lemma cls_of_c (σ : Bool × Bool × Bool × Bool) (h : σ.1 = true) :
    cls σ = .o true σ.2.1 σ.2.2.1 := by
  obtain ⟨c, a, b, e⟩ := σ; simp only at h; subst h; simp [cls]

lemma cls_of_e (σ : Bool × Bool × Bool × Bool) (h : σ.2.2.2 = true) :
    cls σ = .o σ.1 σ.2.1 σ.2.2.1 := by
  obtain ⟨c, a, b, e⟩ := σ; simp only at h; subst h; simp [cls]

lemma cls_o_c {σ : Bool × Bool × Bool × Bool} {c a b : Bool} (h : cls σ = .o c a b) :
    σ.1 = c ∧ σ.2.1 = a ∧ σ.2.2.1 = b := by
  obtain ⟨c', a', b', e'⟩ := σ
  cases c' <;> cases e' <;> simp_all [cls]

lemma cls_u {σ : Bool × Bool × Bool × Bool} {a : Bool} (h : cls σ = .u a) :
    σ.1 = false ∧ σ.2.2.2 = false := by
  obtain ⟨c', a', b', e'⟩ := σ
  cases c' <;> cases e' <;> simp_all [cls]

/-- The signature with a given class `t ≠ w, j`: `u a ← (0, a, 1, 0)`, `o c a b ← (c, a, b, 1)`. -/
def rep : Pt → Bool × Bool × Bool × Bool
  | .w => (false, false, false, false)
  | .j => (false, false, false, false)
  | .u a => (false, a, true, false)
  | .o c a b => (c, a, b, true)

lemma cls_rep (t : Pt) (h1 : t ≠ .w) (h2 : t ≠ .j) : cls (rep t) = t := by
  cases t with
  | w => exact absurd rfl h1
  | j => exact absurd rfl h2
  | u a => simp [rep, cls]
  | o c a b => simp [rep, cls]

variable {n : ℕ}

section config

variable (P : Par) (S : Finset (Fin n)) (w j0 : Fin n)

/-- The prescribed arrows inside `S`. -/
def pres (u v : Fin n) : Bool :=
  if u = w then (if v = w then P.lam else (P.g && decide (v = j0))) else (P.al && decide (v = w))

/-- `A_σ`: the arrows inside `S` are as prescribed. -/
def Ain' (x : St n) : Prop := ∀ u ∈ S, ∀ v ∈ S, x (u, v) = pres P w j0 u v

/-- `v` is excluded. -/
def excl (v : Fin n) (x : St n) : Prop :=
  x (w, v) = true ∧ x (v, w) = P.aE ∧ ∀ s ∈ S.erase w, x (v, s) = false

/-- `D_σ`. -/
def Dg (x : St n) : Prop := Ain' P S w j0 x ∧ ∀ v ∈ Sᶜ, ¬ excl P S w v x

/-- The signature `(c, a, b, e)` of `v`. -/
def sig (v : Fin n) (x : St n) : Bool × Bool × Bool × Bool :=
  (x (w, v), x (v, w), decide (∃ s ∈ S.erase w, x (v, s) = true),
    decide (∃ s ∈ S.erase w, x (s, v) = true))

/-- The cluster map. -/
def fmap (x : St n) (v : Fin n) : Pt :=
  if v = w then .w else if v ∈ S then .j else cls (sig S w v x)

/-- (h1): every point outside `S` sees each of the nine outside clusters. -/
def H1 (x : St n) : Prop :=
  ∀ v ∈ Sᶜ, ∀ t : Pt, t ≠ .w → t ≠ .j → t ≠ P.ex → ∃ v', fmap S w x v' = t ∧ x (v, v') = true

/-- (h2): every point of `J` sees each cluster `o c a b`. -/
def H2 (x : St n) : Prop :=
  ∀ j' ∈ S.erase w, ∀ c a b : Bool, Pt.o c a b ≠ P.ex →
    ∃ v', fmap S w x v' = .o c a b ∧ x (j', v') = true

/-- (h3): every point outside `S` with `c = e = 0` has an arrow into `J`. -/
def H3 (x : St n) : Prop :=
  ∀ v ∈ Sᶜ, ¬ ((sig S w v x).1 = false ∧ (sig S w v x).2.2.1 = false ∧
      (sig S w v x).2.2.2 = false)

/-- `H_σ`: (h1), (h2), (h3). -/
def Hev (x : St n) : Prop := H1 P S w x ∧ H2 P S w x ∧ H3 S w x

end config

/-! ## The partition lemma -/

section partition

variable {P : Par} {S : Finset (Fin n)} {w j0 : Fin n} {x : St n}

lemma excl_iff_sig {v : Fin n} :
    excl P S w v x ↔ (sig S w v x).1 = true ∧ (sig S w v x).2.1 = P.aE ∧
      (sig S w v x).2.2.1 = false := by
  simp only [excl, sig, decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]

lemma fmap_of_notMem {v : Fin n} (hv : v ∉ S) (hw : w ∈ S) :
    fmap S w x v = cls (sig S w v x) := by
  have : v ≠ w := fun h => hv (h ▸ hw)
  simp [fmap, this, hv]

lemma fmap_ne_ex (hD : Dg P S w j0 x) (v : Fin n) : fmap S w x v ≠ P.ex := by
  unfold fmap
  split_ifs with h1 h2
  · simp [Par.ex]
  · simp [Par.ex]
  · intro h
    obtain ⟨hc, ha, hb⟩ := cls_o_c h
    exact hD.2 v (mem_compl.2 h2) (excl_iff_sig.2 ⟨hc, ha, hb⟩)

lemma fmap_notMem {v : Fin n} {t : Pt} (h : fmap S w x v = t) (h1 : t ≠ .w) (h2 : t ≠ .j) :
    v ∉ S := by
  intro hv
  unfold fmap at h
  split_ifs at h with h3
  · exact h1 h.symm
  · exact h2 h.symm

/-- **Lemma 2 of Theorem 208 / the lemma of Theorem 210.** -/
theorem partition (hw : w ∈ S) (hk : 2 ≤ S.card) (hj0 : P.g = true → j0 ∈ S.erase w)
    (hout : ∃ v, v ∉ S) (hD : Dg P S w j0 x) (hH : Hev P S w x) : MapsOnto (Rx x) (RF P) := by
  obtain ⟨hA, hB⟩ := hD
  obtain ⟨h1, h2, h3⟩ := hH
  obtain ⟨v0, hv0⟩ := hout
  have hD : Dg P S w j0 x := ⟨hA, hB⟩
  have hJ : (S.erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hw]; omega
  obtain ⟨j1, hj1⟩ := hJ
  have hj1S : j1 ∈ S := mem_of_mem_erase hj1
  have hj1w : j1 ≠ w := ne_of_mem_erase hj1
  -- outside clusters are hit
  have hhit : ∀ t : Pt, t ≠ .w → t ≠ .j → t ≠ P.ex → ∃ v', fmap S w x v' = t :=
    fun t a b c => by
      obtain ⟨v', hv', -⟩ := h1 v0 (mem_compl.2 hv0) t a b c
      exact ⟨v', hv'⟩
  have fj : ∀ v ∈ S.erase w, fmap S w x v = .j := fun v hv => by
    simp [fmap, ne_of_mem_erase hv, mem_of_mem_erase hv]
  have fw : fmap S w x w = .w := by simp [fmap]
  refine ⟨fun v => ⟨fmap S w x v, fmap_ne_ex hD v⟩, ?_, ⟨?_, ?_⟩⟩
  · -- surjective
    rintro ⟨t, ht⟩
    by_cases htw : t = .w
    · subst htw; exact ⟨w, Subtype.ext fw⟩
    by_cases htj : t = .j
    · subst htj; exact ⟨j1, Subtype.ext (fj j1 hj1)⟩
    obtain ⟨v', hv'⟩ := hhit t htw htj ht
    exact ⟨v', Subtype.ext hv'⟩
  · -- forth
    intro v v' hvv'
    simp only [RF, Rx] at hvv' ⊢
    by_cases hvw : v = w
    · subst hvw
      rw [fw]
      by_cases hv'w : v' = v
      · subst hv'w; rw [fw]; have := hA _ hw _ hw; simp [pres] at this
        show P.lam = true; rw [← this, hvv']
      by_cases hv'S : v' ∈ S
      · rw [fj v' (mem_erase.2 ⟨hv'w, hv'S⟩)]
        have := hA _ hw _ hv'S
        simp only [pres, ↓reduceIte, hv'w] at this
        rw [hvv'] at this
        show P.g = true
        revert this; cases P.g <;> simp
      · rw [fmap_of_notMem hv'S hw, cls_of_c _ (by simpa [sig] using hvv')]
        rfl
    by_cases hvS : v ∈ S
    · rw [fj v (mem_erase.2 ⟨hvw, hvS⟩)]
      by_cases hv'w : v' = w
      · subst hv'w; rw [fw]
        have := hA _ hvS _ hw
        simp only [pres, hvw, ↓reduceIte, decide_true, Bool.and_true] at this
        rw [hvv'] at this; simp [rb, ← this]
      by_cases hv'S : v' ∈ S
      · have := hA _ hvS _ hv'S
        simp only [pres, hvw, hv'w, ↓reduceIte, decide_false, Bool.and_false] at this
        rw [hvv'] at this; exact absurd this (by simp)
      · rw [fmap_of_notMem hv'S hw, cls_of_e _ (by
          simp only [sig, decide_eq_true_eq]; exact ⟨v, mem_erase.2 ⟨hvw, hvS⟩, hvv'⟩)]
        rfl
    · rw [fmap_of_notMem hvS hw]
      by_cases hv'w : v' = w
      · subst hv'w; rw [fw, rb_cls_w]; simpa [sig] using hvv'
      by_cases hv'S : v' ∈ S
      · rw [fj v' (mem_erase.2 ⟨hv'w, hv'S⟩), rb_cls_j]
        split_ifs
        · rfl
        · simp only [sig, decide_eq_true_eq]; exact ⟨v', mem_erase.2 ⟨hv'w, hv'S⟩, hvv'⟩
      · rw [fmap_of_notMem hv'S hw, rb_cls_cls]
  · -- back
    rintro v ⟨t, ht⟩ hvt
    simp only [RF] at hvt
    simp only [Rx, Subtype.ext_iff]
    by_cases hvw : v = w
    · subst hvw
      rw [fw] at hvt
      cases t with
      | w => exact ⟨v, by have := hA _ hw _ hw; simp [pres] at this; rw [this]; exact hvt, fw⟩
      | j =>
        have hg : P.g = true := hvt
        have hj := hj0 hg
        refine ⟨j0, ?_, fj j0 hj⟩
        have := hA _ hw _ (mem_of_mem_erase hj)
        simp only [pres, ↓reduceIte, ne_of_mem_erase hj, hg, decide_true, Bool.and_true] at this
        exact this
      | u a => exact absurd hvt (by simp [rb])
      | o c a b =>
        have hc : c = true := hvt
        subst hc
        obtain ⟨v', hv'⟩ := hhit _ (by simp) (by simp) ht
        refine ⟨v', ?_, hv'⟩
        have hv'S := fmap_notMem hv' (by simp) (by simp)
        rw [fmap_of_notMem hv'S hw] at hv'
        have := (cls_o_c hv').1
        simpa [sig] using this
    by_cases hvS : v ∈ S
    · have hvJ : v ∈ S.erase w := mem_erase.2 ⟨hvw, hvS⟩
      rw [fj v hvJ] at hvt
      cases t with
      | w =>
        refine ⟨w, ?_, fw⟩
        have := hA _ hvS _ hw
        simp only [pres, hvw, ↓reduceIte, decide_true, Bool.and_true] at this
        rw [this]; exact hvt
      | j => exact absurd hvt (by simp [rb])
      | u a => exact absurd hvt (by simp [rb])
      | o c a b =>
        obtain ⟨v', hv', hx⟩ := h2 v hvJ c a b ht
        exact ⟨v', hx, hv'⟩
    · rw [fmap_of_notMem hvS hw] at hvt
      by_cases htw : t = .w
      · subst htw
        rw [rb_cls_w] at hvt
        exact ⟨w, by simpa [sig] using hvt, fw⟩
      by_cases htj : t = .j
      · subst htj
        rw [rb_cls_j] at hvt
        have hb : (sig S w v x).2.2.1 = true := by
          split_ifs at hvt with hce
          · by_contra hb
            exact h3 v (mem_compl.2 hvS) ⟨hce.1, by simpa using hb, hce.2⟩
          · exact hvt
        simp only [sig, decide_eq_true_eq] at hb
        obtain ⟨s, hs, hxs⟩ := hb
        exact ⟨s, hxs, fj s hs⟩
      obtain ⟨v', hv', hx⟩ := h1 v (mem_compl.2 hvS) t htw htj ht
      exact ⟨v', hx, hv'⟩

end partition

end Modal.S208
