import Maths.Random.S224Thm
import Maths.Random.S227Main

/-!
# S227C: the frame `𝓕''_{Σ,θ}` of Theorem 227(c) for abstract data, and the partition lemma

Source: `thesis/statements/227-*.md`, part (c); monograph chapter 14 (`\stno{227}`).

For the abstract data `e : Dat7 ι` of Theorem 227 and `θ > 0` the frame has the points (`PtC ι`,
valid ones `validC e θ`):

* `role j`, `part I`, `ecl o` as in Theorem 224's frame (`Maths/Random/S224Frame.lean`);
* `wcl o` for every profile `o` (the book's `W_A`: the points of `W` that see exactly the roles
  in `o`);
* `blk K o M N` (the book's `V_{K,A,M}`): `K` a non-empty set of parts, `o` a profile, `M` a set
  of classes `N_π` and `N` a set of classes `W_o` that are missed, with
  `δ(K, M, N) = 1 - |K|/q + θ ω'(M) + θ ω_W(N) < 1`, where `ω_W(o)` (`ww`) is the share of the
  patterns `(o, i)` without an arrow from an excluded role (`= 2^{-e-|P|}`).

The arrows (`arrC`) are Theorem 224's table with the book's additions: no part sends an arrow to
a class `W_o`; a role sends arrows into `W_o` iff it is not excluded; a class `W_o` sends arrows
into every part, to the roles of `o`, to every class and every bulk label; a class `N_π` sends
arrows into every `W_o`; a bulk label sends arrows into `W_o` iff `o ∉ N`.

`HevC`: the additional conditions on a configuration (with `D_Z`, the good events `Good7` of
Theorem 227 and the event `H_Z` of Theorem 224) under which the clusters are a partition
(`partitionC`), and then the point `r` of the frame has the type `(col r, Tcomp)` (`of_configC`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227C

open Modal.S223 Modal.S224 Modal.S227 Modal.Random Modal.S236 Finset
open Modal.S207 (Rx)

/-- The labels of the points. -/
inductive PtC (ι : Type*)
  | role (j : ι)
  | part (I : ι → Bool)
  | ecl (o : ι → Bool)
  | wcl (o : ι → Bool)
  | blk (K : Finset (ι → Bool)) (o : ι → Bool) (M N : Finset (ι → Bool))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels as a sum type. -/
def PtC.equiv : PtC ι ≃ ι ⊕ (ι → Bool) ⊕ (ι → Bool) ⊕ (ι → Bool) ⊕
    (Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool) × Finset (ι → Bool)) where
  toFun
    | .role j => .inl j
    | .part I => .inr (.inl I)
    | .ecl o => .inr (.inr (.inl o))
    | .wcl o => .inr (.inr (.inr (.inl o)))
    | .blk K o M N => .inr (.inr (.inr (.inr (K, o, M, N))))
  invFun
    | .inl j => .role j
    | .inr (.inl I) => .part I
    | .inr (.inr (.inl o)) => .ecl o
    | .inr (.inr (.inr (.inl o))) => .wcl o
    | .inr (.inr (.inr (.inr (K, o, M, N)))) => .blk K o M N
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with j | I | o | o | ⟨K, o, M, N⟩ <;> rfl

noncomputable instance : DecidableEq (PtC ι) := Classical.decEq _
noncomputable instance : Fintype (PtC ι) := Fintype.ofEquiv _ PtC.equiv.symm

variable (e : Dat7 ι)

/-- The weight `ω_W(o)` of the class `W_o`: the share of the patterns `(o, i)` without an arrow
from an excluded role. -/
noncomputable def ww (o : ι → Bool) : ℝ :=
  shareP (fun o' i => o' = o ∧ ∀ j, e.exc j = true → i j = false)

/-- `ω_W(N)`. -/
noncomputable def wW (N : Finset (ι → Bool)) : ℝ := ∑ o ∈ N, ww e o

/-- `δ(K, M, N) = (q - |K|)/q + θ ω'(M) + θ ω_W(N)`. -/
noncomputable def delC (θ : ℝ) (K M N : Finset (ι → Bool)) : ℝ :=
  del e.d θ K M + θ * wW e N

/-- A bulk label is admissible. -/
def vBlkC (θ : ℝ) (K M N : Finset (ι → Bool)) : Prop :=
  K.Nonempty ∧ K ⊆ parts e.d ∧ M ⊆ Pi e.d ∧ delC e θ K M N < 1

/-- The admissible labels. -/
def validC (θ : ℝ) : PtC ι → Prop
  | .role _ => True
  | .part I => vPart e.d I
  | .ecl o => o ∈ Pi e.d
  | .wcl _ => True
  | .blk K _ M N => vBlkC e θ K M N

/-- Genericity of `θ`: `δ(K, M, N) ≠ 1`. -/
def GenericC (θ : ℝ) : Prop :=
  ∀ K M N : Finset (ι → Bool), K.Nonempty → K ⊆ parts e.d → M ⊆ Pi e.d → delC e θ K M N ≠ 1

/-- The arrows. -/
def arrC : PtC ι → PtC ι → Bool
  | .role j, .role j' => e.d.A j j'
  | .role j, .part _ => !e.d.cout j
  | .role j, .ecl o => decide (∃ i, e.d.forb o i = false ∧ i j = true)
  | .role j, .wcl _ => !e.exc j
  | .role _, .blk _ _ _ _ => true
  | .part I, .role j => I j
  | .part _, .part _ => false
  | .part _, .ecl _ => true
  | .part _, .wcl _ => false
  | .part _, .blk _ _ _ _ => true
  | .ecl o, .role j => o j
  | .ecl _, .part _ => false
  | .ecl _, .ecl _ => true
  | .ecl _, .wcl _ => true
  | .ecl _, .blk _ _ _ _ => true
  | .wcl o, .role j => o j
  | .wcl _, .part _ => true
  | .wcl _, .ecl _ => true
  | .wcl _, .wcl _ => true
  | .wcl _, .blk _ _ _ _ => true
  | .blk _ o _ _, .role j => o j
  | .blk K _ _ _, .part I => decide (I ∈ K)
  | .blk _ _ M _, .ecl π => decide (π ∉ M)
  | .blk _ _ _ N, .wcl o => decide (o ∉ N)
  | .blk _ _ _ _, .blk _ _ _ _ => true

/-- The points of `𝓕''_{Σ,θ}`. -/
abbrev FPtC (θ : ℝ) := {p : PtC ι // validC e θ p}

noncomputable instance (θ : ℝ) : Fintype (FPtC e θ) := by
  classical infer_instance

/-- The frame `𝓕''_{Σ,θ}`. -/
def RFC (θ : ℝ) (p p' : FPtC e θ) : Prop := arrC e p.1 p'.1 = true

/-- The colour of a label: `1` at the parts, at the classes `W_o` and at the roles of colour 1. -/
def colC : PtC ι → Bool
  | .role j => e.d.col j
  | .part _ => true
  | .wcl _ => true
  | _ => false

/-- The valuation of (c). -/
def VFC (θ : ℝ) : ℕ → Set (FPtC e θ) := fun _ => {p | colC e p.1 = true}

lemma wW_empty : wW e ∅ = 0 := by simp [wW]

/-- The central label. -/
def ctrC : PtC ι := .blk (parts e.d) (fun _ => true) ∅ ∅

lemma ctrC_valid (θ : ℝ) : validC e θ (ctrC e) := by
  refine ⟨⟨_, zero_mem_parts e.d⟩, subset_refl _, empty_subset _, ?_⟩
  have := parts_card_pos e.d
  simp only [delC, del, wM_empty, wW_empty, mul_zero, add_zero, div_self this.ne']
  norm_num

/-- **The central point.** -/
theorem centralC (θ : ℝ) : IsCentral (RFC e θ) ⟨ctrC e, ctrC_valid e θ⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p with
    | role j => rfl
    | part I => simp [RFC, arrC, ctrC, parts]; exact hp
    | ecl o => simp [RFC, arrC, ctrC]
    | wcl o => simp [RFC, arrC, ctrC]
    | blk K o M N => rfl
  · cases p <;> rfl

/-! ## The clusters -/

variable {n : ℕ} (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The class `W_o`: the outside points of `W` (with an arrow into `S`) with the profile `o`. -/
noncomputable def Wcl (o : ι → Bool) (x : St n) : Finset (Fin n) := by
  classical exact (Zs S ρ)ᶜ.filter fun v => bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o

/-- The classes `W_o` that `v` misses. -/
noncomputable def Wmiss (v : Fin n) (x : St n) : Finset (ι → Bool) := by
  classical exact univ.filter fun o => ∀ c ∈ Wcl e S ρ o x, x (v, c) = false

/-- The map onto the labels. -/
noncomputable def fmapC (x : St n) (u : Fin n) : PtC ι := by
  classical exact
    if u ∈ S then .part (Spart e.d ρ x u)
    else if h : ∃ j, ρ j = u then .role h.choose
    else if bulk S u x then
      (if inW e S ρ u x then .wcl (ob ρ u x)
        else .blk (Kset e.d S ρ u x) (ob ρ u x) (Mset e.d S ρ u x) (Wmiss e S ρ u x))
    else .ecl (ob ρ u x)

/-- The additional conditions on a configuration. -/
structure HevC (θ : ℝ) (x : St n) : Prop where
  c3 : ∀ u ∉ Zs S ρ, (¬ bulk S u x ∨ inW e S ρ u x) → ∀ o, ∃ c ∈ Wcl e S ρ o x, x (u, c) = true
  c3N : ∀ u ∉ Zs S ρ, bulk S u x → inW e S ρ u x → ∀ π ∈ Pi e.d,
    ∃ c ∈ Nset S ρ π x, x (u, c) = true
  c3P : ∀ u ∉ Zs S ρ, bulk S u x → inW e S ρ u x → ∀ I ∈ parts e.d,
    ∃ a ∈ S, Spart e.d ρ x a = I ∧ x (u, a) = true
  h5 : ∀ K o M N, vBlkC e θ K M N → ∃ v ∉ Zs S ρ, bulk S v x ∧ ¬ inW e S ρ v x ∧
    Kset e.d S ρ v x = K ∧ ob ρ v x = o ∧ Mset e.d S ρ v x = M ∧ Wmiss e S ρ v x = N ∧
    ∀ j, x (ρ j, v) = true
  h6 : ∀ w, w ∉ univ.image ρ → ∀ K o M N, vBlkC e θ K M N → ∃ v ∉ Zs S ρ, bulk S v x ∧
    ¬ inW e S ρ v x ∧ Kset e.d S ρ v x = K ∧ ob ρ v x = o ∧ Mset e.d S ρ v x = M ∧
    Wmiss e S ρ v x = N ∧ x (w, v) = true
  h7 : ∀ v ∉ Zs S ρ, bulk S v x → ¬ inW e S ρ v x →
    delC e θ (Kset e.d S ρ v x) (Mset e.d S ρ v x) (Wmiss e S ρ v x) < 1

variable {e S ρ} {k : ℕ} {x : St n}

lemma mem_Wcl {o : ι → Bool} {v : Fin n} :
    v ∈ Wcl e S ρ o x ↔ v ∉ Zs S ρ ∧ bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o := by
  classical unfold Wcl; simp

lemma mem_Wmiss {v : Fin n} {o : ι → Bool} :
    o ∈ Wmiss e S ρ v x ↔ ∀ c ∈ Wcl e S ρ o x, x (v, c) = false := by
  classical unfold Wmiss; simp

section cases

variable (hv : Valid S ρ k)
include hv

lemma fmapC_S {a : Fin n} (ha : a ∈ S) : fmapC e S ρ x a = .part (Spart e.d ρ x a) := by
  simp [fmapC, ha]

lemma fmapC_rho (j : ι) : fmapC e S ρ x (ρ j) = .role j := by
  have h1 : ρ j ∉ S := hv.2.2 j
  have h2 : ∃ j', ρ j' = ρ j := ⟨j, rfl⟩
  simp only [fmapC, h1, ite_false, dif_pos h2]
  congr 1
  exact hv.2.1 h2.choose_spec

lemma fmapC_free {v : Fin n} (hvZ : v ∉ Zs S ρ) (hb : bulk S v x) (hw : ¬ inW e S ρ v x) :
    fmapC e S ρ x v =
      .blk (Kset e.d S ρ v x) (ob ρ v x) (Mset e.d S ρ v x) (Wmiss e S ρ v x) := by
  have h := notMem_Zs.1 hvZ
  have h2 : ¬ ∃ j, ρ j = v := fun ⟨j, hj⟩ => h.2 j hj
  simp [fmapC, h.1, h2, hb, hw]

lemma fmapC_W {v : Fin n} (hvZ : v ∉ Zs S ρ) (hb : bulk S v x) (hw : inW e S ρ v x) :
    fmapC e S ρ x v = .wcl (ob ρ v x) := by
  have h := notMem_Zs.1 hvZ
  have h2 : ¬ ∃ j, ρ j = v := fun ⟨j, hj⟩ => h.2 j hj
  simp [fmapC, h.1, h2, hb, hw]

lemma fmapC_nb {v : Fin n} (hvZ : v ∉ Zs S ρ) (hb : ¬ bulk S v x) :
    fmapC e S ρ x v = .ecl (ob ρ v x) := by
  have h := notMem_Zs.1 hvZ
  have h2 : ¬ ∃ j, ρ j = v := fun ⟨j, hj⟩ => h.2 j hj
  simp [fmapC, h.1, h2, hb]

end cases

/-- `fmapC` lands in the admissible labels. -/
lemma fmapC_valid (hv : Valid S ρ k) {θ : ℝ} (hD : D e.d S ρ x) (hH : HevC e S ρ θ x)
    (u : Fin n) : validC e θ (fmapC e S ρ x u) := by
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmapC_S hv hu]; exact vPart_Spart u
  · rw [fmapC_rho hv]; trivial
  · by_cases hb : bulk S u x
    · by_cases hw : inW e S ρ u x
      · rw [fmapC_W hv hu hb hw]; trivial
      · rw [fmapC_free hv hu hb hw]
        refine ⟨?_, fun I hI => ?_, fun π hπ => (mem_Mset.1 hπ).1, hH.h7 u hu hb hw⟩
        · obtain ⟨a, ha, hx⟩ := hb
          exact ⟨Spart e.d ρ x a, mem_Kset.2 ⟨a, ha, hx, rfl⟩⟩
        · obtain ⟨a, -, -, rfl⟩ := mem_Kset.1 hI
          exact mem_parts.2 (vPart_Spart a)
    · rw [fmapC_nb hv hu hb]
      exact mem_Pi.2 ⟨_, forb_of_ok hD hu hb⟩

/-- The map into `𝓕''_{Σ,θ}`. -/
noncomputable def fptC (hv : Valid S ρ k) {θ : ℝ} (hD : D e.d S ρ x) (hH : HevC e S ρ θ x)
    (u : Fin n) : FPtC e θ := ⟨fmapC e S ρ x u, fmapC_valid hv hD hH u⟩

/-- The pattern without arrows from the excluded roles and with arrows from all others. -/
def iNex (e : Dat7 ι) : ι → Bool := fun j => !e.exc j

/-- **The partition lemma**: on `D_Z`, `Good7`, Theorem 224's `H_Z` and `HevC` the clusters are an
`𝓕''_{Σ,θ}`-partition. -/
theorem partitionC (hv : Valid S ρ k) {θ θ' : ℝ} (hD : D e.d S ρ x) (hG : Good7 e S ρ x)
    (hH : Hev e.d S ρ θ' x) (hC : HevC e S ρ θ x) :
    Function.Surjective (fptC hv hD hC) ∧ IsPMorphism (Rx x) (RFC e θ) (fptC hv hD hC) := by
  obtain ⟨hSS, hcin, hcout, hA⟩ := (Pre_iff hv x).1 hD.1
  have nbS : ∀ {u a : Fin n}, ¬ bulk S u x → a ∈ S → x (u, a) = false := fun hb ha => by
    by_contra h; exact hb ⟨_, ha, by simpa using h⟩
  -- the witnesses in the classes `W_o`
  have wW : ∀ o, ∃ v ∉ Zs S ρ, bulk S v x ∧ inW e S ρ v x ∧ ob ρ v x = o ∧
      ∀ j, e.exc j = false → x (ρ j, v) = true := by
    intro o
    obtain ⟨v, hvZ, hb, hS, ho, hi⟩ := hG.w2 o (iNex e) (fun j hj => by simp [iNex, hj])
    refine ⟨v, hvZ, hb, ⟨hS, fun j hj => ?_⟩, ho, fun j hj => ?_⟩
    · have := congrFun hi j; simp only [ib, iNex, hj] at this; simpa using this
    · have := congrFun hi j; simp only [ib, iNex, hj] at this; simpa using this
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · -- surjective
    rintro ⟨p, hp⟩
    cases p with
    | role j => exact ⟨ρ j, Subtype.ext (fmapC_rho hv j)⟩
    | part I =>
      obtain ⟨a, ha, rfl⟩ := hH.h1 I (mem_parts.2 hp)
      exact ⟨a, Subtype.ext (fmapC_S hv ha)⟩
    | ecl o =>
      obtain ⟨i, hi⟩ := mem_Pi.1 hp
      obtain ⟨v, hvZ, hb, ho, -⟩ := hG.h5 o i hi
      exact ⟨v, Subtype.ext (by show fmapC e S ρ x v = _; rw [fmapC_nb hv hvZ hb, ho])⟩
    | wcl o =>
      obtain ⟨v, hvZ, hb, hw, ho, -⟩ := wW o
      exact ⟨v, Subtype.ext (by show fmapC e S ρ x v = _; rw [fmapC_W hv hvZ hb hw, ho])⟩
    | blk K o M N =>
      obtain ⟨v, hvZ, hb, hw, hK, ho, hM, hN, -⟩ := hC.h5 K o M N hp
      exact ⟨v, Subtype.ext (by
        show fmapC e S ρ x v = _; rw [fmapC_free hv hvZ hb hw, hK, ho, hM, hN])⟩
  · -- forth
    intro u u' huu
    simp only [Rx] at huu
    show arrC e (fmapC e S ρ x u) (fmapC e S ρ x u') = true
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmapC_S hv hu]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [hSS u hu u' hu'] at huu; exact absurd huu (by simp)
      · rw [fmapC_rho hv]
        simp only [arrC, Spart]
        have : e.d.cin j' = false := by
          by_contra h; rw [hcin j' (by simpa using h) u hu] at huu; exact absurd huu (by simp)
        simp [this, huu]
      · by_cases hb : bulk S u' x
        · by_cases hw : inW e S ρ u' x
          · rw [hw.1 u hu] at huu; exact absurd huu (by simp)
          · rw [fmapC_free hv hu' hb hw]; rfl
        · rw [fmapC_nb hv hu' hb]; rfl
    · rw [fmapC_rho hv]
      rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
      · rw [fmapC_S hv hu']
        simp only [arrC]
        have : e.d.cout j = false := by
          by_contra h; rw [hcout j (by simpa using h) u' hu'] at huu; exact absurd huu (by simp)
        simp [this]
      · rw [fmapC_rho hv]; simp only [arrC]; rw [← hA]; exact huu
      · by_cases hb : bulk S u' x
        · by_cases hw : inW e S ρ u' x
          · rw [fmapC_W hv hu' hb hw]
            simp only [arrC, Bool.not_eq_eq_eq_not, Bool.not_true]
            by_contra h
            rw [hw.2 j (by simpa using h)] at huu; exact absurd huu (by simp)
          · rw [fmapC_free hv hu' hb hw]; rfl
        · rw [fmapC_nb hv hu' hb]
          simp only [arrC, decide_eq_true_eq]
          exact ⟨ib ρ u' x, forb_of_ok hD hu' hb, huu⟩
    · by_cases hb : bulk S u x
      · by_cases hw : inW e S ρ u x
        · rw [fmapC_W hv hu hb hw]
          rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
          · rw [fmapC_S hv hu']; rfl
          · rw [fmapC_rho hv]; exact huu
          · by_cases hb' : bulk S u' x
            · by_cases hw' : inW e S ρ u' x
              · rw [fmapC_W hv hu' hb' hw']; rfl
              · rw [fmapC_free hv hu' hb' hw']; rfl
            · rw [fmapC_nb hv hu' hb']; rfl
        · rw [fmapC_free hv hu hb hw]
          rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
          · rw [fmapC_S hv hu']
            simp only [arrC, decide_eq_true_eq]
            exact mem_Kset.2 ⟨u', hu', huu, rfl⟩
          · rw [fmapC_rho hv]; exact huu
          · by_cases hb' : bulk S u' x
            · by_cases hw' : inW e S ρ u' x
              · rw [fmapC_W hv hu' hb' hw']
                simp only [arrC, decide_eq_true_eq]
                intro hN
                have := mem_Wmiss.1 hN u' (mem_Wcl.2 ⟨hu', hb', hw', rfl⟩)
                rw [this] at huu; exact absurd huu (by simp)
              · rw [fmapC_free hv hu' hb' hw']; rfl
            · rw [fmapC_nb hv hu' hb']
              simp only [arrC, decide_eq_true_eq]
              intro hM
              have := (mem_Mset.1 hM).2 u' (mem_Nset.2 ⟨hu', hb', rfl⟩)
              rw [this] at huu; exact absurd huu (by simp)
      · rw [fmapC_nb hv hu hb]
        rcases point_cases hv u' with hu' | ⟨j', rfl⟩ | hu'
        · rw [nbS hb hu'] at huu; exact absurd huu (by simp)
        · rw [fmapC_rho hv]; exact huu
        · by_cases hb' : bulk S u' x
          · by_cases hw' : inW e S ρ u' x
            · rw [fmapC_W hv hu' hb' hw']; rfl
            · rw [fmapC_free hv hu' hb' hw']; rfl
          · rw [fmapC_nb hv hu' hb']; rfl
  · -- back
    rintro u ⟨p, hp⟩ hup
    change arrC e (fmapC e S ρ x u) p = true at hup
    have toBlk : ∀ w, w ∉ univ.image ρ → ∀ K o M N (hp' : validC e θ (.blk K o M N)),
        ∃ v, Rx x w v ∧ fptC hv hD hC v = ⟨.blk K o M N, hp'⟩ := by
      intro w hw K o M N hp'
      obtain ⟨v, hvZ, hb, hnw, hK, ho, hM, hN, hx⟩ := hC.h6 w hw K o M N hp'
      exact ⟨v, hx, Subtype.ext (by
        show fmapC e S ρ x v = _; rw [fmapC_free hv hvZ hb hnw, hK, ho, hM, hN])⟩
    have toEcl : ∀ w, (∀ π ∈ Pi e.d, ∃ c ∈ Nset S ρ π x, x (w, c) = true) →
        ∀ π (hp' : validC e θ (.ecl π)), ∃ v, Rx x w v ∧ fptC hv hD hC v = ⟨.ecl π, hp'⟩ := by
      intro w hw π hp'
      obtain ⟨c, hc, hx⟩ := hw π hp'
      obtain ⟨hcZ, hb, ho⟩ := mem_Nset.1 hc
      exact ⟨c, hx, Subtype.ext (by show fmapC e S ρ x c = _; rw [fmapC_nb hv hcZ hb, ho])⟩
    have toWcl : ∀ w, (∀ o, ∃ c ∈ Wcl e S ρ o x, x (w, c) = true) →
        ∀ o (hp' : validC e θ (.wcl o)), ∃ v, Rx x w v ∧ fptC hv hD hC v = ⟨.wcl o, hp'⟩ := by
      intro w hw o hp'
      obtain ⟨c, hc, hx⟩ := hw o
      obtain ⟨hcZ, hb, hcw, ho⟩ := mem_Wcl.1 hc
      exact ⟨c, hx, Subtype.ext (by
        show fmapC e S ρ x c = _; rw [fmapC_W hv hcZ hb hcw, ho])⟩
    rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
    · rw [fmapC_S hv hu] at hup
      cases p with
      | role j =>
        refine ⟨ρ j, ?_, Subtype.ext (fmapC_rho hv j)⟩
        simp only [arrC, Spart] at hup
        by_cases hc : e.d.cin j <;> simp_all [Rx]
      | part I => exact absurd hup (by simp [arrC])
      | ecl π => exact toEcl u (hH.h3S u hu) π hp
      | wcl o => exact absurd hup (by simp [arrC])
      | blk K o M N => exact toBlk u (notMem_image_of_S hv hu) K o M N hp
    · rw [fmapC_rho hv] at hup
      cases p with
      | role j' =>
        exact ⟨ρ j', by simp only [Rx]; rw [hA]; exact hup, Subtype.ext (fmapC_rho hv j')⟩
      | part I =>
        simp only [arrC, Bool.not_eq_eq_eq_not, Bool.not_true] at hup
        obtain ⟨a, ha, hI, hx⟩ := hH.h4 j hup I (mem_parts.2 hp)
        exact ⟨a, hx, Subtype.ext (by show fmapC e S ρ x a = _; rw [fmapC_S hv ha, hI])⟩
      | ecl π =>
        simp only [arrC, decide_eq_true_eq] at hup
        obtain ⟨i, hi, hij⟩ := hup
        obtain ⟨v, hvZ, hb, ho, hib⟩ := hG.h5 π i hi
        refine ⟨v, ?_, Subtype.ext (by show fmapC e S ρ x v = _; rw [fmapC_nb hv hvZ hb, ho])⟩
        have := congrFun hib j
        simp only [ib] at this
        simp only [Rx]; rw [this]; exact hij
      | wcl o =>
        simp only [arrC, Bool.not_eq_eq_eq_not, Bool.not_true] at hup
        obtain ⟨v, hvZ, hb, hw, ho, hi⟩ := wW o
        exact ⟨v, hi j hup, Subtype.ext (by
          show fmapC e S ρ x v = _; rw [fmapC_W hv hvZ hb hw, ho])⟩
      | blk K o M N =>
        obtain ⟨v, hvZ, hb, hnw, hK, ho, hM, hN, hx⟩ := hC.h5 K o M N hp
        exact ⟨v, hx j, Subtype.ext (by
          show fmapC e S ρ x v = _; rw [fmapC_free hv hvZ hb hnw, hK, ho, hM, hN])⟩
    · by_cases hb : bulk S u x
      · by_cases hw : inW e S ρ u x
        · rw [fmapC_W hv hu hb hw] at hup
          cases p with
          | role j => exact ⟨ρ j, hup, Subtype.ext (fmapC_rho hv j)⟩
          | part I =>
            obtain ⟨a, ha, hI, hx⟩ := hC.c3P u hu hb hw I (mem_parts.2 hp)
            exact ⟨a, hx, Subtype.ext (by show fmapC e S ρ x a = _; rw [fmapC_S hv ha, hI])⟩
          | ecl π => exact toEcl u (hC.c3N u hu hb hw) π hp
          | wcl o => exact toWcl u (hC.c3 u hu (Or.inr hw)) o hp
          | blk K o M N => exact toBlk u (notMem_image_of_O hu) K o M N hp
        · rw [fmapC_free hv hu hb hw] at hup
          cases p with
          | role j => exact ⟨ρ j, hup, Subtype.ext (fmapC_rho hv j)⟩
          | part I =>
            simp only [arrC, decide_eq_true_eq] at hup
            obtain ⟨a, ha, hx, hI⟩ := mem_Kset.1 hup
            exact ⟨a, hx, Subtype.ext (by show fmapC e S ρ x a = _; rw [fmapC_S hv ha, hI])⟩
          | ecl π =>
            simp only [arrC, decide_eq_true_eq] at hup
            have : ¬ ∀ c ∈ Nset S ρ π x, x (u, c) = false := fun h =>
              hup (mem_Mset.2 ⟨hp, h⟩)
            push Not at this
            obtain ⟨c, hc, hx⟩ := this
            obtain ⟨hcZ, hb', ho⟩ := mem_Nset.1 hc
            exact ⟨c, by simpa [Rx] using hx,
              Subtype.ext (by show fmapC e S ρ x c = _; rw [fmapC_nb hv hcZ hb', ho])⟩
          | wcl o =>
            simp only [arrC, decide_eq_true_eq] at hup
            have : ¬ ∀ c ∈ Wcl e S ρ o x, x (u, c) = false := fun h => hup (mem_Wmiss.2 h)
            push Not at this
            obtain ⟨c, hc, hx⟩ := this
            obtain ⟨hcZ, hb', hcw, ho⟩ := mem_Wcl.1 hc
            exact ⟨c, by simpa [Rx] using hx,
              Subtype.ext (by show fmapC e S ρ x c = _; rw [fmapC_W hv hcZ hb' hcw, ho])⟩
          | blk K o M N => exact toBlk u (notMem_image_of_O hu) K o M N hp
      · rw [fmapC_nb hv hu hb] at hup
        cases p with
        | role j => exact ⟨ρ j, hup, Subtype.ext (fmapC_rho hv j)⟩
        | part I => exact absurd hup (by simp [arrC])
        | ecl π => exact toEcl u (hH.h3O u hu hb) π hp
        | wcl o => exact toWcl u (hC.c3 u hu (Or.inl hb)) o hp
        | blk K o M N => exact toBlk u (notMem_image_of_O hu) K o M N hp

/-! ## The valuation and the type of `r` -/

lemma ValC_eq (hv : Valid S ρ k) {θ : ℝ} (hD : D e.d S ρ x) (hG : Good7 e S ρ x)
    (hC : HevC e S ρ θ x) :
    Val7 e S ρ x = fun a => (fptC hv hD hC) ⁻¹' VFC e θ a := by
  funext a
  ext u
  simp only [Val7, VFC, Set.mem_setOf_eq, Set.mem_preimage, fptC]
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmapC_S hv hu]; simp [colC, hu]
  · rw [fmapC_rho hv]
    simp only [colC]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨j', e', hc⟩)
      · exact absurd h (hv.2.2 j)
      · exact absurd (rho_mem_Zs j) h
      · rw [← hv.2.1 e']; exact hc
    · intro h; exact Or.inr (Or.inr ⟨j, rfl, h⟩)
  · have h := notMem_Zs.1 hu
    by_cases hb : bulk S u x
    · by_cases hw : inW e S ρ u x
      · rw [fmapC_W hv hu hb hw]
        simp only [colC, iff_true]
        exact Or.inr (Or.inl ⟨hu, hw⟩)
      · rw [fmapC_free hv hu hb hw]
        simp only [colC, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
        exact ⟨h.1, fun _ => hw, fun j e' _ => h.2 j e'⟩
    · have hw : ¬ inW e S ρ u x := fun hw => hb (hG.w0 u hu hw)
      rw [fmapC_nb hv hu hb]
      simp only [colC, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
      exact ⟨h.1, fun _ => hw, fun j e' _ => h.2 j e'⟩

/-- A configuration with `D_Z`, `Good7`, `H_Z` and `HevC` gives a partition and the type of `r`
on the frame. -/
theorem of_configC (hwf : e.WF7) (hv : Valid S ρ k) {θ θ' : ℝ} (hD : D e.d S ρ x)
    (hG : Good7 e S ρ x) (hH : Hev e.d S ρ θ' x) (hC : HevC e S ρ θ x) :
    MapsOnto (Rx x) (RFC e θ) ∧
      tp3 (RFC e θ) (VFC e θ) ⟨.role e.d.r, trivial⟩ = (e.d.col e.d.r, e.Tcomp) := by
  obtain ⟨hs, hp⟩ := partitionC hv hD hG hH hC
  refine ⟨⟨_, hs, hp⟩, ?_⟩
  have ht := tp3_r7 hv hwf hD hG
  rw [← sat_hat3] at ht ⊢
  rw [ValC_eq hv hD hG hC, hp.sat_iff] at ht
  have e' : fptC hv hD hC (ρ e.d.r) = ⟨.role e.d.r, trivial⟩ := Subtype.ext (fmapC_rho hv e.d.r)
  rwa [e'] at ht

end Modal.S227C
