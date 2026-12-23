import Maths.Random.S227Main

/-!
# S227D: `δ = all` by flipping a block of prescribed arrows

Source: `thesis/statements/227-colouring-the-points-that-the-independent-set-misses.md`, monograph
chapter 14 (`\stno{227}`), the value `δ = all` of the scheme.

For `δ = all` the arrows from `S` to the designated points are prescribed *present*. Theorem 223's
event `D_Z` prescribes them absent (the field `cin`). We add a set `J` of roles (`Dat8`) whose block
`S → ρ j` is prescribed present, and define

* `flp J S ρ x`: the state `x` with the arrows of the block `S × ρ(J)` flipped (`flipB`);
* `DA e S ρ x := D e.d S ρ (flp e.J S ρ x)`, the event `D_Z` with those blocks present.

`flp` is an involution, and at `p = 1/2` every state has the same weight, so
`P(A ∘ flp) = P(A)` (`pr_comp_flp`). The good events `Good7` of Theorem 227 and the patterns `ok`
of the outside points do not read the flipped arrows (`good7_flp`, `ok_flp`, which need
`J j → cin j`: the flipped block lies in the prescribed set). Hence:

* `pr_DA`: `P(DA) = P(D)`;
* `pr_bad8`: `P(DA ∧ ¬Good7) = P(D ∧ ¬Good7) ≤ P(D) ε` (Theorem 227's Lemma 2 transferred);
* `pre8`: the prescribed arrows under `DA` (absent `S ↛ ρ j` for `cin j` and `j ∉ J`, present
  `S → ρ j` for `j ∈ J`);
* `DA_sub`: `DA` implies that the arrows of `PreSet` have the values `pvA` and the outside
  points are not forbidden (for the pair bound).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S227 Finset
open Modal.S207 hiding St

/-- The data of Theorem 227 with a set `J` of roles whose block `S → ρ j` is present. -/
structure Dat8 (ι : Type*) where
  e : Dat7 ι
  J : ι → Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

namespace Dat8

variable (f : Dat8 ι)

/-- The structural conditions: `WF7`, and a role in `J` has a prescribed block `S → ρ j`
(`cin j`) and the colour `0`. -/
structure WF8 : Prop where
  wf7 : f.e.WF7
  J_cin : ∀ j, f.J j = true → f.e.d.cin j = true
  J_col : ∀ j, f.J j = true → f.e.d.col j = false

instance : Decidable f.WF8 :=
  decidable_of_iff (f.e.WF7 ∧ (∀ j, f.J j = true → f.e.d.cin j = true) ∧
    ∀ j, f.J j = true → f.e.d.col j = false)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.wf7, h.J_cin, h.J_col⟩⟩

/-- The set of the 2-types of the successors of `r` (the book's `T''(Σ)`): Theorem 227's, with
the points of `S` seeing exactly the roles of `J` among the roles with a prescribed block. -/
def Tcomp : Finset T2 :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => π.2 f.e.d.r = true ∧ f.e.d.forb π.1 π.2 = false)).image (fun π => f.e.sT π.1) ∪
    univ.image f.e.bT ∪
    (if f.e.exc f.e.d.r then ∅ else univ.image f.e.wT) ∪
    (if f.e.d.cout f.e.d.r then ∅ else
      (univ.filter fun B : ι → Bool => ∀ j, f.e.d.cin j = true → B j = f.J j).image f.e.sP) ∪
    (univ.filter fun j => f.e.d.A f.e.d.r j = true).image f.e.t2role

/-- With `J` empty, `Tcomp` is Theorem 227's. -/
lemma Tcomp_of_J (h : ∀ j, f.J j = false) : f.Tcomp = f.e.Tcomp := by
  unfold Tcomp Dat7.Tcomp
  simp only [h]

end Dat8

section flip

variable (J : ι → Bool) (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- The flipped block `S × ρ(J)`. -/
def flipB (a : Fin n × Fin n) : Prop := a.1 ∈ S ∧ ∃ j, J j = true ∧ ρ j = a.2

instance (a : Fin n × Fin n) : Decidable (flipB J S ρ a) := by unfold flipB; infer_instance

/-- The state with the block flipped. -/
def flp (x : St n) : St n := fun a => if flipB J S ρ a then !x a else x a

/-- `D_Z` with the blocks `S → ρ j`, `j ∈ J`, present. -/
def DA (f : Dat8 ι) (x : St n) : Prop := D f.e.d S ρ (flp f.J S ρ x)

/-- The prescribed values of `DA`. -/
def pvA (d : Dat ι) (a : Fin n × Fin n) : Bool :=
  if flipB J S ρ a then !pv d ρ a else pv d ρ a

end flip

variable {J : ι → Bool} {S : Finset (Fin n)} {ρ : ι → Fin n} {k : ℕ}

lemma flp_flp (x : St n) : flp J S ρ (flp J S ρ x) = x := by
  funext a; unfold flp; split_ifs <;> simp

lemma flp_invol : Function.Involutive (flp J S ρ) := flp_flp

lemma flp_of_not {x : St n} {a : Fin n × Fin n} (h : ¬ flipB J S ρ a) : flp J S ρ x a = x a := by
  unfold flp; rw [if_neg h]

lemma wt_half (x : St n) : wt (1 / 2) x = (1 / 2) ^ Fintype.card (Fin n × Fin n) := by
  unfold wt; rw [Finset.prod_congr rfl fun a _ => af_half (x a), prod_const, card_univ]

/-- `P(A ∘ φ) = P(A)` for an involution `φ`, at `p = 1/2`. -/
lemma pr_comp_invol (φ : St n → St n) (hφ : Function.Involutive φ) (A : St n → Prop) :
    pr (1 / 2) (fun x => A (φ x)) = pr (1 / 2) A := by
  classical
  unfold pr
  rw [← Equiv.sum_comp (hφ.toPerm φ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.Involutive.coe_toPerm, hφ x, wt_half]

lemma pr_comp_flp (A : St n → Prop) :
    pr (1 / 2) (fun x => A (flp J S ρ x)) = pr (1 / 2) A := pr_comp_invol _ flp_invol A

/-! ## What the flip does not touch -/

section touch

variable (hv : Valid S ρ k)
include hv

lemma flp_src {x : St n} {a b : Fin n} (h : a ∉ S) : flp J S ρ x (a, b) = x (a, b) :=
  flp_of_not fun h' => h h'.1

lemma flp_rho_src {x : St n} (j : ι) (b : Fin n) : flp J S ρ x (ρ j, b) = x (ρ j, b) :=
  flp_src hv (hv.2.2 j)

lemma flp_out {x : St n} {a b : Fin n} (h : b ∉ Zs S ρ) : flp J S ρ x (a, b) = x (a, b) :=
  flp_of_not fun ⟨_, j, _, e⟩ => h (by have e' : ρ j = b := e; exact e' ▸ rho_mem_Zs j)

lemma flp_S {x : St n} {a b : Fin n} (h : b ∈ S) : flp J S ρ x (a, b) = x (a, b) :=
  flp_of_not fun ⟨_, j, _, e⟩ => hv.2.2 j (by have e' : ρ j = b := e; exact e' ▸ h)

lemma flp_notJ {x : St n} {a : Fin n} {j : ι} (h : J j = false) :
    flp J S ρ x (a, ρ j) = x (a, ρ j) :=
  flp_of_not fun ⟨_, j', hj', e⟩ => by
    rw [hv.2.1 e] at hj'; rw [h] at hj'; exact absurd hj' (by simp)

lemma flp_J {x : St n} {a : Fin n} {j : ι} (ha : a ∈ S) (h : J j = true) :
    flp J S ρ x (a, ρ j) = !x (a, ρ j) := by
  unfold flp; rw [if_pos ⟨ha, j, h, rfl⟩]

/-- The patterns of outside points are not flipped. -/
lemma Kp_notFlip {v : Fin n} (hvZ : v ∉ Zs S ρ) {a : Fin n × Fin n} (ha : a ∈ Kp S ρ v) :
    ¬ flipB J S ρ a := by
  rintro ⟨h1, j, -, h2⟩
  rcases Kp_cases ha with ⟨e, -⟩ | ⟨e, -⟩
  · exact hvZ (e ▸ S_sub_Zs h1)
  · exact hvZ (e ▸ h2 ▸ rho_mem_Zs j)

omit hv in
lemma ok_flp {d : Dat ι} {v : Fin n} (hvZ : v ∉ Zs S ρ) (x : St n) :
    ok d S ρ v (flp J S ρ x) ↔ ok d S ρ v x := by
  by_cases hS : ∃ j, ρ j = v
  · obtain ⟨j, rfl⟩ := hS; exact absurd (rho_mem_Zs j) hvZ
  exact dep_ok v _ _ fun a ha => flp_of_not (fun h => by
    rcases Kp_cases (mem_coe.1 ha) with ⟨e, -⟩ | ⟨e, -⟩
    · exact hvZ (e ▸ S_sub_Zs h.1)
    · obtain ⟨-, j, -, h2⟩ := h; exact hS ⟨j, h2.trans e⟩)

lemma bulk_flp {v : Fin n} (hvZ : v ∉ Zs S ρ) (x : St n) :
    bulk S v (flp J S ρ x) ↔ bulk S v x := by
  unfold bulk
  have hvS : v ∉ S := fun h => hvZ (S_sub_Zs h)
  simp only [flp_src hv hvS]

lemma ob_flp {v : Fin n} (hvZ : v ∉ Zs S ρ) (x : St n) : ob ρ v (flp J S ρ x) = ob ρ v x := by
  have hvS : v ∉ S := fun h => hvZ (S_sub_Zs h)
  funext j; exact flp_src hv hvS

lemma ib_flp (v : Fin n) (x : St n) : ib ρ v (flp J S ρ x) = ib ρ v x := by
  funext j; exact flp_rho_src hv j v

lemma inW_flp (e : Dat7 ι) {v : Fin n} (hvZ : v ∉ Zs S ρ) (x : St n) :
    inW e S ρ v (flp J S ρ x) ↔ inW e S ρ v x := by
  unfold inW
  simp only [flp_out hv hvZ]

/-- `Good7` does not read the flipped arrows. -/
lemma good7_flp_imp (e : Dat7 ι) (hJ : ∀ j, J j = true → e.d.cin j = true) {x : St n}
    (hG : Good7 e S ρ x) : Good7 e S ρ (flp J S ρ x) := by
  have hcin : ∀ a j, e.d.cin j = false → flp J S ρ x (a, ρ j) = x (a, ρ j) := fun a j h =>
    flp_notJ hv (by
      rcases hj : J j
      · rfl
      · rw [hJ j hj] at h; exact absurd h (by simp))
  constructor
  · intro w hw
    obtain ⟨v, hvZ, hb, ⟨a, ha, hxa⟩, hx⟩ := hG.h1 w hw
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, ⟨a, ha, by rw [flp_out hv hvZ]; exact hxa⟩,
      by rw [flp_out hv hvZ]; exact hx⟩
  · intro o i
    obtain ⟨v, hvZ, hb, ⟨a, ha, hxa⟩, ho, hi⟩ := hG.h2 o i
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, ⟨a, ha, by rw [flp_out hv hvZ]; exact hxa⟩,
      by rw [ob_flp hv hvZ]; exact ho, by rw [ib_flp hv]; exact hi⟩
  · intro o i hf
    obtain ⟨v, hvZ, hb, ho, hi⟩ := hG.h5 o i hf
    exact ⟨v, hvZ, by rw [bulk_flp hv hvZ]; exact hb, by rw [ob_flp hv hvZ]; exact ho,
      by rw [ib_flp hv]; exact hi⟩
  · intro v hvZ hW
    exact (bulk_flp hv hvZ x).2 (hG.w0 v hvZ ((inW_flp hv e hvZ x).1 hW))
  · intro u hu
    obtain ⟨v, hvZ, hW, hx⟩ := hG.w1 u hu
    exact ⟨v, hvZ, (inW_flp hv e hvZ x).2 hW, by rw [flp_out hv hvZ]; exact hx⟩
  · intro o i hi
    obtain ⟨v, hvZ, hb, hS, ho, hi'⟩ := hG.w2 o i hi
    exact ⟨v, hvZ, (bulk_flp hv hvZ x).2 hb, fun a ha => by rw [flp_out hv hvZ]; exact hS a ha,
      by rw [ob_flp hv hvZ]; exact ho, by rw [ib_flp hv]; exact hi'⟩
  · intro j hj
    obtain ⟨a, ha, hx⟩ := hG.h6 j hj
    exact ⟨a, ha, by rw [flp_rho_src hv]; exact hx⟩
  · intro hc B hB
    obtain ⟨a, ha, hx, hab⟩ := hG.h6S hc B hB
    exact ⟨a, ha, by rw [flp_rho_src hv]; exact hx, fun j hj => by rw [hcin a j hj]; exact hab j hj⟩

lemma good7_flp (e : Dat7 ι) (hJ : ∀ j, J j = true → e.d.cin j = true) (x : St n) :
    Good7 e S ρ (flp J S ρ x) ↔ Good7 e S ρ x :=
  ⟨fun h => by simpa only [flp_flp] using good7_flp_imp hv e hJ h, good7_flp_imp hv e hJ⟩

end touch

/-! ## The probabilities -/

variable {f : Dat8 ι}

lemma pr_DA (hv : Valid S ρ k) : pr (1 / 2) (DA S ρ f) = PD f.e.d n k := by
  unfold DA; rw [pr_comp_flp (A := D f.e.d S ρ), pr_D hv]

/-- **Lemma 2 for `DA`**: `P(DA ∧ ¬Good7) = P(D ∧ ¬Good7)`. -/
lemma pr_DA_bad (hv : Valid S ρ k) (hJ : ∀ j, f.J j = true → f.e.d.cin j = true) :
    pr (1 / 2) (fun x => DA S ρ f x ∧ ¬ Good7 f.e S ρ x) =
      pr (1 / 2) (fun x => D f.e.d S ρ x ∧ ¬ Good7 f.e S ρ x) := by
  rw [← pr_comp_flp (J := f.J) (S := S) (ρ := ρ)
    (A := fun x => D f.e.d S ρ x ∧ ¬ Good7 f.e S ρ x)]
  refine pr_congr fun x => ?_
  unfold DA
  rw [good7_flp hv f.e hJ]

/-- **Lemma 2 for `DA`**, with Theorem 227's bound. -/
lemma pr_bad8 (hv : Valid S ρ k) (hJ : ∀ j, f.J j = true → f.e.d.cin j = true) (hk : 1 ≤ k)
    (m : ℕ) (hm : (m : ℝ) < muW f.e n k) :
    pr (1 / 2) (fun x => DA S ρ f x ∧ ¬ Good7 f.e S ρ x) ≤ PD f.e.d n k * eps7 f.e n k m := by
  rw [pr_DA_bad hv hJ]; exact pr_bad7 hv hk m hm

/-! ## The prescribed arrows under `DA` -/

/-- The prescribed arrows under `DA`. -/
lemma pre8 (hv : Valid S ρ k) (hJ : ∀ j, f.J j = true → f.e.d.cin j = true) {x : St n}
    (hD : DA S ρ f x) :
    (∀ a ∈ S, ∀ b ∈ S, x (a, b) = false) ∧
    (∀ j, f.e.d.cin j = true → f.J j = false → ∀ a ∈ S, x (a, ρ j) = false) ∧
    (∀ j, f.J j = true → ∀ a ∈ S, x (a, ρ j) = true) ∧
    (∀ j, f.e.d.cout j = true → ∀ a ∈ S, x (ρ j, a) = false) ∧
    (∀ j j', x (ρ j, ρ j') = f.e.d.A j j') ∧
    (∀ v ∉ Zs S ρ, ok f.e.d S ρ v x) := by
  obtain ⟨hP, hO⟩ := hD
  obtain ⟨h1, h2, h3, h4⟩ := (Pre_iff hv _).1 hP
  refine ⟨fun a ha b hb => ?_, fun j hc hj a ha => ?_, fun j hj a ha => ?_, fun j hc a ha => ?_,
    fun j j' => ?_, fun v hv' => ?_⟩
  · rw [← flp_S hv hb (J := f.J) (x := x)]; exact h1 a ha b hb
  · rw [← flp_notJ hv hj (x := x)]; exact h2 j hc a ha
  · have := h2 j (hJ j hj) a ha
    rw [flp_J hv ha hj] at this
    simpa using this
  · rw [← flp_rho_src hv (J := f.J) (x := x)]; exact h3 j hc a ha
  · rw [← flp_rho_src hv (J := f.J) (x := x)]; exact h4 j j'
  · exact (ok_flp hv' x).1 (hO v (mem_compl.2 hv'))

end Modal.S227D
