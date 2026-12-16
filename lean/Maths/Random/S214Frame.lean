import Maths.Statements.S209
import Maths.Modal.Preservation

/-!
# S214: the frame `ℱ₂` with 16 points, and part (a)

`ℱ₂` (`R2` on `P2`): the points `w`, `j`, four small points `q_a`, `u_a` (`a ∈ {1, 0}`) and ten
big points `z_a^m`, `m = ∅` or one of the small points (`P2.z a none`, `P2.z a (some k)`, with a
small point coded by `k = (kind, a)`, kind `false` for `q`, `true` for `u`). The arrows, as in the
book:

* `w → w` and all big points;
* `j → q₁, q₀` and all big points;
* `q_a → w` iff `a = 1`; to all small and all big points; not to `j`;
* `u_a`: the same, and also `→ j`;
* `z_a^m → w` iff `a = 1`; `→ j`; to all small points except `m`; to all big points.

`card_P2`, `F2_absent_count`: 16 points, 26 absent arrows among the 15 non-central ones (as in
the book). `F2_central`: `z₁^∅` is a central point. **(a)** `tp3_w`: under the valuation true
at `w, j, u₁, u₀` the point `w` has the type `T₂` (computed: the types are evaluated by `decide` after rewriting the
type functions into their finite, computable form `tpOf_fin`). `F2_not_valid`: `φ_{T₂}` fails on
`ℱ₂`; `realises_of_mapsOnto`: a frame that maps onto `ℱ₂` realises `T₂`.

`R16` is the same frame on `Fin 16` (through an equivalence `P2 ≃ Fin 16`), for the logic `Λ`
of Proposition 203, which quantifies over frames on `Fin k`.
-/

namespace Modal.S214

open Modal.S236 Modal.S209 Modal.Random Finset

/-- The points of `ℱ₂`. -/
inductive P2 where
  | w
  | j
  | q (a : Bool)
  | u (a : Bool)
  | z (a : Bool) (m : Option (Bool × Bool))
  deriving DecidableEq, Fintype

/-- The small point coded by `k`. -/
def sm (k : Bool × Bool) : P2 := if k.1 then P2.u k.2 else P2.q k.2

/-- The arrows of `ℱ₂`. -/
def R2b : P2 → P2 → Bool
  | .w, .w => true
  | .w, .z _ _ => true
  | .w, _ => false
  | .j, .q _ => true
  | .j, .z _ _ => true
  | .j, _ => false
  | .q a, .w => a
  | .q _, .j => false
  | .q _, _ => true
  | .u a, .w => a
  | .u _, _ => true
  | .z a _, .w => a
  | .z _ _, .j => true
  | .z _ m, .q b => decide (m ≠ some (false, b))
  | .z _ m, .u b => decide (m ≠ some (true, b))
  | .z _ _, .z _ _ => true

/-- `ℱ₂`. -/
def R2 (x y : P2) : Prop := R2b x y = true

instance : DecidableRel R2 := fun x y => inferInstanceAs (Decidable (R2b x y = true))

lemma card_P2 : Fintype.card P2 = 16 := by decide

/-- The book's count: `26` absent arrows among the `15` non-central points. -/
theorem F2_absent_count : (univ.filter fun p : P2 × P2 => p.1 ≠ .z true none ∧
    p.2 ≠ .z true none ∧ R2b p.1 p.2 = false).card = 26 := by decide

/-- `z₁^∅` is central. -/
theorem F2_central : IsCentral R2 (P2.z true none) := by
  refine ⟨rfl, fun x => ?_⟩
  cases x <;> simp [R2, R2b]

/-! ## Types on finite frames, computably -/

section fin

variable {W : Type*} [Fintype W]

/-- On a finite frame, the type built from `f` is `(colour, f-image of the successors)`. -/
lemma tpOf_fin {α : Type*} [Fintype α] [DecidableEq α] (R : W → W → Prop) [DecidableRel R]
    (V : ℕ → Set W) (f : W → α) (u : W) :
    tpOf R V f u = (col V u, (univ.filter (R u)).image f) := by
  refine Prod.ext rfl ?_
  ext a
  rw [mem_tpOf]
  simp

end fin

/-- The valuation: true at `w, j, u₁, u₀`. -/
def colb : P2 → Bool
  | .w => true
  | .j => true
  | .u _ => true
  | _ => false

def V2 : ℕ → Set P2 := fun _ => {x | colb x = true}

lemma col_V2 : col V2 = colb := by
  funext x
  cases h : colb x
  · rw [col_eq_false]; simp [V2, h]
  · rw [col_eq_true]; simp [V2, h]

/-- The computable types. -/
def tp1c (x : P2) : T1 := (colb x, (univ.filter (R2 x)).image colb)
def tp2c (x : P2) : T2 := (colb x, (univ.filter (R2 x)).image tp1c)
def tp3c (x : P2) : T3 := (colb x, (univ.filter (R2 x)).image tp2c)

lemma tp1_eq : tp1 R2 V2 = tp1c := by
  funext x; unfold tp1; rw [tpOf_fin, col_V2]; rfl

lemma tp2_eq : tp2 R2 V2 = tp2c := by
  funext x; unfold tp2; rw [tpOf_fin, col_V2, tp1_eq]; rfl

lemma tp3_eq : tp3 R2 V2 = tp3c := by
  funext x; unfold tp3; rw [tpOf_fin, col_V2, tp2_eq]; rfl

/-- **S214(a)**: `w` has the type `T₂` under the valuation true at `w, j, u₁, u₀`. -/
theorem tp3_w : tp3 R2 V2 P2.w = typeT2 := by
  rw [tp3_eq]; decide

/-- `φ_{T₂}` fails at `w`. -/
theorem F2_not_valid : ¬ ValidOn R2 phiT2 := by
  intro h
  have := h V2 P2.w
  simp only [phiT2, sat_neg, sat_hat3] at this
  exact this tp3_w

/-- A frame that maps onto `ℱ₂` realises `T₂`. -/
theorem realises_of_mapsOnto {n : ℕ} {E : Config n} (h : MapsOnto (rel E) R2) :
    RealisesT2 E := by
  by_contra hn
  refine F2_not_valid (ValidOn.of_mapsOnto h ?_)
  intro V u
  simp only [phiT2, sat_neg, sat_hat3]
  exact fun ht => hn ⟨V, u, ht⟩

/-! ## The frame on `Fin 16` -/

/-- An equivalence `P2 ≃ Fin 16`. -/
noncomputable def e16 : P2 ≃ Fin 16 := Fintype.equivFinOfCardEq card_P2

/-- `ℱ₂` on `Fin 16`. -/
def R16 (a b : Fin 16) : Prop := R2 (e16.symm a) (e16.symm b)

lemma mapsOnto_R16_R2 : MapsOnto R16 R2 :=
  ⟨e16.symm, e16.symm.surjective, ⟨fun a b h => h, fun a t ht =>
    ⟨e16 t, by simp [R16, ht], by simp⟩⟩⟩

lemma mapsOnto_R2_R16 : MapsOnto R2 R16 :=
  ⟨e16, e16.surjective, ⟨fun a b h => by simp [R16, h], fun a t ht =>
    ⟨e16.symm t, by simpa [R16] using ht, by simp⟩⟩⟩

lemma mapsOnto_iff {W : Type*} (R : W → W → Prop) : MapsOnto R R16 ↔ MapsOnto R R2 := by
  constructor
  · rintro ⟨f, hs, hf⟩
    obtain ⟨g, hgs, hg⟩ := mapsOnto_R16_R2
    exact ⟨g ∘ f, hgs.comp hs, ⟨fun a b h => hg.forth _ _ (hf.forth a b h), fun a t ht => by
      obtain ⟨b, hb, hbt⟩ := hg.back (f a) t ht
      obtain ⟨c, hc, hcb⟩ := hf.back a b hb
      exact ⟨c, hc, by simp [hcb, hbt]⟩⟩⟩
  · rintro ⟨f, hs, hf⟩
    obtain ⟨g, hgs, hg⟩ := mapsOnto_R2_R16
    exact ⟨g ∘ f, hgs.comp hs, ⟨fun a b h => hg.forth _ _ (hf.forth a b h), fun a t ht => by
      obtain ⟨b, hb, hbt⟩ := hg.back (f a) t ht
      obtain ⟨c, hc, hcb⟩ := hf.back a b hb
      exact ⟨c, hc, by simp [hcb, hbt]⟩⟩⟩

theorem R16_central : IsCentral R16 (e16 (P2.z true none)) := by
  refine ⟨by simpa [R16] using F2_central.1, fun x => ?_⟩
  have := F2_central.2 (e16.symm x)
  simpa [R16] using this

theorem R16_not_valid : ¬ ValidOn R16 phiT2 :=
  fun h => F2_not_valid (ValidOn.of_mapsOnto mapsOnto_R16_R2 h)

end Modal.S214
