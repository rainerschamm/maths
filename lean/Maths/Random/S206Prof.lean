import Maths.Random.S236Types

/-!
# One-variable types: profiles, exchange of colours, computable types (for S206 and S219)

Shared definitions for Propositions 206 and 219 (monograph chapter 12, `prop:global-depth-three`,
`prop:three-types`). Types are those of `Maths/Random/S236Types.lean` (`T1`, `T2`, `T3`, `tp1`,
`tp2`, `tp3`, the colour `col`, the variable `var 0`).

* The six 1-types `g_c`, `d_c`, `e_c` in the letters of statement 219 and the monograph
  (`d_c` sees only the other colour, `e_c` only its own).
* `s206profile R V`: the set of the 1-types of the points (the *profile*, Proposition 206).
* `s206PiCond c Π`: conditions (1) and (2) of Proposition 219(b) on the set `Π` of 1-types with
  central colour `c`; `s206_profile_piCond`: the profile of a frame with a central point satisfies
  them; `s206_piCond_thirteen` (by `decide`): every such `Π` is one of the thirteen profiles.
* `s206ex1`, `s206ex2`, `s206ex3`, `s206exV`: exchanging the colours (the substitution `p ↦ ¬p`);
  `s206_tp3_exV`: types of the exchanged valuation are the exchanged types.
* `s206ctp`: computable types for frames given by a Boolean relation (`s206_tpOf_eq_ctp`), so that
  the types on concrete small frames can be computed by `decide`.
-/

namespace Modal.S206

open Modal Modal.S236 Finset

/-! ## The six 1-types and the thirteen profiles -/

/-- `g_0`: colour 0, sees both colours. -/
def g0 : T1 := (false, {false, true})
/-- `g_1`: colour 1, sees both colours. -/
def g1 : T1 := (true, {false, true})
/-- `d_0`: colour 0, sees only colour 1. -/
def d0 : T1 := (false, {true})
/-- `d_1`: colour 1, sees only colour 0. -/
def d1 : T1 := (true, {false})
/-- `e_0`: colour 0, sees only colour 0. -/
def e0 : T1 := (false, {false})
/-- `e_1`: colour 1, sees only colour 1. -/
def e1 : T1 := (true, {true})

/-- The thirteen profiles of Proposition 206(a), in the book's order. -/
def s206thirteen : List (Finset T1) :=
  [{e0}, {e1}, {g0, g1}, {g0, d1}, {g0, g1, d1}, {g0, g1, e0}, {g0, d1, e0}, {g0, g1, d1, e0},
   {g1, d0}, {g0, g1, d0}, {g0, g1, e1}, {g1, d0, e1}, {g0, g1, d0, e1}]

/-- The eleven profiles of Proposition 206(b): all but the kernel profile `{g₀, d₁}` and its
exchange `{g₁, d₀}`. -/
def s206eleven : List (Finset T1) :=
  [{e0}, {e1}, {g0, g1}, {g0, g1, d1}, {g0, g1, e0}, {g0, d1, e0}, {g0, g1, d1, e0},
   {g0, g1, d0}, {g0, g1, e1}, {g1, d0, e1}, {g0, g1, d0, e1}]

/-- Conditions (1) and (2) of Proposition 219(b) for a set `Π` of 1-types and the colour `c` of
the central point: `t_x = (c, col Π) ∈ Π`, and every `(c_ρ, X_ρ) ∈ Π` has `c ∈ X_ρ ⊆ col Π`. -/
def s206PiCond (c : Bool) (P : Finset T1) : Prop :=
  (c, colSet P) ∈ P ∧ ∀ ρ ∈ P, c ∈ ρ.2 ∧ ρ.2 ⊆ colSet P

instance (c : Bool) (P : Finset T1) : Decidable (s206PiCond c P) := by
  unfold s206PiCond; infer_instance

set_option maxRecDepth 100000 in
/-- **Every set of 1-types satisfying (1), (2) is one of the thirteen profiles** (`decide`, over
all `2 · 2⁸` pairs). -/
theorem s206_piCond_thirteen : ∀ c : Bool, ∀ P : Finset T1, s206PiCond c P → P ∈ s206thirteen := by
  decide +kernel

/-! ## Profiles -/

section profile

variable {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)

open Classical in
/-- The profile: the set of the 1-types of the points. -/
noncomputable def s206profile : Finset T1 := univ.filter fun ρ => ∃ u, tp1 R V u = ρ

variable {R V}

lemma s206_mem_profile (ρ : T1) : ρ ∈ s206profile R V ↔ ∃ u, tp1 R V u = ρ := by
  classical
  simp [s206profile]

lemma s206_tp1_mem_profile (u : W) : tp1 R V u ∈ s206profile R V :=
  (s206_mem_profile _).2 ⟨u, rfl⟩

lemma s206_mem_colSet {α : Type*} (s : Finset (Bool × α)) (b : Bool) :
    b ∈ colSet s ↔ ∃ a ∈ s, a.1 = b := by
  simp [colSet]

lemma s206_mem_colSet_profile (b : Bool) : b ∈ colSet (s206profile R V) ↔ ∃ u, col V u = b := by
  rw [s206_mem_colSet]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := (s206_mem_profile a).1 ha
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, s206_tp1_mem_profile u, rfl⟩

/-- The 1-type of a central point is `(c_x, col Π)`. -/
lemma s206_tp1_central {x : W} (hx : IsCentral R x) :
    tp1 R V x = (col V x, colSet (s206profile R V)) := by
  refine Prod.ext rfl ?_
  ext b
  rw [mem_tp1, s206_mem_colSet_profile]
  exact ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w, (hx.2 w).1, h⟩⟩

/-- **The profile of a frame with a central point satisfies (1) and (2) of Proposition 219(b).** -/
theorem s206_profile_piCond {x : W} (hx : IsCentral R x) :
    s206PiCond (col V x) (s206profile R V) := by
  refine ⟨?_, fun ρ hρ => ?_⟩
  · rw [← s206_tp1_central hx]; exact s206_tp1_mem_profile x
  · obtain ⟨u, rfl⟩ := (s206_mem_profile ρ).1 hρ
    refine ⟨(mem_tp1 u _).2 ⟨x, (hx.2 u).2, rfl⟩, fun b hb => ?_⟩
    obtain ⟨w, -, rfl⟩ := (mem_tp1 u b).1 hb
    exact (s206_mem_colSet_profile _).2 ⟨w, rfl⟩

/-- **Proposition 206(a), first half**: on a frame with a central point every valuation has one of
the thirteen profiles. -/
theorem s206_profile_thirteen {x : W} (hx : IsCentral R x) : s206profile R V ∈ s206thirteen :=
  s206_piCond_thirteen _ _ (s206_profile_piCond hx)

lemma s206_profile_eq_image [Fintype W] : s206profile R V = univ.image (tp1 R V) := by
  ext ρ
  rw [s206_mem_profile]
  simp

end profile

/-! ## Exchanging the colours -/

/-- Exchange on 1-types. -/
def s206ex1 (ρ : T1) : T1 := (!ρ.1, ρ.2.image (!·))
/-- Exchange on 2-types. -/
def s206ex2 (σ : T2) : T2 := (!σ.1, σ.2.image s206ex1)
/-- Exchange on 3-types. -/
def s206ex3 (τ : T3) : T3 := (!τ.1, τ.2.image s206ex2)

lemma s206_ex1_ex1 (ρ : T1) : s206ex1 (s206ex1 ρ) = ρ := by
  obtain ⟨c, K⟩ := ρ
  simp only [s206ex1, Bool.not_not, Finset.image_image]
  congr 1
  conv_rhs => rw [← Finset.image_id (s := K)]
  congr 1
  funext b
  simp

lemma s206_ex2_ex2 (σ : T2) : s206ex2 (s206ex2 σ) = σ := by
  obtain ⟨c, S⟩ := σ
  simp only [s206ex2, Bool.not_not, Finset.image_image]
  congr 1
  conv_rhs => rw [← Finset.image_id (s := S)]
  congr 1
  funext ρ
  simp [s206_ex1_ex1]

lemma s206_ex3_ex3 (τ : T3) : s206ex3 (s206ex3 τ) = τ := by
  obtain ⟨c, T⟩ := τ
  simp only [s206ex3, Bool.not_not, Finset.image_image]
  congr 1
  conv_rhs => rw [← Finset.image_id (s := T)]
  congr 1
  funext σ
  simp [s206_ex2_ex2]

/-- Membership in the image under an involution. -/
lemma s206_mem_image_invol {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ a, e (e a) = a)
    (s : Finset α) (a : α) : a ∈ s.image e ↔ e a ∈ s := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨b, hb, h⟩ => by rw [← h, he]; exact hb, fun h => ⟨e a, h, he a⟩⟩

section exchange

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- The exchanged valuation: `p` replaced by `¬p` (other variables unchanged). -/
def s206exV (V : ℕ → Set W) : ℕ → Set W := fun a => if a = 0 then (V 0)ᶜ else V a

lemma s206_col_exV (u : W) : col (s206exV V) u = !col V u := by
  classical
  simp [col, s206exV]

/-- The generic step: the exchanged valuation exchanges the types. -/
lemma s206_tpOf_exV {α : Type*} [Fintype α] [DecidableEq α] (f f' : W → Bool × α)
    (e : Bool × α → Bool × α) (he : ∀ a, e (e a) = a) (hf : ∀ w, f' w = e (f w)) (u : W) :
    tpOf R (s206exV V) f' u = (!(tpOf R V f u).1, (tpOf R V f u).2.image e) := by
  refine Prod.ext (s206_col_exV u) ?_
  ext a
  rw [s206_mem_image_invol he, mem_tpOf, mem_tpOf]
  refine exists_congr fun w => and_congr Iff.rfl ?_
  rw [hf]
  exact ⟨fun h => by rw [← h, he], fun h => by rw [h, he]⟩

lemma s206_tp1_exV (u : W) : tp1 R (s206exV V) u = s206ex1 (tp1 R V u) := by
  classical
  refine Prod.ext (s206_col_exV u) ?_
  ext b
  rw [s206ex1, s206_mem_image_invol (fun b => Bool.not_not b), mem_tp1, mem_tp1]
  refine exists_congr fun w => and_congr Iff.rfl ?_
  rw [s206_col_exV]
  exact ⟨fun h => by rw [← h, Bool.not_not], fun h => by rw [h, Bool.not_not]⟩

lemma s206_tp2_exV (u : W) : tp2 R (s206exV V) u = s206ex2 (tp2 R V u) := by
  classical
  have := s206_tpOf_exV (R := R) (V := V) (tp1 R V) (tp1 R (s206exV V)) s206ex1
    s206_ex1_ex1 (fun w => s206_tp1_exV w) u
  exact this

lemma s206_tp3_exV (u : W) : tp3 R (s206exV V) u = s206ex3 (tp3 R V u) := by
  classical
  exact s206_tpOf_exV (R := R) (V := V) (tp2 R V) (tp2 R (s206exV V)) s206ex2
    s206_ex2_ex2 (fun w => s206_tp2_exV w) u

lemma s206_profile_exV : s206profile R (s206exV V) = (s206profile R V).image s206ex1 := by
  ext ρ
  rw [s206_mem_image_invol s206_ex1_ex1, s206_mem_profile, s206_mem_profile]
  refine exists_congr fun u => ?_
  rw [s206_tp1_exV]
  exact ⟨fun h => by rw [← h, s206_ex1_ex1], fun h => by rw [h, s206_ex1_ex1]⟩

end exchange

/-! ## Computable types on frames given by a Boolean relation -/

section computable

variable {W : Type*} [Fintype W]

/-- The type built from `g` on a frame given by the Boolean relation `Rb` and colours `f`. -/
def s206ctp {α : Type*} [DecidableEq α] (Rb : W → W → Bool) (f : W → Bool) (g : W → α)
    (u : W) : Bool × Finset α :=
  (f u, (univ.filter fun w => Rb u w = true).image g)

/-- The valuation given by colours `f` (every variable true at the points of colour 1). -/
def s206vOf (f : W → Bool) : ℕ → Set W := fun _ => {u | f u = true}

variable {R : W → W → Prop} {Rb : W → W → Bool} {f : W → Bool}

omit [Fintype W] in
lemma s206_col_vOf (u : W) : col (s206vOf f) u = f u := by
  classical
  cases h : f u <;> simp [col, s206vOf, h]

lemma s206_tpOf_eq_ctp {α : Type*} [Fintype α] [DecidableEq α] (hR : ∀ u v, R u v ↔ Rb u v = true)
    (g : W → α) (u : W) : tpOf R (s206vOf f) g u = s206ctp Rb f g u := by
  refine Prod.ext (s206_col_vOf u) ?_
  ext a
  rw [mem_tpOf]
  simp [s206ctp, hR]

lemma s206_tp1_eq (hR : ∀ u v, R u v ↔ Rb u v = true) :
    tp1 R (s206vOf f) = s206ctp Rb f f := by
  funext u
  have h : col (s206vOf f) = f := funext fun u => s206_col_vOf u
  unfold tp1
  rw [h]
  exact s206_tpOf_eq_ctp hR f u

lemma s206_tp2_eq (hR : ∀ u v, R u v ↔ Rb u v = true) :
    tp2 R (s206vOf f) = s206ctp Rb f (s206ctp Rb f f) := by
  funext u
  unfold tp2
  rw [s206_tp1_eq hR]
  exact s206_tpOf_eq_ctp hR _ u

lemma s206_tp3_eq (hR : ∀ u v, R u v ↔ Rb u v = true) :
    tp3 R (s206vOf f) = s206ctp Rb f (s206ctp Rb f (s206ctp Rb f f)) := by
  funext u
  unfold tp3
  rw [s206_tp2_eq hR]
  exact s206_tpOf_eq_ctp hR _ u

lemma s206_profile_eq_ctp (hR : ∀ u v, R u v ↔ Rb u v = true) :
    s206profile R (s206vOf f) = univ.image (s206ctp Rb f f) := by
  rw [s206_profile_eq_image, s206_tp1_eq hR]

end computable

end Modal.S206
