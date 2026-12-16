import Maths.Random.S208Asym
import Maths.Statements.S207
import Maths.Statements.S205
import Maths.Statements.S167

/-!
# S208 (monograph chapter 12): the frame `𝓕_t` is present; five seven-point images; `t` on them

Source: `thesis/statements/208-a-frame-that-realises-t.md` and the monograph, chapter 12. `p = 1/2`.

**The frame `𝓕_t`** (`Ft`, on `Fin 11`): `0 = x` (central), `1 = w`, `2 = j`, `3 = u₁`, `4 = u₀`,
`5 = x₁₀`, `6 = x₀₁`, `7 = y₁₁`, `8 = y₁₀`, `9 = y₀₁`, `10 = y₀₀`; all arrows, loops included,
except the book's 19 (`FtAbs`): `w ↛ w, j, u₁, u₀, y₁₁, y₁₀, y₀₁, y₀₀`; `j ↛ w, j, u₁, u₀`;
`u₀, x₀₁, y₀₁, y₀₀ ↛ w`; `x₁₀, y₁₀, y₀₀ ↛ j`.

## Statements

* **(a)** `S208a`: `Present (1/2) Ft` — the probability that the random frame has an
  `𝓕_t`-partition (a surjective p-morphism onto `𝓕_t`) tends to `1`.
* **(b)** `S208b`: each of the five frames `G7 (L i)` with seven points (central `0`, the missing
  arrows among `1..6` as in the book's table) is present, being an image of `𝓕_t` by the explicit
  map `qmap i` (checked by `decide`). The maps are the blocks of the monograph's table
  (`tab:Ft-images`, blocks of `x; y₁, …, y₆`); the statement file lists the same blocks in another
  order.
* **(c)** `S208c_Ft`: with the valuation true at `w, j, u₁, u₀`, the point `w` of `𝓕_t` has the
  type `t` (`typeT` of `Maths/Statements/S207.lean`); `S208c_seven`: on the first seven-point frame,
  with the valuation true at the blocks `{w}, {j}, {u₀}` (points `6, 5, 4`), the point `6` (`{w}`)
  has the type `t`; `S208c_refuted`: `φ_t` is not valid on this present seven-point frame.

## Proof

`Maths/Random/S208*.lean`, for the frames `F(P)` of Theorem 210 with every parameter `P`;
`𝓕_t = F(aE = 0, λ = α = g = 0)` up to the isomorphism `ftIso` (checked by `decide`). The book's
configuration (Theorem 207's `D_{S,w}`, here `Dg`), its blocks and its Lemma 2 (`partition`), the
second moment (`s208_fixed`, with Theorem 207's ratio), and `P(H | D) → 1` (`pr_badH_le`).
Differences from the book, none affecting the statement:
* the window: `k` largest with `9k 2^k ≤ 4n` (`u ∈ [2.25k, 4.5(k+1))`) instead of `u ≥ 2.6k`;
* the cluster sizes by Chebyshev restricted to `D` on single signatures instead of Chernoff; the
  pair bound with one common `γ_i` for all cases (see `Maths/Random/S208Pair.lean`).
* Only the limit; no rate.

## Not formalised

That the five seven-point classes were left open by the classifier, the count of 52 image classes
(the Remarks), and "seven points is the least number possible" (rests on Proposition 206(d)).
`φ_t ∉ Λ` is given as "`φ_t` is refuted on a present (hence not absent) finite frame"
(`S208c_refuted`, with `S208b`).
-/

namespace Modal.S208

open Modal.Random Modal.S207 Modal.S236 Modal.S209 Finset Filter Topology

/-! ## Presence of every `F(P)` -/

lemma prob_not_maps (P : Par) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ MapsOnto (rel E) (RF P)) =
      pr (1 / 2) (fun x : St n => ¬ MapsOnto (Rx x) (RF P)) := by
  rw [prob_eq_pr]; rfl

/-- **Every `F(P)` is present at `p = 1/2`** (Theorems 208(a) and 210(a)). -/
theorem present_RF (P : Par) : Present (1 / 2) (RF P) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (s208_tendsto P)
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => MapsOnto (rel E) (RF P))
  rw [prob_not_maps] at this
  linarith

/-! ## The frame `𝓕_t` -/

/-- The 19 absent arrows of `𝓕_t`. -/
def FtAbs : Finset (Fin 11 × Fin 11) :=
  {(1, 1), (1, 2), (1, 3), (1, 4), (1, 7), (1, 8), (1, 9), (1, 10),
   (2, 1), (2, 2), (2, 3), (2, 4),
   (4, 1), (6, 1), (9, 1), (10, 1),
   (5, 2), (8, 2), (10, 2)}

/-- **The frame `𝓕_t`.** -/
def Ft (a b : Fin 11) : Prop := (a, b) ∉ FtAbs

instance : DecidableRel Ft := fun a b => by unfold Ft; infer_instance

lemma FtAbs_card : FtAbs.card = 19 := by decide

/-- The parameters of `𝓕_t`: `E = x₀₀`, `λ = α = g = 0`. -/
def P0 : Par := ⟨false, false, false, false⟩

/-- The labels of `𝓕_t` in `Fin 11`. -/
def toFin : Pt → Fin 11
  | .o true true true => 0
  | .w => 1
  | .j => 2
  | .u true => 3
  | .u false => 4
  | .o true true false => 5
  | .o true false true => 6
  | .o false true true => 7
  | .o false true false => 8
  | .o false false true => 9
  | .o false false false => 10
  | .o true false false => 0

/-- The inverse labelling. -/
def ofFin : Fin 11 → FPt P0 := ![
  ⟨.o true true true, by decide⟩, ⟨.w, by decide⟩, ⟨.j, by decide⟩, ⟨.u true, by decide⟩,
  ⟨.u false, by decide⟩, ⟨.o true true false, by decide⟩, ⟨.o true false true, by decide⟩,
  ⟨.o false true true, by decide⟩, ⟨.o false true false, by decide⟩,
  ⟨.o false false true, by decide⟩, ⟨.o false false false, by decide⟩]

/-- `F(P₀) ≅ 𝓕_t`. -/
def ftIso : FPt P0 ≃ Fin 11 where
  toFun p := toFin p.1
  invFun := ofFin
  left_inv := by decide
  right_inv := by decide

lemma ftIso_frameIso : FrameIso (RF P0) Ft ftIso := by
  unfold FrameIso; decide

/-- **Theorem 208(a)**: `𝓕_t` is present at `p = 1/2`. -/
theorem S208a : Present (1 / 2) Ft :=
  s205_present_image (by norm_num) (by norm_num) (present_RF P0)
    (s167_iso_mapsOnto ftIso ftIso_frameIso)

/-! ## (b): five seven-point images -/

/-- A frame on `Fin 7` by its missing arrows. -/
def G7 (L : Finset (Fin 7 × Fin 7)) (a b : Fin 7) : Prop := (a, b) ∉ L

instance (L : Finset (Fin 7 × Fin 7)) : DecidableRel (G7 L) := fun a b => by
  unfold G7; infer_instance

/-- The missing arrows of the five classes of the table (among the non-central points `1..6`). -/
def L : Fin 5 → Finset (Fin 7 × Fin 7) := ![
  {(1, 5), (2, 6), (3, 5), (3, 6), (4, 6), (5, 4), (5, 5), (5, 6), (6, 3), (6, 4), (6, 5), (6, 6)},
  {(1, 5), (2, 6), (3, 5), (3, 6), (5, 4), (5, 5), (5, 6), (6, 3), (6, 4), (6, 5), (6, 6)},
  {(1, 5), (2, 6), (3, 5), (4, 5), (4, 6), (5, 5), (5, 6), (6, 3), (6, 4), (6, 5), (6, 6)},
  {(1, 5), (2, 6), (3, 6), (4, 5), (4, 6), (5, 5), (5, 6), (6, 3), (6, 4), (6, 5), (6, 6)},
  {(1, 5), (2, 6), (4, 5), (4, 6), (5, 5), (5, 6), (6, 3), (6, 4), (6, 5), (6, 6)}]

/-- The quotient maps `𝓕_t → G7 (L i)` (the blocks of the table, numbered as the first column):
the value at `x, w, j, u₁, u₀, x₁₀, x₀₁, y₁₁, y₁₀, y₀₁, y₀₀`. -/
def qmap : Fin 5 → Fin 11 → Fin 7 := ![
  ![0, 6, 5, 0, 4, 1, 2, 0, 1, 2, 3],
  ![0, 6, 5, 4, 2, 1, 2, 0, 1, 2, 3],
  ![0, 6, 5, 0, 2, 1, 2, 0, 3, 2, 4],
  ![0, 6, 5, 0, 2, 1, 2, 0, 1, 3, 4],
  ![0, 6, 5, 0, 2, 1, 2, 3, 1, 2, 4]]

lemma isPMorphism_of {W F : Type*} {R : W → W → Prop} {RF : F → F → Prop} {f : W → F}
    (h1 : ∀ u v, R u v → RF (f u) (f v)) (h2 : ∀ u t, RF (f u) t → ∃ v, R u v ∧ f v = t) :
    IsPMorphism R RF f := ⟨h1, h2⟩

lemma qmap_forth : ∀ i : Fin 5, ∀ u v, Ft u v → G7 (L i) (qmap i u) (qmap i v) := by decide

lemma qmap_back : ∀ i : Fin 5, ∀ u t, G7 (L i) (qmap i u) t → ∃ v, Ft u v ∧ qmap i v = t := by
  decide

lemma qmap_surj : ∀ i : Fin 5, ∀ t, ∃ u, qmap i u = t := by decide

lemma Ft_maps (i : Fin 5) : MapsOnto Ft (G7 (L i)) :=
  ⟨qmap i, qmap_surj i, isPMorphism_of (qmap_forth i) (qmap_back i)⟩

/-- **Theorem 208(b)**: the five seven-point frames of the table are images of `𝓕_t`, hence
present at `p = 1/2`. -/
theorem S208b (i : Fin 5) : MapsOnto Ft (G7 (L i)) ∧ Present (1 / 2) (G7 (L i)) :=
  ⟨Ft_maps i, s205_present_image (by norm_num) (by norm_num) S208a (Ft_maps i)⟩

/-- Point `0` is central in each of them. -/
lemma G7_central (i : Fin 5) : IsCentral (G7 (L i)) 0 := by
  unfold IsCentral; revert i; decide

/-! ## (c): the type `t` -/

section types

variable {W : Type*} [Fintype W] [DecidableEq W] (R : W → W → Prop) [DecidableRel R]
  (cb : W → Bool)

/-- The valuation true where `cb` is. -/
def valOf : ℕ → Set W := fun _ => {u | cb u = true}

lemma col_valOf (u : W) : col (valOf cb) u = cb u := by
  cases h : cb u
  · exact col_eq_false.2 (by simp [valOf, h])
  · exact col_eq_true.2 (by simp [valOf, h])

lemma tpOf_eq {α : Type*} [Fintype α] [DecidableEq α] (V : ℕ → Set W) (f : W → α) (u : W) :
    tpOf R V f u = (col V u, (univ.filter fun w => R u w).image f) := by
  refine Prod.ext rfl ?_
  ext a
  rw [mem_tpOf]
  simp [mem_image]

/-- Computable 1-, 2-, 3-types. -/
def c1 (u : W) : T1 := (cb u, (univ.filter fun w => R u w).image cb)
def c2 (u : W) : T2 := (cb u, (univ.filter fun w => R u w).image (c1 R cb))
def c3 (u : W) : T3 := (cb u, (univ.filter fun w => R u w).image (c2 R cb))

lemma tp3_eq (u : W) : tp3 R (valOf cb) u = c3 R cb u := by
  have h1 : tp1 R (valOf cb) = c1 R cb := by
    funext v
    rw [tp1, tpOf_eq, col_valOf, show col (valOf cb) = cb from funext (col_valOf cb)]
    rfl
  have h2 : tp2 R (valOf cb) = c2 R cb := by
    funext v
    rw [tp2, tpOf_eq, col_valOf, h1]
    rfl
  rw [tp3, tpOf_eq, col_valOf, h2]
  rfl

end types

/-- The valuation of (c) on `𝓕_t`: true at `w, j, u₁, u₀`. -/
def cbFt : Fin 11 → Bool :=
  ![false, true, true, true, true, false, false, false, false, false, false]

/-- The valuation of (c) on the first seven-point frame: true at `{w}, {j}, {u₀}`. -/
def cb7 : Fin 7 → Bool := ![false, false, false, false, true, true, true]

/-- **Theorem 208(c)**, on `𝓕_t`: `w` has the type `t`. -/
theorem S208c_Ft : tp3 Ft (valOf cbFt) 1 = typeT := by
  rw [tp3_eq]; decide

/-- **Theorem 208(c)**, on the first seven-point frame: the block `{w}` has the type `t`. -/
theorem S208c_seven : tp3 (G7 (L 0)) (valOf cb7) 6 = typeT := by
  rw [tp3_eq]; decide

/-- `φ_t` is refuted on the present seven-point frame `G7 (L 0)`. -/
theorem S208c_refuted : Present (1 / 2) (G7 (L 0)) ∧ ¬ ValidOn (G7 (L 0)) phiT := by
  refine ⟨(S208b 0).2, fun h => ?_⟩
  have := h (valOf cb7) 6
  simp only [phiT, sat_neg, sat_hat3] at this
  exact this S208c_seven

end Modal.S208
