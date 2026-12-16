import Maths.Statements.S218
import Maths.Statements.S220
import Maths.Statements.S236

/-!
# The three definitions of modal types, related

The project has three independent definitions of types:

* `Maths/Statements/S218.lean`: `s218Ty m d`, `s218tp`, `s218hat`, any depth `d`, variables
  `Fin m`, formulae in `Formula (Fin m)`; `s218pn`, `s218TF`, `S218a`.
* `Maths/Random/S236Types.lean`: one variable `var 0` of `Formula ℕ`, depth `≤ 3`: `T1`, `T2`,
  `T3`, `tp1`–`tp3`, `hat1`–`hat3` (`sat_hat3`); `Modal.S236.Realises`, `negHat_mem_MLas`.
* `Maths/Random/S220Types.lean`: the same types with their own maps `t1`–`t3` and formulae
  `f1`–`f3` (`sat_f3`); `Modal.S220.pn`, `S220ab`.

## Verified here

**S236 and S220.** The type `Modal.S236.T3` *is* `Modal.S220.T3` (both are
`Bool × Finset (Bool × Finset (Bool × Finset Bool))`), so the translation is the identity
(`ty_toS220 := id`), and so are those of the 1- and 2-types:
* `ty_tp1_eq`, `ty_tp2_eq`, `ty_tp3_eq`: `tp_i R V u = t_i R V u` on every frame and valuation, so a
  point has S236-type `τ` iff it has the S220-type `τ` (`ty_tp3_iff`);
* `ty_sat_hat3_iff_f3`: `hat3 τ` and `f3 τ` hold at the same points of every model, hence
  `ty_validOn_hat3_iff`, `ty_Pn_negHat` and `ty_negHat_mem_MLas_iff` (`¬hat3 τ ∈ ML^as_p` iff
  `¬f3 τ ∈ ML^as_p`, every `p`);
* `ty_pn_eq`: `Modal.S220.pn τ n = Pr_{1/2}(Modal.S236.Realises τ)` (the events are equal);
* `ty_g0_eq`, ..., `ty_Ae_eq`, `ty_tauDagger_eq`: the named types of the two files agree.

**S236 and S218 at `m = 1`.** The representations differ: S218's 0-type is a subset of `Fin 1`
(not a `Bool`) and its `(d+1)`-type is a pair (0-type, set of `d`-types). The equivalences
`ty_E0 : Bool ≃ s218Ty 1 0` (`true ↦ {0}`, `false ↦ ∅`), `ty_E1 : T1 ≃ s218Ty 1 1`,
`ty_E2 : T2 ≃ s218Ty 1 2`, `ty_E3 : T3 ≃ s218Ty 1 3` (componentwise, `ty_Succ`: `Equiv.prodCongr`
and `Equiv.finsetCongr`) are **bijections**, so the S236 types are exactly S218's at `m = 1`,
`d = 1, 2, 3`. A valuation `V : ℕ → Set W` of S236 is read as `ty_val V = fun _ => V 0` in S218;
every `V₁ : Fin 1 → Set W` is of this form (`ty_val_ofFin1`).
* `ty_tp1_E1`, `ty_tp2_E2`, `ty_tp3_E3` (and `ty_col_E0`):
  `s218tp R (ty_val V) d u = E_d (tp_d R V u)`; `ty_tp3_E3'` for every `V₁ : Fin 1 → Set W`;
* `ty_sat_hat3_iff_s218`: `hat3 τ` holds at `u` under `V` iff `s218hat 3 (ty_E3 τ)` does under
  `ty_val V`;
* `ty_realises_iff`, `ty_s218pn_eq`: the realisation events are equal, so
  `s218pn p (ty_E3 τ) n = Pr_p(Modal.S236.Realises τ)` for every `p`.
* Formulae: `ty_toNat : Formula (Fin 1) → Formula ℕ` and `ty_toFin1 : Formula ℕ → Formula (Fin 1)`
  (every variable to `var 0`), depth preserved; `ty_mem_MLas_toNat`: `ψ ∈ ML^as_p(Fin 1)` iff
  `ty_toNat ψ ∈ ML^as_p(ℕ)`; for `φ : Formula ℕ` with only the variable `0` (`ty_OneVar φ`),
  `ty_toNat (ty_toFin1 φ) = φ`. `ty_sat_toNat_s218hat`: `ty_toNat (s218hat 3 (ty_E3 τ))` and
  `hat3 τ` hold at the same points.

**Consequences.**
* `ty_S220ab`: under the hypotheses of S220 (at `p = 1/2`), for the S236 type `τ`:
  `Pr(Realises τ) → 0`, `¬hat3 τ ∈ ML^as`, `s218pn (1/2) (ty_E3 τ) → 0` and
  `¬s218hat 3 (ty_E3 τ) ∈ ML^as(Fin 1)`.
* `ty_S236`: under `Hyp236 τ`, `0 < p < 1`: `s218pn p (ty_E3 τ) → 0`,
  `¬s218hat 3 (ty_E3 τ) ∈ ML^as_p(Fin 1)`, `¬f3 τ ∈ ML^as_p`; `ty_S236_pn`: at `p = 1/2`
  also `Modal.S220.pn τ → 0`.
* `ty_S218a_fin1` and `ty_S218a`: **S218(a) with the types of S236**: for a one-variable formula
  `φ` of depth `≤ 3` (in `Formula (Fin 1)`, or in `Formula ℕ` using only `var 0`),
  `φ ∈ ML^as_p` iff `Pr_p(Realises τ) → 0` for every S236 3-type `τ` that refutes `φ`
  (`ty_Refutes τ φ`: some point of some model has type `τ` and falsifies `φ`), `0 ≤ p ≤ 1`.
* `ty_MLas_of_criteria`: at `p = 1/2`, if every 3-type refuting such a `φ` satisfies `Hyp236` or
  the hypotheses of S220, then `φ ∈ ML^as`.

Nothing here is unverified; it is bookkeeping between the three files, which are not modified.
-/

namespace Modal.Types

open Formula Finset Filter Topology Modal.Random
open Modal.S236 (T1 T2 T3 tp1 tp2 tp3 col tpOf hat3 Hyp236)

/-! ## S236 and S220: the same types, the same maps -/

/-- The translation from S236's 3-types to S220's: the identity (the types are the same). -/
def ty_toS220 : Modal.S236.T3 → Modal.S220.T3 := id

example : Modal.S236.T3 = Modal.S220.T3 := rfl
example : Modal.S236.T2 = Modal.S220.T2 := rfl
example : Modal.S236.T1 = Modal.S220.T1 := rfl

section S220

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma ty_col_eq (u : W) : col V u = Modal.S220.colB V u := rfl

lemma ty_tp1_eq (u : W) : tp1 R V u = Modal.S220.t1 R V u := by
  ext1
  · rfl
  · ext b; rw [Modal.S236.mem_tp1, Modal.S220.mem_t1]; rfl

lemma ty_tp2_eq (u : W) : tp2 R V u = Modal.S220.t2 R V u := by
  ext1
  · rfl
  · ext t; rw [Modal.S236.mem_tp2, Modal.S220.mem_t2]; simp only [ty_tp1_eq]

/-- **The 3-type maps of S236 and S220 agree** on every frame and valuation. -/
lemma ty_tp3_eq (u : W) : tp3 R V u = Modal.S220.t3 R V u := by
  ext1
  · rfl
  · ext σ; rw [Modal.S236.mem_tp3, Modal.S220.mem_t3]; simp only [ty_tp2_eq]

lemma ty_tp3_iff (u : W) (τ : T3) : tp3 R V u = τ ↔ Modal.S220.t3 R V u = ty_toS220 τ := by
  rw [ty_tp3_eq]; rfl

/-- **`hat3 τ` and `f3 τ` are equivalent**: they hold at the same points of every model. -/
lemma ty_sat_hat3_iff_f3 (τ : T3) (u : W) :
    Sat R V (hat3 τ) u ↔ Sat R V (Modal.S220.f3 (ty_toS220 τ)) u := by
  rw [Modal.S236.sat_hat3, Modal.S220.sat_f3, ty_tp3_eq]; rfl

lemma ty_validOn_hat3_iff (τ : T3) :
    ValidOn R (hat3 τ) ↔ ValidOn R (Modal.S220.f3 (ty_toS220 τ)) := by
  simp only [ValidOn, ty_sat_hat3_iff_f3]

end S220

/-- Formulae true at the same points of every model have the same `P_n`. -/
lemma ty_Pn_congr {α : Type*} {φ ψ : Formula α}
    (h : ∀ (n : ℕ) (E : Config n), ValidOn (rel E) φ ↔ ValidOn (rel E) ψ) (p : ℝ) (n : ℕ) :
    Pn p n φ = Pn p n ψ := by
  unfold Pn; congr 1; funext E; exact propext (h n E)

lemma ty_Pn_negHat (τ : T3) (p : ℝ) (n : ℕ) :
    Pn p n (neg (hat3 τ)) = Pn p n (neg (Modal.S220.f3 (ty_toS220 τ))) :=
  ty_Pn_congr (fun _ _ => by simp only [ValidOn, sat_neg, ty_sat_hat3_iff_f3]) p n

/-- `¬hat3 τ ∈ ML^as_p` iff `¬f3 τ ∈ ML^as_p`, for every `p`. -/
lemma ty_negHat_mem_MLas_iff (τ : T3) (p : ℝ) :
    neg (hat3 τ) ∈ MLas p ℕ ↔ neg (Modal.S220.f3 (ty_toS220 τ)) ∈ MLas p ℕ := by
  simp only [MLas, Set.mem_ofPred_eq, ty_Pn_negHat]

/-- **The realisation probabilities agree**: S220's `p_n(τ)` is `Pr_{1/2}(Realises τ)`. -/
lemma ty_pn_eq (τ : T3) (n : ℕ) :
    Modal.S220.pn (ty_toS220 τ) n = prob (1 / 2) (Modal.S236.Realises (n := n) τ) := by
  unfold Modal.S220.pn Modal.S236.Realises
  congr 1

/-! The named types of the two files agree. -/

lemma ty_g0_eq : Modal.S236.g0 = Modal.S220.g0 := rfl
lemma ty_g1_eq : Modal.S236.g1 = Modal.S220.g1 := rfl
lemma ty_d1_eq : Modal.S236.d1 = Modal.S220.d1 := rfl
lemma ty_e0_eq : Modal.S236.e0 = Modal.S220.e0 := rfl
lemma ty_Ae_eq : Modal.S236.Ae = Modal.S220.Ae := by decide
lemma ty_tauDagger_eq : Modal.S236.tauDagger = Modal.S220.tauDagger := by decide
lemma ty_t1of (σ : T2) : Modal.S236.t1of σ = Modal.S220.tOf σ := rfl


/-! ## S236 and S218 at `m = 1` -/

/-- Colours as subsets of `Fin 1`: `true ↦ {0}`, `false ↦ ∅`. -/
def ty_B0 : Bool ≃ Finset (Fin 1) where
  toFun b := if b then {0} else ∅
  invFun s := decide ((0 : Fin 1) ∈ s)
  left_inv b := by cases b <;> decide
  right_inv s := by
    by_cases h : (0 : Fin 1) ∈ s
    · ext i; rw [Subsingleton.elim i 0]; simp [h]
    · ext i; rw [Subsingleton.elim i 0]; simp [h]

lemma ty_B0_true : ty_B0 true = {0} := rfl
lemma ty_B0_false : ty_B0 false = ∅ := rfl

/-- Colours as the 0-types of S218 in one variable. -/
def ty_E0 : Bool ≃ s218Ty 1 0 := ty_B0

/-- One level up: `(c, S) ↦ ({0} or ∅, e(S))`. -/
def ty_Succ {d : ℕ} {α : Type*} (e : α ≃ s218Ty 1 d) : Bool × Finset α ≃ s218Ty 1 (d + 1) :=
  ty_B0.prodCongr e.finsetCongr

lemma ty_Succ_fst {d : ℕ} {α : Type*} (e : α ≃ s218Ty 1 d) (x : Bool × Finset α) :
    s218fst (ty_Succ e x) = ty_B0 x.1 := rfl

lemma ty_Succ_snd {d : ℕ} {α : Type*} (e : α ≃ s218Ty 1 d) (x : Bool × Finset α) :
    s218snd (ty_Succ e x) = x.2.map e.toEmbedding := rfl

/-- S236's 1-types are S218's 1-types in one variable. -/
def ty_E1 : T1 ≃ s218Ty 1 1 := ty_Succ ty_E0
/-- S236's 2-types are S218's 2-types in one variable. -/
def ty_E2 : T2 ≃ s218Ty 1 2 := ty_Succ ty_E1
/-- S236's 3-types are S218's 3-types in one variable. -/
def ty_E3 : T3 ≃ s218Ty 1 3 := ty_Succ ty_E2

section S218

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- A valuation of S236 (only `V 0` matters) as a valuation of S218 in one variable. -/
def ty_val (V : ℕ → Set W) : Fin 1 → Set W := fun _ => V 0

/-- A valuation of S218 in one variable as one of S236. -/
def ty_ofFin1 (V₁ : Fin 1 → Set W) : ℕ → Set W := fun _ => V₁ 0

lemma ty_val_ofFin1 (V₁ : Fin 1 → Set W) : ty_val (ty_ofFin1 V₁) = V₁ := by
  funext i; rw [Subsingleton.elim i 0]; rfl

lemma ty_col_E0 (u : W) : s218tp R (ty_val V) 0 u = ty_E0 (col V u) := by
  classical
  change s218t0 (ty_val V) u = ty_B0 (col V u)
  by_cases h : u ∈ V 0
  · have hc : col V u = true := Modal.S236.col_eq_true.2 h
    rw [hc, ty_B0_true]; ext i; rw [Subsingleton.elim i 0, s218_mem_t0]; simp [ty_val, h]
  · have hc : col V u = false := Modal.S236.col_eq_false.2 h
    rw [hc, ty_B0_false]; ext i; rw [Subsingleton.elim i 0, s218_mem_t0]; simp [ty_val, h]

/-- The generic step: S218's `(d+1)`-type is the image of `tpOf f` when its `d`-type is the image
of `f`. -/
lemma ty_step {d : ℕ} {α : Type*} [Fintype α] (e : α ≃ s218Ty 1 d) (f : W → α)
    (hf : ∀ v, s218tp R (ty_val V) d v = e (f v)) (u : W) :
    s218tp R (ty_val V) (d + 1) u = ty_Succ e (tpOf R V f u) := by
  classical
  rw [s218_ext]
  constructor
  · rw [s218_fst_tp, ty_Succ_fst]
    exact ty_col_E0 (R := R) u
  · rw [s218_snd_tp, ty_Succ_snd]
    ext σ
    rw [Finset.mem_map_equiv, Modal.S236.mem_tpOf]
    simp only [mem_filter, mem_univ, true_and, hf, Equiv.eq_symm_apply]

lemma ty_tp1_E1 (u : W) : s218tp R (ty_val V) 1 u = ty_E1 (tp1 R V u) :=
  ty_step ty_E0 (col V) (fun v => ty_col_E0 v) u

lemma ty_tp2_E2 (u : W) : s218tp R (ty_val V) 2 u = ty_E2 (tp2 R V u) :=
  ty_step ty_E1 (tp1 R V) (fun v => ty_tp1_E1 v) u

/-- **The 3-type maps of S236 and S218 commute with `ty_E3`.** -/
lemma ty_tp3_E3 (u : W) : s218tp R (ty_val V) 3 u = ty_E3 (tp3 R V u) :=
  ty_step ty_E2 (tp2 R V) (fun v => ty_tp2_E2 v) u

/-- The same for every valuation `V₁ : Fin 1 → Set W` of S218. -/
lemma ty_tp3_E3' (V₁ : Fin 1 → Set W) (u : W) :
    s218tp R V₁ 3 u = ty_E3 (tp3 R (ty_ofFin1 V₁) u) := by
  rw [← ty_tp3_E3, ty_val_ofFin1]

/-- A point has the S236-type `τ` iff it has the S218-type `ty_E3 τ`. -/
lemma ty_tp3_iff_s218 (u : W) (τ : T3) : tp3 R V u = τ ↔ s218tp R (ty_val V) 3 u = ty_E3 τ := by
  rw [ty_tp3_E3, ty_E3.apply_eq_iff_eq]

/-- **`hat3 τ` and `s218hat 3 (ty_E3 τ)` hold at the same points.** -/
lemma ty_sat_hat3_iff_s218 (τ : T3) (u : W) :
    Sat R V (hat3 τ) u ↔ Sat R (ty_val V) (s218hat 3 (ty_E3 τ)) u := by
  rw [Modal.S236.sat_hat3, s218_sat_hat, ty_tp3_iff_s218]

/-- The realisation events agree. -/
lemma ty_realises_iff (R : W → W → Prop) (τ : T3) :
    (∃ V : ℕ → Set W, ∃ w, tp3 R V w = τ) ↔ s218Realises R (ty_E3 τ) := by
  constructor
  · rintro ⟨V, w, h⟩
    exact ⟨ty_val V, w, (ty_tp3_iff_s218 w τ).1 h⟩
  · rintro ⟨V₁, w, h⟩
    refine ⟨ty_ofFin1 V₁, w, ?_⟩
    rw [ty_tp3_iff_s218, ty_val_ofFin1]
    exact h

end S218

/-- **`p_n` of S218 is `Pr_p(Realises τ)` of S236**, for every `p`. -/
lemma ty_s218pn_eq (p : ℝ) (τ : T3) (n : ℕ) :
    s218pn p (ty_E3 τ) n = prob p (Modal.S236.Realises (n := n) τ) := by
  unfold s218pn Modal.S236.Realises
  congr 1; funext E
  exact propext (ty_realises_iff (rel E) τ).symm

/-! ### Formulae in one variable: `Formula (Fin 1)` and `Formula ℕ` -/

/-- Every variable to `var 0`. -/
def ty_toNat : Formula (Fin 1) → Formula ℕ
  | .var _ => var 0
  | .falsum => falsum
  | .neg φ => neg (ty_toNat φ)
  | .conj φ ψ => conj (ty_toNat φ) (ty_toNat ψ)
  | .disj φ ψ => disj (ty_toNat φ) (ty_toNat ψ)
  | .imp φ ψ => imp (ty_toNat φ) (ty_toNat ψ)
  | .box φ => box (ty_toNat φ)
  | .dia φ => dia (ty_toNat φ)

/-- Every variable to `var 0`. -/
def ty_toFin1 : Formula ℕ → Formula (Fin 1)
  | .var _ => var 0
  | .falsum => falsum
  | .neg φ => neg (ty_toFin1 φ)
  | .conj φ ψ => conj (ty_toFin1 φ) (ty_toFin1 ψ)
  | .disj φ ψ => disj (ty_toFin1 φ) (ty_toFin1 ψ)
  | .imp φ ψ => imp (ty_toFin1 φ) (ty_toFin1 ψ)
  | .box φ => box (ty_toFin1 φ)
  | .dia φ => dia (ty_toFin1 φ)

/-- `φ` has no variable but `var 0`. -/
def ty_OneVar : Formula ℕ → Prop
  | .var a => a = 0
  | .falsum => True
  | .neg φ => ty_OneVar φ
  | .conj φ ψ => ty_OneVar φ ∧ ty_OneVar ψ
  | .disj φ ψ => ty_OneVar φ ∧ ty_OneVar ψ
  | .imp φ ψ => ty_OneVar φ ∧ ty_OneVar ψ
  | .box φ => ty_OneVar φ
  | .dia φ => ty_OneVar φ

lemma ty_toNat_toFin1 {φ : Formula ℕ} (h : ty_OneVar φ) : ty_toNat (ty_toFin1 φ) = φ := by
  induction φ with
  | var a => change a = 0 at h; subst h; rfl
  | falsum => rfl
  | neg φ ih => simp only [ty_OneVar] at h; simp only [ty_toFin1, ty_toNat, ih h]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 | imp φ ψ ih1 ih2 =>
    simp only [ty_OneVar] at h; simp only [ty_toFin1, ty_toNat, ih1 h.1, ih2 h.2]
  | box φ ih | dia φ ih => simp only [ty_OneVar] at h; simp only [ty_toFin1, ty_toNat, ih h]

lemma ty_depth_toNat (ψ : Formula (Fin 1)) : (ty_toNat ψ).depth = ψ.depth := by
  induction ψ <;> simp_all [ty_toNat, Formula.depth]

lemma ty_depth_toFin1 (φ : Formula ℕ) : (ty_toFin1 φ).depth = φ.depth := by
  induction φ <;> simp_all [ty_toFin1, Formula.depth]

lemma ty_sat_toNat {W : Type*} {R : W → W → Prop} (V : ℕ → Set W) (ψ : Formula (Fin 1))
    (u : W) : Sat R V (ty_toNat ψ) u ↔ Sat R (ty_val V) ψ u := by
  induction ψ generalizing u <;> simp_all [ty_toNat, ty_val]

lemma ty_validOn_toNat {W : Type*} (R : W → W → Prop) (ψ : Formula (Fin 1)) :
    ValidOn R (ty_toNat ψ) ↔ ValidOn R ψ := by
  constructor
  · intro h V₁ u
    rw [← ty_val_ofFin1 V₁, ← ty_sat_toNat]
    exact h _ u
  · intro h V u
    rw [ty_sat_toNat]
    exact h _ u

/-- `ψ ∈ ML^as_p(Fin 1)` iff its copy in `Formula ℕ` is in `ML^as_p(ℕ)`. -/
lemma ty_mem_MLas_toNat (p : ℝ) (ψ : Formula (Fin 1)) :
    ψ ∈ MLas p (Fin 1) ↔ ty_toNat ψ ∈ MLas p ℕ := by
  have : ∀ n, Pn p n ψ = Pn p n (ty_toNat ψ) := fun n => by
    unfold Pn; congr 1; funext E; exact propext (ty_validOn_toNat (rel E) ψ).symm
  simp only [MLas, Set.mem_ofPred_eq, this]

/-- `ty_toNat (s218hat 3 (ty_E3 τ))` and `hat3 τ` hold at the same points. -/
lemma ty_sat_toNat_s218hat {W : Type*} {R : W → W → Prop} (V : ℕ → Set W) (τ : T3) (u : W) :
    Sat R V (ty_toNat (s218hat 3 (ty_E3 τ))) u ↔ Sat R V (hat3 τ) u := by
  rw [ty_sat_toNat, ty_sat_hat3_iff_s218]

/-! ### S218(a) with the types of S236 -/

/-- The S236 3-type `τ` refutes `φ`: some point of some model has type `τ` and falsifies `φ`. -/
def ty_Refutes (τ : T3) (φ : Formula ℕ) : Prop :=
  ∃ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (u : W), tp3 R V u = τ ∧ ¬ Sat R V φ u

/-- S218's `T_ψ` at `d = 3`, `m = 1` is the image of the S236 types refuting `ψ`. -/
lemma ty_mem_TF_iff (τ : T3) (ψ : Formula (Fin 1)) :
    ty_E3 τ ∈ s218TF 3 ψ ↔ ty_Refutes τ (ty_toNat ψ) := by
  constructor
  · rintro ⟨W, R, V₁, u, h1, h2⟩
    refine ⟨W, R, ty_ofFin1 V₁, u, ?_, ?_⟩
    · rw [ty_tp3_iff_s218, ty_val_ofFin1]; exact h1
    · rw [ty_sat_toNat, ty_val_ofFin1]; exact h2
  · rintro ⟨W, R, V, u, h1, h2⟩
    exact ⟨W, R, ty_val V, u, (ty_tp3_iff_s218 u τ).1 h1, by rwa [ty_sat_toNat] at h2⟩

/-- **S218(a) for one variable and depth `≤ 3`, with the types of S236**, for `ψ : Formula (Fin 1)`:
`ψ ∈ ML^as_p` iff `Pr_p(Realises τ) → 0` for every S236 3-type `τ` refuting `ψ`. -/
theorem ty_S218a_fin1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ψ : Formula (Fin 1))
    (hd : ψ.depth ≤ 3) :
    ψ ∈ MLas p (Fin 1) ↔ ∀ τ : T3, ty_Refutes τ (ty_toNat ψ) →
      Tendsto (fun n => prob p (Modal.S236.Realises (n := n) τ)) atTop (𝓝 0) := by
  rw [S218a hp0 hp1 ψ hd]
  constructor
  · intro h τ hτ
    have := h (ty_E3 τ) ((ty_mem_TF_iff τ ψ).2 hτ)
    rwa [show s218pn p (ty_E3 τ) = fun n => prob p (Modal.S236.Realises (n := n) τ) from
      funext (ty_s218pn_eq p τ)] at this
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := ty_E3.surjective σ
    have := h τ ((ty_mem_TF_iff τ ψ).1 hσ)
    have heq : s218pn p (ty_E3 τ) = fun n => prob p (Modal.S236.Realises (n := n) τ) :=
      funext (ty_s218pn_eq p τ)
    rw [heq]; exact this

/-- **S218(a) for one variable and depth `≤ 3`, with the types of S236**, for `φ : Formula ℕ`
whose only variable is `var 0`: `φ ∈ ML^as_p` iff `Pr_p(Realises τ) → 0` for every S236 3-type
`τ` refuting `φ`. -/
theorem ty_S218a {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : Formula ℕ) (h1 : ty_OneVar φ)
    (hd : φ.depth ≤ 3) :
    φ ∈ MLas p ℕ ↔ ∀ τ : T3, ty_Refutes τ φ →
      Tendsto (fun n => prob p (Modal.S236.Realises (n := n) τ)) atTop (𝓝 0) := by
  have hφ := ty_toNat_toFin1 h1
  have hd' : (ty_toFin1 φ).depth ≤ 3 := by rw [ty_depth_toFin1]; exact hd
  have := ty_S218a_fin1 hp0 hp1 (ty_toFin1 φ) hd'
  rw [hφ, ty_mem_MLas_toNat] at this
  rw [hφ] at this
  exact this

/-! ## Theorems 220 and 236 for the same types -/

/-- **Theorem 220 for the S236 type `τ`**, in all three languages (at `p = 1/2`). -/
theorem ty_S220ab {τ : T3} {Q : Finset Modal.S220.T2} (hD : Modal.S220.DForced τ)
    (hQ : Modal.S220.IsWitness τ Q)
    (h : 0 < Modal.S220.beta τ Q true true ∨
      (2 : ℝ) ^ ((Modal.S220.kk τ Q : ℤ) - Modal.S220.nu τ Q) < Modal.S220.lam τ Q) :
    Tendsto (fun n => prob (1 / 2) (Modal.S236.Realises (n := n) τ)) atTop (𝓝 0) ∧
      neg (hat3 τ) ∈ MLas (1 / 2) ℕ ∧
      Tendsto (s218pn (1 / 2) (ty_E3 τ)) atTop (𝓝 0) ∧
      neg (s218hat 3 (ty_E3 τ)) ∈ MLas (1 / 2) (Fin 1) := by
  obtain ⟨ht, hm⟩ := Modal.S220.S220ab hD hQ h
  have h1 : (fun n => prob (1 / 2) (Modal.S236.Realises (n := n) τ)) = Modal.S220.pn τ :=
    funext fun n => (ty_pn_eq τ n).symm
  have h3 : s218pn (1 / 2) (ty_E3 τ) = Modal.S220.pn τ :=
    funext fun n => (ty_s218pn_eq _ τ n).trans (ty_pn_eq τ n).symm
  refine ⟨h1 ▸ ht, (ty_negHat_mem_MLas_iff τ _).2 hm, h3 ▸ ht, (s218_tendsto_iff _).1 (h3 ▸ ht)⟩

/-- **Theorem 236 for the type `τ`**, in all three languages (every `0 < p < 1`). -/
theorem ty_S236 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ) :
    Tendsto (s218pn p (ty_E3 τ)) atTop (𝓝 0) ∧
      neg (s218hat 3 (ty_E3 τ)) ∈ MLas p (Fin 1) ∧
      neg (Modal.S220.f3 (ty_toS220 τ)) ∈ MLas p ℕ := by
  have ht := Modal.S236.S236_tendsto hp0 hp1 hτ
  have h3 : s218pn p (ty_E3 τ) = fun n => prob p (Modal.S236.Realises (n := n) τ) :=
    funext (ty_s218pn_eq p τ)
  refine ⟨h3 ▸ ht, (s218_tendsto_iff _).1 (h3 ▸ ht), ?_⟩
  exact (ty_negHat_mem_MLas_iff τ p).1 (Modal.S236.negHat_mem_MLas hp0 hp1 hτ)

/-- Theorem 236 at `p = 1/2` in the terms of S220: `p_n(τ) → 0`. -/
theorem ty_S236_pn {τ : T3} (hτ : Hyp236 τ) :
    Tendsto (Modal.S220.pn (ty_toS220 τ)) atTop (𝓝 0) := by
  have h1 : Modal.S220.pn (ty_toS220 τ) =
      fun n => prob (1 / 2) (Modal.S236.Realises (n := n) τ) := funext (ty_pn_eq τ)
  rw [h1]
  exact Modal.S236.S236_tendsto (by norm_num) (by norm_num) hτ

/-- **S218(a) applied**: at `p = 1/2`, a formula of depth `≤ 3` in the one variable `var 0` is in
`ML^as` if every 3-type refuting it satisfies the hypotheses of Theorem 236 or of Theorem 220. -/
theorem ty_MLas_of_criteria (φ : Formula ℕ) (h1 : ty_OneVar φ) (hd : φ.depth ≤ 3)
    (h : ∀ τ : T3, ty_Refutes τ φ → Hyp236 τ ∨
      ∃ Q : Finset Modal.S220.T2, Modal.S220.DForced τ ∧ Modal.S220.IsWitness τ Q ∧
        (0 < Modal.S220.beta τ Q true true ∨
          (2 : ℝ) ^ ((Modal.S220.kk τ Q : ℤ) - Modal.S220.nu τ Q) < Modal.S220.lam τ Q)) :
    φ ∈ MLas (1 / 2) ℕ := by
  refine (ty_S218a (by norm_num) (by norm_num) φ h1 hd).2 fun τ hτ => ?_
  rcases h τ hτ with h236 | ⟨Q, hD, hQ, hc⟩
  · exact Modal.S236.S236_tendsto (by norm_num) (by norm_num) h236
  · exact (ty_S220ab hD hQ hc).1

end Modal.Types
