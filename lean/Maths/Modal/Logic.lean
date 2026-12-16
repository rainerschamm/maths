import Maths.Modal.Basic

/-!
# Normal modal logics and soundness

`Derives Γ φ`: `φ` belongs to the smallest normal modal logic containing `Γ` (written `K ⊕ Γ`;
the monograph's `ML^r ⊕ Γ` is `Derives (ML^r ∪ Γ)`). A normal modal logic contains all
propositional tautologies and the axiom `K`, and is closed under modus ponens, necessitation and
uniform substitution.
Since `◇` is primitive here, the two halves of the duality `◇φ ↔ ¬□¬φ` are axioms too.

Tautologies are defined semantically: `φ` is a tautology if it is true under every evaluation that
respects the Boolean connectives and treats `var`, `box` and `dia` formulae as atoms.

**Soundness**: on a frame that validates every formula of `Γ`, every formula derivable from `Γ` is
valid.
-/

namespace Modal

open Formula

variable {α : Type*}

/-- An evaluation of formulae that respects the Boolean connectives. -/
structure IsBoolEval (e : Formula α → Prop) : Prop where
  falsum : ¬ e falsum
  neg : ∀ φ, e (neg φ) ↔ ¬ e φ
  conj : ∀ φ ψ, e (conj φ ψ) ↔ e φ ∧ e ψ
  disj : ∀ φ ψ, e (disj φ ψ) ↔ e φ ∨ e ψ
  imp : ∀ φ ψ, e (imp φ ψ) ↔ (e φ → e ψ)

/-- A propositional tautology (modal subformulae and variables treated as atoms). -/
def IsTaut (φ : Formula α) : Prop :=
  ∀ e : Formula α → Prop, IsBoolEval e → e φ

/-- Uniform substitution of formulae for variables. -/
def Formula.subst {β : Type*} (σ : α → Formula β) : Formula α → Formula β
  | var a => σ a
  | falsum => falsum
  | neg φ => neg (φ.subst σ)
  | conj φ ψ => conj (φ.subst σ) (ψ.subst σ)
  | disj φ ψ => disj (φ.subst σ) (ψ.subst σ)
  | imp φ ψ => imp (φ.subst σ) (ψ.subst σ)
  | box φ => box (φ.subst σ)
  | dia φ => dia (φ.subst σ)

/-- `Derives Γ φ`: `φ` is in the smallest normal modal logic that contains `Γ`. -/
inductive Derives (Γ : Set (Formula α)) : Formula α → Prop
  | ax {φ} : φ ∈ Γ → Derives Γ φ
  | taut {φ} : IsTaut φ → Derives Γ φ
  | K (φ ψ : Formula α) : Derives Γ (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  | diaBox (φ : Formula α) : Derives Γ (imp (dia φ) (neg (box (neg φ))))
  | boxDia (φ : Formula α) : Derives Γ (imp (neg (box (neg φ))) (dia φ))
  | mp {φ ψ} : Derives Γ (imp φ ψ) → Derives Γ φ → Derives Γ ψ
  | nec {φ} : Derives Γ φ → Derives Γ (box φ)
  | subst {φ} (σ : α → Formula α) : Derives Γ φ → Derives Γ (φ.subst σ)

variable {W : Type*} {R : W → W → Prop}

lemma isBoolEval_sat (V : α → Set W) (w : W) : IsBoolEval (fun φ => Sat R V φ w) where
  falsum := id
  neg _ := Iff.rfl
  conj _ _ := Iff.rfl
  disj _ _ := Iff.rfl
  imp _ _ := Iff.rfl

/-- Truth of a substituted formula: substitute in the valuation instead. -/
lemma sat_subst {β : Type*} (σ : α → Formula β) (V : β → Set W) (φ : Formula α) (w : W) :
    Sat R V (φ.subst σ) w ↔ Sat R (fun a => {u | Sat R V (σ a) u}) φ w := by
  induction φ generalizing w with
  | var a => rfl
  | falsum => rfl
  | neg φ ih => simp [Formula.subst, ih]
  | conj φ ψ ih1 ih2 => simp [Formula.subst, ih1, ih2]
  | disj φ ψ ih1 ih2 => simp [Formula.subst, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp [Formula.subst, ih1, ih2]
  | box φ ih => simp [Formula.subst, ih]
  | dia φ ih => simp [Formula.subst, ih]

/-- **Soundness.** A frame that validates `Γ` validates everything derivable from `Γ`. -/
theorem Derives.sound {Γ : Set (Formula α)} (hΓ : ∀ ψ ∈ Γ, ValidOn R ψ) {φ : Formula α}
    (h : Derives Γ φ) : ValidOn R φ := by
  induction h with
  | ax hφ => exact hΓ _ hφ
  | taut hφ => exact fun V w => hφ _ (isBoolEval_sat V w)
  | K φ ψ =>
      intro V w h1 h2 v hv
      exact h1 v hv (h2 v hv)
  | diaBox φ =>
      intro V w h1 h2
      obtain ⟨v, hv, hφ⟩ := h1
      exact h2 v hv hφ
  | boxDia φ =>
      intro V w h1
      by_contra h2
      exact h1 fun v hv hφ => h2 ⟨v, hv, hφ⟩
  | mp _ _ ih1 ih2 => exact fun V w => ih1 V w (ih2 V w)
  | nec _ ih => exact fun V w v _ => ih V v
  | subst σ _ ih => exact fun V w => (sat_subst σ V _ w).2 (ih _ w)


/-! ## Boolean evaluations of big conjunctions and disjunctions -/

namespace IsBoolEval

variable {e : Formula α → Prop}

lemma e_top (he : IsBoolEval e) : e (top : Formula α) := (he.neg Formula.falsum).2 he.falsum

lemma e_bigAnd (he : IsBoolEval e) (l : List (Formula α)) : e (bigAnd l) ↔ ∀ φ ∈ l, e φ := by
  induction l with
  | nil => simp [Formula.bigAnd, he.e_top]
  | cons φ l ih => simp [Formula.bigAnd, he.conj, ih]

lemma e_bigOr (he : IsBoolEval e) (l : List (Formula α)) : e (bigOr l) ↔ ∃ φ ∈ l, e φ := by
  induction l with
  | nil => simp [Formula.bigOr, he.falsum]
  | cons φ l ih => simp [Formula.bigOr, he.disj, ih]

lemma e_fAnd (he : IsBoolEval e) {ι : Type*} [Fintype ι] (f : ι → Formula α) :
    e (fAnd f) ↔ ∀ i, e (f i) := by
  simp [Formula.fAnd, he.e_bigAnd]

lemma e_fOr (he : IsBoolEval e) {ι : Type*} [Fintype ι] (f : ι → Formula α) :
    e (fOr f) ↔ ∃ i, e (f i) := by
  simp [Formula.fOr, he.e_bigOr]

end IsBoolEval

/-! ## Derived rules of `K` -/

namespace Derives

variable {Γ : Set (Formula α)}

/-- Propositional reasoning: from derivable hypotheses, derive whatever follows from them under
every Boolean evaluation. -/
theorem of_bool (H : List (Formula α)) {φ : Formula α} (hH : ∀ ψ ∈ H, Derives Γ ψ)
    (hb : ∀ e, IsBoolEval e → (∀ ψ ∈ H, e ψ) → e φ) : Derives Γ φ := by
  induction H generalizing φ with
  | nil => exact taut fun e he => hb e he (by simp)
  | cons ψ H ih =>
    have h1 : Derives Γ (imp ψ φ) := by
      refine ih (fun χ hχ => hH χ (List.mem_cons_of_mem _ hχ)) fun e he hall => ?_
      exact (he.imp _ _).2 fun hψ => hb e he fun χ hχ => by
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact hψ
        · exact hall χ hχ
    exact mp h1 (hH ψ List.mem_cons_self)

/-- Propositional reasoning with a finite family of hypotheses. -/
theorem of_bool_fam {ι : Type*} [Finite ι] (H : ι → Formula α) {φ : Formula α}
    (hH : ∀ i, Derives Γ (H i)) (hb : ∀ e, IsBoolEval e → (∀ i, e (H i)) → e φ) :
    Derives Γ φ :=
  have := Fintype.ofFinite ι
  of_bool ((Finset.univ : Finset ι).toList.map H) (by simpa using hH)
    (fun e he hall => hb e he fun i => hall (H i) (by simp))

/-- A finite conjunction of derivable formulae is derivable. -/
theorem fAnd_intro {ι : Type*} [Fintype ι] (f : ι → Formula α) (hf : ∀ i, Derives Γ (f i)) :
    Derives Γ (fAnd f) :=
  of_bool_fam f hf fun _ he hall => (he.e_fAnd f).2 hall

theorem box_mono {φ ψ : Formula α} (h : Derives Γ (imp φ ψ)) :
    Derives Γ (imp (box φ) (box ψ)) :=
  mp (K φ ψ) (nec h)

theorem dia_mono {φ ψ : Formula α} (h : Derives Γ (imp φ ψ)) :
    Derives Γ (imp (dia φ) (dia ψ)) := by
  have h1 : Derives Γ (imp (neg ψ) (neg φ)) := by
    refine of_bool [imp φ ψ] (by simpa using h) fun e he hall => ?_
    have := hall _ List.mem_cons_self
    rw [he.imp] at this
    rw [he.imp, he.neg, he.neg]
    exact fun h1 h2 => h1 (this h2)
  refine of_bool [imp (dia φ) (neg (box (neg φ))), imp (box (neg ψ)) (box (neg φ)),
    imp (neg (box (neg ψ))) (dia ψ)] ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨diaBox φ, box_mono h1, boxDia ψ⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.imp, he.neg] at hall
    rw [he.imp]
    intro hd
    exact hall.2.2 fun hb => hall.1 hd (hall.2.1 hb)

/-- `◇(A ∨ B) → ◇A ∨ ◇B`. -/
theorem dia_disj (A B : Formula α) : Derives Γ (imp (dia (disj A B)) (disj (dia A) (dia B))) := by
  have t1 : Derives Γ (imp (neg A) (imp (neg B) (neg (disj A B)))) := by
    refine taut fun e he => ?_
    rw [he.imp, he.imp, he.neg, he.neg, he.neg, he.disj]
    tauto
  refine of_bool [imp (dia (disj A B)) (neg (box (neg (disj A B)))),
    imp (neg (box (neg A))) (dia A), imp (neg (box (neg B))) (dia B),
    imp (box (neg A)) (box (imp (neg B) (neg (disj A B)))),
    imp (box (imp (neg B) (neg (disj A B)))) (imp (box (neg B)) (box (neg (disj A B))))] ?_
    fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨diaBox _, boxDia A, boxDia B, box_mono t1, K _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.imp, he.neg] at hall
    rw [he.imp, he.disj]
    intro hd
    by_contra hno
    push Not at hno
    exact hall.1 hd (hall.2.2.2.2 (hall.2.2.2.1 (by_contra fun h => hno.1 (hall.2.1 h)))
      (by_contra fun h => hno.2 (hall.2.2.1 h)))

/-- No successor satisfies a disjunct, so none satisfies the disjunction:
`⋀_{φ ∈ l} ¬◇φ → ¬◇⋁l`. -/
theorem neg_dia_bigOr (l : List (Formula α)) :
    Derives Γ (imp (bigAnd (l.map fun φ => neg (dia φ))) (neg (dia (bigOr l)))) := by
  induction l with
  | nil =>
    have h0 : Derives Γ (box (neg falsum)) := nec (taut fun e he => (he.neg _).2 he.falsum)
    refine of_bool [imp (dia falsum) (neg (box (neg falsum))), box (neg falsum)] ?_
      fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨diaBox _, h0⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp, he.neg] at hall
      simp only [List.map_nil, Formula.bigOr, he.imp, he.neg]
      exact fun _ hd => hall.1 hd hall.2
  | cons φ l ih =>
    refine of_bool [imp (bigAnd (l.map fun φ => neg (dia φ))) (neg (dia (bigOr l))),
      imp (dia (disj φ (bigOr l))) (disj (dia φ) (dia (bigOr l)))] ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ih, dia_disj _ _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp, he.neg, he.disj] at hall
      simp only [List.map_cons, Formula.bigAnd, Formula.bigOr, he.imp, he.neg, he.conj]
      rintro ⟨h1, h2⟩ hd
      rcases hall.2 hd with h | h
      · exact h1 h
      · exact hall.1 h2 h

end Derives

/-! ## Monotonicity and compactness of derivations -/

theorem Derives.mono {Γ Γ' : Set (Formula α)} (hΓ : Γ ⊆ Γ') {φ : Formula α} (h : Derives Γ φ) :
    Derives Γ' φ := by
  induction h with
  | ax hφ => exact Derives.ax (hΓ hφ)
  | taut hφ => exact Derives.taut hφ
  | K φ ψ => exact Derives.K φ ψ
  | diaBox φ => exact Derives.diaBox φ
  | boxDia φ => exact Derives.boxDia φ
  | mp _ _ ih1 ih2 => exact Derives.mp ih1 ih2
  | nec _ ih => exact Derives.nec ih
  | subst σ _ ih => exact Derives.subst σ ih

/-- **Compactness**: a derivation uses finitely many axioms. -/
theorem Derives.compact {Γ : Set (Formula α)} {φ : Formula α} (h : Derives Γ φ) :
    ∃ Γ₀ : Finset (Formula α), (↑Γ₀ : Set (Formula α)) ⊆ Γ ∧ Derives ↑Γ₀ φ := by
  classical
  induction h with
  | @ax φ hφ => exact ⟨{φ}, by simpa using hφ, Derives.ax (by simp)⟩
  | taut hφ => exact ⟨∅, by simp, Derives.taut hφ⟩
  | K φ ψ => exact ⟨∅, by simp, Derives.K φ ψ⟩
  | diaBox φ => exact ⟨∅, by simp, Derives.diaBox φ⟩
  | boxDia φ => exact ⟨∅, by simp, Derives.boxDia φ⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨A, hA, dA⟩ := ih1
    obtain ⟨B, hB, dB⟩ := ih2
    refine ⟨A ∪ B, by simpa [Finset.coe_union] using And.intro hA hB,
      Derives.mp (dA.mono (by simp)) (dB.mono (by simp))⟩
  | nec _ ih =>
    obtain ⟨A, hA, dA⟩ := ih
    exact ⟨A, hA, Derives.nec dA⟩
  | subst σ _ ih =>
    obtain ⟨A, hA, dA⟩ := ih
    exact ⟨A, hA, Derives.subst σ dA⟩

end Modal
