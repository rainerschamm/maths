import Maths.Statements.S097
import Maths.Statements.S237.Main
import Maths.Statements.S095

/-!
# S203 (monograph Proposition 3.5): `ML^as` lies between `L` and `Λ`

Notation: `𝒞` the finite frames with a central point, `𝔄 ⊆ 𝒞` the absent ones, `𝒞_na = 𝒞 \ 𝔄`;
`L = ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔄}`; `Λ` the formulae valid on every frame of `𝒞_na`;
`K^u = K ⊕ (□□p → □□□p) ⊕ ◇◇⊤`; `Fr_𝒞(M)` the frames of `𝒞` that validate `M`.

**Statement.**
* (a) (Jankov lemma) If a finite frame `ℱ` refutes `φ`, then `χ_ℱ ∈ K^u ⊕ φ`; in particular
  `χ_ℱ ∈ ML^r ⊕ φ`. So for every normal logic `M ⊇ K^u`: if `ℱ ⊭ M`, then `χ_ℱ ∈ M`.
* (b) `L ⊆ ML^as ⊆ Λ`, and `Fr_𝒞(L) = Fr_𝒞(ML^as) = Fr_𝒞(Λ) = 𝒞_na`.
* (c) The normal logics `M ⊇ ML^r` with `Fr_𝒞(M) = 𝒞_na` are exactly those with `L ⊆ M ⊆ Λ`.
* (d) Equivalent: (1) `L = Λ`; (2) every formula not in `L` is refuted on a frame of `Fr_𝒞(L)`;
  (3) `L = ML^as` and `ML^as = Λ`.
* (e) Conjecture 4.5 (`L = ML^as`) holds iff `ML^as = ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔛}` for some set `𝔛` of
  finite frames. If it holds, the bounded-image property holds.

**Formal statements.**
* (a) `S203a` (any `P : S → Formula β` in place of the variables; `chi` renamed by `var ∘ e`),
  `S203a_nat` (frames on `Fin k`, formulae over `ℕ`, `chiNat`), `S203a_MLr`, `S203a_logic`.
  `s203Ku β` is the set of all instances of the two axioms (with `Derives`, which is closed under
  substitution, the same logic as `K ⊕ (□□p → □□□p) ⊕ ◇◇⊤`); `s203_Ku_sub_MLr`: `K^u ⊆ ML^r`.
* (b) `S203b_sub` (`L ⊆ ML^as ⊆ Λ`), `S203b_frames` (for a frame on `Fin k` with a central point:
  validating `L`, validating `ML^as`, validating `Λ` and not being absent are equivalent).
* (c) `S203c`. (d) `S203d`. (e) `S203e`, `S203e_bounded`.
* `s203_LA_eq_Lp`: `L` (the frames of `𝔄`, with a central point) equals `L_p` of S237 (all absent
  finite frames): the characteristic formula of a frame without a central point is in `ML^r`.

**Hypotheses and differences from the book.** `0 < p ≤ 1` for (b)–(e) (the book: every `p`).
Finite frames are frames on `Fin k` (every finite frame is isomorphic to one); formulae over `ℕ`
for (b)–(e). `ML^r` is the Lean `MLr`; `ML^r ⊆ ML^as` (Goranko and Kapron) is proved in S097
(`s097_MLr_subset_MLas`), not assumed. A "normal logic" `M` is a set closed under `Derives`.
-/

namespace Modal

open Modal.Random Finset Filter Topology Formula

/-! ## Derived rules -/

section rules

variable {β : Type*} {Γ : Set (Formula β)}

/-- `A = □□`. -/
def s203A (x : Formula β) : Formula β := box (box x)

/-- `⋀H → b` gives `⋀□H → □b`. -/
lemma s203_box_list (H : List (Formula β)) {b : Formula β}
    (h : Derives Γ (imp (bigAnd H) b)) : Derives Γ (imp (bigAnd (H.map box)) (box b)) := by
  induction H generalizing b with
  | nil =>
    have hb : Derives Γ b := Derives.mp h (Derives.taut fun e he => he.e_top)
    refine Derives.of_bool [box b] (by simpa using Derives.nec hb) fun e he hall => ?_
    rw [he.imp]; exact fun _ => hall _ List.mem_cons_self
  | cons a H ih =>
    have h' : Derives Γ (imp (bigAnd H) (imp a b)) := by
      refine Derives.of_bool [imp (bigAnd (a :: H)) b] (by simpa using h) fun e he hall => ?_
      have := hall _ List.mem_cons_self
      simp only [Formula.bigAnd, he.imp, he.conj] at this ⊢
      exact fun h1 h2 => this ⟨h2, h1⟩
    refine Derives.of_bool [imp (bigAnd (H.map box)) (box (imp a b)),
      imp (box (imp a b)) (imp (box a) (box b))] ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ih h', Derives.K a b⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp] at hall
      simp only [List.map_cons, Formula.bigAnd, he.imp, he.conj]
      rintro ⟨h1, h2⟩
      exact hall.2 (hall.1 h2) h1

/-- **Combining under `A`.** -/
lemma s203_combine {Θ Y : Formula β} (Xs : List (Formula β))
    (hX : ∀ X ∈ Xs, Derives Γ (imp Θ (s203A X))) (hY : Derives Γ (imp (bigAnd Xs) Y)) :
    Derives Γ (imp Θ (s203A Y)) := by
  have hA := s203_box_list _ (s203_box_list Xs hY)
  refine Derives.of_bool (imp (bigAnd ((Xs.map box).map box)) (s203A Y) ::
    Xs.map fun X => imp Θ (s203A X)) ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨hA, hX⟩
  · simp only [List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, he.imp] at hall
    rw [he.imp]
    intro hΘ
    refine hall.1 ((he.e_bigAnd _).2 fun ψ hψ => ?_)
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hψ
    obtain ⟨X, hX', rfl⟩ := hψ
    exact hall.2 X hX' hΘ

/-- `□(a → b) → (◇a → ◇b)`. -/
lemma s203_K_dia (a b : Formula β) : Derives Γ (imp (box (imp a b)) (imp (dia a) (dia b))) := by
  have t : Derives Γ (box (imp (imp a b) (imp (neg b) (neg a)))) :=
    Derives.nec (Derives.taut fun e he => by
      simp only [he.imp, he.neg]; tauto)
  refine Derives.of_bool [imp (dia a) (neg (box (neg a))), imp (neg (box (neg b))) (dia b),
    imp (box (imp (imp a b) (imp (neg b) (neg a))))
      (imp (box (imp a b)) (box (imp (neg b) (neg a)))),
    box (imp (imp a b) (imp (neg b) (neg a))),
    imp (box (imp (neg b) (neg a))) (imp (box (neg b)) (box (neg a)))] ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Derives.diaBox a, Derives.boxDia b, Derives.K _ _, t, Derives.K _ _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.imp, he.neg] at hall
    simp only [he.imp]
    intro h1 h2
    obtain ⟨c1, c2, c3, c4, c5⟩ := hall
    by_contra h3
    exact c1 h2 (c5 (c3 c4 h1) (by by_contra h4; exact h3 (c2 h4)))

/-- `◇¬a → ¬□a`. -/
lemma s203_dia_neg_box (a : Formula β) : Derives Γ (imp (dia (neg a)) (neg (box a))) := by
  have t : Derives Γ (imp (box a) (box (neg (neg a)))) :=
    Derives.box_mono (Derives.taut fun e he => by simp only [he.imp, he.neg]; tauto)
  refine Derives.of_bool [imp (dia (neg a)) (neg (box (neg (neg a)))),
    imp (box a) (box (neg (neg a)))] ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Derives.diaBox _, t⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.imp, he.neg] at hall
    simp only [he.imp, he.neg]
    exact fun h1 h2 => hall.1 h1 (hall.2 h2)

/-- `□¬a → ¬◇a`. -/
lemma s203_boxneg_negdia (a : Formula β) : Derives Γ (imp (box (neg a)) (neg (dia a))) := by
  refine Derives.of_bool [imp (dia a) (neg (box (neg a)))] (by simpa using Derives.diaBox a)
    fun e he hall => ?_
  have := hall _ List.mem_cons_self
  simp only [he.imp, he.neg] at this ⊢
  exact fun h1 h2 => this h2 h1

/-- `¬◇a → □¬a`. -/
lemma s203_negdia_boxneg (a : Formula β) : Derives Γ (imp (neg (dia a)) (box (neg a))) := by
  refine Derives.of_bool [imp (neg (box (neg a))) (dia a)] (by simpa using Derives.boxDia a)
    fun e he hall => ?_
  have := hall _ List.mem_cons_self
  simp only [he.imp, he.neg] at this ⊢
  exact fun h1 => by by_contra h2; exact h1 (this h2)

end rules

/-! ## (a) The Jankov lemma -/

section jankov

variable {β S : Type*} [Fintype S]

open Classical in
/-- `δ_ℱ` with the formulae `P i` in place of the variables. -/
noncomputable def s203Delta (P : S → Formula β) (RF : S → S → Prop) : Formula β :=
  conj (fAnd fun i => dia (dia (P i)))
  (conj (fOr fun i => P i)
  (conj (fAnd fun ij : S × S => if ij.1 = ij.2 then top
          else imp (P ij.1) (neg (P ij.2)))
  (conj (fAnd fun ij : S × S => if RF ij.1 ij.2 then imp (P ij.1) (dia (P ij.2))
          else top)
        (fAnd fun ij : S × S => if RF ij.1 ij.2 then top
          else imp (P ij.1) (neg (dia (P ij.2)))))))

lemma s203_subst_bigAnd {γ : Type*} (σ : γ → Formula β) (l : List (Formula γ)) :
    (bigAnd l).subst σ = bigAnd (l.map (·.subst σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Formula.bigAnd, Formula.subst, ih]

lemma s203_subst_bigOr {γ : Type*} (σ : γ → Formula β) (l : List (Formula γ)) :
    (bigOr l).subst σ = bigOr (l.map (·.subst σ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Formula.bigOr, Formula.subst, ih]

lemma s203_subst_fAnd {γ ι : Type*} [Fintype ι] (σ : γ → Formula β) (f : ι → Formula γ) :
    (fAnd f).subst σ = fAnd fun i => (f i).subst σ := by
  simp [Formula.fAnd, s203_subst_bigAnd, List.map_map, Function.comp_def]

lemma s203_subst_fOr {γ ι : Type*} [Fintype ι] (σ : γ → Formula β) (f : ι → Formula γ) :
    (fOr f).subst σ = fOr fun i => (f i).subst σ := by
  simp [Formula.fOr, s203_subst_bigOr, List.map_map, Function.comp_def]

lemma s203_chi_subst (RF : S → S → Prop) (e : S → β) :
    (chi RF).subst (var ∘ e) = neg (box (box (s203Delta (var ∘ e) RF))) := by
  classical
  simp only [chi, delta, s203Delta, Formula.subst, s203_subst_fAnd, s203_subst_fOr, apply_ite,
    Function.comp_apply]
  rfl

/-- What `δ` says under a Boolean evaluation. -/
lemma s203_e_delta {ev : Formula β → Prop} (he : IsBoolEval ev) (P : S → Formula β)
    (RF : S → S → Prop) :
    ev (s203Delta P RF) ↔
      (∀ i, ev (dia (dia (P i)))) ∧ (∃ i, ev (P i)) ∧
      (∀ i j, i ≠ j → ev (P i) → ¬ ev (P j)) ∧
      (∀ i j, RF i j → ev (P i) → ev (dia (P j))) ∧
      (∀ i j, ¬ RF i j → ev (P i) → ¬ ev (dia (P j))) := by
  classical
  simp only [s203Delta, he.conj, he.e_fAnd, he.e_fOr, Prod.forall]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : i = j
    · simp [h, he.e_top]
    · simp only [h, ↓reduceIte, he.imp, he.neg, ne_eq, not_false_eq_true, true_implies]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : RF i j
    · simp only [h, ↓reduceIte, he.imp, true_implies]
    · simp [h, he.e_top]
  · refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : RF i j
    · simp [h, he.e_top]
    · simp only [h, ↓reduceIte, he.imp, he.neg, not_false_eq_true, true_implies]

variable (RF : S → S → Prop) (V : β → Set S) (P : S → Formula β)

open Classical in
/-- The substitution `q ↦ ⋁ {P j : s_j ∈ V(q)}`. -/
noncomputable def s203σ (q : β) : Formula β :=
  bigOr ((univ.filter fun j => j ∈ V q).toList.map P)

open Classical in
/-- The literal: `ψ^σ` where `ψ` is true at `s_i`, `¬ψ^σ` where it is false. -/
noncomputable def s203Lit (ψ : Formula β) (i : S) : Formula β :=
  if Sat RF V ψ i then ψ.subst (s203σ V P) else neg (ψ.subst (s203σ V P))

variable {RF V P}

lemma s203_ev_lit {ev : Formula β → Prop} (he : IsBoolEval ev) (ψ : Formula β) (i : S) :
    ev (s203Lit RF V P ψ i) ↔ (ev (ψ.subst (s203σ V P)) ↔ Sat RF V ψ i) := by
  unfold s203Lit
  split_ifs with h
  · simp [h]
  · simp [h, he.neg]

lemma s203_ev_σ {ev : Formula β → Prop} (he : IsBoolEval ev) (q : β) :
    ev (s203σ V P q) ↔ ∃ j ∈ V q, ev (P j) := by
  classical
  simp only [s203σ, he.e_bigOr, List.mem_map, Finset.mem_toList, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩

/-- From `δ`: `δ → Y` gives `Aδ → AY`. -/
lemma s203_fromDelta {Γ : Set (Formula β)} {Y : Formula β}
    (h : Derives Γ (imp (s203Delta P RF) Y)) :
    Derives Γ (imp (s203A (s203Delta P RF)) (s203A Y)) := by
  refine s203_combine [s203Delta P RF] ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact Derives.taut fun e he => by rw [he.imp]; exact id
  · refine Derives.of_bool [imp (s203Delta P RF) Y] (by simpa using h) fun e he hall => ?_
    have := hall _ List.mem_cons_self
    simp only [Formula.bigAnd, he.imp, he.conj] at this ⊢
    exact fun h => this h.1

/-- The axioms of `K^u`, all instances. -/
def s203Ku (β : Type*) : Set (Formula β) :=
  {ψ | ∃ X, ψ = imp (box (box X)) (box (box (box X)))} ∪ {dia (dia top)}

lemma s203_axA {X : Formula β} : Derives (s203Ku β) (imp (s203A X) (s203A (box X))) :=
  Derives.ax (Or.inl ⟨X, rfl⟩)

/-- One successor: `P i → ◇ lit_j` under `A`. -/
lemma s203_one_succ {θ : Formula β} {i j : S} (hij : RF i j)
    (IH : Derives (s203Ku β)
      (imp (s203A (s203Delta P RF)) (s203A (imp (P j) (s203Lit RF V P θ j))))) :
    Derives (s203Ku β)
      (imp (s203A (s203Delta P RF)) (s203A (imp (P i) (dia (s203Lit RF V P θ j))))) := by
  set L := s203Lit RF V P θ j
  set δ := s203Delta P RF
  have h1 : Derives (s203Ku β) (imp (s203A δ) (s203A (box (imp (P j) L)))) := by
    refine Derives.of_bool [imp (s203A δ) (s203A (imp (P j) L)),
      imp (s203A (imp (P j) L)) (s203A (box (imp (P j) L)))] ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨IH, s203_axA⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp] at hall
      rw [he.imp]; exact fun h => hall.2 (hall.1 h)
  have h2 : Derives (s203Ku β) (imp (s203A δ) (s203A δ)) :=
    Derives.taut fun e he => by rw [he.imp]; exact id
  refine s203_combine [box (imp (P j) L), δ] ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨h1, h2⟩
  · refine Derives.of_bool [imp (box (imp (P j) L)) (imp (dia (P j)) (dia L))]
      (by simpa using s203_K_dia (P j) L) fun e he hall => ?_
    have hK := hall _ List.mem_cons_self
    simp only [Formula.bigAnd, he.imp, he.conj] at hK ⊢
    rintro ⟨hb, hd, -⟩ hPi
    exact hK hb (((s203_e_delta he P RF).1 hd).2.2.2.1 i j hij hPi)

/-- All successors: if the literals at the successors of `s_i` give `Z`, then `P i → □Z`
under `A`. -/
lemma s203_all_succ {θ Z : Formula β} {i : S}
    (hZ : ∀ j, RF i j → ∀ ev, IsBoolEval ev → ev (s203Lit RF V P θ j) → ev Z)
    (IH : ∀ j, Derives (s203Ku β)
      (imp (s203A (s203Delta P RF)) (s203A (imp (P j) (s203Lit RF V P θ j))))) :
    Derives (s203Ku β) (imp (s203A (s203Delta P RF)) (s203A (imp (P i) (box Z)))) := by
  classical
  set δ := s203Delta P RF with hδ
  let L : S → Formula β := fun j => s203Lit RF V P θ j
  let H : List (Formula β) := ((univ : Finset S).toList.map fun j => imp (P j) (L j)) ++ [δ] ++
    ((univ.filter fun j => ¬ RF i j).toList.map fun j => neg (P j))
  have hK : Derives (s203Ku β) (imp (bigAnd H) Z) := Derives.taut fun e he => by
    rw [he.imp, he.e_bigAnd]
    intro hall
    have hd : e δ := hall δ (by simp [H])
    rw [hδ, s203_e_delta he P RF] at hd
    obtain ⟨j, hj⟩ := hd.2.1
    by_cases hij : RF i j
    · have := hall (imp (P j) (L j)) (by simp [H]; exact Or.inl ⟨j, rfl, rfl⟩)
      rw [he.imp] at this
      exact hZ j hij e he (this hj)
    · have := hall (neg (P j)) (by simp [H]; exact Or.inr ⟨j, hij, rfl⟩)
      rw [he.neg] at this
      exact absurd hj this
  have hB := s203_box_list H hK
  let Xs : List (Formula β) := ((univ : Finset S).toList.map fun j => box (imp (P j) (L j))) ++
    [box δ, δ]
  refine s203_combine Xs ?_ ?_
  · intro X hX
    simp only [Xs, List.mem_append, List.mem_map, Finset.mem_toList, mem_univ, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with ⟨j, rfl⟩ | rfl | rfl
    · refine Derives.of_bool [imp (s203A δ) (s203A (imp (P j) (L j))),
        imp (s203A (imp (P j) (L j))) (s203A (box (imp (P j) (L j))))] ?_ fun e he hall => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨IH j, s203_axA⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          he.imp] at hall
        rw [he.imp]; exact fun h => hall.2 (hall.1 h)
    · exact s203_axA
    · exact Derives.taut fun e he => by rw [he.imp]; exact id
  · refine Derives.of_bool (imp (bigAnd (H.map box)) (box Z) ::
      (univ : Finset S).toList.map fun j => imp (neg (dia (P j))) (box (neg (P j)))) ?_
      fun e he hall => ?_
    · simp only [List.mem_cons, List.mem_map, Finset.mem_toList, mem_univ, true_and,
        forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff]
      exact ⟨hB, fun j => s203_negdia_boxneg (P j)⟩
    · simp only [List.mem_cons, List.mem_map, Finset.mem_toList, mem_univ, true_and,
        forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff, he.imp] at hall
      rw [he.imp, he.e_bigAnd, he.imp]
      intro hXs hPi
      have hd : e δ := hXs δ (by simp [Xs])
      have hd' := (s203_e_delta he P RF).1 hd
      refine hall.1 ((he.e_bigAnd _).2 fun ψ hψ => ?_)
      simp only [H, List.map_append, List.mem_append, List.mem_map, Finset.mem_toList, mem_univ,
        true_and, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        mem_filter] at hψ
      rcases hψ with (⟨_, ⟨j, rfl⟩, rfl⟩ | rfl) | ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      · exact hXs _ (by simp [Xs]; exact Or.inl ⟨j, rfl, rfl⟩)
      · exact hXs _ (by simp [Xs])
      · exact hall.2 j (by rw [he.neg]; exact hd'.2.2.2.2 i j hj hPi)

/-- **The induction of (a).** -/
lemma s203_claim (ψ : Formula β) (i : S) :
    Derives (s203Ku β) (imp (s203A (s203Delta P RF)) (s203A (imp (P i) (s203Lit RF V P ψ i)))) := by
  classical
  induction ψ generalizing i with
  | var q =>
    refine s203_fromDelta (Derives.taut fun e he => ?_)
    rw [he.imp, he.imp, s203_ev_lit he, s203_e_delta he P RF]
    intro hd hPi
    simp only [Formula.subst, s203_ev_σ he, sat_var]
    constructor
    · rintro ⟨j, hj, hPj⟩
      by_cases hij : i = j
      · exact hij ▸ hj
      · exact absurd hPj (hd.2.2.1 i j hij hPi)
    · exact fun h => ⟨i, h, hPi⟩
  | falsum =>
    refine s203_fromDelta (Derives.taut fun e he => ?_)
    rw [he.imp, he.imp, s203_ev_lit he]
    intro _ _
    simp [Formula.subst, he.falsum]
  | neg θ ih =>
    refine s203_combine [imp (P i) (s203Lit RF V P θ i)] (by simpa using ih i) ?_
    refine Derives.taut fun e he => ?_
    simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst, he.neg, sat_neg]
    intro h hPi
    have := h.1 hPi
    tauto
  | conj θ χ ih1 ih2 | disj θ χ ih1 ih2 | imp θ χ ih1 ih2 =>
    refine s203_combine [imp (P i) (s203Lit RF V P θ i), imp (P i) (s203Lit RF V P χ i)]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨ih1 i, ih2 i⟩) ?_
    refine Derives.taut fun e he => ?_
    simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst, he.disj,
      sat_conj, sat_disj, sat_imp]
    intro h hPi
    have h1 := h.1 hPi
    have h2 := h.2.1 hPi
    tauto
  | box θ ih =>
    by_cases h : Sat RF V (box θ) i
    · have hA := s203_all_succ (θ := θ) (Z := θ.subst (s203σ V P)) (i := i)
        (fun j hij e he hL => ((s203_ev_lit he θ j).1 hL).2 (h j hij)) ih
      refine s203_combine [imp (P i) (box (θ.subst (s203σ V P)))] (by simpa using hA) ?_
      refine Derives.taut fun e he => ?_
      simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst]
      intro h' hPi
      exact ⟨fun _ => h, fun _ => h'.1 hPi⟩
    · simp only [sat_box, not_forall] at h
      obtain ⟨j, hij, hnot⟩ := h
      have hL : s203Lit RF V P θ j = neg (θ.subst (s203σ V P)) := by simp [s203Lit, hnot]
      have hA := s203_one_succ (θ := θ) hij (ih j)
      rw [hL] at hA
      refine s203_combine [imp (P i) (dia (neg (θ.subst (s203σ V P))))] (by simpa using hA) ?_
      refine Derives.of_bool [imp (dia (neg (θ.subst (s203σ V P))))
        (neg (box (θ.subst (s203σ V P))))] (by simpa using s203_dia_neg_box _)
        fun e he hall => ?_
      have hd := hall _ List.mem_cons_self
      simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst, sat_box,
        he.neg] at hd ⊢
      intro h' hPi
      have hb := hd (h'.1 hPi)
      refine ⟨fun hb' => absurd hb' hb, fun h'' => absurd (h'' j hij) hnot⟩
  | dia θ ih =>
    by_cases h : Sat RF V (dia θ) i
    · obtain ⟨j, hij, hsat⟩ := h
      have hL : s203Lit RF V P θ j = θ.subst (s203σ V P) := by simp [s203Lit, hsat]
      have hA := s203_one_succ (θ := θ) hij (ih j)
      rw [hL] at hA
      refine s203_combine [imp (P i) (dia (θ.subst (s203σ V P)))] (by simpa using hA) ?_
      refine Derives.taut fun e he => ?_
      simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst]
      intro h' hPi
      exact ⟨fun _ => ⟨j, hij, hsat⟩, fun _ => h'.1 hPi⟩
    · have hA := s203_all_succ (θ := θ) (Z := neg (θ.subst (s203σ V P))) (i := i)
        (fun j hij e he hL => by
          rw [he.neg]
          exact fun hθ => h ⟨j, hij, ((s203_ev_lit he θ j).1 hL).1 hθ⟩) ih
      refine s203_combine [imp (P i) (box (neg (θ.subst (s203σ V P))))] (by simpa using hA) ?_
      refine Derives.of_bool [imp (box (neg (θ.subst (s203σ V P))))
        (neg (dia (θ.subst (s203σ V P))))] (by simpa using s203_boxneg_negdia _)
        fun e he hall => ?_
      have hd := hall _ List.mem_cons_self
      simp only [Formula.bigAnd, he.imp, he.conj, s203_ev_lit he, Formula.subst,
        he.neg] at hd ⊢
      intro h' hPi
      have hb := hd (h'.1 hPi)
      exact ⟨fun hb' => absurd hb' hb, fun h'' => absurd h'' h⟩

/-- The axioms of `K^u` are valid on every 2-step complete frame with a point. -/
lemma s203_Ku_valid {W : Type*} [Nonempty W] {R : W → W → Prop} (h2 : TwoStepComplete R)
    {ψ : Formula β} (hψ : ψ ∈ s203Ku β) : ValidOn R ψ := by
  rcases hψ with ⟨X, rfl⟩ | hψ
  · intro V w hw a _ b _ c _
    obtain ⟨m, hwm, hmc⟩ := h2 w c
    exact hw m hwm c hmc
  · rw [Set.mem_singleton_iff] at hψ
    subst hψ
    intro V w
    obtain ⟨m, hwm, hmw⟩ := h2 w w
    exact ⟨m, hwm, w, hmw, sat_top w⟩

/-- `K^u ⊆ ML^r`. -/
lemma s203_Ku_sub_MLr : s203Ku β ⊆ MLr β := fun _ hψ _ _ _ hEP =>
  have := hEP.nonempty
  s203_Ku_valid hEP.twoStepComplete hψ

/-- **S203(a), the Jankov lemma.** If a finite frame `ℱ` refutes `φ`, then `χ_ℱ ∈ K^u ⊕ φ` (with
the variables of `χ_ℱ` renamed by any `e`). -/
theorem S203a (RF : S → S → Prop) {φ : Formula β} (hφ : ¬ ValidOn RF φ) (e : S → β) :
    Derives (s203Ku β ∪ {φ}) ((chi RF).subst (var ∘ e)) := by
  classical
  simp only [ValidOn, not_forall] at hφ
  obtain ⟨V, w, hw⟩ := hφ
  set P : S → Formula β := var ∘ e
  set δ := s203Delta P RF
  set Θ := s203A δ
  set σ := s203σ V P
  set Γ' := s203Ku β ∪ {φ}
  have lift : ∀ {ψ}, Derives (s203Ku β) ψ → Derives Γ' ψ :=
    fun h => h.mono Set.subset_union_left
  have c := s203_claim (RF := RF) (V := V) (P := P) φ w
  have hL : s203Lit RF V P φ w = neg (φ.subst σ) := by simp [s203Lit, hw, σ]
  rw [hL] at c
  have hAφ : Derives Γ' (s203A (φ.subst σ)) :=
    Derives.nec (Derives.nec (Derives.subst σ (Derives.ax (Or.inr rfl))))
  have tri : Derives Γ' (imp Θ Θ) := Derives.taut fun e he => by rw [he.imp]; exact id
  have chain : ∀ {a b c : Formula β}, Derives Γ' (imp a b) → Derives Γ' (imp b c) →
      Derives Γ' (imp a c) := fun h1 h2 =>
    Derives.of_bool [_, _] (by simpa using ⟨h1, h2⟩) fun e he hall => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp] at hall
      rw [he.imp]; exact fun h => hall.2 (hall.1 h)
  -- step 1: `Θ → A¬p_w`
  have s1 : Derives Γ' (imp Θ (s203A (neg (P w)))) := by
    refine s203_combine [imp (P w) (neg (φ.subst σ)), φ.subst σ] ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨lift c, Derives.of_bool [s203A (φ.subst σ)] (by simpa using hAφ)
        fun e he hall => ?_⟩
      rw [he.imp]; exact fun _ => hall _ List.mem_cons_self
    · refine Derives.taut fun e he => ?_
      simp only [Formula.bigAnd, he.imp, he.conj, he.neg]
      exact fun h hP => h.1 hP h.2.1
  -- step 2: `Θ → A□□¬p_w`
  have s2 : Derives Γ' (imp Θ (s203A (box (box (neg (P w)))))) :=
    chain (chain s1 (lift s203_axA)) (lift s203_axA)
  -- step 3: `Θ → A◇◇p_w`
  have s3 : Derives Γ' (imp Θ (s203A (dia (dia (P w))))) :=
    lift (s203_fromDelta (Derives.taut fun e he => by
      rw [he.imp, s203_e_delta he P RF]
      exact fun h => h.1 w))
  -- step 4: `Θ → A⊥`
  have s4 : Derives Γ' (imp Θ (s203A falsum)) := by
    refine s203_combine [box (box (neg (P w))), dia (dia (P w))] ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨s2, s3⟩
    · refine Derives.of_bool [imp (dia (dia (P w))) (neg (box (neg (dia (P w))))),
        imp (box (box (neg (P w)))) (box (neg (dia (P w))))] ?_ fun e he hall => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Derives.diaBox _, Derives.box_mono (s203_boxneg_negdia _)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          he.imp, he.neg] at hall
        simp only [Formula.bigAnd, he.imp, he.conj]
        exact fun h => absurd (hall.2 h.1) (hall.1 h.2.1)
  -- step 5: `◇◇⊤` refutes `A⊥`
  have hbot : Derives Γ' (imp (box falsum) (neg (dia top))) := by
    refine Derives.of_bool [imp (box falsum) (box (neg top)), imp (box (neg top)) (neg (dia top))]
      ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Derives.box_mono (Derives.taut fun e he => by
        rw [he.imp]; exact fun h => absurd h he.falsum), s203_boxneg_negdia _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp] at hall
      rw [he.imp]; exact fun h => hall.2 (hall.1 h)
  rw [s203_chi_subst]
  refine Derives.of_bool [imp Θ (s203A falsum), dia (dia top),
    imp (dia (dia top)) (neg (box (neg (dia top)))),
    imp (s203A falsum) (box (neg (dia top)))] ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨s4, Derives.ax (Or.inl (Or.inr rfl)), Derives.diaBox _, Derives.box_mono hbot⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.imp, he.neg] at hall
    rw [he.neg]
    exact fun h => hall.2.2.1 hall.2.1 (hall.2.2.2 (hall.1 h))

/-! ### Consequences of (a) -/

/-- **S203(a)** for frames on `Fin k` and formulae over `ℕ`. -/
theorem S203a_nat {k : ℕ} (RF : Fin k → Fin k → Prop) {φ : Formula ℕ} (hφ : ¬ ValidOn RF φ) :
    Derives (s203Ku ℕ ∪ {φ}) (chiNat RF) := S203a RF hφ Fin.val

/-- **S203(a)**, "in particular": `χ_ℱ ∈ ML^r ⊕ φ`. -/
theorem S203a_MLr {k : ℕ} (RF : Fin k → Fin k → Prop) {φ : Formula ℕ} (hφ : ¬ ValidOn RF φ) :
    Derives (MLr ℕ ∪ {φ}) (chiNat RF) :=
  (S203a_nat RF hφ).mono (Set.union_subset_union_left _ s203_Ku_sub_MLr)

/-- **S203(a)**, last sentence: for a normal logic `M ⊇ K^u` and a finite frame `ℱ ⊭ M`,
`χ_ℱ ∈ M`. -/
theorem S203a_logic (M : Set (Formula β)) (hM : ∀ ψ, Derives M ψ → ψ ∈ M)
    (hKu : s203Ku β ⊆ M) (RF : S → S → Prop) (h : ¬ ∀ φ ∈ M, ValidOn RF φ) (e : S → β) :
    (chi RF).subst (var ∘ e) ∈ M := by
  push Not at h
  obtain ⟨φ, hφM, hφ⟩ := h
  exact hM _ ((S203a RF hφ e).mono (Set.union_subset hKu (Set.singleton_subset_iff.2 hφM)))

end jankov

/-! ## (b)–(e) -/

section between

variable {p : ℝ}

/-- `Λ`: the formulae valid on every frame of `𝒞_na` (finite frames on `Fin k` with a central
point that are not absent). -/
def s203Lam (p : ℝ) (α : Type*) : Set (Formula α) :=
  {φ | ∀ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) → ¬ Absent p RF →
    ValidOn RF φ}

/-- `𝒞_na`. -/
def s203Cna (p : ℝ) : Set (Σ k : ℕ, Fin k → Fin k → Prop) :=
  {F | (∃ x, IsCentral F.2 x) ∧ ¬ Absent p F.2}

/-- `Fr_𝒞(M)`: the frames of `𝒞` (on `Fin k`) that validate `M`. -/
def s203Fr (M : Set (Formula ℕ)) : Set (Σ k : ℕ, Fin k → Fin k → Prop) :=
  {F | (∃ x, IsCentral F.2 x) ∧ ∀ φ ∈ M, ValidOn F.2 φ}

lemma s203_Fr_anti {M M' : Set (Formula ℕ)} (h : M ⊆ M') : s203Fr M' ⊆ s203Fr M :=
  fun _ hF => ⟨hF.1, fun φ hφ => hF.2 φ (h hφ)⟩

/-- Derivations compose. -/
lemma s203_derives_trans {α : Type*} {Γ Δ : Set (Formula α)} (h : ∀ ψ ∈ Δ, Derives Γ ψ)
    {φ : Formula α} (hφ : Derives Δ φ) : Derives Γ φ := by
  induction hφ with
  | ax hψ => exact h _ hψ
  | taut hψ => exact Derives.taut hψ
  | K a b => exact Derives.K a b
  | diaBox a => exact Derives.diaBox a
  | boxDia a => exact Derives.boxDia a
  | mp _ _ ih1 ih2 => exact Derives.mp ih1 ih2
  | nec _ ih => exact Derives.nec ih
  | subst σ _ ih => exact Derives.subst σ ih

/-- `ML^r` is closed under substitution (also between variable types). -/
lemma s203_MLr_subst {α γ : Type*} {φ : Formula α} (hφ : φ ∈ MLr α) (σ : α → Formula γ) :
    φ.subst σ ∈ MLr γ := fun W R hW hEP V w => (sat_subst σ V φ w).2 (hφ W R hW hEP _ w)

/-- A frame refutes its own characteristic formula when it has a central point. -/
lemma s203_refutes_own {k : ℕ} {RF : Fin k → Fin k → Prop} {x : Fin k} (hx : IsCentral RF x) :
    ¬ ValidOn RF (chiNat RF) := by
  rw [validOn_chiNat_iff]
  have : Nonempty (Fin k) := ⟨x⟩
  exact (lemma_2_2 RF hx.twoStepComplete RF).2
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩

/-- `χ_ℱ ∈ ML^r` for a finite frame without a central point. -/
lemma s203_chiNat_MLr {k : ℕ} {RF : Fin k → Fin k → Prop} (h : ¬ ∃ x, IsCentral RF x) :
    chiNat RF ∈ MLr ℕ := by
  have : chi RF ∈ MLr (Fin k) := by
    by_contra h'; exact h ((chi_notMem_MLr_iff RF).1 h')
  exact s203_MLr_subst this _

/-- `L` (the frames of `𝔄`, with a central point) is `L_p` of S237 (all absent finite frames). -/
theorem s203_LA_eq_Lp : s097LA p = Modal.S237.Lp p := by
  ext φ
  constructor
  · intro h
    refine Derives.mono ?_ h
    rintro ψ (hψ | ⟨F, hF, rfl⟩)
    · exact Or.inl hψ
    · exact Or.inr ⟨F.1, F.2, hF.2, rfl⟩
  · intro h
    refine s203_derives_trans ?_ h
    rintro ψ (hψ | ⟨m, RF, hA, rfl⟩)
    · exact Derives.ax (Or.inl hψ)
    · by_cases hc : ∃ x, IsCentral RF x
      · exact Derives.ax (Or.inr ⟨⟨m, RF⟩, ⟨hc, hA⟩, rfl⟩)
      · exact Derives.ax (Or.inl (s203_chiNat_MLr hc))

/-- `L` is closed under derivation. -/
lemma s203_LA_normal {φ : Formula ℕ} (h : Derives (s097LA p) φ) : φ ∈ s097LA p :=
  s203_derives_trans (fun _ hψ => hψ) h

/-- **S203(b), inclusions**: `L ⊆ ML^as ⊆ Λ`. -/
theorem S203b_sub (hp0 : 0 < p) (hp1 : p ≤ 1) :
    s097LA p ⊆ MLas p ℕ ∧ MLas p ℕ ⊆ s203Lam p ℕ :=
  ⟨S097_sub hp0 hp1, fun _ hφ _ _ _ hna => validOn_of_not_absent hp0.le hp1 hna hφ⟩

/-- A frame of `𝒞` validating `L` is not absent. -/
lemma s203_not_absent_of_L {F : Σ k : ℕ, Fin k → Fin k → Prop} (hF : F ∈ s203Fr (s097LA p)) :
    ¬ Absent p F.2 := by
  intro hA
  obtain ⟨⟨x, hx⟩, hv⟩ := hF
  exact s203_refutes_own hx (hv _ (Derives.ax (Or.inr ⟨F, ⟨⟨x, hx⟩, hA⟩, rfl⟩)))

/-- **S203(b), frames**: `Fr_𝒞(L) = Fr_𝒞(ML^as) = Fr_𝒞(Λ) = 𝒞_na`. -/
theorem S203b_frames (hp0 : 0 < p) (hp1 : p ≤ 1) :
    s203Fr (s097LA p) = s203Cna p ∧ s203Fr (MLas p ℕ) = s203Cna p ∧
      s203Fr (s203Lam p ℕ) = s203Cna p := by
  obtain ⟨h1, h2⟩ := S203b_sub hp0 hp1
  have hL : s203Fr (s097LA p) ⊆ s203Cna p := fun F hF => ⟨hF.1, s203_not_absent_of_L hF⟩
  have hΛ : s203Cna p ⊆ s203Fr (s203Lam p ℕ) := fun F hF =>
    ⟨hF.1, fun φ hφ => hφ F.1 F.2 hF.1 hF.2⟩
  have c1 := s203_Fr_anti h1
  have c2 := s203_Fr_anti h2
  refine ⟨subset_antisymm hL (hΛ.trans (c2.trans c1)), subset_antisymm (c1.trans hL)
    (hΛ.trans c2), subset_antisymm (c2.trans (c1.trans hL)) hΛ⟩

/-- **S203(c)**: the normal logics `M ⊇ ML^r` with `Fr_𝒞(M) = 𝒞_na` are exactly those with
`L ⊆ M ⊆ Λ`. -/
theorem S203c (hp0 : 0 < p) (hp1 : p ≤ 1) (M : Set (Formula ℕ))
    (hM : ∀ ψ, Derives M ψ → ψ ∈ M) (hMr : MLr ℕ ⊆ M) :
    s203Fr M = s203Cna p ↔ s097LA p ⊆ M ∧ M ⊆ s203Lam p ℕ := by
  obtain ⟨hL, -, hΛ⟩ := S203b_frames hp0 hp1
  constructor
  · intro hFr
    refine ⟨fun φ hφ => hM _ (Derives.mono ?_ hφ), fun φ hφ k RF hc hna => ?_⟩
    · rintro ψ (hψ | ⟨F, ⟨hc, hA⟩, rfl⟩)
      · exact hMr hψ
      · have hnot : F ∉ s203Fr M := by rw [hFr]; exact fun h => h.2 hA
        have : ¬ ∀ φ ∈ M, ValidOn F.2 φ := fun h => hnot ⟨hc, h⟩
        exact S203a_logic M hM (s203_Ku_sub_MLr.trans hMr) F.2 this Fin.val
    · have : (⟨k, RF⟩ : Σ k : ℕ, Fin k → Fin k → Prop) ∈ s203Fr M := by rw [hFr]; exact ⟨hc, hna⟩
      exact this.2 φ hφ
  · rintro ⟨h1, h2⟩
    exact subset_antisymm (hL ▸ s203_Fr_anti h1) (hΛ ▸ s203_Fr_anti h2)

/-- **S203(d)**: `L = Λ` iff `L` is complete for `Fr_𝒞(L)`, iff `L = ML^as` and `ML^as = Λ`. -/
theorem S203d (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (s097LA p = s203Lam p ℕ ↔
      ∀ φ, φ ∉ s097LA p → ∃ F ∈ s203Fr (s097LA p), ¬ ValidOn F.2 φ) ∧
    (s097LA p = s203Lam p ℕ ↔ s097LA p = MLas p ℕ ∧ MLas p ℕ = s203Lam p ℕ) := by
  obtain ⟨h1, h2⟩ := S203b_sub hp0 hp1
  obtain ⟨hL, -, -⟩ := S203b_frames hp0 hp1
  refine ⟨⟨fun h φ hφ => ?_, fun h => subset_antisymm (h1.trans h2) fun φ hφ => ?_⟩,
    ⟨fun h => ⟨subset_antisymm h1 (h ▸ h2), subset_antisymm h2 (h ▸ h1)⟩,
      fun h => h.1.trans h.2⟩⟩
  · rw [h] at hφ
    simp only [s203Lam, Set.mem_ofPred_eq, not_forall] at hφ
    obtain ⟨k, RF, hc, hna, hnv⟩ := hφ
    exact ⟨⟨k, RF⟩, by rw [hL]; exact ⟨hc, hna⟩, hnv⟩
  · by_contra hn
    obtain ⟨F, hF, hnv⟩ := h φ hn
    rw [hL] at hF
    exact hnv (hφ F.1 F.2 hF.1 hF.2)

/-- **S203(e)**, first sentence: Conjecture 4.5 holds iff `ML^as` is axiomatised over `ML^r` by
characteristic formulae of finite frames at all. -/
theorem S203e (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∃ X : Set (Σ k : ℕ, Fin k → Fin k → Prop), MLas p ℕ = s097LB X) ↔
      s097LA p = MLas p ℕ := by
  constructor
  · rintro ⟨X, hX⟩
    refine subset_antisymm (S097_sub hp0 hp1) fun φ hφ => ?_
    rw [hX] at hφ
    refine s203_derives_trans ?_ hφ
    rintro ψ (hψ | ⟨F, hF, rfl⟩)
    · exact Derives.ax (Or.inl hψ)
    · by_cases hc : ∃ x, IsCentral F.2 x
      · obtain ⟨x, hx⟩ := hc
        have hmem : chiNat F.2 ∈ MLas p ℕ := by
          rw [hX]; exact Derives.ax (Or.inr ⟨F, hF, rfl⟩)
        have hA : Absent p F.2 := by
          by_contra hna
          exact s203_refutes_own hx (validOn_of_not_absent hp0.le hp1 hna hmem)
        exact Derives.ax (Or.inr ⟨F, ⟨⟨x, hx⟩, hA⟩, rfl⟩)
      · exact Derives.ax (Or.inl (s203_chiNat_MLr hc))
  · intro h
    exact ⟨s097A p, h.symm⟩

/-- **S203(e)**, second sentence: if Conjecture 4.5 holds, the bounded-image property holds. -/
theorem S203e_bounded (h : s097LA p = MLas p ℕ) (φ : Formula ℕ) (hφ : φ ∈ MLas p ℕ) :
    ∃ b : ℕ, ∀ (k : ℕ) (RF : Fin k → Fin k → Prop), (∃ x, IsCentral RF x) →
      ¬ ValidOn RF φ → ∃ F ∈ s097A p, F.1 ≤ b ∧ MapsOnto RF F.2 := by
  classical
  rw [← h] at hφ
  obtain ⟨Γ₀, hΓ₀, hd⟩ := Derives.compact hφ
  let size : Formula ℕ → ℕ := fun χ =>
    if hχ : ∃ F ∈ s097A p, χ = chiNat F.2 then hχ.choose.1 else 0
  refine ⟨Γ₀.sup size, fun k RF ⟨x, hx⟩ hnv => ?_⟩
  have : ¬ ∀ γ ∈ (↑Γ₀ : Set (Formula ℕ)), ValidOn RF γ := fun hall =>
    hnv (Derives.sound hall hd)
  push Not at this
  obtain ⟨γ, hγ, hγv⟩ := this
  rcases hΓ₀ hγ with hγ' | hγ'
  · exact absurd (validOn_MLr hx hγ') hγv
  · have hex : ∃ F ∈ s097A p, γ = chiNat F.2 := hγ'
    obtain ⟨hF, heq⟩ := hex.choose_spec
    have hsz : size γ = hex.choose.1 := by simp only [size, hex, ↓reduceDIte]
    refine ⟨hex.choose, hF, hsz ▸ Finset.le_sup (f := size) hγ, ?_⟩
    rw [heq, validOn_chiNat_iff] at hγv
    have : Nonempty (Fin k) := ⟨x⟩
    exact (lemma_2_2 RF hx.twoStepComplete _).1 hγv

end between


end Modal
