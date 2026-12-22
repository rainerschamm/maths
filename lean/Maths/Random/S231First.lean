import Maths.Random.S231Sum
import Maths.Statements.S228

/-!
# S228 for the siblings `τ₂'`, `τ₂''` (part (1) of Theorem 231, monograph Theorem 14.40)

Source: `thesis/statements/228-three-types-with-a-bounded-first-moment.md` (monograph chapter
14, `\stno{228}`), for the two types that `Maths/Statements/S228.lean` leaves out; needed for
Theorem 231 (`thesis/statements/231-the-siblings-of-the-bounded-type.md`). `p = 1/2`.

Types as in `Maths/Random/S228Prob.lean`: `A = (0,{g₀,d₁,e₀})`,
`τ₂' = (0,{A,(1,{g₀})})` (`tau2'`), `τ₂'' = (1,{A,(0,{g₀})})` (`tau2''`). `D` is the set of the
points of colour 1, `E` (`InE`) the set of the points of colour 0 with no arrow into `D`, and
`H` (`HH`): every `r, c` have `r → v → c` for some `v`.

## Statements

* **(a)** `S231_228a'`, `S231_228a''`: the structure lemmas, exactly the book's lists.
* **(b)** `S231_228b'`, `S231_228b''`: `p_n(τ) ≤ n²(3/4)^{n-2} + ∑_{k=1}^n ∑_m e^τ_{k,m}(n)`
  with the book's summands (`s231_e' n k m` for `m ≥ 0`; `s231_e'' n k j` at `m = j + 1`), each
  the exact probability of the book's event for fixed `(D, r, y)` and `E` (`s231_pr_Ev'`,
  `s231_pr_Ev''`), times the number of choices.
* **(c)** `S231_228c'`, `S231_228c''`: `S^τ(n) → 0` and `p_n(τ) → 0` along the sizes outside
  `s228Exc` (density `0`: `s228_Exc_density`).
* **(d)** `S231_MLd'`, `S231_MLd''`: `¬τ̂ ∈ ML^d`; `S231_MLasA'`, `S231_MLasA''`:
  `¬τ̂ ∈ ML^as_A` for `A` the complement of `s228Exc`.
* **Corollary** `S231_cor'`, `S231_cor''`: a finite frame on which some point has the type
  under some valuation is not present.

## Differences from the book

As for `τ₂` in `Maths/Statements/S228.lean`: the wider exceptional window `s228Exc`; cruder
estimates, here by exact comparison with the summands of Theorem 232
(`Maths/Random/S231Sum.lean`). **Not verified**: `sup_n S^τ(n) < ∞`, the bound
`C√k e^{-0.107k}` along `⌈2√2 k 2^k⌉`, `¬τ̂ ∈ ML^as_A` for `A = {n_k}`, the estimate (E), and
`¬τ̂ ∉ ML^r ⊕ κ` (Theorem 225).
-/

namespace Modal.S231

open Modal.S236 Modal.S228 Modal.Random Finset Filter Topology

/-- `¬τ̂₂'`. -/
noncomputable def phiTau2' : Formula ℕ := Formula.neg (hat3 tau2')

/-- `¬τ̂₂''`. -/
noncomputable def phiTau2'' : Formula ℕ := Formula.neg (hat3 tau2'')

/-- **S228(a) for `τ₂'`**: on a frame in `H`, if `r` has the type `τ₂'` under some valuation,
then `D ≠ ∅`, no arrow inside `D`; `r ∉ D ∪ E`, `r ↛ r`, and `r` has no arrow into `E`; some
`y ∈ D` has `r → y`; every successor of `r` in `D` has no arrow into `E`; every successor of `r`
outside `D ∪ E` has an arrow into `E`. -/
theorem S231_228a' {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} (hH : HH R) {r : W}
    (hr : tp3 R V r = tau2') :
    (∃ u, col V u = true) ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (col V r = false ∧ ¬ InE R V r ∧ ¬ R r r ∧ ∀ w, R r w → ¬ InE R V w) ∧
    (∃ y, R r y ∧ col V y = true) ∧
    (∀ v, R r v → col V v = true → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) :=
  s231_structure' hH hr

/-- **S228(a) for `τ₂''`**: on a frame in `H`, if `r` has the type `τ₂''` under some valuation,
then `r ∈ D`, no arrow inside `D`; some `y ∈ E` has `r → y` and no arrow into `E`; every
successor of `r` in `E` has no arrow into `E`; every successor of `r` outside `D ∪ E` has an
arrow into `E`. -/
theorem S231_228a'' {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} (hH : HH R) {r : W}
    (hr : tp3 R V r = tau2'') :
    col V r = true ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (∃ y, R r y ∧ InE R V y ∧ ∀ w, R y w → ¬ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) :=
  s231_structure'' hH hr

/-- **S228(b) for `τ₂'`.** -/
theorem S231_228b' (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2' E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s231_T' n :=
  s231_union' n

/-- **S228(b) for `τ₂''`.** -/
theorem S231_228b'' (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2'' E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s231_T'' n :=
  s231_union'' n

/-- From the first-moment sum to the probability. -/
lemma s231_c_aux {τ : T3} {T : ℕ → ℝ}
    (hb : ∀ n, prob (1 / 2) (fun E : Config n => Realises τ E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + T n)
    (hT : Tendsto T (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  have h := (Modal.S228.s228_H_tendsto.mono_left inf_le_left).add hT
  rw [add_zero] at h
  exact squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) hb h

/-- **S228(c) for `τ₂'`.** -/
theorem S231_228c' : DensityZero s228Exc ∧
    Tendsto s231_T' (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises tau2' E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
  ⟨s228_Exc_density, s231_T'_tendsto, s231_c_aux S231_228b' s231_T'_tendsto⟩

/-- **S228(c) for `τ₂''`.** -/
theorem S231_228c'' : DensityZero s228Exc ∧
    Tendsto s231_T'' (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises tau2'' E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
  ⟨s228_Exc_density, s231_T''_tendsto, s231_c_aux S231_228b'' s231_T''_tendsto⟩

/-- `P_n(¬τ̂) = 1 - p_n(τ)`. -/
lemma s231_Pn (τ : T3) (n : ℕ) : Pn (1 / 2) n (Formula.neg (hat3 τ)) =
    1 - prob (1 / 2) (fun E : Config n => Realises τ E) := by
  have hsplit := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => Realises τ E)
  have : Pn (1 / 2) n (Formula.neg (hat3 τ)) =
      prob (1 / 2) (fun E : Config n => ¬ Realises τ E) := by
    unfold Pn
    congr 1
    funext E
    simp only [Realises, ValidOn, sat_neg, sat_hat3, not_exists]
  rw [this]; linarith

/-- `P_n(¬τ̂₂') = 1 - p_n(τ₂')`. -/
theorem S231_Pn' (n : ℕ) :
    Pn (1 / 2) n phiTau2' = 1 - prob (1 / 2) (fun E : Config n => Realises tau2' E) :=
  s231_Pn tau2' n

/-- `P_n(¬τ̂₂'') = 1 - p_n(τ₂'')`. -/
theorem S231_Pn'' (n : ℕ) :
    Pn (1 / 2) n phiTau2'' = 1 - prob (1 / 2) (fun E : Config n => Realises tau2'' E) :=
  s231_Pn tau2'' n

lemma s231_tendsto_Pn {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) :
    Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 τ))) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 1) := by
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simp only [sub_zero] at h'
  exact h'.congr fun n => (s231_Pn τ n).symm

lemma s231_MLd {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) : Formula.neg (hat3 τ) ∈ MLd (1 / 2) ℕ := by
  rw [MLd_eq (by norm_num) (by norm_num)]
  show Tendsto _ densityFilter _
  rw [tendsto_densityFilter_iff]
  refine ⟨s228Excᶜ, ?_, s231_tendsto_Pn h⟩
  unfold DensityOne
  rw [compl_compl]
  exact s228_Exc_density

/-- **S228(d) for `τ₂'`**: `¬τ̂₂' ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S231_MLasA' : phiTau2' ∈ MLasA (1 / 2) s228Excᶜ ℕ := s231_tendsto_Pn S231_228c'.2.2

/-- **S228(d) for `τ₂''`**: `¬τ̂₂'' ∈ ML^as_A` for `A` the complement of the exceptional
sizes. -/
theorem S231_MLasA'' : phiTau2'' ∈ MLasA (1 / 2) s228Excᶜ ℕ := s231_tendsto_Pn S231_228c''.2.2

/-- **S228(d) for `τ₂'`**: `¬τ̂₂' ∈ ML^d`. -/
theorem S231_MLd' : phiTau2' ∈ MLd (1 / 2) ℕ := s231_MLd S231_228c'.2.2

/-- **S228(d) for `τ₂''`**: `¬τ̂₂'' ∈ ML^d`. -/
theorem S231_MLd'' : phiTau2'' ∈ MLd (1 / 2) ℕ := s231_MLd S231_228c''.2.2

/-- The corollary for a type whose probability tends to `0` outside `s228Exc`. -/
lemma s231_cor {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0))
    {S : Type*} [Fintype S] {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = τ) :
    (∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises τ E)) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    ¬ Present (1 / 2) RF := by
  have hle : ∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises τ E) := by
    intro n
    refine prob_mono (by norm_num) (by norm_num) fun E hE => ?_
    by_contra hno
    have hv : ValidOn (rel E) (Formula.neg (hat3 τ)) := by
      intro V w
      simp only [sat_neg, sat_hat3]
      exact fun h => hno ⟨V, w, h⟩
    obtain ⟨V, w, hw⟩ := hF
    have := (ValidOn.of_mapsOnto hE hv) V w
    simp only [sat_neg, sat_hat3] at this
    exact this hw
  have hlim : Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
    squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) hle h
  refine ⟨hle, hlim, fun hP => ?_⟩
  have hne : (atTop ⊓ 𝓟 s228Excᶜ).NeBot := Modal.S228.s228_neBot s228_Exc_density
  have h1 := (hP.mono_left (inf_le_left : atTop ⊓ 𝓟 s228Excᶜ ≤ atTop))
  exact absurd (tendsto_nhds_unique h1 hlim) (by norm_num)

/-- **The corollary of S228 for `τ₂'`**: the probability that `𝒢_n` maps onto a frame on which
some point has the type `τ₂'` is at most `p_n(τ₂')`, so it tends to `0` outside `s228Exc`, and
such a frame is not present. -/
theorem S231_cor' {S : Type*} [Fintype S] {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = tau2') :
    (∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises tau2' E)) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    ¬ Present (1 / 2) RF :=
  s231_cor S231_228c'.2.2 hF

/-- **The corollary of S228 for `τ₂''`.** -/
theorem S231_cor'' {S : Type*} [Fintype S] {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = tau2'') :
    (∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises tau2'' E)) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    ¬ Present (1 / 2) RF :=
  s231_cor S231_228c''.2.2 hF

end Modal.S231
