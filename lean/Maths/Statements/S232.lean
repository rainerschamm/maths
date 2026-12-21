import Maths.Random.S232Sum
import Maths.Statements.S228

/-!
# S232 (monograph chapter 14, `\stno{232}`): three more types without `g₁`: `υ₁` is never
realised, `υ₂` and `υ₃` are not realised at almost all sizes

Source: `thesis/statements/232-three-more-types-without-g1.md` and the monograph, chapter 14.
`p = 1/2`.

Types as in `Maths/Random/S236Types.lean` and `Maths/Random/S228Prob.lean`: `g₀ = (0,{0,1})`,
`d₁ = (1,{0})`, `e₀ = (0,{0})`, `A = (0,{g₀,d₁,e₀})`, and

  `υ₁ = (0,{A,(0,{g₀}),(1,{g₀})})` (`ups1`),
  `υ₂ = (0,{A,(0,{g₀,e₀}),(0,{g₀}),(1,{g₀})})` (`ups2`),
  `υ₃ = (0,{A,(0,{g₀}),(1,{g₀,e₀}),(1,{g₀})})` (`ups3`).

`D` is the set of the points of colour 1, `E` the set of the points of colour 0 with no arrow
into `D` (`InE`), `H` the event that every two points are joined by a path of length 2 (`HH`).

## Statements

* **(a)** `S232a₁`, `S232a₂`, `S232a₃`: on a frame in `H`, if `r` has the type `υ_i` under some
  valuation, then there is no arrow inside `D`; `r` has colour 0; there are `y_C ∈ D` and
  `y_B ∈ E` with `r → y_C`, `r → y_B`, neither with an arrow into `E`; every successor of `r`
  outside `D ∪ E` has an arrow into `E`; for `υ₁`, `υ₂` every successor of `r` in `D` has no arrow
  into `E`; for `υ₁`, `υ₃` every successor of `r` in `E` has no arrow into `E`. (The book's
  `D ≠ ∅` and `r ∉ D ∪ E` follow: `y_C ∈ D`, `r` has colour 0 and the arrow `r → y_C`.)
* **(b)** `S232b₁`, `S232b₂`, `S232b₃`: `p_n(υ_i) ≤ n²(3/4)^{n-2} + ∑_{k=1}^n ∑_{m≥1}
  e^{υ_i}_{k,m}(n)` with the book's `e^{υ_i}_{k,m}` (`s232e₁_eq`, `s232e₂_eq`, `s232e₃_eq`, with
  `j = m - 1`); each term is the exact probability of the book's event for fixed
  `(D, y_C, r, y_B)` and `E \ {y_B}` (`s232_pr_Ev`).
* **(d)1** `S232d₁`: the first-moment sum of `υ₁` and `p_n(υ₁)` tend to `0` (at all sizes);
  `S232d₁_MLas`: `¬υ̂₁ ∈ ML^as`; `S232d₁_absent`: every frame on which some point has the type
  `υ₁` under some valuation is absent.
* **(d)2, 3** `S232d₂`, `S232d₃`: the set `s228Exc` of S228 (sizes `n` with
  `(θ_k/2 - 1)² < 45 ln k/k` for some `k ≥ 1`, `θ_k = n 2^{-k}/k`) has density `0`, and the
  first-moment sums of `υ₂`, `υ₃` and `p_n(υ₂)`, `p_n(υ₃)` tend to `0` along the sizes outside it;
  `S232d₂_MLd`, `S232d₃_MLd`: `¬υ̂₂, ¬υ̂₃ ∈ ML^d`; `S232d₂_MLasA`, `S232d₃_MLasA`: they are in
  `ML^as_A` for `A` the complement of `s228Exc`; `S232_cor₂`, `S232_cor₃`: a frame on which
  some point has the type `υ₂` or `υ₃` is not present.

## Differences from the book

* (b)–(d): the book compares `e^{υ_i}` with the term `e''` of `τ₂''` (part (c)) and uses the steps
  1–4 and the estimate (E) of S228 for `τ₂''`. Lean has S228 only for `τ₂` and with cruder
  estimates, so the sums are bounded directly (`Maths/Random/S232Sum.lean`): in the main range
  of `m` the term is at most `(e/16) k n² P_k 2^{-j} exp(-n 2^{-j-4})` (`P_k` the Poisson
  probability `(u/2)^k e^{-u/2}/k!`, `u = n 2^{-k}`), times `2·2^{-k}` for the condition on the
  successors in `D` and `2·2^{-j}` for the one on the successors in `E`; the sums over `j`
  telescope. This gives the main terms `256e·k 2^{-k} P_k` (`υ₁`), `4e·k u P_k` (`υ₂`) and
  `128e·k P_k` (`υ₃`), in line with the book's factors `a 2^{-k}`, `u/2`, `a/2`.
* (d)2, 3: one exceptional set for both types, the window `|θ_k - 2| < 2√(45 ln k/k) ≈
  13.4√(ln k/k)` of the Lean S228, wider than the book's `W` (`5√(ln k/k)`, for `υ₃`) and `W₈`
  (`8√(ln k/k)`, for `υ₂`); all have density `0`.

## Not verified

* (c), the comparison with `e''_{k,m}` (Lean has no `τ₂''` first moment).
* The rates: `p_n(υ₁) = O(log n/n)` (only the limit `0`); that `∑ e^{υ₃}` is bounded; the
  decay along `⌈2√2 k 2^k⌉` and `⌈2.8 k 2^k⌉` and membership in `ML^as_A` for those sequences.
* `¬υ̂₁ ∉ L = ML^r ⊕ κ` (needs Theorem 225, not in Lean), and the count "exactly nine normal
  forms without `g₁`".
-/

namespace Modal.S232

open Modal.S236 Modal.S228 Modal.Random Finset Filter Topology

/-- `¬υ̂₁`. -/
noncomputable def phiUps1 : Formula ℕ := Formula.neg (hat3 ups1)
/-- `¬υ̂₂`. -/
noncomputable def phiUps2 : Formula ℕ := Formula.neg (hat3 ups2)
/-- `¬υ̂₃`. -/
noncomputable def phiUps3 : Formula ℕ := Formula.neg (hat3 ups3)

/-! ## (a) The structure lemma -/

section structureA

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

/-- **S232(a)** for `υ₁`. -/
theorem S232a₁ (hH : HH R) {r : W} (hr : tp3 R V r = ups1) :
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    col V r = false ∧
    (∃ c, R r c ∧ col V c = true ∧ ∀ w, R c w → ¬ InE R V w) ∧
    (∃ b, R r b ∧ InE R V b ∧ ∀ w, R b w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) ∧
    (∀ v, R r v → col V v = true → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := s232_structure (τ := ups1) hH rfl (by decide)
    (by decide) (by decide) hr
  exact ⟨h1, h2, h3, h4, h5, h6 (by decide), h7 (by decide)⟩

/-- **S232(a)** for `υ₂`. -/
theorem S232a₂ (hH : HH R) {r : W} (hr : tp3 R V r = ups2) :
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    col V r = false ∧
    (∃ c, R r c ∧ col V c = true ∧ ∀ w, R c w → ¬ InE R V w) ∧
    (∃ b, R r b ∧ InE R V b ∧ ∀ w, R b w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) ∧
    (∀ v, R r v → col V v = true → ∀ w, R v w → ¬ InE R V w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s232_structure (τ := ups2) hH rfl (by decide)
    (by decide) (by decide) hr
  exact ⟨h1, h2, h3, h4, h5, h6 (by decide)⟩

/-- **S232(a)** for `υ₃`. -/
theorem S232a₃ (hH : HH R) {r : W} (hr : tp3 R V r = ups3) :
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    col V r = false ∧
    (∃ c, R r c ∧ col V c = true ∧ ∀ w, R c w → ¬ InE R V w) ∧
    (∃ b, R r b ∧ InE R V b ∧ ∀ w, R b w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := s232_structure (τ := ups3) hH rfl (by decide)
    (by decide) (by decide) hr
  exact ⟨h1, h2, h3, h4, h5, h7 (by decide)⟩

end structureA

/-! ## (b) The first moments -/

/-- The book's `e^{υ₁}_{k,m}` at `m = j + 1`, `h = (1 + 2^{-m})/2`, `η₁ = h^{k-1} h^{m-1}`. -/
lemma s232e₁_eq (n k j : ℕ) : s232e true true n k j =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((n - k - 2).choose j : ℝ) *
      (1 / 2 : ℝ) ^ (k * j) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) *
      (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 2 - j) *
      ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ (k - 1) * ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ j := by
  simp only [s232e, hh, ite_true]

/-- The book's `e^{υ₂}_{k,m}` at `m = j + 1`, `η₂ = h^{k-1}`. -/
lemma s232e₂_eq (n k j : ℕ) : s232e true false n k j =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((n - k - 2).choose j : ℝ) *
      (1 / 2 : ℝ) ^ (k * j) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) *
      (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 2 - j) *
      ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ (k - 1) := by
  simp only [s232e, hh, ite_true, Bool.false_eq_true, ite_false, mul_one]

/-- The book's `e^{υ₃}_{k,m}` at `m = j + 1`, `η₃ = h^{m-1}`. -/
lemma s232e₃_eq (n k j : ℕ) : s232e false true n k j =
    (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      (1 / 2 : ℝ) ^ (k ^ 2 + k + 2) * (1 / 4 : ℝ) ^ (j + 1) * ((n - k - 2).choose j : ℝ) *
      (1 / 2 : ℝ) ^ (k * j) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) *
      (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - k - 2 - j) *
      ((1 + (1 / 2 : ℝ) ^ (j + 1)) / 2) ^ j := by
  simp only [s232e, hh, ite_true, Bool.false_eq_true, ite_false, mul_one]

/-- **S232(b)** for `υ₁`. -/
theorem S232b₁ (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises ups1 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s232T true true n :=
  s232_union true true (τ := ups1) rfl (by decide) (by decide) (by decide) (fun _ => by decide)
    (fun _ => by decide) n

/-- **S232(b)** for `υ₂`. -/
theorem S232b₂ (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises ups2 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s232T true false n :=
  s232_union true false (τ := ups2) rfl (by decide) (by decide) (by decide) (fun _ => by decide)
    (fun h => absurd h (by decide)) n

/-- **S232(b)** for `υ₃`. -/
theorem S232b₃ (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises ups3 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s232T false true n :=
  s232_union false true (τ := ups3) rfl (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) (fun _ => by decide) n

/-! ## (d) The limits and the logics -/

/-- `P_n(¬τ̂) = 1 - p_n(τ)`. -/
lemma s232_Pn (τ : T3) (n : ℕ) : Pn (1 / 2) n (Formula.neg (hat3 τ)) =
    1 - prob (1 / 2) (fun E : Config n => Realises τ E) := by
  have hsplit := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => Realises τ E)
  have : Pn (1 / 2) n (Formula.neg (hat3 τ)) =
      prob (1 / 2) (fun E : Config n => ¬ Realises τ E) := by
    unfold Pn
    congr 1
    funext E
    simp only [Realises, ValidOn, sat_neg, sat_hat3, not_exists]
  rw [this]; linarith

/-- The probability that `𝒢_n` maps onto a frame on which some point has the type `τ` is at most
`p_n(τ)`. -/
lemma s232_mapsOnto_le (τ : T3) {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = τ) (n : ℕ) :
    prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises τ E) := by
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

/-- A first-moment bound that tends to `0` along a filter gives `p_n(τ) → 0` along it. -/
lemma s232_tendsto_of_bound {τ : T3} {T : ℕ → ℝ} {l : Filter ℕ} (hl : l ≤ atTop)
    (hb : ∀ n, prob (1 / 2) (fun E : Config n => Realises τ E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + T n) (hT : Tendsto T l (𝓝 0)) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E)) l (𝓝 0) := by
  have h := (s228_H_tendsto.mono_left hl).add hT
  rw [add_zero] at h
  exact squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) hb h

/-- **S232(d)1**: the first-moment sum of `υ₁` and `p_n(υ₁)` tend to `0`. -/
theorem S232d₁ : Tendsto (s232T true true) atTop (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises ups1 E)) atTop (𝓝 0) :=
  ⟨s232_T1_tendsto, s232_tendsto_of_bound le_rfl S232b₁ s232_T1_tendsto⟩

/-- **S232(d)1**: `¬υ̂₁ ∈ ML^as`. -/
theorem S232d₁_MLas : phiUps1 ∈ MLas (1 / 2) ℕ := by
  show Tendsto (fun n => Pn (1 / 2) n phiUps1) atTop (𝓝 1)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub S232d₁.2
  simp only [sub_zero] at h
  exact h.congr fun n => (s232_Pn ups1 n).symm

/-- **S232(d)1**: every frame on which some point has the type `υ₁` under some valuation is
absent. -/
theorem S232d₁_absent {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = ups1) : Absent (1 / 2) RF :=
  squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    (s232_mapsOnto_le ups1 hF) S232d₁.2

/-- **S232(d)3** (`υ₂`): outside a set of sizes of density `0` the first-moment sum and
`p_n(υ₂)` tend to `0`. -/
theorem S232d₂ : DensityZero s228Exc ∧
    Tendsto (s232T true false) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises ups2 E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
  ⟨s228_Exc_density, s232_T2_tendsto, s232_tendsto_of_bound inf_le_left S232b₂ s232_T2_tendsto⟩

/-- **S232(d)2** (`υ₃`): outside a set of sizes of density `0` the first-moment sum and
`p_n(υ₃)` tend to `0`. -/
theorem S232d₃ : DensityZero s228Exc ∧
    Tendsto (s232T false true) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises ups3 E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
  ⟨s228_Exc_density, s232_T3_tendsto, s232_tendsto_of_bound inf_le_left S232b₃ s232_T3_tendsto⟩

lemma s232_tendsto_Pn {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) :
    Tendsto (fun n => Pn (1 / 2) n (Formula.neg (hat3 τ))) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 1) := by
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simp only [sub_zero] at h'
  exact h'.congr fun n => (s232_Pn τ n).symm

lemma s232_MLd {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) : Formula.neg (hat3 τ) ∈ MLd (1 / 2) ℕ := by
  rw [MLd_eq (by norm_num) (by norm_num)]
  show Tendsto _ densityFilter _
  rw [tendsto_densityFilter_iff]
  refine ⟨s228Excᶜ, ?_, s232_tendsto_Pn h⟩
  unfold DensityOne
  rw [compl_compl]
  exact s228_Exc_density

/-- **S232(d)**: `¬υ̂₂ ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S232d₂_MLasA : phiUps2 ∈ MLasA (1 / 2) s228Excᶜ ℕ := s232_tendsto_Pn S232d₂.2.2

/-- **S232(d)**: `¬υ̂₃ ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S232d₃_MLasA : phiUps3 ∈ MLasA (1 / 2) s228Excᶜ ℕ := s232_tendsto_Pn S232d₃.2.2

/-- **S232(d)**: `¬υ̂₂ ∈ ML^d`. -/
theorem S232d₂_MLd : phiUps2 ∈ MLd (1 / 2) ℕ := s232_MLd S232d₂.2.2

/-- **S232(d)**: `¬υ̂₃ ∈ ML^d`. -/
theorem S232d₃_MLd : phiUps3 ∈ MLd (1 / 2) ℕ := s232_MLd S232d₃.2.2

lemma s232_not_present {τ : T3}
    (h : Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises τ E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0)) {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = τ) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧ ¬ Present (1 / 2) RF := by
  have hlim : Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
    squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) (s232_mapsOnto_le τ hF) h
  refine ⟨hlim, fun hP => ?_⟩
  have hne : (atTop ⊓ 𝓟 s228Excᶜ).NeBot := s228_neBot s228_Exc_density
  have h1 := (hP.mono_left (inf_le_left : atTop ⊓ 𝓟 s228Excᶜ ≤ atTop))
  exact absurd (tendsto_nhds_unique h1 hlim) (by norm_num)

/-- **Corollary** (`υ₂`): the probability that `𝒢_n` maps onto a frame on which some point has
the type `υ₂` tends to `0` outside `s228Exc`; such a frame is not present. -/
theorem S232_cor₂ {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = ups2) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧ ¬ Present (1 / 2) RF :=
  s232_not_present S232d₂.2.2 hF

/-- **Corollary** (`υ₃`): the same for `υ₃`. -/
theorem S232_cor₃ {S : Type*} {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = ups3) :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧ ¬ Present (1 / 2) RF :=
  s232_not_present S232d₃.2.2 hF

end Modal.S232
