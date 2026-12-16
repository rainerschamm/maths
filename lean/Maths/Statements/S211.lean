import Maths.Random.S211Lim
import Maths.Statements.S207

/-!
# S211 (monograph chapter 12, `\stno{211}`): random frames realise the 3-types `T₃`, `T₄`

Source: `thesis/statements/211-the-types-of-the-central-point.md` and the monograph, chapter 12.
`p = 1/2`.

Types are those of `Maths/Random/S236Types.lean` (one variable; colour `1` where it holds), with
`g₀, g₁, d₁`, `A = (0,{g₀,g₁,d₁})`, `B = (1,{g₀,g₁})` from `Maths/Statements/S209.lean`, and
(`Maths/Random/S211Event.lean`) `e₀ = (0,{0})`, `C = (1,{g₀})`, `A' = (0,{g₀,g₁,e₀})`,
`C' = (0,{g₀})`,

  `T₃ = (0, {A, B, C})` (`typeT3`),   `T₄ = (0, {A', B, C'})` (`typeT4`),

and `φ_{T₃} = ¬T̂₃`, `φ_{T₄} = ¬T̂₄` (`phiT3`, `phiT4`).

## Statements

* **The types** (`K5_T3`, `K5_T4`): `T₃` is the 3-type of the central point `x` of `K₅` under the
  valuation true at `y₁, y₂`, and `T₄` under the valuation true at `y₁`.
* **Theorem 211** (`S211_realised`): the probability that the random frame `𝒢_n` has a point that
  has the type `T₃` under one valuation and the type `T₄` under another tends to `1`.
* **Corollary** (`S211_Pn_T3`, `S211_Pn_T4`, `S211_notMem_MLas`, `S211_notMem_MLd`,
  `S211_notMem_MLasA`): `P_n(φ_{T₃}) → 0`, `P_n(φ_{T₄}) → 0`; neither formula is in `ML^as`,
  `ML^d`, or `ML^as_A` for any infinite `A`.
* **Lemma 1** (`lemma1`, `Maths/Random/S211Event.lean`): on `D_σ ∩ G_σ` the point `x₀` has the
  type `T₃` under the valuation true on `S ∪ U'` and `T₄` under the valuation true on `U'`.

## Proof, and how it differs from the book's

The book's triples `σ = (S, x₀, r)`, events `D_σ` (`Dev`) and `G_σ` (`Gev`), `U'`, `T'`, and its
second-moment scheme `P(Z* = 0) ≤ E[Z*²]/E[Z*]² - 1`, `Z* ≤ Z`, `E[Z*] ≥ (1-ε) E[Z]`
(`s211_fixed`). Differences, none affecting the statement:

* **The triples are restricted**: `x₀, r` range over a fixed set `Q` of `q = 2^k` points and `S`
  over the `k`-subsets of its complement (`Zc`). This removes the book's overlap cases
  `c = [r = r'] + [r ∈ S'] + [r' ∈ S] = 2` and `x₀ ∈ S'`; the pair bound (`pr_pair_le`) then has
  the book's exact `λ` (`2^{2i}`, or `2^{2i+1}` if also `x₀ = x₀'`, when `r = r'`) and the book's
  two values of `γ_i`. The cost is `E[Z] ≈ C(n-2^k,k) 2^{-k²} β^n/2` instead of the book's
  `M u² β^n/2`, still `→ ∞`.
* **The parameter `k`** is the largest with `11 k 2^k ≤ 5n` (`kk2`), so `u = n2^{-k} ∈ [2.2k,
  4.4(k+1))` instead of the book's `[2.6k, 5.2(k+1))`; the exponents `f(θ) = 1 + ln θ - θ/2 ≥ 1/25`
  (S207's `f_ge`) and `h(θ) = 1 + ln(θ/2) - θ/4 ≥ 1/10` (`h_ge`, the book's `h`) are used for
  `θ ∈ [1.9, 4.5]`.
* **The second moment** (`ratio2_le`): the book's two ranges `i ≤ i₀`, `i > i₀` with
  `i₀ = k - L`, `L = 2 log₂ k + 2` (S207's `LL`); in the large range Case I (`x₀ = x₀'`,
  `γ₁ ≤ β`) and Case II (`x₀ ≠ x₀'`, `γ₀ ≤ 1 - ¾2^{-k}`, the factor `e^{u/4}` and `h(θ) > 0`)
  as in the book, with the counts `q`, `q - 1` of the choices of `x₀', r'`.
* **The conditions `G` given `D`** (`pr_bad_le`): Chebyshev for `|U' \ {r}|` restricted to `D`
  (exact factorial moments `P(D ∧ X ⊆ U') = P(D) π^{|X|}`, `π = 2^{-k-1}/β`) instead of the
  book's Chernoff bounds, `m = k + ⌊k/20⌋`, `M = ⌊n/2⌋`; the "fair coins given `U'`" step is the
  conditioning lemma `s055_pr_condition_mul` on the arrows that touch `S` or leave `x₀`. (g2) at a
  point of `S` and at `x₀`, and (g3), are computed with the product formula (`pr_prod`).
* Only the limit is verified; no rate.

## Not formalised

The count of the four 3-types of `K₅` in the corollary (with Theorems 207 and 209), and the remark
on Theorem 212.
-/

namespace Modal.S211

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset Filter Topology

/-! ## The types are those of the central point of `K₅` -/

/-- The valuation true at `y₁` only. -/
def V4 : ℕ → Set (Option (Fin 2)) := fun _ => {u | u = some 0}

lemma col_V4 (u : Option (Fin 2)) : col V4 u = decide (u = some 0) := by
  classical
  rcases u with _ | i <;> simp [col, V4]

/-- The 1-types on `K₅` under `V4`. -/
def f4 : Option (Fin 2) → T1
  | none => g0
  | some i => if i = 0 then g1 else e0

lemma tp1_K5_V4 (u : Option (Fin 2)) : tp1 K5 V4 u = f4 u := by
  refine Prod.ext ?_ ?_
  · show col V4 u = _
    rw [col_V4]
    rcases u with _ | i
    · rfl
    · fin_cases i <;> rfl
  · ext b
    rw [mem_tp1]
    simp only [col_V4]
    rcases u with _ | i
    · cases b <;> simp [f4, g0, K5, Option.exists]
    · fin_cases i <;> cases b <;> simp [f4, g1, e0, K5, Option.exists]

lemma tp2_K5_y2 : tp2 K5 V5 (some 1) = tC := by
  refine Prod.ext ?_ ?_
  · show col V5 (some 1) = _
    rw [col_V5]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5]
    simp only [K5, Option.exists, Fin.exists_fin_two, f1, tC]
    simp [eq_comm]

/-- `x` has the type `T₃` in `K₅` under the valuation true at `y₁, y₂`. -/
theorem K5_T3 : tp3 K5 V5 none = typeT3 := by
  refine Prod.ext ?_ ?_
  · show col V5 none = _
    rw [col_V5]; rfl
  · ext σ
    rw [mem_tp3]
    constructor
    · rintro ⟨w, -, rfl⟩
      rcases w with _ | i
      · rw [tp2_K5_x]; simp [typeT3]
      · fin_cases i
        · show tp2 K5 V5 (some 0) ∈ _
          rw [tp2_K5_y1]; simp [typeT3]
        · show tp2 K5 V5 (some 1) ∈ _
          rw [tp2_K5_y2]; simp [typeT3]
    · intro h
      simp only [typeT3, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨none, trivial, tp2_K5_x⟩
      · exact ⟨some 0, trivial, tp2_K5_y1⟩
      · exact ⟨some 1, trivial, tp2_K5_y2⟩

lemma tp2_K5_V4_x : tp2 K5 V4 none = tA' := by
  refine Prod.ext ?_ ?_
  · show col V4 none = _
    rw [col_V4]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5_V4]
    simp only [K5, Option.exists, Fin.exists_fin_two, f4, tA']
    simp
    tauto

lemma tp2_K5_V4_y1 : tp2 K5 V4 (some 0) = tB := by
  refine Prod.ext ?_ ?_
  · show col V4 (some 0) = _
    rw [col_V4]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5_V4]
    simp only [K5, Option.exists, Fin.exists_fin_two, f4, tB]
    simp
    tauto

lemma tp2_K5_V4_y2 : tp2 K5 V4 (some 1) = tC' := by
  refine Prod.ext ?_ ?_
  · show col V4 (some 1) = _
    rw [col_V4]; rfl
  · ext σ
    rw [mem_tp2]
    simp only [tp1_K5_V4]
    simp only [K5, Option.exists, Fin.exists_fin_two, f4, tC']
    simp [eq_comm]

/-- `x` has the type `T₄` in `K₅` under the valuation true at `y₁`. -/
theorem K5_T4 : tp3 K5 V4 none = typeT4 := by
  refine Prod.ext ?_ ?_
  · show col V4 none = _
    rw [col_V4]; rfl
  · ext σ
    rw [mem_tp3]
    constructor
    · rintro ⟨w, -, rfl⟩
      rcases w with _ | i
      · rw [tp2_K5_V4_x]; simp [typeT4]
      · fin_cases i
        · show tp2 K5 V4 (some 0) ∈ _
          rw [tp2_K5_V4_y1]; simp [typeT4]
        · show tp2 K5 V4 (some 1) ∈ _
          rw [tp2_K5_V4_y2]; simp [typeT4]
    · intro h
      simp only [typeT4, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨none, trivial, tp2_K5_V4_x⟩
      · exact ⟨some 0, trivial, tp2_K5_V4_y1⟩
      · exact ⟨some 1, trivial, tp2_K5_V4_y2⟩

/-! ## Theorem 211 and the corollary -/

/-- Realising `T₃` and `T₄` at one point of the random frame (configurations). -/
def RealisesT34E {n : ℕ} (E : Config n) : Prop :=
  ∃ w, (∃ V : ℕ → Set (Fin n), tp3 (rel E) V w = typeT3) ∧
    ∃ V : ℕ → Set (Fin n), tp3 (rel E) V w = typeT4

lemma prob_not_realises (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ RealisesT34E E) =
      pr (1 / 2) (fun x : St n => ¬ RealisesT34 x) := by
  rw [prob_eq_pr]; rfl

/-- **Theorem 211**: `P(𝒢_n has a point of type T₃ under one valuation and T₄ under another)
→ 1`. -/
theorem S211_realised :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesT34E E)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s211_tendsto
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesT34E E)
  rw [prob_not_realises] at this
  linarith

lemma Pn_le (n : ℕ) {φ : Formula ℕ} (hφ : ∀ E : Config n, ValidOn (rel E) φ → ¬ RealisesT34E E) :
    Pn (1 / 2) n φ ≤ pr (1 / 2) (fun x : St n => ¬ RealisesT34 x) := by
  rw [← prob_not_realises]
  exact prob_mono (by norm_num) (by norm_num) hφ

/-- **Corollary**: `P_n(φ_{T₃}) → 0`. -/
theorem S211_Pn_T3 : Tendsto (fun n => Pn (1 / 2) n phiT3) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    (fun n => Pn_le n ?_) s211_tendsto
  rintro E hE ⟨w, ⟨V, hV⟩, -⟩
  have := hE V w
  simp only [phiT3, sat_neg, sat_hat3] at this
  exact this hV

/-- **Corollary**: `P_n(φ_{T₄}) → 0`. -/
theorem S211_Pn_T4 : Tendsto (fun n => Pn (1 / 2) n phiT4) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    (fun n => Pn_le n ?_) s211_tendsto
  rintro E hE ⟨w, -, ⟨V, hV⟩⟩
  have := hE V w
  simp only [phiT4, sat_neg, sat_hat3] at this
  exact this hV

lemma notMem_MLas_of {φ : Formula ℕ} (h0 : Tendsto (fun n => Pn (1 / 2) n φ) atTop (𝓝 0)) :
    φ ∉ MLas (1 / 2) ℕ := fun h => absurd (tendsto_nhds_unique h0 h) (by norm_num)

lemma notMem_MLasA_of {φ : Formula ℕ} (h0 : Tendsto (fun n => Pn (1 / 2) n φ) atTop (𝓝 0))
    {A : Set ℕ} (hA : A.Infinite) : φ ∉ MLasA (1 / 2) A ℕ := by
  intro h
  have hne : (atTop ⊓ 𝓟 A).NeBot := by
    rw [← Filter.frequently_iff_neBot]
    exact Nat.frequently_atTop_iff_infinite.2 hA
  have h0' := h0.mono_left (inf_le_left : atTop ⊓ 𝓟 A ≤ atTop)
  exact absurd (tendsto_nhds_unique h0' h) (by norm_num)

lemma notMem_MLd_of {φ : Formula ℕ} (h0 : Tendsto (fun n => Pn (1 / 2) n φ) atTop (𝓝 0)) :
    φ ∉ MLd (1 / 2) ℕ := by
  intro h
  rw [MLd_eq (by norm_num) (by norm_num)] at h
  have h' : Tendsto (fun n => Pn (1 / 2) n φ) densityFilter (𝓝 1) := h
  obtain ⟨B, hB, hT⟩ := (tendsto_densityFilter_iff _ _).1 h'
  have hne : (atTop ⊓ 𝓟 B).NeBot := by
    have := s071_neBot_of_density (S := Bᶜ) hB
    rwa [compl_compl] at this
  have h0' := h0.mono_left (inf_le_left : atTop ⊓ 𝓟 B ≤ atTop)
  exact absurd (tendsto_nhds_unique h0' hT) (by norm_num)

/-- **Corollary**: `φ_{T₃}, φ_{T₄} ∉ ML^as`. -/
theorem S211_notMem_MLas : phiT3 ∉ MLas (1 / 2) ℕ ∧ phiT4 ∉ MLas (1 / 2) ℕ :=
  ⟨notMem_MLas_of S211_Pn_T3, notMem_MLas_of S211_Pn_T4⟩

/-- **Corollary**: `φ_{T₃}, φ_{T₄} ∉ ML^d`. -/
theorem S211_notMem_MLd : phiT3 ∉ MLd (1 / 2) ℕ ∧ phiT4 ∉ MLd (1 / 2) ℕ :=
  ⟨notMem_MLd_of S211_Pn_T3, notMem_MLd_of S211_Pn_T4⟩

/-- **Corollary**: `φ_{T₃}, φ_{T₄} ∉ ML^as_A` for every infinite `A`. -/
theorem S211_notMem_MLasA {A : Set ℕ} (hA : A.Infinite) :
    phiT3 ∉ MLasA (1 / 2) A ℕ ∧ phiT4 ∉ MLasA (1 / 2) A ℕ :=
  ⟨notMem_MLasA_of S211_Pn_T3 hA, notMem_MLasA_of S211_Pn_T4 hA⟩

end Modal.S211
