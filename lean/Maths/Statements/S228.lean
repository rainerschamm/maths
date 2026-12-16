import Maths.Random.S228Sum
import Maths.Statements.S096
import Maths.Statements.S171.Main

/-!
# S228 (monograph chapter 14, `\stno{228}`): `τ₂` has a bounded first moment and is not realised
at almost all sizes

Source: `thesis/statements/228-three-types-with-a-bounded-first-moment.md` and the monograph,
chapter 14. `p = 1/2`.

Types as in `Maths/Random/S236Types.lean`. `g₀ = (0,{0,1})`, `d₁ = (1,{0})`, `e₀ = (0,{0})`,
`A = (0,{g₀,d₁,e₀})`, and `τ₂ = (0,{A,(0,{g₀})})` (`tau2`); the siblings `τ₂' = (0,{A,(1,{g₀})})`,
`τ₂'' = (1,{A,(0,{g₀})})` are defined (`tau2'`, `tau2''`). `¬τ̂₂` is `phiTau2`.

## Statements (for `τ₂`)

* **(a)** `S228a_H`: `P(H) ≥ 1 - n²(3/4)^{n-2}`, `H`: every `r, c` have `r → v → c` for some `v`.
  `S228a`: on a frame in `H`, if `r` has the type `τ₂` under some valuation, then with `D` the
  points of colour 1 and `E` the points of colour 0 with no arrow into `D`: `D ≠ ∅`, no arrow
  inside `D`, `r ∈ E`, `r ↛ r`, some `y ∈ E \ {r}` with `r → y` and no arrow into `E`, every
  successor of `r` in `E` has no arrow into `E`, every successor of `r` outside `D ∪ E` has one.
  (Exactly the book's list for `τ₂`.)
* **(b)** `S228b`: `p_n(τ₂) ≤ n²(3/4)^{n-2} + ∑_{k=1}^n ∑_{m≥2} e^{τ₂}_{k,m}(n)` with the book's
  `e^{τ₂}_{k,m}` (`s228e n k j`, `j = m - 2`), each term the exact probability of the book's event
  for fixed `(D, r, y)` and `E \ {r,y}`, summed over the sets `E \ {r,y}` (`pr_Pat`, `pr_Q`).
* **(c)** `S228c`: the set `s228Exc` of sizes `n` with `(θ_k/2 - 1)² < 45 ln k/k` for some `k ≥ 1`
  (`θ_k = n 2^{-k}/k`) has density `0`, and `S^{τ₂}(n) → 0` and `p_n(τ₂) → 0` along the sizes
  outside it.
* **(d)** `S228d_MLd`: `¬τ̂₂ ∈ ML^d`; `S228d_MLasA`: `¬τ̂₂ ∈ ML^as_A` for `A` the complement of
  `s228Exc`.
* **Corollary** `S228_cor`: a finite frame on which some point has the type `τ₂` under some
  valuation is not present (the probability of a partition is at most `p_n(τ₂)`).

## Differences from the book

* (c): the window is `|θ_k/2 - 1| < √(45 ln k/k)`, i.e. `|θ_k - 2| < 2√(45 ln k/k) ≈ 13.4√(ln k/k)`,
  wider than the book's `W` (`5√(ln k/k)`); both have density `0`. The estimates are cruder than
  the book's steps 1–4 (`Maths/Random/S228Sum.lean`): in the main range of `m` the first moment is
  bounded by `4e(k+1) u P_k` with `P_k` the Poisson probability `(u/2)^k e^{-u/2}/k!`, i.e. by the
  exponent `k g(θ)` once, not `2k g(θ)`. **Not verified**: `sup_n S^τ(n) < ∞`, the bound
  `C√k e^{-0.107k}` along `n_k = ⌈2√2 k 2^k⌉`, `¬τ̂ ∈ ML^as_A` for `A = {n_k}`, and the
  estimate (E).
* (d): `¬τ̂ ∉ ML^r ⊕ κ` (Theorem 225) is not formalised (`κ` is not defined in Lean).
* **The siblings `τ₂'`, `τ₂''`**: only the types are defined; (a)–(d) and the corollary are
  formalised for `τ₂` alone.
-/

namespace Modal.S228

open Modal.S236 Modal.Random Finset Filter Topology

/-- `¬τ̂₂`. -/
noncomputable def phiTau2 : Formula ℕ := Formula.neg (hat3 tau2)

/-- **S228(a)**, the probability of `H`. -/
theorem S228a_H (n : ℕ) :
    1 - (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) ≤ prob (1 / 2) (fun E : Config n => HH (rel E)) := by
  have h := s228_prob_notH n
  have h2 := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => HH (rel E))
  linarith

/-- **S228(a)**, the structure lemma (`τ₂`). -/
theorem S228a {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} (hH : HH R) {r : W}
    (hr : tp3 R V r = tau2) :
    (∃ u, col V u = true) ∧
    (∀ u v, col V u = true → col V v = true → ¬ R u v) ∧
    (InE R V r ∧ ¬ R r r) ∧
    (∃ y, y ≠ r ∧ R r y ∧ InE R V y ∧ ∀ w, R y w → ¬ InE R V w) ∧
    (∀ v, R r v → InE R V v → ∀ w, R v w → ¬ InE R V w) ∧
    (∀ v, R r v → col V v = false → ¬ InE R V v → ∃ w, R v w ∧ InE R V w) :=
  s228_structure hH hr

/-- **S228(b)** (`τ₂`). -/
theorem S228b (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises tau2 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s228T n :=
  s228_union n

lemma s228_H_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (by rw [abs_of_nonneg (by norm_num)]; norm_num : |(3 / 4 : ℝ)| < 1)
  have h' := h.const_mul ((4 / 3 : ℝ) ^ 2)
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, pow_add]
  ring_nf

/-- **S228(c)** (`τ₂`). -/
theorem S228c : DensityZero s228Exc ∧
    Tendsto s228T (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => Realises tau2 E))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) := by
  refine ⟨s228_Exc_density, s228_T_tendsto, ?_⟩
  have h := (s228_H_tendsto.mono_left inf_le_left).add s228_T_tendsto
  rw [add_zero] at h
  exact squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) S228b h

lemma Pn_phiTau2 (n : ℕ) :
    Pn (1 / 2) n phiTau2 = 1 - prob (1 / 2) (fun E : Config n => Realises tau2 E) := by
  have hsplit := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => Realises tau2 E)
  have : Pn (1 / 2) n phiTau2 = prob (1 / 2) (fun E : Config n => ¬ Realises tau2 E) := by
    unfold Pn
    congr 1
    funext E
    simp only [phiTau2, Realises, ValidOn, sat_neg, sat_hat3, not_exists]
  rw [this]; linarith

lemma tendsto_Pn_phiTau2 :
    Tendsto (fun n => Pn (1 / 2) n phiTau2) (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub S228c.2.2
  simp only [sub_zero] at h
  exact h.congr fun n => (Pn_phiTau2 n).symm

/-- **S228(d)**: `¬τ̂₂ ∈ ML^as_A` for `A` the complement of the exceptional sizes. -/
theorem S228d_MLasA : phiTau2 ∈ MLasA (1 / 2) s228Excᶜ ℕ := tendsto_Pn_phiTau2

/-- **S228(d)**: `¬τ̂₂ ∈ ML^d`. -/
theorem S228d_MLd : phiTau2 ∈ MLd (1 / 2) ℕ := by
  rw [MLd_eq (by norm_num) (by norm_num)]
  show Tendsto _ densityFilter _
  rw [tendsto_densityFilter_iff]
  refine ⟨s228Excᶜ, ?_, tendsto_Pn_phiTau2⟩
  unfold DensityOne
  rw [compl_compl]
  exact s228_Exc_density

/-- The sizes outside a set of density `0` form a non-trivial filter. -/
lemma s228_neBot {S : Set ℕ} (hS : DensityZero S) : (atTop ⊓ 𝓟 Sᶜ).NeBot := by
  have huniv : ¬ DensityZero Set.univ := by
    intro h
    have h1 : ∀ᶠ n in atTop, densityFrac Set.univ n = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold densityFrac
      rw [Set.univ_inter, Set.ncard_eq_toFinset_card' (Set.Iio n)]
      simp only [Set.toFinset_Iio, Nat.card_Iio]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
    have h2 := tendsto_nhds_unique (h.congr' h1) tendsto_const_nhds
    norm_num at h2
  have hD : densityFilter.NeBot := ⟨fun h => huniv (by
    have : (∅ : Set ℕ) ∈ densityFilter := by rw [h]; exact Filter.mem_bot
    simpa using mem_densityFilter.1 this)⟩
  refine hD.mono (le_inf densityFilter_le_atTop (le_principal_iff.2 ?_))
  rw [mem_densityFilter, compl_compl]; exact hS

/-- **The corollary of S228** (`τ₂`): the probability that `𝒢_n` maps onto a frame on which some
point has the type `τ₂` is at most `p_n(τ₂)`, so it tends to `0` outside `s228Exc`, and such a
frame is not present. -/
theorem S228_cor {S : Type*} [Fintype S] {RF : S → S → Prop}
    (hF : ∃ V : ℕ → Set S, ∃ w, tp3 RF V w = tau2) :
    (∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises tau2 E)) ∧
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) ∧
    ¬ Present (1 / 2) RF := by
  have hle : ∀ n, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2) (fun E : Config n => Realises tau2 E) := by
    intro n
    refine prob_mono (by norm_num) (by norm_num) fun E hE => ?_
    by_contra hno
    have hv : ValidOn (rel E) phiTau2 := by
      intro V w
      simp only [phiTau2, sat_neg, sat_hat3]
      exact fun h => hno ⟨V, w, h⟩
    obtain ⟨V, w, hw⟩ := hF
    have := (ValidOn.of_mapsOnto hE hv) V w
    simp only [phiTau2, sat_neg, sat_hat3] at this
    exact this hw
  have hlim : Tendsto (fun n => prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF))
      (atTop ⊓ 𝓟 s228Excᶜ) (𝓝 0) :=
    squeeze_zero (fun n => prob_nonneg (by norm_num) (by norm_num) _) hle S228c.2.2
  refine ⟨hle, hlim, fun hP => ?_⟩
  -- along the good sizes the limit would be both `1` and `0`
  have hne : (atTop ⊓ 𝓟 s228Excᶜ).NeBot := s228_neBot s228_Exc_density
  have h1 := (hP.mono_left (inf_le_left : atTop ⊓ 𝓟 s228Excᶜ ≤ atTop))
  exact absurd (tendsto_nhds_unique h1 hlim) (by norm_num)

end Modal.S228
