import Maths.Statements.S203

/-!
# S98 (monograph Proposition 3.8, `prop:complexity`): absence and the arithmetical hierarchy

**Statement (book).** Let `0 < p < 1` be computable.
* (a) `ML^as` and `𝔄` are `Π⁰₃` sets.
* (b) `𝔄` is many-one reducible to `ML^as`, by `ℱ ↦ χ_ℱ` for `ℱ ∈ 𝒞` and `ℱ ↦ ⊥` for the other
  finite frames. Hence if `ML^as` is r.e. or decidable, so is `𝔄`.
* (c) If `ML^as` were finitely axiomatisable over `ML^r`, then `𝔄` would be decidable (every `p`).
* (d) `L` is r.e. iff `𝔄` is.

**What is formalised.** Computability (computable reals, r.e. and decidable sets, `Π⁰₃`) is not
formalised: Mathlib has no arithmetical hierarchy, and a faithful coding of formulae, frames and
the computable real `P_n(φ)` would be a project of its own. What is formalised is every part of
the proofs that is not about computability:
* (a) `S098a_MLas`: given any approximations `r n k` with `|r n k − P_n(φ)| < 1/(2k)` (the book's
  rationals, here reals), `φ ∈ ML^as ↔ ∀ k ≥ 1, ∃ N, ∀ n ≥ N, 1 − 1/k ≤ r n k`: the `∀∃∀`
  form of the book's proof. `S098a_absent`: the same for `𝔄`, with approximations of
  `Pr(𝒢_n ↠ ℱ)` and `r n k ≤ 1/k`. (That `P_n(φ)` is a finite sum over the frames on `n` points
  is the definition `Pn`/`prob`; its computability is not formalised.)
* (b) `S098b`: for every frame `ℱ` on `Fin k`, `ℱ ∈ 𝔄 ↔ s098Red ℱ ∈ ML^as`, where `s098Red ℱ` is
  `χ_ℱ` (renamed into `ℕ`) if `ℱ` has a central point and `⊥` otherwise (`0 < p ≤ 1`);
  `S098b_falsum`: `⊥ ∉ ML^as`. The computability of the reduction (deciding a central point) is
  not formalised.
* (c) `S098c`: if `ML^as = ML^r ⊕ Ψ` with `Ψ` finite, then for `ℱ ∈ 𝒞`, `ℱ ∈ 𝔄` iff `ℱ` refutes
  some formula of `Ψ` (`0 < p ≤ 1`). That this is decidable (validity on a finite frame) is not
  formalised.
* (d) `S098d`: for `ℱ ∈ 𝒞`, `ℱ ∈ 𝔄 ↔ χ_ℱ ∈ L` (the "only if" of (d) as a reduction; the "if"
  is that `L` is the closure of `ML^r ∪ {χ_ℱ : ℱ ∈ 𝔄}` under `Derives`, which is the definition
  `s097LA`). The r.e. claims are not formalised.

Frames are on `Fin k`; formulae over `ℕ` for (b)–(d); `𝔄 = s097A p`, `L = s097LA p`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Filter Topology Formula

variable {p : ℝ}

/-! ## (a): the quantifier form -/

/-- A sequence in `[0, 1]` tends to `1` iff its `1/(2k)`-approximations eventually exceed
`1 − 1/k`, for every `k ≥ 1`. -/
lemma s098_tendsto_one_iff (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1) (r : ℕ → ℕ → ℝ)
    (hr : ∀ n k, 1 ≤ k → |r n k - f n| < 1 / (2 * k)) :
    Tendsto f atTop (𝓝 1) ↔ ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, 1 - 1 / (k : ℝ) ≤ r n k := by
  constructor
  · intro h k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) _ hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := (abs_lt.1 (hr n k hk)).1
    have : 1 / (k : ℝ) = 1 / (2 * k) + 1 / (2 * k) := by field_simp; ring
    linarith
  · intro h
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / (2 * ε))
    have hk1 : 1 ≤ k := by
      have : (0 : ℝ) < k := lt_trans (by positivity) hk
      exact_mod_cast this
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    obtain ⟨N, hN⟩ := h k hk1
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := (abs_lt.1 (hr n k hk1)).2
    have h3 : 3 / (2 * (k : ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith
    have : 1 / (k : ℝ) + 1 / (2 * k) = 3 / (2 * k) := by field_simp; ring
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hf n]

/-- **S98(a)** for `ML^as`, the logical core: with any `1/(2k)`-approximations `r n k` of
`P_n(φ)`, `φ ∈ ML^as` iff `∀ k ≥ 1, ∃ N, ∀ n ≥ N, r n k ≥ 1 − 1/k`. -/
theorem S098a_MLas (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : Type*} (φ : Formula α)
    (r : ℕ → ℕ → ℝ) (hr : ∀ n k, 1 ≤ k → |r n k - Pn p n φ| < 1 / (2 * k)) :
    φ ∈ MLas p α ↔ ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, 1 - 1 / (k : ℝ) ≤ r n k :=
  s098_tendsto_one_iff _ (fun _ => prob_le_one hp0 hp1 _) r hr

/-- **S98(a)** for `𝔄`, the logical core: with any `1/(2k)`-approximations `r n k` of
`Pr(𝒢_n ↠ ℱ)`, `ℱ` is absent iff `∀ k ≥ 1, ∃ N, ∀ n ≥ N, r n k ≤ 1/k`. -/
theorem S098a_absent (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Type*} (RF : S → S → Prop)
    (r : ℕ → ℕ → ℝ)
    (hr : ∀ n k, 1 ≤ k →
      |r n k - prob p (fun E : Config n => MapsOnto (rel E) RF)| < 1 / (2 * k)) :
    Absent p RF ↔ ∀ k : ℕ, 1 ≤ k → ∃ N, ∀ n ≥ N, r n k ≤ 1 / (k : ℝ) := by
  set f : ℕ → ℝ := fun n => prob p (fun E : Config n => MapsOnto (rel E) RF)
  have key := s098_tendsto_one_iff (fun n => 1 - f n)
    (fun n => by linarith [prob_nonneg hp0 hp1 (fun E : Config n => MapsOnto (rel E) RF)])
    (fun n k => 1 - r n k) (fun n k hk => by
      rw [show 1 - r n k - (1 - f n) = -(r n k - f n) by ring, abs_neg]; exact hr n k hk)
  have h1 : Absent p RF ↔ Tendsto (fun n => 1 - f n) atTop (𝓝 1) := by
    constructor
    · intro h; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    · intro h
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      simp only [sub_sub_cancel, sub_self] at this
      exact this
  rw [h1, key]
  refine forall_congr' fun k => forall_congr' fun _ => exists_congr fun N =>
    forall_congr' fun n => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith

/-! ## (b): the reduction -/

open Classical in
/-- The reduction of (b): `χ_ℱ` for a frame with a central point, `⊥` otherwise. -/
noncomputable def s098Red {k : ℕ} (RF : Fin k → Fin k → Prop) : Formula ℕ :=
  if ∃ x, IsCentral RF x then chiNat RF else falsum

/-- `⊥ ∉ ML^as`. -/
theorem S098b_falsum {α : Type*} : (falsum : Formula α) ∉ MLas p α := by
  intro h
  have h0 : ∀ n, 1 ≤ n → Pn p n (falsum : Formula α) = 0 := by
    intro n hn
    have hs := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) (falsum : Formula α))
    have : (fun E : Config n => ¬ ValidOn (rel E) (falsum : Formula α)) = fun _ => True := by
      funext E
      simp only [eq_iff_iff, iff_true]
      intro hv
      exact hv (fun _ => ∅) ⟨0, hn⟩
    rw [this, prob_true] at hs
    simp only [Pn]
    linarith
  have : Tendsto (fun n => Pn p n (falsum : Formula α)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn using (h0 n hn).symm)
  have := tendsto_nhds_unique h this
  norm_num at this

/-- **S98(b)**: `ℱ ∈ 𝔄` iff its image under the reduction is in `ML^as` (`0 < p ≤ 1`). -/
theorem S098b (hp0 : 0 < p) (hp1 : p ≤ 1) {k : ℕ} (RF : Fin k → Fin k → Prop) :
    (⟨k, RF⟩ : Σ k : ℕ, Fin k → Fin k → Prop) ∈ s097A p ↔ s098Red RF ∈ MLas p ℕ := by
  unfold s098Red
  split_ifs with hc
  · rw [chiNat, mem_MLas_subst_var_iff Fin.val_injective, chi_mem_MLas_iff_absent hp0 hp1]
    exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  · exact ⟨fun h => absurd h.1 hc, fun h => absurd h S098b_falsum⟩

/-! ## (c), (d) -/

/-- **S98(c)**: if `ML^as = ML^r ⊕ Ψ` with `Ψ` finite, a frame of `𝒞` is absent iff it refutes a
formula of `Ψ` (`0 < p ≤ 1`). -/
theorem S098c (hp0 : 0 < p) (hp1 : p ≤ 1) (Ψ : Finset (Formula ℕ))
    (hΨ : ∀ φ, φ ∈ MLas p ℕ ↔ Derives (MLr ℕ ∪ ↑Ψ) φ) {k : ℕ} {RF : Fin k → Fin k → Prop}
    {x : Fin k} (hx : IsCentral RF x) :
    Absent p RF ↔ ∃ ψ ∈ Ψ, ¬ ValidOn RF ψ := by
  constructor
  · intro hA
    by_contra hno
    push Not at hno
    have hchi : chiNat RF ∈ MLas p ℕ := by
      rw [chiNat, mem_MLas_subst_var_iff Fin.val_injective]
      exact (chi_mem_MLas_iff_absent hp0 hp1 RF).2 hA
    refine s203_refutes_own hx (Derives.sound (fun ψ hψ => ?_) ((hΨ _).1 hchi))
    rcases hψ with hψ | hψ
    · exact validOn_MLr hx hψ
    · exact hno ψ hψ
  · rintro ⟨ψ, hψ, hnv⟩
    by_contra hna
    exact hnv (validOn_of_not_absent hp0.le hp1 hna ((hΨ ψ).2 (Derives.ax (Or.inr hψ))))

/-- **S98(d)**, "only if" as a reduction: for `ℱ ∈ 𝒞`, `ℱ ∈ 𝔄` iff `χ_ℱ ∈ L` (`0 < p ≤ 1`). -/
theorem S098d (hp0 : 0 < p) (hp1 : p ≤ 1) {k : ℕ} {RF : Fin k → Fin k → Prop}
    (hc : ∃ x, IsCentral RF x) :
    (⟨k, RF⟩ : Σ k : ℕ, Fin k → Fin k → Prop) ∈ s097A p ↔ chiNat RF ∈ s097LA p := by
  constructor
  · intro h; exact Derives.ax (Or.inr ⟨⟨k, RF⟩, h, rfl⟩)
  · intro h
    have hm := S097_sub hp0 hp1 h
    rw [chiNat, mem_MLas_subst_var_iff Fin.val_injective, chi_mem_MLas_iff_absent hp0 hp1] at hm
    exact ⟨hc, hm⟩

end Modal
