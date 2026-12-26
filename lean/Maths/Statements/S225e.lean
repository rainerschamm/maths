import Maths.Statements.S225

/-!
# S225(e) (monograph Theorem 12.10(e), `st:225`): `¬τ̂ ∈ ML^as` iff `¬τ̂ ∈ ML^as \ L` iff
`p_n(τ) → 0`

Types are those of `Maths/Random/S236Types.lean`; `s219Crit τ`: `τ` is realised by a frame with a
central point (S219(b)); `s225Kernel`: the two kernel types and their exchanges; `L = s097LA p`;
`p_n(τ) = Pr_p(Modal.S236.Realises τ)`, the probability that some point of `𝒢_n` has the type `τ`
under some valuation.

**Statement (book), part (e), at `p = 1/2`.** For a 3-type `τ` with one variable that frames of
`𝒞` realise and that is not a kernel type or the exchange of one,
`¬τ̂ ∈ ML^as ⟺ ¬τ̂ ∈ ML^as \ L ⟺ p_n(τ) → 0`. In particular every normal form shown never
realised gives a formula of `ML^as \ L`. The table of chapter 15 has 11,076 never-realised normal
forms: the two kernel types and 11,074 others (3,840 by S220, 1,984 more by S221, `τ*` by S215,
5,248 more by S236, `υ₁` by S232). Up to exchanging the colours, the kernel types are the only
3-types with one variable whose negations are in `L \ ML^r`.

**Formal statements.**
* `S225e_pn` (no certificate; every `p`, every `τ`): `¬τ̂ ∈ ML^as_p ↔ p_n(τ) → 0`.
* `S225e` (**certificate**; every `0 < p < 1`, stronger than the book's `p = 1/2`): for `τ` with
  `s219Crit τ` and `τ ∉ s225Kernel`:
  `(¬τ̂ ∈ ML^as ↔ ¬τ̂ ∈ ML^as ∧ ¬τ̂ ∉ L) ∧ (¬τ̂ ∈ ML^as ↔ p_n(τ) → 0)`.
* `S225e_never` (**certificate**): such a `τ` with `p_n(τ) → 0` gives `¬τ̂ ∈ ML^as \ L`.
* `S225e_of_S220` (**certificate**, `p = 1/2`): every such `τ` satisfying the hypotheses of
  Theorem 220 as formalised in `Modal.S220` (through `ty_S220ab`) gives `¬τ̂ ∈ ML^as \ L`.
  (For the hypotheses of Theorems 221 and 236, every `p`, see `S225Cor_236` in
  `Maths/Statements/S225Cor.lean`; for `υ₁`, `S225Cor_ups1`.)
* `S225e_kernel` (**certificate**; every `0 < p < 1`): `¬τ̂ ∈ L ∧ ¬τ̂ ∉ ML^r ↔ τ ∈ s225Kernel`
  (the last sentence of (e); `s225Kernel` lists the two kernel types and their exchanges).
  `s225e_MLr_iff` (no certificate): `¬τ̂ ∈ ML^r ↔ ¬ s219Crit τ`.

**Not formalised.** The counts of the table (11,076; 3,840; 1,984; 5,248; 11,074) and the claim
that none of the 5,825 types of S220, S221, S215 is a kernel type (a computation in the book): the
corresponding statements here carry `s219Crit τ` and `τ ∉ s225Kernel` as hypotheses.

**Proof.** As in the book: `¬τ̂ ∈ ML^as ↔ p_n(τ) → 0` because `𝒢_n ⊨ ¬τ̂` exactly when `τ` is not
realised; `¬τ̂ ∉ L` by S225(d) (`S225d_type`), which rests on the certificate of S225(c).

**Axioms.** `S225e_pn` and `s225e_MLr_iff`: `propext`, `Classical.choice`, `Quot.sound`. The others
use `S225d_type`, hence in addition `s225_allOK._native.native_decide.ax_1_1` (the agreed
`native_decide` certificate of Theorem 225(c); no new `native_decide` here).
-/

namespace Modal.S225E

open Modal Modal.S236 Modal.S206 Modal.S219 Modal.S225 Modal.Random Finset Formula Filter
  Topology

/-- `¬τ̂ ∈ ML^as_p` iff `p_n(τ) → 0` (no certificate). -/
theorem S225e_pn (p : ℝ) (τ : T3) :
    neg (hat3 τ) ∈ MLas p ℕ ↔
      Tendsto (fun n => prob p (Realises (n := n) τ)) atTop (𝓝 0) := by
  have hP : ∀ n, Pn p n (neg (hat3 τ)) = 1 - prob p (Realises (n := n) τ) := by
    intro n
    have hsplit := prob_add_not (p := p) (Realises (n := n) τ)
    have : Pn p n (neg (hat3 τ)) = prob p (fun E : Config n => ¬ Realises τ E) := by
      unfold Pn
      congr 1
      funext E
      exact propext (validOn_neg_hat3_iff _ τ)
    rw [this]
    linarith
  change Tendsto (fun n => Pn p n (neg (hat3 τ))) atTop (𝓝 1) ↔ _
  simp only [hP]
  constructor
  · intro h
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simp only [sub_sub_cancel, sub_self] at this
    exact this
  · intro h
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa using this

/-- `¬τ̂ ∈ ML^r` iff no frame with a central point realises `τ` (no certificate). -/
theorem s225e_MLr_iff (τ : T3) : neg (hat3 τ) ∈ MLr ℕ ↔ ¬ s219Crit τ := by
  refine ⟨fun h hc => ?_, s225_unreal_MLr⟩
  obtain ⟨k, G, V, r, ⟨x, hx⟩, hr⟩ := (S219b τ).2 hc
  exact validOn_MLr hx h V r ((sat_hat3 τ r).2 hr)

/-- **S225(e)** (certificate): for a realised type that is not a kernel type,
`¬τ̂ ∈ ML^as ↔ ¬τ̂ ∈ ML^as \ L ↔ p_n(τ) → 0`, for every `0 < p < 1`. -/
theorem S225e {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hc : s219Crit τ)
    (hk : τ ∉ s225Kernel) :
    (neg (hat3 τ) ∈ MLas p ℕ ↔ neg (hat3 τ) ∈ MLas p ℕ ∧ neg (hat3 τ) ∉ s097LA p) ∧
      (neg (hat3 τ) ∈ MLas p ℕ ↔
        Tendsto (fun n => prob p (Realises (n := n) τ)) atTop (𝓝 0)) := by
  have hL : neg (hat3 τ) ∉ s097LA p := fun h => by
    rcases (S225d_type hp0 hp1 τ).1.1 h with h' | h'
    · exact h' hc
    · exact hk h'
  exact ⟨⟨fun h => ⟨h, hL⟩, fun h => h.1⟩, S225e_pn p τ⟩

/-- **S225(e), never realised** (certificate): a realised type that is not a kernel type and is
almost surely not realised gives a formula of `ML^as \ L`. -/
theorem S225e_never {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hc : s219Crit τ)
    (hk : τ ∉ s225Kernel)
    (ht : Tendsto (fun n => prob p (Realises (n := n) τ)) atTop (𝓝 0)) :
    neg (hat3 τ) ∈ MLas p ℕ ∧ neg (hat3 τ) ∉ s097LA p := by
  obtain ⟨h1, h2⟩ := S225e hp0 hp1 hc hk
  exact h1.1 (h2.2 ht)

/-- **S225(e) for the types of Theorem 220** (certificate, `p = 1/2`). -/
theorem S225e_of_S220 {τ : T3} {Q : Finset Modal.S220.T2} (hD : Modal.S220.DForced τ)
    (hQ : Modal.S220.IsWitness τ Q)
    (h : 0 < Modal.S220.beta τ Q true true ∨
      (2 : ℝ) ^ ((Modal.S220.kk τ Q : ℤ) - Modal.S220.nu τ Q) < Modal.S220.lam τ Q)
    (hc : s219Crit τ) (hk : τ ∉ s225Kernel) :
    neg (hat3 τ) ∈ MLas (1 / 2) ℕ ∧ neg (hat3 τ) ∉ s097LA (1 / 2) :=
  S225e_never (by norm_num) (by norm_num) hc hk (Modal.Types.ty_S220ab hD hQ h).1

set_option maxRecDepth 100000 in
lemma s225e_kernel_crit : ∀ τ ∈ s225Kernel, ∃ σx ∈ τ.2, s219Cond τ σx := by
  intro τ hτ
  simp only [s225Kernel, mem_insert, mem_singleton] at hτ
  unfold s219Cond
  rcases hτ with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **S225(e), last sentence** (certificate): `¬τ̂ ∈ L \ ML^r` iff `τ` is a kernel type or the
exchange of one, for every `0 < p < 1`. -/
theorem S225e_kernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : T3) :
    neg (hat3 τ) ∈ s097LA p ∧ neg (hat3 τ) ∉ MLr ℕ ↔ τ ∈ s225Kernel := by
  rw [s225e_MLr_iff, not_not, (S225d_type hp0 hp1 τ).1]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact absurd hc h
    · exact h
  · intro h
    exact ⟨Or.inr h, s225e_kernel_crit τ h⟩

end Modal.S225E
