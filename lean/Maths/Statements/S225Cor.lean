import Maths.Statements.S225
import Maths.Statements.S232
import Maths.Statements.S209
import Maths.Statements.S216
import Maths.Statements.S228
import Maths.Statements.S231

/-!
# Corollaries of S225 (monograph Theorem 12.10, `st:225`)

Short consequences of Theorem 225 for formulae `¬τ̂` of depth 3 with one variable. Notation as in
`Maths/Statements/S225.lean`: `L = s097LA p` (the book's logic of Conjecture 4.5, equal to S237's
`Lp p` by `s203_LA_eq_Lp`), `ML^r ⊕ κ` is `Derives (MLr ℕ ∪ {s205kappa 0})`.

**Statements.**
* `S225Cor_notMem_of_check`, `S225Cor_notMem_Lp_of_check` (no certificate axiom): if the
  executable checker `s225Check τ l` passes on an explicit entry `l` (decided by the kernel) and
  `τ` is not exceptional, then `¬τ̂ ∉ L` (and `∉ L_p`) for every `0 < p < 1`;
  `S225Cor_notMem_kappa`: a formula outside `L` is not derivable in `ML^r ⊕ κ`
  (`ML^r ⊕ κ ⊆ L`, S206, no certificate).
* **Theorem 232, `υ₁`** (`S225Cor_ups1`): `¬υ̂₁ ∈ ML^as \ L` at `p = 1/2`, also `∉ L_p`,
  `∉ ML^r ⊕ κ`; `¬υ̂₁ ∉ L` holds for every `p` (`S225Cor_ups1_notMem`). This is the book's claim
  (statement 232(d)) that `¬υ̂₁` is a new axiom of `ML^as` outside `L`. Simple frame:
  entry `[7, 66, 7, 100930124]` of the certificate (8 points), checked here by
  `decide +kernel`, not by the certificate.
* `υ₂`, `υ₃` (232), `T₂` (209), `τ₂` (228), `τ₂′`, `τ₂″` (231): `¬τ̂ ∈ ML^d \ L`, also
  `∉ ML^r ⊕ κ` (items "φ ∉ ML^r ⊕ κ not formalised" of the STATUS rows of S209, S228), each by
  an explicit entry checked by `decide +kernel`.
* **Theorem 236's types** (`S225Cor_236`): for every `0 < p < 1` and every 3-type `τ` with
  `Hyp236 τ` that is realised by a frame with a central point (`s219Crit τ`),
  `¬τ̂ ∈ ML^as_p \ L_p` and `∉ ML^r ⊕ κ`. No type satisfying `Hyp236` is a kernel type or a
  complete type (`s225cor_exc_of_hyp236`, `decide`), so no exclusion is needed. **Uses `S225c`
  through `S225d_type`, hence the certificate axiom `s225_allOK._native.native_decide.ax_1_1`.**
  The certificate-free form `S225Cor_236_of_check` takes an explicit passing entry instead of
  `s219Crit τ`; applied to `τ‡` of S237 (`S225Cor_tauDD`, entry `[6, 76, 6, 531852]`) and `τ†` of
  S217 as a type (`S225Cor_tauDagger`, entry `[7, 202, 7, 101851532]`).
* `κ` for the earlier witnesses (`ML^r ⊕ κ` does not depend on `p`; each is derived from the
  witness's `∉ L` at `p = 1/2`): `S225Cor_phiDagger_kappa` (`φ† ∉ ML^r ⊕ κ`, S217/S236),
  `S225Cor_phiStar_kappa` (`φ* ∉ ML^r ⊕ κ`, S216(c)), `S225Cor_phi237_kappa` (`φ‡ ∉ ML^r ⊕ κ`,
  S237); the STATUS rows of S216 and S217 list these as not formalised.

The entries for types of colour 1 are the certificate's entries for the exchanged type with the
colours complemented; they were found by `#eval` in a scratch file and are trusted only through
the `decide +kernel` checks here.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`, except for
`S225Cor_236` (and only it), which in addition has `s225_allOK._native.native_decide.ax_1_1`.
-/

namespace Modal.S225Cor

open Modal Modal.S236 Modal.S219 Modal.S225 Modal.Random Formula

/-! ## General lemmas (no certificate) -/

/-- `ML^r ⊕ κ ⊆ L`: a formula outside `L` is not derivable from `ML^r` and `κ`. -/
theorem S225Cor_notMem_kappa {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ}
    (h : φ ∉ s097LA p) : ¬ Derives (MLr ℕ ∪ {s205kappa 0}) φ :=
  fun hd => h (s225_kappa_sub_L hp0 hp1 hd)

/-- A passing entry of the checker of S225(c) for a non-exceptional type gives `¬τ̂ ∉ L_p`. -/
theorem S225Cor_notMem_Lp_of_check {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} {l : List ℕ}
    (hc : s225Check τ l = true) (he : s225Exc τ = false) : neg (hat3 τ) ∉ Modal.S237.Lp p := by
  rcases s225_check_spec hc with h | ⟨k, G, V, x, r, hx, hs, hr, hk, rfl⟩
  · rw [he] at h; exact absurd h Bool.false_ne_true
  · exact S225b hp0 hp1 (by omega) hx hs hr

/-- A passing entry of the checker of S225(c) for a non-exceptional type gives `¬τ̂ ∉ L`. -/
theorem S225Cor_notMem_of_check {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} {l : List ℕ}
    (hc : s225Check τ l = true) (he : s225Exc τ = false) : neg (hat3 τ) ∉ s097LA p := by
  rw [s203_LA_eq_Lp]; exact S225Cor_notMem_Lp_of_check hp0 hp1 hc he

set_option maxRecDepth 100000 in
/-- No type satisfying the hypotheses of Theorem 236 is a kernel type or a complete type. -/
lemma s225cor_exc_of_hyp236 {τ : T3} (h : Hyp236 τ) : s225Exc τ = false := by
  have hK : ∀ σ ∈ s225Kernel, ¬ Hyp236 σ := by decide
  have hC : ∀ σ ∈ s225Complete, ¬ Hyp236 σ := by decide
  simp only [s225Exc, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun hm => hK τ hm h, fun hm => hC τ hm h⟩

/-! ## Theorem 232: `υ₁`, `υ₂`, `υ₃` -/

set_option maxRecDepth 100000 in
lemma s225cor_ups1_check : s225Check Modal.S232.ups1 [7, 66, 7, 100930124] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_ups2_check : s225Check Modal.S232.ups2 [10, 610, 10, 16396468252651628] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_ups3_check : s225Check Modal.S232.ups3 [9, 386, 9, 15466278827116] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_ups_exc : s225Exc Modal.S232.ups1 = false ∧ s225Exc Modal.S232.ups2 = false ∧
    s225Exc Modal.S232.ups3 = false := by decide

/-- `¬υ̂₁ ∉ L` (and `∉ L_p`, `∉ ML^r ⊕ κ`) for every `0 < p < 1`. -/
theorem S225Cor_ups1_notMem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Modal.S232.phiUps1 ∉ s097LA p ∧ Modal.S232.phiUps1 ∉ Modal.S237.Lp p ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S232.phiUps1 :=
  ⟨S225Cor_notMem_of_check hp0 hp1 s225cor_ups1_check s225cor_ups_exc.1,
    S225Cor_notMem_Lp_of_check hp0 hp1 s225cor_ups1_check s225cor_ups_exc.1,
    S225Cor_notMem_kappa hp0 hp1
      (S225Cor_notMem_of_check hp0 hp1 s225cor_ups1_check s225cor_ups_exc.1)⟩

/-- **Theorem 232, `υ₁`**: `¬υ̂₁ ∈ ML^as \ L` at `p = 1/2` (a new axiom of `ML^as` outside `L`);
also outside `L_p` and `ML^r ⊕ κ`. -/
theorem S225Cor_ups1 :
    Modal.S232.phiUps1 ∈ MLas (1 / 2) ℕ ∧ Modal.S232.phiUps1 ∉ s097LA (1 / 2) ∧
      Modal.S232.phiUps1 ∉ Modal.S237.Lp (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S232.phiUps1 :=
  ⟨Modal.S232.S232d₁_MLas, S225Cor_ups1_notMem (by norm_num) (by norm_num)⟩

/-- `¬υ̂₂ ∈ ML^d \ L` at `p = 1/2`, and `¬υ̂₂ ∉ ML^r ⊕ κ`. -/
theorem S225Cor_ups2 :
    Modal.S232.phiUps2 ∈ MLd (1 / 2) ℕ ∧ Modal.S232.phiUps2 ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S232.phiUps2 :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_ups2_check s225cor_ups_exc.2.1
  ⟨Modal.S232.S232d₂_MLd, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-- `¬υ̂₃ ∈ ML^d \ L` at `p = 1/2`, and `¬υ̂₃ ∉ ML^r ⊕ κ`. -/
theorem S225Cor_ups3 :
    Modal.S232.phiUps3 ∈ MLd (1 / 2) ℕ ∧ Modal.S232.phiUps3 ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S232.phiUps3 :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_ups3_check s225cor_ups_exc.2.2
  ⟨Modal.S232.S232d₃_MLd, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-! ## Theorems 209, 228, 231: `T₂`, `τ₂`, `τ₂′`, `τ₂″` -/

set_option maxRecDepth 100000 in
lemma s225cor_T2_check : s225Check Modal.S209.typeT2 [8, 406, 8, 17265424108] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_tau2_check : s225Check Modal.S228.tau2 [8, 82, 8, 17188873644] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_tau2'_check : s225Check Modal.S228.tau2' [8, 226, 8, 17457029932] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_tau2''_check : s225Check Modal.S228.tau2'' [6, 66, 6, 536684] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_tau_exc : s225Exc Modal.S209.typeT2 = false ∧ s225Exc Modal.S228.tau2 = false ∧
    s225Exc Modal.S228.tau2' = false ∧ s225Exc Modal.S228.tau2'' = false := by decide

/-- `φ_{T₂} ∈ ML^d \ L` at `p = 1/2`, and `φ_{T₂} ∉ ML^r ⊕ κ` (Theorem 209). -/
theorem S225Cor_T2 :
    Modal.S209.phiT2 ∈ MLd (1 / 2) ℕ ∧ Modal.S209.phiT2 ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S209.phiT2 :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_T2_check s225cor_tau_exc.1
  ⟨Modal.S209.S209d_MLd, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-- `¬τ̂₂ ∈ ML^d \ L` at `p = 1/2`, and `¬τ̂₂ ∉ ML^r ⊕ κ` (Theorem 228). -/
theorem S225Cor_tau2 :
    Modal.S228.phiTau2 ∈ MLd (1 / 2) ℕ ∧ Modal.S228.phiTau2 ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S228.phiTau2 :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_tau2_check s225cor_tau_exc.2.1
  ⟨Modal.S228.S228d_MLd, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-- `¬τ̂₂′ ∈ ML^d \ L` at `p = 1/2`, and `¬τ̂₂′ ∉ ML^r ⊕ κ` (Theorem 231). -/
theorem S225Cor_tau2' :
    Modal.S231.phiTau2' ∈ MLd (1 / 2) ℕ ∧ Modal.S231.phiTau2' ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S231.phiTau2' :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_tau2'_check s225cor_tau_exc.2.2.1
  ⟨Modal.S231.S231_agree'.1, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-- `¬τ̂₂″ ∈ ML^d \ L` at `p = 1/2`, and `¬τ̂₂″ ∉ ML^r ⊕ κ` (Theorem 231). -/
theorem S225Cor_tau2'' :
    Modal.S231.phiTau2'' ∈ MLd (1 / 2) ℕ ∧ Modal.S231.phiTau2'' ∉ s097LA (1 / 2) ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S231.phiTau2'' :=
  have h := S225Cor_notMem_of_check (p := 1 / 2) (by norm_num) (by norm_num)
    s225cor_tau2''_check s225cor_tau_exc.2.2.2
  ⟨Modal.S231.S231_agree''.1, h, S225Cor_notMem_kappa (by norm_num) (by norm_num) h⟩

/-! ## Theorem 236's types -/

/-- **Theorem 236 with Theorem 225(d)** (certificate axiom, through `S225d_type`): for every
`0 < p < 1`, every 3-type satisfying the hypotheses of Theorem 236 and realised by a frame with
a central point gives `¬τ̂ ∈ ML^as_p \ L_p`, also outside `ML^r ⊕ κ`. -/
theorem S225Cor_236 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ)
    (hc : s219Crit τ) :
    neg (hat3 τ) ∈ MLas p ℕ ∧ neg (hat3 τ) ∉ s097LA p ∧ neg (hat3 τ) ∉ Modal.S237.Lp p ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 τ)) := by
  have hK : τ ∉ s225Kernel := fun hm => by
    have := s225cor_exc_of_hyp236 hτ
    simp [s225Exc, hm] at this
  have hL : neg (hat3 τ) ∉ s097LA p := fun h => by
    rcases (S225d_type hp0 hp1 τ).1.1 h with h' | h'
    · exact h' hc
    · exact hK h'
  exact ⟨negHat_mem_MLas hp0 hp1 hτ, hL, by rwa [← s203_LA_eq_Lp],
    S225Cor_notMem_kappa hp0 hp1 hL⟩

/-- **Theorem 236 with Theorem 225(b)** (no certificate): the same for a type with an explicit
passing entry of the checker. -/
theorem S225Cor_236_of_check {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3} (hτ : Hyp236 τ)
    {l : List ℕ} (hc : s225Check τ l = true) :
    neg (hat3 τ) ∈ MLas p ℕ ∧ neg (hat3 τ) ∉ s097LA p ∧ neg (hat3 τ) ∉ Modal.S237.Lp p ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 τ)) :=
  have he := s225cor_exc_of_hyp236 hτ
  ⟨negHat_mem_MLas hp0 hp1 hτ, S225Cor_notMem_of_check hp0 hp1 hc he,
    S225Cor_notMem_Lp_of_check hp0 hp1 hc he,
    S225Cor_notMem_kappa hp0 hp1 (S225Cor_notMem_of_check hp0 hp1 hc he)⟩

set_option maxRecDepth 100000 in
lemma s225cor_tauDD_check : s225Check tauDD [6, 76, 6, 531852] = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma s225cor_tauDagger_check : s225Check tauDagger [7, 202, 7, 101851532] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `τ‡ = (1, {A^e})` of S237 as a type: `¬τ̂‡ ∈ ML^as_p \ L_p`, `∉ ML^r ⊕ κ`, every `p`. -/
theorem S225Cor_tauDD {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    neg (hat3 tauDD) ∈ MLas p ℕ ∧ neg (hat3 tauDD) ∉ s097LA p ∧
      neg (hat3 tauDD) ∉ Modal.S237.Lp p ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 tauDD)) :=
  S225Cor_236_of_check hp0 hp1 (by decide) s225cor_tauDD_check

set_option maxRecDepth 100000 in
/-- `τ† = (1, {A^e, B, C'})` of S217 as a type: `¬τ̂† ∈ ML^as_p \ L_p`, `∉ ML^r ⊕ κ`, every
`p`. -/
theorem S225Cor_tauDagger {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    neg (hat3 tauDagger) ∈ MLas p ℕ ∧ neg (hat3 tauDagger) ∉ s097LA p ∧
      neg (hat3 tauDagger) ∉ Modal.S237.Lp p ∧
      ¬ Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 tauDagger)) :=
  S225Cor_236_of_check hp0 hp1 (by decide) s225cor_tauDagger_check

/-! ## `κ` for the earlier witnesses `φ†`, `φ*`, `φ‡` -/

/-- `φ† ∉ ML^r ⊕ κ` (S217, S236). -/
theorem S225Cor_phiDagger_kappa :
    ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S217.phiDagger := fun hd =>
  phiDagger_notMem_Lp (p := 1 / 2) (by norm_num) (by norm_num)
    (by rw [← s203_LA_eq_Lp]; exact s225_kappa_sub_L (by norm_num) (by norm_num) hd)

/-- `φ* ∉ ML^r ⊕ κ` (S216(c)). -/
theorem S225Cor_phiStar_kappa :
    ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S215.phiStar := fun hd =>
  Modal.S215.S216c (by
    show Modal.S215.phiStar ∈ Modal.S237.Lp (1 / 2)
    rw [← s203_LA_eq_Lp]; exact s225_kappa_sub_L (by norm_num) (by norm_num) hd)

/-- `φ‡ ∉ ML^r ⊕ κ` (S237). -/
theorem S225Cor_phi237_kappa :
    ¬ Derives (MLr ℕ ∪ {s205kappa 0}) Modal.S237.phi := fun hd =>
  Modal.S237.phi_notMem_Lp (p := 1 / 2) (by norm_num) (by norm_num)
    (by rw [← s203_LA_eq_Lp]; exact s225_kappa_sub_L (by norm_num) (by norm_num) hd)

end Modal.S225Cor
