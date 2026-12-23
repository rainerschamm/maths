import Maths.Random.S225Ext
import Maths.Random.S225Cert
import Maths.Statements.S206
import Maths.Statements.S237.Main
import Maths.Statements.Types

/-!
# S225 (monograph Theorem 12.10, `st:225`): at depth 3 with one variable, `L = ML^r ⊕ κ`

Types with one variable: `T3`, `tp3`, `hat3` (`τ̂`), `sat_hat3` of `Maths/Random/S236Types.lean`;
the criterion `s219Crit τ` (realised by a frame with a central point, S219(b)); simple frames
`S225Simple` (statement 175 = monograph Theorem 10.12: no sink, no proper congruence). Logics
over the variables `ℕ`:
`L = s097LA p` (= S237's `Lp p`, `s203_LA_eq_Lp`), `Λ = s203Lam p ℕ`, `κ = s205kappa 0`, and
`ML^r ⊕ κ` is `Derives (MLr ℕ ∪ {κ})`. A one-variable formula is one with `ty_OneVar φ`.

**Statement (book).**
* (b) If a 3-type `τ` is realised at a non-central point of a simple frame with `j ≥ 5`
  non-central points, it is realised at a non-central point of a simple frame with `N` non-central
  points for every `N ≥ j`; consequently `¬τ̂ ∉ L`.
* (c) Of the realised normal forms, all except the two kernel types and the two complete types are
  realised at a non-central point of a simple frame with at least 6 non-central points
  (computation). The kernel types are realised by no simple frame with two or more non-central
  points; the complete types are realised by complete frames.
* (d) For every `p` and every `φ` of depth `≤ 3` in one variable, `φ ∈ L ↔ φ ∈ ML^r ⊕ κ`;
  equivalently `¬τ̂ ∈ L` iff `τ` is realised by no frame with a central point or is a kernel type.

**Formal statements** (`0 < p < 1` wherever `p` occurs).
* (b) `S225b_sizes` (`Maths/Random/S225Ext.lean`): frames on `Fin k`, `k ≥ 6` points, every
  `N ≥ k`. `S225b`: `¬τ̂ ∉ L_p` for `τ = tp₃(r)`, `L_p` with **all** absent finite frames (S237's
  `Lp`, larger than the book's `L`); `S225b_L`: the same for the book's `L = s097LA p`.
* (c) `S225c`: every `τ` with `s219Crit τ` that is not exceptional (`s225Exc τ = false`: not one
  of the four types `s225Kernel` (the two kernel types of the book and their exchanges) and not
  one of the two complete types `s225Complete`) is realised at a non-central point of a simple
  frame on `Fin k`, `k ≥ 7` (6 non-central points, as in the book), with a central point. This
  covers **all** realised types, not only
  normal forms: the certificate covers the realised types of colour `0` (65,761 entries of
  `s225E0`, one type repeated), and the others are exchanges. **Uses the certificate
  `s225_allOK`, proved by `native_decide`.** `S225c_kernel`: a finite frame with a central point
  realising one of the four kernel types (at any point) and simple has at most 2 points (one
  non-central point). `S225c_complete`: the complete types are realised on the complete frame
  `s017codeFrame 1 1` (two points), which is present (`S225c_complete_present`, by S10).
* (d) `S225d_type`: `¬τ̂ ∈ L ↔ (¬ s219Crit τ ∨ τ ∈ s225Kernel)`, and `¬τ̂ ∈ L ↔ ¬τ̂ ∈ ML^r ⊕ κ`.
  **`S225d`**: for `φ` with `ty_OneVar φ` and depth `≤ 3`, `φ ∈ L ↔ φ ∈ ML^r ⊕ κ`. Both use
  the certificate (through (c)), hence `native_decide`.

**Not verified.** The counts (65,761 normal forms, 65,760 orbits, 131,520 realised types) and
part (e) are not formalised. Part (a) is not formalised.

**Proof and differences from the book.** (b) as in the book (the extension `𝒢^{O,1}`, the count
of twins, Theorem 175(b), proved here as `s225_ext_simple`); the consequence as in S216(c)/S237:
a derivation uses finitely many `χ_ℱ`, and a large simple frame maps onto none of them. (c): the
book's computation is replaced by a certificate: for each realised type of colour 0, a frame of
the family `T_k` of Theorem 175(d) coded by numbers (found by the search of
`thesis/scripts/thm225_check.py`, colours exchanged where needed), checked by an executable
checker proved correct (chain of one-point extensions from `K₂` that are not twins and have
`O ≠ ∅`, hence simple by Theorem 175(b); the 3-type at `r` computed by `s206ctp`). The kernel
types: their `Π` is `{g₀, d₁}` or `{g₁, d₀}` for every admissible `σ_x` (checked by `decide`),
so the division by colour is a congruence, which a simple frame with three or more points does
not have. (d) as in the book, with the reduction to types proved semantically (the truth of a
formula of depth `≤ 3` in one variable depends only on the 3-type), and `κ ∈ L` from S206. The
exchanged kernel types are listed with the kernel types (the book's two are normal forms).

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound` for (b) and the lemmas not
depending on the certificate; in addition the axiom `s225_allOK._native.native_decide.ax_1_1`
recorded by `native_decide` (this toolchain's form of `Lean.ofReduceBool`) for `S225c`,
`S225d_type`, `S225d`.
-/

namespace Modal.S225

open Modal Modal.S236 Modal.S206 Modal.S219 Modal.Random Modal.Types Finset Formula

/-! ## The truth of a formula of depth `≤ 3` depends only on the 3-type -/

/-- For `φ` in the one variable `var 0` of depth `≤ 3`, points with the same 3-type agree on
`φ`. -/
lemma s225_sat_of_tp3 {φ : Formula ℕ} (h1 : ty_OneVar φ) (hd : φ.depth ≤ 3) {W W' : Type*}
    {R : W → W → Prop} {V : ℕ → Set W} {R' : W' → W' → Prop} {V' : ℕ → Set W'} {u : W} {u' : W'}
    (h : tp3 R V u = tp3 R' V' u') : Sat R V φ u ↔ Sat R' V' φ u' := by
  rw [← ty_toNat_toFin1 h1, ty_sat_toNat, ty_sat_toNat]
  refine s218_sat_of_tp (d := 3) _ (by rw [ty_depth_toFin1]; exact hd) ?_
  rw [ty_tp3_E3, ty_tp3_E3, h]

/-- A formula valid on every frame is in `ML^r`. -/
lemma s225_mem_MLr {φ : Formula ℕ} (h : ∀ (W : Type) (R : W → W → Prop), ValidOn R φ) :
    φ ∈ MLr ℕ := fun W R _ _ => h W R

/-- **The reduction to types**: over any `Γ ⊇ ML^r`, a one-variable formula of depth `≤ 3` is
derivable iff `¬τ̂` is, for every 3-type `τ` at which it fails. -/
lemma s225_reduce {Γ : Set (Formula ℕ)} (hΓ : MLr ℕ ⊆ Γ) {φ : Formula ℕ} (h1 : ty_OneVar φ)
    (hd : φ.depth ≤ 3) :
    Derives Γ φ ↔ ∀ τ, ty_Refutes τ φ → Derives Γ (neg (hat3 τ)) := by
  classical
  constructor
  · rintro hφ τ ⟨W', R', V', u, hu, hnu⟩
    have hM : imp φ (neg (hat3 τ)) ∈ MLr ℕ := s225_mem_MLr fun W R V w hw ht => by
      rw [sat_hat3] at ht
      exact hnu ((s225_sat_of_tp3 h1 hd (ht.trans hu.symm)).1 hw)
    exact Derives.mp (Derives.ax (hΓ hM)) hφ
  · intro h
    set H := ((univ : Finset T3).filter fun τ => ty_Refutes τ φ).toList.map
      fun τ => neg (hat3 τ)
    have hM : imp (bigAnd H) φ ∈ MLr ℕ := s225_mem_MLr fun W R V w hw => by
      by_contra hn
      have hmem : neg (hat3 (tp3 R V w)) ∈ H := by
        simp only [H, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨_, ⟨W, R, V, w, rfl, hn⟩, rfl⟩
      exact ((sat_bigAnd H w).1 hw _ hmem) ((sat_hat3 _ w).2 rfl)
    refine Derives.of_bool (imp (bigAnd H) φ :: H) ?_ fun e he hall => ?_
    · intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact Derives.ax (hΓ hM)
      · simp only [H, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at hψ
        obtain ⟨τ, hτ, rfl⟩ := hψ
        exact h τ hτ
    · have himp := hall _ List.mem_cons_self
      rw [he.imp, he.e_bigAnd] at himp
      exact himp fun ψ hψ => hall ψ (List.mem_cons_of_mem _ hψ)

/-! ## (b) The consequence: `¬τ̂ ∉ L` -/

/-- A simple frame with `N` points validates `χ_ℱ` for every absent frame `ℱ` with fewer points. -/
lemma s225_valid_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} {G : Fin N → Fin N → Prop}
    {x : Fin N} (hx : IsCentral G x) (hs : S225Simple G x) {m : ℕ} (RF : Fin m → Fin m → Prop)
    (hm : m < N) (habs : Absent p RF) : ValidOn G (chiNat RF) := by
  rw [validOn_chiNat_iff]
  by_contra hnv
  have : Nonempty (Fin N) := ⟨x⟩
  rcases s225_simple_mapsOnto hx hs ((lemma_2_2 G hx.twoStepComplete RF).1 hnv) with h | h
  · simp only [Fintype.card_fin] at h; omega
  · exact Modal.S217.one_point_loop_not_absent hp0 hp1.le RF h.1 h.2 habs

/-- **S225(b), consequence**: a 3-type realised at a non-central point of a simple frame with
`k ≥ 6` points (`j ≥ 5` non-central points) has `¬τ̂ ∉ L_p` (`L_p` with all absent finite frames,
which contains the book's `L`). -/
theorem S225b {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 6 ≤ k) {G : Fin k → Fin k → Prop}
    {x r : Fin k} {V : ℕ → Set (Fin k)} (hx : IsCentral G x) (hs : S225Simple G x)
    (hr : r ≠ x) : neg (hat3 (tp3 G V r)) ∉ Modal.S237.Lp p := by
  classical
  intro hd
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := Derives.compact hd
  let size : Formula ℕ → ℕ := fun ψ =>
    if h : ∃ (m : ℕ) (RF : Fin m → Fin m → Prop), Absent p RF ∧ ψ = chiNat RF
    then h.choose else 0
  set M := Γ₀.sup size
  obtain ⟨G', V', x', r', hx', hs', -, ht⟩ := S225b_sizes hk hx hs hr (max k (M + 1))
    (le_max_left _ _)
  refine absurd ((sat_hat3 _ r').2 ht) (Derives.sound ?_ hd₀ V' r')
  intro ψ hψ
  rcases hΓ₀ hψ with hψ' | ⟨m, RF, habs, rfl⟩
  · exact validOn_MLr hx' hψ'
  · have hex : ∃ (m' : ℕ) (RF' : Fin m' → Fin m' → Prop),
        Absent p RF' ∧ chiNat RF = chiNat RF' := ⟨m, RF, habs, rfl⟩
    obtain ⟨RF', habs', heq⟩ := hex.choose_spec
    have hsz : size (chiNat RF) = hex.choose := by simp only [size, hex, ↓reduceDIte]
    have hle : hex.choose ≤ M := hsz ▸ Finset.le_sup (f := size) hψ
    rw [heq]
    exact s225_valid_chi hp0 hp1 hx' hs' RF' (by omega) habs'

/-- **S225(b), consequence**, for the book's `L = s097LA p` (absent frames with a central
point). -/
theorem S225b_L {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 6 ≤ k)
    {G : Fin k → Fin k → Prop} {x r : Fin k} {V : ℕ → Set (Fin k)} (hx : IsCentral G x)
    (hs : S225Simple G x) (hr : r ≠ x) : neg (hat3 (tp3 G V r)) ∉ s097LA p := by
  rw [s203_LA_eq_Lp]
  exact S225b hp0 hp1 hk hx hs hr

/-! ## (c) -/

lemma s225_exc_exchange (τ : T3) : s225Exc (s206ex3 τ) = s225Exc τ := by
  have hK : s206ex3 τ ∈ s225Kernel ↔ τ ∈ s225Kernel := by
    constructor
    · intro h
      have := (by decide : ∀ σ ∈ s225Kernel, s206ex3 σ ∈ s225Kernel) _ h
      rwa [s206_ex3_ex3] at this
    · exact fun h => (by decide : ∀ σ ∈ s225Kernel, s206ex3 σ ∈ s225Kernel) _ h
  have hC : s206ex3 τ ∈ s225Complete ↔ τ ∈ s225Complete := by
    constructor
    · intro h
      have := (by decide : ∀ σ ∈ s225Complete, s206ex3 σ ∈ s225Complete) _ h
      rwa [s206_ex3_ex3] at this
    · exact fun h => (by decide : ∀ σ ∈ s225Complete, s206ex3 σ ∈ s225Complete) _ h
  simp only [s225Exc, hK, hC]

/-- **S225(c)** (certificate, `native_decide`): every realised 3-type with one variable other than
the kernel types (and their exchanges) and the complete types is realised at a non-central point
of a simple frame with at least 7 points (6 non-central). -/
theorem S225c {τ : T3} (h : s219Crit τ) (he : s225Exc τ = false) :
    ∃ (k : ℕ) (G : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) (x r : Fin k),
      IsCentral G x ∧ S225Simple G x ∧ r ≠ x ∧ 7 ≤ k ∧ tp3 G V r = τ := by
  -- colour 0 directly from the certificate
  have h0 : ∀ σ : T3, s219Crit σ → σ.1 = false → s225Exc σ = false →
      ∃ (k : ℕ) (G : Fin k → Fin k → Prop) (V : ℕ → Set (Fin k)) (x r : Fin k),
        IsCentral G x ∧ S225Simple G x ∧ r ≠ x ∧ 7 ≤ k ∧ tp3 G V r = σ := by
    intro σ hσ hσ0 hσe
    obtain ⟨l, hl⟩ := s225_cert σ (s225_mem_E0 hσ hσ0)
    rcases s225_check_spec hl with h' | h'
    · rw [hσe] at h'; exact absurd h' (by decide)
    · exact h'
  cases hc : τ.1
  · exact h0 τ h hc he
  · obtain ⟨k, G, V, x, r, hx, hs, hr, hk, ht⟩ := h0 (s206ex3 τ) ((S219c_exchange τ).1 h)
      (by simp [s206ex3, hc]) (by rw [s225_exc_exchange, he])
    refine ⟨k, G, s206exV V, x, r, hx, hs, hr, hk, ?_⟩
    rw [s206_tp3_exV, ht, s206_ex3_ex3]

set_option maxRecDepth 100000 in
/-- For the kernel types every admissible `σ_x` has `Π = {g₀, d₁}` or `{g₁, d₀}` (`decide`). -/
lemma s225_kernel_Pi : ∀ τ ∈ s225Kernel, ∀ σx ∈ τ.2,
    (s206PiCond σx.1 σx.2 ∧ (∀ σ ∈ τ.2, t1of σx ∈ σ.2 ∧ σ.2 ⊆ σx.2 ∧ t1of σ ∈ σx.2) ∧
      t1of τ ∈ σx.2) → σx.2 = {S206.g0, S206.d1} ∨ σx.2 = {S206.g1, S206.d0} := by
  decide +kernel

/-- On a frame with a central point realising a kernel type, the profile is `{g₀, d₁}` or
`{g₁, d₀}`. -/
lemma s225_kernel_profile {W : Type*} {R : W → W → Prop} {V : ℕ → Set W} {x r : W}
    (hx : IsCentral R x) (hτ : tp3 R V r ∈ s225Kernel) :
    s206profile R V = {S206.g0, S206.d1} ∨ s206profile R V = {S206.g1, S206.d0} := by
  obtain ⟨h1, h2, h3⟩ := S219b_nec (V := V) hx r
  rw [← h3]
  exact s225_kernel_Pi _ hτ _ h1 h2

/-- **S225(c), the kernel types**: a finite simple frame with a central point on which a kernel
type (or the exchange of one) is realised at some point has at most two points, that is, at most
one non-central point. -/
theorem S225c_kernel {W : Type*} [Fintype W] {R : W → W → Prop} {V : ℕ → Set W} {x r : W}
    (hx : IsCentral R x) (hs : S225Simple R x) (hτ : tp3 R V r ∈ s225Kernel) :
    Fintype.card W ≤ 2 := by
  classical
  have hP := s225_kernel_profile hx hτ
  -- in the profile the colour determines the 1-type, and both colours occur
  have hdet : ∀ ρ ∈ s206profile R V, ∀ ρ' ∈ s206profile R V, ρ.1 = ρ'.1 → ρ = ρ' := by
    rcases hP with h | h <;> rw [h] <;> decide
  have hboth : ∀ c : Bool, ∃ ρ ∈ s206profile R V, ρ.1 = c := by
    rcases hP with h | h <;> rw [h] <;> decide
  let s : Setoid W := Setoid.ker (col V)
  have hcong : IsCongruence R s := by
    intro u u' v huu' huv
    have heq : tp1 R V u = tp1 R V u' :=
      hdet _ (s206_tp1_mem_profile u) _ (s206_tp1_mem_profile u') huu'
    have : col V v ∈ (tp1 R V u').2 := by rw [← heq, mem_tp1]; exact ⟨v, huv, rfl⟩
    obtain ⟨v', h1, h2⟩ := (mem_tp1 u' _).1 this
    exact ⟨v', h1, h2.symm⟩
  rcases hs.2 s hcong with hall | hdisc
  · exfalso
    obtain ⟨ρ0, hρ0, hc0⟩ := hboth false
    obtain ⟨ρ1, hρ1, hc1⟩ := hboth true
    obtain ⟨u0, rfl⟩ := (s206_mem_profile _).1 hρ0
    obtain ⟨u1, rfl⟩ := (s206_mem_profile _).1 hρ1
    have : col V u0 = col V u1 := hall u0 u1
    rw [← tp1_fst, ← tp1_fst (R := R), hc0, hc1] at this
    exact Bool.false_ne_true this
  · have hinj : Function.Injective (col V) := fun u v h => hdisc u v h
    simpa using Fintype.card_le_of_injective _ hinj

/-- The colours on the complete frame with two points: the central point `0`, the other `1`. -/
def s225cc : Option (Fin 1) → Bool := fun o => o.isSome

/-- **S225(c), the complete types**: both are realised on the complete frame `s017codeFrame 1 1`
(the central point and one non-central point, all arrows and loops). -/
theorem S225c_complete : ∀ τ ∈ s225Complete, ∃ u,
    tp3 (s017codeFrame 1 1) (s206vOf s225cc) u = τ := by
  rw [s206_tp3_eq (R := s017codeFrame 1 1) (Rb := s017codeB 1 1) fun _ _ => Iff.rfl]
  decide +kernel

/-- The complete frame with two points is complete, and present for `0 < p < 1` (S10). -/
theorem S225c_complete_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ a b, s017codeFrame 1 1 a b) ∧ Present p (s017codeFrame 1 1) :=
  ⟨by decide, Modal.S008.S010 hp0 hp1 s206_anc1⟩

/-! ## (d) -/

/-- `ML^r ⊕ κ ⊆ L`. -/
lemma s225_kappa_sub_L {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ}
    (h : Derives (MLr ℕ ∪ {s205kappa 0}) φ) : φ ∈ s097LA p :=
  s203_derives_trans (fun ψ hψ => by
    rcases hψ with hψ | rfl
    · exact Derives.ax (Or.inl hψ)
    · exact s206_kappa_mem_L hp0 hp1) h

/-- An unrealised type: `¬τ̂ ∈ ML^r`. -/
lemma s225_unreal_MLr {τ : T3} (h : ¬ s219Crit τ) : neg (hat3 τ) ∈ MLr ℕ := by
  refine s097_ffp.2 fun k RF ⟨x, hx⟩ V w hw => h ?_
  rw [← S219b]
  exact ⟨k, RF, V, w, ⟨x, hx⟩, (sat_hat3 τ w).1 hw⟩

/-- A kernel type: `¬τ̂ ∈ ML^r ⊕ κ`. -/
lemma s225_kernel_kappa {τ : T3} (hτ : τ ∈ s225Kernel) :
    Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 τ)) := by
  have hM : imp (conj (s205kappa 0) s206kappa') (neg (hat3 τ)) ∈ MLr ℕ := by
    refine s097_ffp.2 fun k RF ⟨x, hx⟩ V w => ?_
    rintro ⟨hk, hk'⟩ hw
    have h2 := hx.twoStepComplete
    rw [sat_hat3] at hw
    rcases s225_kernel_profile (V := V) hx (hw ▸ hτ) with h | h
    · exact s206_kappa_false h2 ((S206a_kernel h2).1 h) w hk
    · have h' : s206profile RF (s206exV V) = {S206.g0, S206.d1} := by
        rw [s206_profile_exV, h]; decide
      exact s206_kappa_false h2 ((S206a_kernel h2).1 h') w ((s206_sat_kappa' w).1 hk')
  have hk : Derives (MLr ℕ ∪ {s205kappa 0}) (s205kappa 0) := Derives.ax (Or.inr rfl)
  refine Derives.of_bool [imp (conj (s205kappa 0) s206kappa') (neg (hat3 τ)), s205kappa 0,
    s206kappa'] ?_ fun e he hall => ?_
  · intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · exact Derives.ax (Or.inl hM)
    · exact hk
    · exact Derives.subst s206negσ hk
  · have h1 := hall (imp (conj (s205kappa 0) s206kappa') (neg (hat3 τ))) (by simp)
    have h2 := hall (s205kappa 0) (by simp)
    have h3 := hall s206kappa' (by simp)
    exact (he.imp _ _).1 h1 ((he.conj _ _).2 ⟨h2, h3⟩)

/-- A complete type: `¬τ̂ ∉ L` (it is refuted on a present frame). -/
lemma s225_complete_notMem {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {τ : T3}
    (hτ : τ ∈ s225Complete) : neg (hat3 τ) ∉ s097LA p := by
  intro hL
  obtain ⟨u, hu⟩ := S225c_complete τ hτ
  refine s206_notMem_Lam hp0 hp1 (s017codeFrame_central 1 1)
    (S225c_complete_present hp0 hp1).2 (φ := neg (hat3 τ)) (fun hv => ?_)
    ((S203b_sub hp0 hp1.le).2 ((S203b_sub hp0 hp1.le).1 hL))
  exact hv (s206vOf s225cc) u ((sat_hat3 τ u).2 hu)

/-- **S225(d), the type form** (certificate, `native_decide`): `¬τ̂ ∈ L` iff `τ` is realised by
no frame with a central point or is a kernel type (or the exchange of one), iff
`¬τ̂ ∈ ML^r ⊕ κ`. -/
theorem S225d_type {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : T3) :
    (neg (hat3 τ) ∈ s097LA p ↔ ¬ s219Crit τ ∨ τ ∈ s225Kernel) ∧
      (neg (hat3 τ) ∈ s097LA p ↔ Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 τ))) := by
  have hback : ¬ s219Crit τ ∨ τ ∈ s225Kernel → Derives (MLr ℕ ∪ {s205kappa 0}) (neg (hat3 τ)) := by
    rintro (h | h)
    · exact Derives.ax (Or.inl (s225_unreal_MLr h))
    · exact s225_kernel_kappa h
  have hfwd : neg (hat3 τ) ∈ s097LA p → ¬ s219Crit τ ∨ τ ∈ s225Kernel := by
    intro hL
    by_contra hn
    push Not at hn
    obtain ⟨hc, hk⟩ := hn
    by_cases hC : τ ∈ s225Complete
    · exact s225_complete_notMem hp0 hp1 hC hL
    · have he : s225Exc τ = false := by simp [s225Exc, hk, hC]
      obtain ⟨k, G, V, x, r, hx, hs, hr, hk6, rfl⟩ := S225c hc he
      exact S225b_L hp0 hp1 (by omega) hx hs hr hL
  exact ⟨⟨hfwd, fun h => s225_kappa_sub_L hp0 hp1 (hback h)⟩,
    ⟨fun h => hback (hfwd h), s225_kappa_sub_L hp0 hp1⟩⟩

/-- **S225(d)** (certificate, `native_decide`): for every `0 < p < 1` and every formula `φ` of
depth at most 3 in the one variable `var 0`, `φ ∈ L ↔ φ ∈ ML^r ⊕ κ`. -/
theorem S225d {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : Formula ℕ} (h1 : ty_OneVar φ)
    (hd : φ.depth ≤ 3) : φ ∈ s097LA p ↔ Derives (MLr ℕ ∪ {s205kappa 0}) φ := by
  have hL : φ ∈ s097LA p ↔ ∀ τ, ty_Refutes τ φ → neg (hat3 τ) ∈ s097LA p :=
    s225_reduce (Γ := MLr ℕ ∪ {ψ | ∃ F ∈ s097A p, ψ = chiNat F.2})
      Set.subset_union_left h1 hd
  rw [hL, s225_reduce Set.subset_union_left h1 hd]
  exact forall_congr' fun τ => imp_congr_right fun _ => (S225d_type hp0 hp1 τ).2

end Modal.S225
