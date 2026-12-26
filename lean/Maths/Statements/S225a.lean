import Maths.Statements.S097

/-!
# S225(a) (monograph Theorem 12.10(a), `st:225`): membership in `L` by definable images

`L = s097LA p = ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔄}`, with `𝔄 = s097A p` the absent finite frames with a central
point (on `Fin k`), `χ_ℱ` renamed into the variables `ℕ` (`chiNat`).

**Statement (book).** A formula `φ` is in `L` iff there are finitely many frames
`ℱ₁, …, ℱ_m ∈ 𝔄` and, for each `i`, formulae `ψ_{i,s}` (`s` a point of `ℱ_i`) in the variables of
`φ`, such that on every frame of `𝒞`, under every valuation that refutes `φ` somewhere, for some
`i` the sets defined by the `ψ_{i,s}` form an `ℱ_i`-partition.

An `ℱ`-partition (monograph §2.1) is a partition of the points into non-empty clusters `P_s`, one
for each point `s` of `ℱ`, such that if `s → t` in `ℱ` every point of `P_s` sees a point of `P_t`,
and if `s ↛ t` no point of `P_s` sees a point of `P_t` (`s225aPart`).

**Formal statement.** `S225a`: for every `p` and every `φ : Formula ℕ`,
`φ ∈ s097LA p` iff there are `m`, frames `F : Fin m → Σ k, (Fin k → Fin k → Prop)` with
`F i ∈ s097A p`, and formulae `ψ i s` (`s : Fin (F i).1`) all of whose variables occur in `φ`
(`s225aOcc`), such that for every frame `G` on `Fin k` with a central point and every valuation
`V : ℕ → Set (Fin k)` with a point refuting `φ`, some `i` has the `F i`-partition
`s ↦ {w | w ⊨ ψ i s}`. The frames of `𝒞` are taken on `Fin k` (as in `s097_ffp`). No hypothesis on
`p` is needed (`𝔄` enters only as a set of frames).

**Proof and differences from the book.** The book uses the deduction theorem for normal extensions
(Chagrov–Zakharyaschev, §3.6) with `□^{≤n}`. Here the direction `⇒` is a direct induction on
derivations (`s225a_global`): from a derivation of `φ` from `ML^r ∪ X` one reads off finitely many
substitution instances `γ_j` of members of `X` such that on every frame validating `ML^r`, under
every valuation, `φ` holds everywhere if all `γ_j` hold everywhere (the substitution rule is
handled by changing the valuation). Variables outside `φ` are then replaced by `⊥`, as in the
book. On a 2-step complete frame, an instance of `χ_ℱ` fails somewhere iff the sets defined by the
substituted formulae form an `ℱ`-partition (`s225a_part_iff`, from `sat_delta` as in Lemma 2.2).
The direction `⇐` is the book's: `ML^r ⊢ ⋀ᵢ □□γ_i → φ` by the finite frame property of `ML^r`
(`s097_ffp`), and the `γ_i` are substitution instances of axioms of `L`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S225A

open Modal Formula

/-! ## Partitions and the characteristic formula -/

/-- `P` is an `ℱ`-partition of `(W, R)`: non-empty clusters, every point in exactly one, and the
arrows between clusters as in `ℱ`. -/
def s225aPart {W S : Type*} (R : W → W → Prop) (RF : S → S → Prop) (P : S → Set W) : Prop :=
  (∀ s, (P s).Nonempty) ∧ (∀ w, ∃! s, w ∈ P s) ∧
    (∀ s t, RF s t → ∀ u ∈ P s, ∃ v ∈ P t, R u v) ∧
    (∀ s t, ¬ RF s t → ∀ u ∈ P s, ∀ v ∈ P t, ¬ R u v)

/-- On a 2-step complete frame, `δ_ℱ` holds everywhere iff the valuation is an `ℱ`-partition. -/
lemma s225a_delta_iff {W S : Type*} [Fintype S] {R : W → W → Prop} [Nonempty W]
    (h2 : TwoStepComplete R) (RF : S → S → Prop) (V : S → Set W) :
    (∀ u, Sat R V (delta RF) u) ↔ s225aPart R RF V := by
  simp only [sat_delta]
  constructor
  · intro h
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨fun s => ?_, fun u => ?_, fun s t hst u hu => ?_, fun s t hst u hu v hv huv => ?_⟩
    · obtain ⟨-, -, v, -, hv⟩ := (h w).1 s
      exact ⟨v, hv⟩
    · obtain ⟨s, hs⟩ := (h u).2.1
      refine ⟨s, hs, fun t ht => ?_⟩
      by_contra hne
      exact (h u).2.2.1 t s hne ht hs
    · obtain ⟨v, huv, hv⟩ := (h u).2.2.2.1 s t hst hu
      exact ⟨v, hv, huv⟩
    · exact (h u).2.2.2.2 s t hst hu v huv hv
  · rintro ⟨hne, huniq, hback, hforth⟩ u
    refine ⟨fun s => ?_, (huniq u).exists, fun s t hst hs ht => ?_, fun s t hst hs => ?_,
      fun s t hst hs v huv hv => hforth s t hst u hs v hv huv⟩
    · obtain ⟨v, hv⟩ := hne s
      obtain ⟨m, hum, hmv⟩ := h2 u v
      exact ⟨m, hum, v, hmv, hv⟩
    · exact hst ((huniq u).unique hs ht)
    · obtain ⟨v, hv, huv⟩ := hback s t hst u hs
      exact ⟨v, huv, hv⟩

/-- **An instance of `χ_ℱ` fails at a point iff the substituted formulae define an
`ℱ`-partition** (2-step complete frames). -/
lemma s225a_part_iff {W : Type*} [Nonempty W] {R : W → W → Prop} (h2 : TwoStepComplete R)
    {k : ℕ} (RF : Fin k → Fin k → Prop) (σ : ℕ → Formula ℕ) (V : ℕ → Set W) (w : W) :
    ¬ Sat R V ((chiNat RF).subst σ) w ↔
      s225aPart R RF (fun s => {u | Sat R V (σ s.val) u}) := by
  rw [← s225a_delta_iff h2, ← not_sat_chi_iff h2 RF w, chiNat, sat_subst, sat_subst]
  rfl

/-! ## Variables -/

/-- The variable `a` occurs in a formula. -/
def s225aOcc (a : ℕ) : Formula ℕ → Prop
  | .var b => a = b
  | .falsum => False
  | .neg φ => s225aOcc a φ
  | .conj φ ψ => s225aOcc a φ ∨ s225aOcc a ψ
  | .disj φ ψ => s225aOcc a φ ∨ s225aOcc a ψ
  | .imp φ ψ => s225aOcc a φ ∨ s225aOcc a ψ
  | .box φ => s225aOcc a φ
  | .dia φ => s225aOcc a φ

/-- Truth depends only on the variables that occur. -/
lemma s225a_sat_congr {W : Type*} {R : W → W → Prop} {V V' : ℕ → Set W} (φ : Formula ℕ)
    (h : ∀ a, s225aOcc a φ → V a = V' a) (w : W) : Sat R V φ w ↔ Sat R V' φ w := by
  induction φ generalizing w with
  | var b => simp only [sat_var, h b rfl]
  | falsum => exact Iff.rfl
  | neg φ ih => simp only [sat_neg, ih h]
  | conj φ ψ ih1 ih2 =>
      simp only [sat_conj, ih1 fun a ha => h a (Or.inl ha), ih2 fun a ha => h a (Or.inr ha)]
  | disj φ ψ ih1 ih2 =>
      simp only [sat_disj, ih1 fun a ha => h a (Or.inl ha), ih2 fun a ha => h a (Or.inr ha)]
  | imp φ ψ ih1 ih2 =>
      simp only [sat_imp, ih1 fun a ha => h a (Or.inl ha), ih2 fun a ha => h a (Or.inr ha)]
  | box φ ih => simp only [sat_box, ih h]
  | dia φ ih => simp only [sat_dia, ih h]

/-- The variables of a substituted formula. -/
lemma s225a_occ_subst {a : ℕ} (σ : ℕ → Formula ℕ) (φ : Formula ℕ)
    (h : s225aOcc a (φ.subst σ)) : ∃ b, s225aOcc b φ ∧ s225aOcc a (σ b) := by
  induction φ with
  | var b => exact ⟨b, rfl, h⟩
  | falsum => exact h.elim
  | neg φ ih => exact ih h
  | conj φ ψ ih1 ih2 =>
      rcases h with h | h
      · obtain ⟨b, hb, h'⟩ := ih1 h; exact ⟨b, Or.inl hb, h'⟩
      · obtain ⟨b, hb, h'⟩ := ih2 h; exact ⟨b, Or.inr hb, h'⟩
  | disj φ ψ ih1 ih2 =>
      rcases h with h | h
      · obtain ⟨b, hb, h'⟩ := ih1 h; exact ⟨b, Or.inl hb, h'⟩
      · obtain ⟨b, hb, h'⟩ := ih2 h; exact ⟨b, Or.inr hb, h'⟩
  | imp φ ψ ih1 ih2 =>
      rcases h with h | h
      · obtain ⟨b, hb, h'⟩ := ih1 h; exact ⟨b, Or.inl hb, h'⟩
      · obtain ⟨b, hb, h'⟩ := ih2 h; exact ⟨b, Or.inr hb, h'⟩
  | box φ ih => exact ih h
  | dia φ ih => exact ih h

/-! ## Derivations give global consequences from finitely many instances -/

/-- **Global consequence from finitely many instances.** If `φ` is derivable from `ML^r ∪ X`,
there are finitely many pairs `(γ, σ)` with `γ ∈ X` such that on every frame validating `ML^r`,
under every valuation under which every `γ.subst σ` holds everywhere, `φ` holds everywhere. -/
theorem s225a_global {X : Set (Formula ℕ)} {φ : Formula ℕ} (h : Derives (MLr ℕ ∪ X) φ) :
    ∃ l : List (Formula ℕ × (ℕ → Formula ℕ)), (∀ q ∈ l, q.1 ∈ X) ∧
      ∀ {W : Type} (R : W → W → Prop), (∀ ψ ∈ MLr ℕ, ValidOn R ψ) → ∀ V : ℕ → Set W,
        (∀ q ∈ l, ∀ w, Sat R V (q.1.subst q.2) w) → ∀ w, Sat R V φ w := by
  have hsound : ∀ {ψ : Formula ℕ}, Derives (∅ : Set (Formula ℕ)) ψ →
      ∃ l : List (Formula ℕ × (ℕ → Formula ℕ)), (∀ q ∈ l, q.1 ∈ X) ∧
        ∀ {W : Type} (R : W → W → Prop), (∀ ψ ∈ MLr ℕ, ValidOn R ψ) → ∀ V : ℕ → Set W,
          (∀ q ∈ l, ∀ w, Sat R V (q.1.subst q.2) w) → ∀ w, Sat R V ψ w :=
    fun hd => ⟨[], by simp, fun R _ V _ w =>
      Derives.sound (R := R) (fun _ h => absurd h (Set.notMem_empty _)) hd V w⟩
  induction h with
  | ax hφ =>
      rcases hφ with hφ | hφ
      · exact ⟨[], by simp, fun R hR V _ w => hR _ hφ V w⟩
      · refine ⟨[(_, var)], by simpa using hφ, fun R _ V hl w => ?_⟩
        have := hl _ List.mem_cons_self w
        rwa [sat_subst] at this
  | taut hφ => exact hsound (Derives.taut hφ)
  | K φ ψ => exact hsound (Derives.K φ ψ)
  | diaBox φ => exact hsound (Derives.diaBox φ)
  | boxDia φ => exact hsound (Derives.boxDia φ)
  | mp _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, h1⟩ := ih1
      obtain ⟨l2, hl2, h2⟩ := ih2
      refine ⟨l1 ++ l2, fun q hq => ?_, fun R hR V hl w => ?_⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact hl1 q hq
        · exact hl2 q hq
      · exact h1 R hR V (fun q hq => hl q (List.mem_append_left _ hq)) w
          (h2 R hR V (fun q hq => hl q (List.mem_append_right _ hq)) w)
  | nec _ ih =>
      obtain ⟨l, hl, h⟩ := ih
      exact ⟨l, hl, fun R hR V hV w v _ => h R hR V hV v⟩
  | subst σ _ ih =>
      obtain ⟨l, hl, h⟩ := ih
      refine ⟨l.map fun q => (q.1, fun a => (q.2 a).subst σ), fun q hq => ?_,
        fun R hR V hV w => ?_⟩
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hl q' hq'
      · rw [sat_subst]
        refine h R hR _ (fun q hq u => ?_) w
        have := hV _ (List.mem_map_of_mem hq) u
        rw [sat_subst] at this ⊢
        simpa only [sat_subst] using this

/-! ## Theorem 225(a) -/

/-- The substitution of `⊥` for the variables that do not occur in `φ`. -/
noncomputable def s225aBot (φ : Formula ℕ) : ℕ → Formula ℕ := by
  classical
  exact fun a => if s225aOcc a φ then var a else falsum

lemma s225a_occ_bot {φ χ : Formula ℕ} {a : ℕ} (h : s225aOcc a (χ.subst (s225aBot φ))) :
    s225aOcc a φ := by
  classical
  obtain ⟨b, -, hb⟩ := s225a_occ_subst _ χ h
  unfold s225aBot at hb
  split_ifs at hb with hφ
  · exact (show a = b from hb) ▸ hφ
  · exact hb.elim

/-- **Theorem 225(a)**: `φ ∈ L` iff finitely many absent frames with a central point and
formulae in the variables of `φ` give, under every refutation of `φ` on a frame with a central
point, a definable partition onto one of them. -/
theorem S225a (p : ℝ) (φ : Formula ℕ) :
    φ ∈ s097LA p ↔
      ∃ (m : ℕ) (F : Fin m → Σ k : ℕ, (Fin k → Fin k → Prop))
        (ψ : (i : Fin m) → Fin (F i).1 → Formula ℕ),
        (∀ i, F i ∈ s097A p) ∧ (∀ i s a, s225aOcc a (ψ i s) → s225aOcc a φ) ∧
        ∀ (k : ℕ) (G : Fin k → Fin k → Prop), (∃ x, IsCentral G x) →
          ∀ V : ℕ → Set (Fin k), (∃ w, ¬ Sat G V φ w) →
            ∃ i, s225aPart G (F i).2 (fun s => {w | Sat G V (ψ i s) w}) := by
  classical
  constructor
  · intro hL
    obtain ⟨l, hl, hglob⟩ := s225a_global hL
    have hF : ∀ q ∈ l, ∃ F ∈ s097A p, q.1 = chiNat F.2 := fun q hq => hl q hq
    let F : Fin l.length → Σ k : ℕ, (Fin k → Fin k → Prop) := fun i =>
      Classical.choose (hF (l.get i) (List.get_mem l i))
    have hFA : ∀ i, F i ∈ s097A p := fun i =>
      (Classical.choose_spec (hF (l.get i) (List.get_mem l i))).1
    have hFq : ∀ i, (l.get i).1 = chiNat (F i).2 := fun i =>
      (Classical.choose_spec (hF (l.get i) (List.get_mem l i))).2
    refine ⟨l.length, F, fun i s => ((l.get i).2 s.val).subst (s225aBot φ), hFA,
      fun i s a ha => s225a_occ_bot ha, ?_⟩
    rintro k G ⟨x, hx⟩ V ⟨w, hw⟩
    have : Nonempty (Fin k) := ⟨x⟩
    set V0 : ℕ → Set (Fin k) := fun a => {u | Sat G V (s225aBot φ a) u} with hV0
    have hV0φ : ∀ u, Sat G V0 φ u ↔ Sat G V φ u := by
      refine fun u => s225a_sat_congr φ (fun a ha => ?_) u
      ext v
      simp [hV0, s225aBot, ha]
    by_contra hno
    push Not at hno
    refine hw ((hV0φ w).1 (hglob G (fun ψ hψ => validOn_MLr hx hψ) V0 (fun q hq u => ?_) w))
    obtain ⟨i, rfl⟩ := List.get_of_mem hq
    by_contra hu
    rw [hFq] at hu
    refine hno i ?_
    have hP := (s225a_part_iff hx.twoStepComplete (F i).2 _ V0 u).1 hu
    convert hP using 3 with s
    funext v
    rw [sat_subst]
  · rintro ⟨m, F, ψ, hFA, -, hpart⟩
    let σ : Fin m → ℕ → Formula ℕ := fun i a =>
      if h : a < (F i).1 then ψ i ⟨a, h⟩ else falsum
    let γ : Fin m → Formula ℕ := fun i => (chiNat (F i).2).subst (σ i)
    have hθ : imp (fAnd fun i => box (box (γ i))) φ ∈ MLr ℕ := by
      refine s097_ffp.2 fun k G ⟨x, hx⟩ V w hw => ?_
      have : Nonempty (Fin k) := ⟨x⟩
      by_contra hφ
      obtain ⟨i, hi⟩ := hpart k G ⟨x, hx⟩ V ⟨w, hφ⟩
      have hall : ∀ u, Sat G V (γ i) u := by
        intro u
        obtain ⟨m', hwm, hmu⟩ := hx.twoStepComplete w u
        exact (sat_fAnd _ w).1 hw i m' hwm u hmu
      refine (s225a_part_iff hx.twoStepComplete (F i).2 (σ i) V w).2 ?_ (hall w)
      convert hi using 3 with s
      have hs : σ i s.val = ψ i s := by simp only [σ, s.isLt, ↓reduceDIte]
      rw [hs]
    have hγ : ∀ i, Derives (MLr ℕ ∪ {ψ | ∃ F ∈ s097A p, ψ = chiNat F.2}) (box (box (γ i))) :=
      fun i => Derives.nec (Derives.nec (Derives.subst (σ i)
        (Derives.ax (Or.inr ⟨F i, hFA i, rfl⟩))))
    exact Derives.mp (Derives.ax (Or.inl hθ)) (Derives.fAnd_intro _ hγ)

end Modal.S225A
