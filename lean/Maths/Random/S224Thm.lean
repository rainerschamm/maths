import Maths.Random.S224Main
import Maths.Statements.S203

/-!
# S224: Theorem 224 for abstract data

* `s224a`: along `n_k = ⌈θ k 2^k⌉` the probability that `𝒢_{n_k}` has an `𝓕_{Σ,θ}`-partition
  tends to `1`; `s224_not_absent`, `s224_image_not_absent`;
* `s224b`: under `VF` (true at the parts and at the roles of colour 1) the point `r` of
  `𝓕_{Σ,θ}` has the type `τ = (col r, Tcomp small)`, `small = (θ m_e < 1)`;
* `notMem_Lam_of`: a finite frame with a central point that is not absent and realises `τ`
  gives `¬τ̂ ∉ Λ` (transport to `Fin m`); `s224_notMem_Lam`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset Filter Topology
open Modal.S207 (Rx)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- The colour of a label: `1` at the parts and at the roles of colour `1`. -/
def colP (d : Dat ι) : Pt ι → Bool
  | .role j => d.col j
  | .part _ => true
  | _ => false

/-- The valuation of (b). -/
def VF (d : Dat ι) (θ : ℝ) : ℕ → Set (FPt d θ) := fun _ => {p | colP d p.1 = true}

section config

variable {n k : ℕ} {S : Finset (Fin n)} {ρ : ι → Fin n} {θ : ℝ} {small : Bool} {x : St n}

lemma Val_eq (hv : Valid S ρ k) (hD : D d S ρ x) (hH : Hev d S ρ θ x) :
    Val d S ρ = fun a => (fpt hv hD hH) ⁻¹' VF d θ a := by
  funext a
  ext u
  simp only [Val, VF, Set.mem_setOf_eq, Set.mem_preimage, fpt]
  rcases point_cases hv u with hu | ⟨j, rfl⟩ | hu
  · rw [fmap_S hv hu]; simp [colP, hu]
  · rw [fmap_rho hv]
    simp only [colP]
    constructor
    · rintro (h | ⟨j', e, hc⟩)
      · exact absurd h (hv.2.2 j)
      · rw [← hv.2.1 e]; exact hc
    · intro h; exact Or.inr ⟨j, rfl, h⟩
  · have h := notMem_Zs.1 hu
    by_cases hb : bulk S u x
    · rw [fmap_bulk hv hu hb]
      simp only [colP, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
      exact ⟨h.1, fun j e _ => h.2 j e⟩
    · rw [fmap_nb hv hu hb]
      simp only [colP, Bool.false_eq_true, iff_false, not_or, not_exists, not_and]
      exact ⟨h.1, fun j e _ => h.2 j e⟩

/-- A configuration with `D_Z ∧ Good ∧ H_Z` gives a partition and the type of `r`. -/
lemma of_config (hwf : d.WF) (hv : Valid S ρ k) (hD : D d S ρ x) (hG : Good d S ρ small x)
    (hH : Hev d S ρ θ x) :
    MapsOnto (Rx x) (RF d θ) ∧
      tp3 (RF d θ) (VF d θ) ⟨.role d.r, trivial⟩ = (d.col d.r, d.Tcomp small) := by
  obtain ⟨hs, hp⟩ := partition hv hD hG hH
  refine ⟨⟨_, hs, hp⟩, ?_⟩
  have ht := tp3_r hv hwf hD hG
  rw [← sat_hat3] at ht ⊢
  rw [Val_eq hv hD hH, hp.sat_iff] at ht
  have e : fpt hv hD hH (ρ d.r) = ⟨.role d.r, trivial⟩ := Subtype.ext (fmap_rho hv d.r)
  rwa [e] at ht

end config

/-- **Theorem 224(a)** for abstract data. -/
theorem s224a (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hne : θ * d.me ≠ 1)
    (hg : Generic d θ) :
    Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) (RF d θ)))
      atTop (𝓝 1) := by
  have h := s224_config hwf hθ hf hne hg
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
    (fun k => prob_le_one (by norm_num) (by norm_num) _)
  rw [prob_eq_pr]
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
    D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x)
  have hm := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (A := fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x)
    (B := fun x : St (nk θ k) => MapsOnto (rel (fun u v => x (u, v))) (RF d θ))
    (fun x ⟨Z, hZ, hD, hG, hH⟩ => (of_config hwf (mem_Cf.1 hZ) hD hG hH).1)
  simp only at hm ⊢
  linarith

lemma nk_tendsto {θ : ℝ} (hθ : 0 < θ) : Tendsto (nk θ) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨⌈b / θ⌉₊, fun k hk => ?_⟩
  have h1 : (b : ℝ) / θ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (b : ℝ) ≤ θ * k := by rwa [div_le_iff₀ hθ, mul_comm] at h1
  have h4 : (b : ℝ) ≤ θ * k * 2 ^ k := by
    have : (0 : ℝ) ≤ θ * k := by positivity
    nlinarith
  exact_mod_cast h4.trans (nk_ge θ k)

/-- **Theorem 224(a)**: every p-morphic image of `𝓕_{Σ,θ}` is not absent. -/
theorem s224_image_not_absent (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ)
    (hne : θ * d.me ≠ 1) (hg : Generic d θ) {G : Type*} {RG : G → G → Prop}
    (h : MapsOnto (RF d θ) RG) : ¬ Absent (1 / 2) RG := by
  intro hA
  have h0 := hA.comp (nk_tendsto hθ)
  have h1 : Tendsto (fun k => prob (1 / 2) (fun E : Config (nk θ k) => MapsOnto (rel E) RG))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (s224a hwf hθ hf hne hg) tendsto_const_nhds
      (fun _ => prob_mono (by norm_num) (by norm_num) fun _ hE => hE.trans h)
      (fun _ => prob_le_one (by norm_num) (by norm_num) _)
  exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)

/-- **Theorem 224(a)**: `𝓕_{Σ,θ}` is not absent. -/
theorem s224_not_absent (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ)
    (hne : θ * d.me ≠ 1) (hg : Generic d θ) : ¬ Absent (1 / 2) (RF d θ) :=
  s224_image_not_absent hwf hθ hf hne hg
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩

/-- **Theorem 224(b)**: under `VF` the point `r` of `𝓕_{Σ,θ}` has the type `τ`. -/
theorem s224b (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ) (hne : θ * d.me ≠ 1)
    (hg : Generic d θ) :
    tp3 (RF d θ) (VF d θ) ⟨.role d.r, trivial⟩ =
      (d.col d.r, d.Tcomp (decide (θ * d.me < 1))) := by
  have h := s224_config hwf hθ hf hne hg
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hsplit := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
    D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x)
  have hpos : 0 < pr (1 / 2) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x) := by
    linarith
  by_contra hne'
  have h0 : pr (1 / 2) (fun x : St (nk θ k) => ∃ Z ∈ Cf ι (nk θ k) k,
      D d Z.1 Z.2 x ∧ Good d Z.1 Z.2 (decide (θ * d.me < 1)) x ∧ Hev d Z.1 Z.2 θ x) = 0 := by
    rw [pr_congr (B := fun _ => False) (fun x => ⟨fun ⟨Z, hZ, hD, hG, hH⟩ =>
      hne' (of_config hwf (mem_Cf.1 hZ) hD hG hH).2, False.elim⟩)]
    unfold pr; simp
  linarith

/-! ## The logic `Λ` -/

/-- A finite frame with a central point that is not absent and realises `τ` refutes `¬τ̂`, so
`¬τ̂ ∉ Λ`. -/
theorem notMem_Lam_of {F : Type*} [Fintype F] {R : F → F → Prop} (hc : ∃ x, IsCentral R x)
    (hA : ¬ Absent (1 / 2) R) {V : ℕ → Set F} {p : F} {τ : T3} (ht : tp3 R V p = τ) :
    Formula.neg (hat3 τ) ∉ s203Lam (1 / 2) ℕ := by
  intro h
  set e := Fintype.equivFin F
  set R' : Fin (Fintype.card F) → Fin (Fintype.card F) → Prop :=
    fun i j => R (e.symm i) (e.symm j)
  have hiso : IsPMorphism R' R e.symm :=
    ⟨fun _ _ h => h, fun u t h => ⟨e t, by simpa [R'] using h, by simp⟩⟩
  have hiso' : MapsOnto R R' :=
    ⟨e, e.surjective, ⟨fun u v h => by simpa [R'] using h,
      fun u t h => ⟨e.symm t, by simpa [R'] using h, by simp⟩⟩⟩
  obtain ⟨x, hx⟩ := hc
  have hc' : IsCentral R' (e x) := by
    refine ⟨by simpa [R'] using hx.1, fun u => ⟨?_, ?_⟩⟩
    · have := (hx.2 (e.symm u)).1; simpa [R'] using this
    · have := (hx.2 (e.symm u)).2; simpa [R'] using this
  have hA' : ¬ Absent (1 / 2) R' := fun hA' =>
    hA (Modal.s097_absent_of_mapsOnto (by norm_num) (by norm_num) hiso' hA')
  have hv := h (Fintype.card F) R' ⟨e x, hc'⟩ hA' (fun a => e.symm ⁻¹' V a) (e p)
  simp only [sat_neg] at hv
  apply hv
  rw [hiso.sat_iff, sat_hat3]
  simpa using ht

/-- **Theorem 224(b)**: `¬τ̂ ∉ Λ`. -/
theorem s224_notMem_Lam (hwf : d.WF) {θ : ℝ} (hθ : 0 < θ) (hf : 0 < fH3 d θ)
    (hne : θ * d.me ≠ 1) (hg : Generic d θ) :
    Formula.neg (hat3 (d.col d.r, d.Tcomp (decide (θ * d.me < 1)))) ∉ s203Lam (1 / 2) ℕ :=
  notMem_Lam_of ⟨_, central d θ⟩ (s224_not_absent hwf hθ hf hne hg) (s224b hwf hθ hf hne hg)

end Modal.S224
