import Maths.Statements.S217.Bound
import Maths.Statements.S217.Frames
import Maths.Statements.S011

/-!
# S217(e) (monograph Theorem 13.2): Conjecture 4.5 of Goranko (2020) fails at `p = 1/2`

All formulae over the variables `ℕ`; finite frames on `Fin m`, their characteristic formulae
renamed into
`ℕ` (`chiNat`, as in S11). `ML^r` as in `Maths/Modal/RandomFrame.lean`.

* `S217e_finite`: `φ† ∉ ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔉}` for every finite set `𝔉` of finite frames none of
which is
  the frame with one point and a loop (for every `p`; nothing random is used).
* `Lhalf`: the logic `L = ML^r ⊕ {χ_ℱ : ℱ absent at p = 1/2}` of Conjecture 4.5. Here all absent
finite
  frames are admitted, not only those with a central point, which makes `L` larger and the result
  stronger.
* `conjecture_4_5_fails`: `φ† ∈ ML^as` and `φ† ∉ L`, at `p = 1/2`.
* `absent_of_realises`: every finite frame on which `τ†` is realised is absent at `p = 1/2`.
-/

namespace Modal.S217

open Modal.Random Filter Topology

/-- A frame with one point and a loop is not absent (for `0 < p ≤ 1`): every 2-step complete frame
with a point maps onto it. -/
theorem one_point_loop_not_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type*} [Fintype S]
    (RF : S → S → Prop) (h1 : Fintype.card S = 1) (hl : ∀ t, RF t t) : ¬ Absent p RF := by
  intro habs
  obtain ⟨t, ht⟩ := Fintype.card_eq_one_iff.1 h1
  have ht2 := tendsto_prob_not_twoStep hp0.le hp1 hp0
  -- `Pr(𝒢_n ↠ ℱ) ≥ 1 - Pr(not 2-step complete)` for `n ≥ 1`
  have hge : ∀ᶠ n in atTop, 1 - prob p (fun E : Config n => ¬ TwoStepComplete (rel E)) ≤
      prob p (fun E : Config n => MapsOnto (rel E) RF) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsum := prob_add_not (p := p) (fun E : Config n => ¬ TwoStepComplete (rel E))
    have hmono : prob p (fun E : Config n => ¬ ¬ TwoStepComplete (rel E)) ≤
        prob p (fun E : Config n => MapsOnto (rel E) RF) := by
      refine prob_mono hp0.le hp1 fun E h2 => ?_
      have h2 : TwoStepComplete (rel E) := not_not.1 h2
      refine ⟨fun _ => t, fun s => ⟨⟨0, hn⟩, (ht s).symm⟩, ⟨fun _ _ _ => hl t, fun u s _ => ?_⟩⟩
      obtain ⟨m, hum, -⟩ := h2 u u
      exact ⟨m, hum, (ht s).symm⟩
    linarith
  have hlim : Tendsto (fun n => 1 - prob p (fun E : Config n => ¬ TwoStepComplete (rel E))) atTop
      (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht2
  have := le_of_tendsto_of_tendsto hlim habs hge
  norm_num at this

/-- `ℛ_k` refutes `φ†`. -/
theorem Rk_refutes (k : ℕ) : ¬ ValidOn (Rk (k := k)) phiDagger := fun h =>
  h Vk RPt.r (Rk_tau k)

/-- `ℛ_k` validates `χ_ℱ` for a frame `ℱ` on `Fin m` with `m < k + 5` that is not the frame with one
point and a loop. -/
theorem Rk_valid_chi (k m : ℕ) (RF : Fin m → Fin m → Prop) (hm : m < k + 5)
    (hloop : ¬ (m = 1 ∧ ∀ t, RF t t)) : ValidOn (Rk (k := k)) (chiNat RF) := by
  rw [validOn_chiNat_iff]
  by_contra hnv
  have : Nonempty (RPt k) := ⟨RPt.x⟩
  have hon := (lemma_2_2 Rk (Rk_central k).twoStepComplete RF).1 hnv
  rcases Rk_mapsOnto hon with h | h
  · simp only [Fintype.card_fin] at h; omega
  · simp only [Fintype.card_fin] at h; exact hloop h

/-- **S217(e)**, first part (every `p`): `φ† ∉ ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔉}` for every finite set `𝔉` of
finite frames none of which is the frame with one point and a loop. -/
theorem S217e_finite (J : Finset (Σ m : ℕ, Fin m → Fin m → Prop))
    (hJ : ∀ F ∈ J, ¬ (F.1 = 1 ∧ ∀ t, F.2 t t)) :
    ¬ Derives (MLr ℕ ∪ {φ | ∃ F ∈ J, φ = chiNat F.2}) phiDagger := by
  intro hd
  set k := J.sup (fun F => F.1) + 1
  refine Rk_refutes k (Derives.sound ?_ hd)
  rintro ψ (hψ | ⟨F, hF, rfl⟩)
  · exact validOn_MLr (Rk_central k) hψ
  · have : F.1 ≤ J.sup (fun F => F.1) := Finset.le_sup (f := fun F => F.1) hF
    exact Rk_valid_chi k F.1 F.2 (by omega) (hJ F hF)

/-- The logic `L` of Conjecture 4.5 at `p = 1/2`: `ML^r` and the characteristic formulae of the
absent finite frames. -/
def Lhalf : Set (Formula ℕ) :=
  {φ | Derives (MLr ℕ ∪ {ψ | ∃ (m : ℕ) (RF : Fin m → Fin m → Prop),
    Absent (1 / 2) RF ∧ ψ = chiNat RF}) φ}

/-- **S217(e)**: `φ† ∉ L` at `p = 1/2`. -/
theorem S217e : phiDagger ∉ Lhalf := by
  classical
  intro hd
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := Derives.compact hd
  -- the size of the frame behind an axiom of `Γ₀`
  let size : Formula ℕ → ℕ := fun ψ =>
    if h : ∃ (m : ℕ) (RF : Fin m → Fin m → Prop), Absent (1 / 2) RF ∧ ψ = chiNat RF
    then h.choose else 0
  set k := Γ₀.sup size + 1
  refine Rk_refutes k (Derives.sound ?_ hd₀)
  intro ψ hψ
  rcases hΓ₀ hψ with hψ' | ⟨m, RF, habs, rfl⟩
  · exact validOn_MLr (Rk_central k) hψ'
  · have hex : ∃ (m' : ℕ) (RF' : Fin m' → Fin m' → Prop),
        Absent (1 / 2) RF' ∧ chiNat RF = chiNat RF' := ⟨m, RF, habs, rfl⟩
    -- the witness recorded by `size`
    obtain ⟨RF', habs', heq⟩ := hex.choose_spec
    have hsz : size (chiNat RF) = hex.choose := by simp only [size, hex, ↓reduceDIte]
    have hle : hex.choose ≤ Γ₀.sup size := hsz ▸ Finset.le_sup (f := size) hψ
    rw [heq]
    refine Rk_valid_chi k _ RF' (by omega) fun ⟨h1, hl⟩ => ?_
    exact one_point_loop_not_absent (by norm_num) (by norm_num) RF'
      (by rw [Fintype.card_fin]; exact h1) hl habs'

/-- **Conjecture 4.5 of Goranko (2020) fails at `p = 1/2`** (S217): `φ† ∈ ML^as \ L`. -/
theorem conjecture_4_5_fails : phiDagger ∈ MLas (1 / 2) ℕ ∧ phiDagger ∉ Lhalf :=
  ⟨S217b, S217e⟩

/-- **S217(e)**, last sentence: every finite frame on which `τ†` is realised is absent at `p =
1/2`. -/
theorem absent_of_realises {S : Type*} {RF : S → S → Prop} {V : ℕ → Set S} {t : S}
    (ht : Sat RF V tauHat t) : Absent (1 / 2) RF := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hlim : Tendsto (fun n => prob (1 / 2) (fun E : Config n =>
      ∃ V : ℕ → Set (Fin n), ∃ w, Sat (rel E) V tauHat w)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [gTerm, mul_assoc] using dagger_sum_tendsto_zero)
      (fun n => prob_nonneg hp hp1 _) S217b_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg hp hp1 _) fun n => prob_mono hp hp1 fun E h => ?_
  obtain ⟨f, hs, hf⟩ := h
  obtain ⟨w, rfl⟩ := hs t
  exact ⟨fun a => f ⁻¹' V a, w, (hf.sat_iff V tauHat w).2 ht⟩

end Modal.S217
