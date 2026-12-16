import Maths.Statements.S215.Bound
import Maths.Statements.S215.Frames
import Maths.Statements.S217.Main

/-!
# S215, corollary, and S216 (monograph Theorems 13.6 and 13.7): `φ* ∈ ML^as \ L`

All formulae over the variables `ℕ`; finite frames on `Fin m`, their characteristic formulae renamed
into `ℕ` (`chiNat`, as in S11 and S217). `ML^r` as in `Maths/Modal/RandomFrame.lean`.

* `S215_cor3` (S215, corollary (3)): every finite frame on which some point has the type `τ*` under
  some valuation is absent at `p = 1/2`.
* `F_star_tau`, `F_star_no_kernel` (S215(c)): `ℱ* = 𝒬_0` has no kernel and `τ*` at `r`.
* `S216a` (`Frames.lean`, S216(a)): `τ*` at `r` in every frame obtained from `ℱ*` by one-point
  extensions (`ChainFrame`; via `tauStar_of_chain`, for any frame with a central point in which
  `r`, `b`, `d` have the successors they have in `ℱ*`).
* `S216c_finite` (S216(c), first part, every `p`): `φ* ∉ ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔉}` for every finite set
  `𝔉` of finite frames none of which is the frame with one point and a loop.
* `S216c` (S216(c)): `φ* ∉ L` (`Lhalf` of S217: `ML^r` and `χ_ℱ` of all absent finite frames,
  which is larger than the `L` of the book and makes the statement stronger).
* `S216d` (**S216(d)**): `φ* ∈ ML^as \ L` at `p = 1/2`; Conjecture 4.5 fails, with the witness `φ*`.

What differs from the book: S216(b) (`ℱ* ∈ T_4`, simplicity of the frames `𝒢_N` obtained by
one-point extensions that are not twins, via Theorem 175) is not formalised. In its place (c) uses
the frames `𝒬_k` of the remark "A simpler family" of statement 216 (`𝒬_0 = ℱ*`), whose only
congruences are the two trivial ones (`Qk_congruence`). "`φ* ∉ ML^r ⊕ κ`" (corollary (2)) is not
formalised, as `κ` is not defined in Lean; `Qk_no_kernel` is its frame-theoretic half.
-/

namespace Modal.S215

open Modal.Random Modal.S217 Filter Topology

/-- **S215(c)**: `ℱ* = 𝒬_0` has the type `τ*` at `r = v 2`, under the valuation true at all
non-central points. -/
theorem F_star_tau : Sat (Qk (k := 0)) (Vq QPt.x) tauStar (QPt.v ⟨2, by omega⟩) := Qk_tau 0

/-- **S215(c)**: `ℱ* = 𝒬_0` has no kernel. -/
theorem F_star_no_kernel : ¬ ∃ C, IsKernel (Qk (k := 0)) C := Qk_no_kernel 0

/-- **S215, corollary (3)**: every finite frame on which `τ*` is realised is absent at `p = 1/2`. -/
theorem S215_cor3 {S : Type*} {RF : S → S → Prop} {V : ℕ → Set S} {t : S}
    (ht : Sat RF V tauStar t) : Absent (1 / 2) RF := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds S215b_tendsto
    (fun n => prob_nonneg hp hp1 _) fun n => prob_mono hp hp1 fun E h => ?_
  obtain ⟨f, hs, hf⟩ := h
  obtain ⟨w, rfl⟩ := hs t
  exact ⟨fun a => f ⁻¹' V a, w, (hf.sat_iff V tauStar w).2 ht⟩

/-- `𝒬_k` refutes `φ*`. -/
theorem Qk_refutes (k : ℕ) : ¬ ValidOn (Qk (k := k)) phiStar := fun h =>
  h (Vq QPt.x) _ (Qk_tau k)

/-- `𝒬_k` validates `χ_ℱ` for a frame `ℱ` on `Fin m` with `m < k + 5` that is not the frame with one
point and a loop. -/
theorem Qk_valid_chi (k m : ℕ) (RF : Fin m → Fin m → Prop) (hm : m < k + 5)
    (hloop : ¬ (m = 1 ∧ ∀ t, RF t t)) : ValidOn (Qk (k := k)) (chiNat RF) := by
  rw [validOn_chiNat_iff]
  by_contra hnv
  have : Nonempty (QPt k) := ⟨QPt.x⟩
  have hon := (lemma_2_2 Qk (Qk_central k).twoStepComplete RF).1 hnv
  rcases Qk_mapsOnto hon with h | h
  · simp only [Fintype.card_fin] at h; omega
  · simp only [Fintype.card_fin] at h; exact hloop h

/-- **S216(c)**, first part (every `p`): `φ* ∉ ML^r ⊕ {χ_ℱ : ℱ ∈ 𝔉}` for every finite set `𝔉` of
finite frames none of which is the frame with one point and a loop. -/
theorem S216c_finite (J : Finset (Σ m : ℕ, Fin m → Fin m → Prop))
    (hJ : ∀ F ∈ J, ¬ (F.1 = 1 ∧ ∀ t, F.2 t t)) :
    ¬ Derives (MLr ℕ ∪ {φ | ∃ F ∈ J, φ = chiNat F.2}) phiStar := by
  intro hd
  set k := J.sup (fun F => F.1) + 1
  refine Qk_refutes k (Derives.sound ?_ hd)
  rintro ψ (hψ | ⟨F, hF, rfl⟩)
  · exact validOn_MLr (Qk_central k) hψ
  · have : F.1 ≤ J.sup (fun F => F.1) := Finset.le_sup (f := fun F => F.1) hF
    exact Qk_valid_chi k F.1 F.2 (by omega) (hJ F hF)

/-- **S216(c)**: `φ* ∉ L` (with `L = Lhalf` of S217, `p = 1/2`). -/
theorem S216c : phiStar ∉ Lhalf := by
  classical
  intro hd
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := Derives.compact hd
  let size : Formula ℕ → ℕ := fun ψ =>
    if h : ∃ (m : ℕ) (RF : Fin m → Fin m → Prop), Absent (1 / 2) RF ∧ ψ = chiNat RF
    then h.choose else 0
  set k := Γ₀.sup size + 1
  refine Qk_refutes k (Derives.sound ?_ hd₀)
  intro ψ hψ
  rcases hΓ₀ hψ with hψ' | ⟨m, RF, habs, rfl⟩
  · exact validOn_MLr (Qk_central k) hψ'
  · have hex : ∃ (m' : ℕ) (RF' : Fin m' → Fin m' → Prop),
        Absent (1 / 2) RF' ∧ chiNat RF = chiNat RF' := ⟨m, RF, habs, rfl⟩
    obtain ⟨RF', habs', heq⟩ := hex.choose_spec
    have hsz : size (chiNat RF) = hex.choose := by simp only [size, hex, ↓reduceDIte]
    have hle : hex.choose ≤ Γ₀.sup size := hsz ▸ Finset.le_sup (f := size) hψ
    rw [heq]
    refine Qk_valid_chi k _ RF' (by omega) fun ⟨h1, hl⟩ => ?_
    exact one_point_loop_not_absent (by norm_num) (by norm_num) RF'
      (by rw [Fintype.card_fin]; exact h1) hl habs'

/-- **S216(d)**: `φ* ∈ ML^as \ L` at `p = 1/2`; Conjecture 4.5 of Goranko (2020) fails, with the
witness `φ*` of S215. -/
theorem S216d : phiStar ∈ MLas (1 / 2) ℕ ∧ phiStar ∉ Lhalf :=
  ⟨S215b, S216c⟩

end Modal.S215
