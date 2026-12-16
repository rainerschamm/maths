import Maths.Statements.S237.Witness
import Maths.Statements.S237.Frames
import Maths.Statements.S217.Main

/-!
# S237 (monograph Theorem 13.24): the analogue of Conjecture 4.5 fails for every `p ∈ (0,1)`

`L_p = ML^r ⊕ {χ_ℱ : ℱ a finite frame absent at p}` (all absent finite frames, not only those with a
central point: a larger `L_p`, so a stronger result). The witness `φ‡` of S237(c) is in `ML^as_p`
(`phi_mem_MLas`) and not in `L_p`: a derivation uses finitely many `χ_ℱ`; the frame `𝒮_m` with `m` large
has only trivial congruences, so it maps onto none of them unless one is the one-point loop frame,
which is not absent; it validates `ML^r` (central point) and refutes `φ‡` at the point `6`.
-/

namespace Modal.S237

open Modal.Random Modal.S217

/-- The logic `L_p` of the analogue of Conjecture 4.5 at `p`. -/
def Lp (p : ℝ) : Set (Formula ℕ) :=
  {φ | Derives (MLr ℕ ∪ {ψ | ∃ (m : ℕ) (RF : Fin m → Fin m → Prop),
    Absent p RF ∧ ψ = chiNat RF}) φ}

theorem Sm_refutes (m : ℕ) : ¬ ValidOn (Sm (m := m)) phi := fun h =>
  h V237 (SPt.c 6) (Sm_tau m)

theorem Sm_valid_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m k : ℕ) (RF : Fin k → Fin k → Prop)
    (hk : k < m + 7) (habs : Absent p RF) : ValidOn (Sm (m := m)) (chiNat RF) := by
  rw [validOn_chiNat_iff]
  by_contra hnv
  have : Nonempty (SPt m) := ⟨SPt.c 0⟩
  rcases Sm_mapsOnto ((lemma_2_2 Sm (Sm_central m).twoStepComplete RF).1 hnv) with h | h
  · simp only [Fintype.card_fin] at h; omega
  · exact one_point_loop_not_absent hp0 hp1.le RF h.1 h.2 habs

/-- **S237(b), (c)**: `φ‡ ∉ L_p`. -/
theorem phi_notMem_Lp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : phi ∉ Lp p := by
  classical
  intro hd
  obtain ⟨Γ₀, hΓ₀, hd₀⟩ := Derives.compact hd
  let size : Formula ℕ → ℕ := fun ψ =>
    if h : ∃ (k : ℕ) (RF : Fin k → Fin k → Prop), Absent p RF ∧ ψ = chiNat RF
    then h.choose else 0
  set m := Γ₀.sup size
  refine Sm_refutes m (Derives.sound ?_ hd₀)
  intro ψ hψ
  rcases hΓ₀ hψ with hψ' | ⟨k, RF, habs, rfl⟩
  · exact validOn_MLr (Sm_central m) hψ'
  · have hex : ∃ (k' : ℕ) (RF' : Fin k' → Fin k' → Prop),
        Absent p RF' ∧ chiNat RF = chiNat RF' := ⟨k, RF, habs, rfl⟩
    obtain ⟨RF', habs', heq⟩ := hex.choose_spec
    have hsz : size (chiNat RF) = hex.choose := by simp only [size, hex, ↓reduceDIte]
    have hle : hex.choose ≤ m := hsz ▸ Finset.le_sup (f := size) hψ
    rw [heq]
    exact Sm_valid_chi hp0 hp1 m _ RF' (by omega) habs'

/-- **S237**: for every `p ∈ (0,1)`, `φ‡ ∈ ML^as_p \ L_p`: the analogue of Conjecture 4.5 of Goranko
(2020) fails for every `p`, already at depth 3 with one variable. -/
theorem conjecture_4_5_fails_every_p {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi ∈ MLas p ℕ ∧ phi ∉ Lp p :=
  ⟨phi_mem_MLas hp0 hp1, phi_notMem_Lp hp0 hp1⟩

end Modal.S237
