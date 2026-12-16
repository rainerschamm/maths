import Maths.Random.Kernel
import Maths.Random.KernelSum

/-!
# S1 (Theorem 4.2) and S3 (Theorem 4.3): kernels

**S1.** Let `Z_n` be the number of kernels of `𝒢_n`. Then
`E Z_n = ∑_{k=1}^{n} C(n,k) q^{k²} (1 - q^k)^{n-k} = O(1/√log n)`; consequently
`Pr(𝒢_n has a kernel) → 0`.

**S3.** Let `ℱ` be a finite frame with a kernel. Then `Pr(𝒢_n ↠ ℱ) ≤ E Z_n → 0`. In particular every
frame of `𝒞` with a kernel is absent, for every `p`.

Verified here: the union bound `Pr(𝒢_n has a kernel) ≤ ∑_{k=1}^{n} C(n,k) q^{k²}(1-q^k)^{n-k}` (the
right side is `E Z_n`, by `prob_isKernel` for each set), the limit `0` of that sum
(`kernel_sum_tendsto_zero`), and S3. **Not verified:** the rate `O(1/√log n)` and the constant
`2√e/√(πL)` of S1; only the limit is proved.
-/

namespace Modal.Random

open Finset Filter Topology

variable {p : ℝ}

/-- The union bound over the non-empty sets: `Pr(𝒢_n has a kernel) ≤ E Z_n`. -/
theorem prob_has_kernel_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    prob p (fun E : Config n => ∃ C, IsKernel (rel E) C) ≤
      ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * (1 - p) ^ (k ^ 2) * (1 - (1 - p) ^ k) ^ (n - k) := by
  classical
  set s : Finset (Finset (Fin n)) := univ.filter fun t => t.Nonempty
  set f : ℕ → ℝ := fun k => (1 - p) ^ (k ^ 2) * (1 - (1 - p) ^ k) ^ (n - k)
  calc prob p (fun E : Config n => ∃ C, IsKernel (rel E) C)
      ≤ prob p (fun E : Config n => ∃ t ∈ s, IsKernel (rel E) (t : Set (Fin n))) := by
        refine prob_mono hp hp1 fun E ⟨C, hC⟩ => ⟨C.toFinset, ?_, by simpa using hC⟩
        simpa [s, Set.toFinset_nonempty] using hC.1
    _ ≤ ∑ t ∈ s, prob p (fun E : Config n => IsKernel (rel E) (t : Set (Fin n))) :=
        prob_exists_le hp hp1 _ _
    _ = ∑ t ∈ s, f t.card := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [prob_isKernel t (by simpa [s] using ht)]
    _ = ∑ k ∈ Icc 1 n, ∑ t ∈ s.filter (fun t => t.card = k), f t.card := by
        refine (Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _).symm
        have hne : t.Nonempty := by simpa [s] using ht
        have : t.card ≤ n := by simpa using Finset.card_le_univ t
        simp only [Finset.mem_Icc]
        exact ⟨Finset.card_pos.2 hne, this⟩
    _ = ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2],
          Finset.sum_const, nsmul_eq_mul]
        congr 1
        have : s.filter (fun t => t.card = k) = powersetCard k (univ : Finset (Fin n)) := by
          ext t
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨Finset.card_pos.1 (by omega), h⟩
        rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [f]
        ring

/-- **S1**: for `0 < p < 1`, `Pr(𝒢_n has a kernel) → 0`. -/
theorem S001 (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => prob p (fun E : Config n => ∃ C, IsKernel (rel E) C)) atTop (𝓝 0) := by
  have h := kernel_sum_tendsto_zero (q := 1 - p) (by linarith) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => prob_nonneg hp0.le hp1.le _) (prob_has_kernel_le hp0.le hp1.le)

/-- A kernel of an image pulls back to a kernel. -/
lemma IsKernel.pullback {W S : Type*} {R : W → W → Prop} {RF : S → S → Prop} {C : Set S}
    (hC : IsKernel RF C) (h : MapsOnto R RF) : ∃ C', IsKernel R C' := by
  obtain ⟨f, hs, hf⟩ := h
  obtain ⟨⟨c, hc⟩, hind, hsee⟩ := hC
  refine ⟨f ⁻¹' C, ?_, fun u hu v hv huv => hind _ hu _ hv (hf.forth u v huv), fun u hu => ?_⟩
  · obtain ⟨w, rfl⟩ := hs c
    exact ⟨w, hc⟩
  · obtain ⟨c', hc', hr⟩ := hsee (f u) hu
    obtain ⟨v, huv, hv⟩ := hf.back u c' hr
    exact ⟨v, by simpa [hv] using hc', huv⟩

/-- **S3**: a finite frame with a kernel is absent, for every `0 < p < 1`; equivalently
`χ_ℱ ∈ ML^as`. -/
theorem S003 (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Fintype S] {RF : S → S → Prop} {C : Set S}
    (hC : IsKernel RF C) : Absent p RF ∧ chi RF ∈ MLas p S := by
  have habs : Absent p RF :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (S001 hp0 hp1)
      (fun n => prob_nonneg hp0.le hp1.le _)
      (fun n => prob_mono hp0.le hp1.le fun E h => IsKernel.pullback hC h)
  exact ⟨habs, (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 habs⟩

end Modal.Random
