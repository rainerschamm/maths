import Maths.Random.S187CDefs
import Maths.Random.S184Lam

/-!
# S187C, part 3: Lemma C with the tiny cluster

The forbidden arrows of `ℱ` without the hosts are those of the scheme and the arrows out of `P_t`
(into `P_Y`, and into `P_t` if `t` has no loop). So for two configurations the common forbidden
arrows are the common ones of the scheme and at most `2 j |U ∩ U'|` more: an arrow out of `P_t`
(resp. `P'_t`) that is forbidden in both ends in `U ∩ U'`. With Lemma C of Theorem 184
(`s184_card_AA_le`) this gives `|A ∩ A'| ≤ (2i + τ M + 2j) |U ∩ U'|` (`s187c_card_AA_le`); the
book's "these products add at most `C j Σ_x = o(L) Σ_x` to `Λ`".
-/

namespace Modal.Random

open Finset

variable {n k : ℕ}
variable {RF : Option (Fin k) → Option (Fin k) → Prop} [DecidableRel RF]
variable {RP : Option (Fin (k + 1)) → Option (Fin (k + 1)) → Prop} [DecidableRel RP]
variable {Y : Fin k}

lemma s187c_U_res (ω : Fin (k + 1) → Finset (Fin n)) : s062U (s187cRes ω) ⊆ s062U ω := by
  intro v hv
  obtain ⟨c, hc⟩ := s062_mem_U.1 hv
  exact s062_mem_U.2 ⟨c.castSucc, hc⟩

/-- An arrow of `A` outside the scheme's starts in `P_t`. -/
lemma s187c_A_new (hX : S187cExt RF RP Y) (ω : Fin (k + 1) → Finset (Fin n))
    {i : Fin n × Fin n} (hi : i ∈ s184A RP ω) (hno : i ∉ s184A RF (s187cRes ω)) :
    i.1 ∈ ω (Fin.last k) := by
  rw [s187c_A_eq hX ω] at hi
  rcases mem_union.1 hi with hi | hi
  · rcases mem_union.1 hi with hi | hi
    · exact absurd hi hno
    · exact (mem_product.1 hi).1
  · split_ifs at hi
    · exact absurd hi (Finset.notMem_empty _)
    · exact (mem_product.1 hi).1

lemma s187c_A_sub_U (ω : Fin (k + 1) → Finset (Fin n)) {i : Fin n × Fin n}
    (hi : i ∈ s184A RP ω) : i.1 ∈ s062U ω ∧ i.2 ∈ s062U ω := by
  obtain ⟨a, b, -, ha, hb⟩ := s184_mem_A.1 (show (i.1, i.2) ∈ s184A RP ω from hi)
  exact ⟨s062_sub_U ω a ha, s062_sub_U ω b hb⟩

/-- **The common forbidden arrows.** -/
theorem s187c_card_AA (hX : S187cExt RF RP Y) {s : Fin (k + 1) → ℕ}
    {ω ω' : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) :
    (s184A RP ω ∩ s184A RP ω').card ≤
      (s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')).card +
        2 * s (Fin.last k) * (s062U ω ∩ s062U ω').card := by
  classical
  set V := s062U ω ∩ s062U ω' with hV
  have hsub : s184A RP ω ∩ s184A RP ω' ⊆
      (s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')) ∪
        (ω (Fin.last k) ×ˢ V ∪ ω' (Fin.last k) ×ˢ V) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_inter.1 hi
    have hV2 : i.2 ∈ V := mem_inter.2 ⟨(s187c_A_sub_U ω h1).2, (s187c_A_sub_U ω' h2).2⟩
    by_cases o1 : i ∈ s184A RF (s187cRes ω)
    · by_cases o2 : i ∈ s184A RF (s187cRes ω')
      · exact mem_union_left _ (mem_inter.2 ⟨o1, o2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.2 ⟨s187c_A_new hX ω' h2 o2, hV2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨s187c_A_new hX ω h1 o1, hV2⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hc1 : (ω (Fin.last k)).card = s (Fin.last k) := (s062_mem_cfg.1 hω).1 _
  have hc2 : (ω' (Fin.last k)).card = s (Fin.last k) := (s062_mem_cfg.1 hω').1 _
  have := card_union_le (ω (Fin.last k) ×ˢ V) (ω' (Fin.last k) ×ˢ V)
  rw [card_product, card_product, hc1, hc2] at this
  have e : 2 * s (Fin.last k) * V.card = s (Fin.last k) * V.card + s (Fin.last k) * V.card := by
    ring
  omega

/-- **Lemma C with the tiny cluster**: `|A ∩ A'| ≤ (2i + τ M + 2j) |U ∩ U'|`. -/
theorem s187c_card_AA_le (hX : S187cExt RF RP Y) {kk : Fin k → ℕ} {j : ℕ}
    {ω ω' : Fin (k + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s187cS j kk))
    (hω' : ω' ∈ s062Cfg n (s187cS j kk)) (s : Fin k) {κ : Fin k → ℝ} {τ M : ℝ}
    (hτ : S184Overlap RF s κ τ) (hτ0 : 0 ≤ τ) (hM : 0 < M) (hk : ∀ a, (kk a : ℝ) ≤ κ a * M) :
    ((s184A RP ω ∩ s184A RP ω').card : ℝ) ≤
      (2 * (ω s.castSucc ∩ ω' s.castSucc).card + τ * M + 2 * j) *
        (s062U ω ∩ s062U ω').card := by
  have hr := s187c_res_mem hω
  have hr' := s187c_res_mem hω'
  simp only [s187cS_cs] at hr hr'
  have h1 := s184_card_AA_le hr hr' s hτ hτ0 hM hk
  have h2 := s187c_card_AA hX hω hω'
  simp only [s187cS_last] at h2
  have h3 : (s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card ≤ (s062U ω ∩ s062U ω').card :=
    card_le_card (inter_subset_inter (s187c_U_res ω) (s187c_U_res ω'))
  have h3' : ((s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card : ℝ) ≤
      (s062U ω ∩ s062U ω').card := by exact_mod_cast h3
  have h2' : ((s184A RP ω ∩ s184A RP ω').card : ℝ) ≤
      ((s184A RF (s187cRes ω) ∩ s184A RF (s187cRes ω')).card : ℝ) +
        2 * j * (s062U ω ∩ s062U ω').card := by exact_mod_cast h2
  have hc0 : 0 ≤ 2 * ((s187cRes ω s ∩ s187cRes ω' s).card : ℝ) + τ * M := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3' hc0
  simp only [s187cRes] at h1 h4
  nlinarith

end Modal.Random
