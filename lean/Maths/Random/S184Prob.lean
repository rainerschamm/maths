import Maths.Random.S184Defs
import Maths.Random.S062Req

/-!
# S184, part 2: the probability of one configuration

`s184_pr_good_ge`: `Pr(G_ω) ≥ q^{|A|} (1-ε)^{Rt} (1 - Rtε) e₀^{n-t}`, where `ε` bounds every
`q^{|P_c|}`. The requirements of the outside points and the forbidden arrows are handled by
`s062_pr_good_ge`; the requirements of the points of the configuration (arrows with both ends
in `U`, outside `A`) are independent of those and fail with probability at most `Rtε` (union
bound): the book's factor `ι ≥ 1 - C L²/n` in (2).
-/

namespace Modal.Random

open Finset Modal.S045

variable {m n : ℕ} {p : ℝ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

/-- The outside part of `G_ω`. -/
def s184Good1 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (sc : S184Scheme m)
    (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s184A RF ω, x i = false) ∧
    ∀ ur ∈ (univ \ s062U ω) ×ˢ (univ : Finset (Fin (s184R sc))),
      ∃ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = true

/-- The inner requirements. -/
noncomputable def s184M (RF : Option (Fin m) → Option (Fin m) → Prop) (sc : S184Scheme m)
    (ω : Fin m → Finset (Fin n)) : Finset (Fin n × Fin (s184R sc)) := by
  classical
  exact (s062U ω ×ˢ univ).filter fun ur => s184App RF ω ur.1 (s184rq sc ur.2)

def s184Inner (RF : Option (Fin m) → Option (Fin m) → Prop) (sc : S184Scheme m)
    (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ ur ∈ s184M RF sc ω, ∃ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = true

lemma s184_mem_M {ω : Fin m → Finset (Fin n)} {ur : Fin n × Fin (s184R sc)} :
    ur ∈ s184M RF sc ω ↔ ur.1 ∈ s062U ω ∧ s184App RF ω ur.1 (s184rq sc ur.2) := by
  classical
  simp [s184M]

lemma s184_good_iff (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    s184Good RF sc ω x ↔ s184Good1 RF sc ω x ∧ s184Inner RF sc ω x := by
  constructor
  · rintro ⟨hA, hR⟩
    refine ⟨⟨hA, fun ur hur => hR _ _ fun c hc => ?_⟩, fun ur hur => hR _ _ (s184_mem_M.1 hur).2⟩
    simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
    exact absurd (s062_sub_U ω c hc) hur
  · rintro ⟨⟨hA, hO⟩, hI⟩
    refine ⟨hA, fun u r happ => ?_⟩
    by_cases hu : u ∈ s062U ω
    · exact hI (u, r) (s184_mem_M.2 ⟨hu, happ⟩)
    · exact hO (u, r) (by simp [hu])

/-- An applicable inner requirement uses no forbidden arrow. -/
lemma s184_H_notA {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {u : Fin n} {r : Fin (s184R sc)} (happ : s184App RF ω u (s184rq sc r)) {i : Fin n × Fin n}
    (hi : i ∈ s062H (s184rq sc) ω u r) : i ∉ s184A RF ω := by
  obtain ⟨a, b⟩ := i
  intro hA
  obtain ⟨a', b', hab, ha, hb⟩ := s184_mem_A.1 hA
  unfold s062H at hi
  unfold s184App at happ
  split_ifs at hi with h
  · obtain ⟨h1, h2⟩ := mem_product.1 hi
    rw [mem_singleton] at h1; subst h1
    have := happ a' ha
    rw [if_pos h] at this
    rw [s184_eq_of_mem hω hb h2] at hab
    exact hab this
  · obtain ⟨h1, h2⟩ := mem_product.1 hi
    rw [mem_singleton] at h2; subst h2
    have := happ b' hb
    rw [if_neg h] at this
    rw [s184_eq_of_mem hω ha h1] at hab
    exact hab this

/-- **The probability of one configuration, from below.** -/
theorem s184_pr_good_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {ε : ℝ} (hε : ∀ r, (1 - p) ^ k (s184rq sc r).1 ≤ ε) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    (1 - p) ^ (s184A RF ω).card * ((1 - ε) ^ (s184R sc * ∑ a, k a) *
        (1 - (s184R sc * ∑ a, k a : ℕ) * ε)) *
      s062e0 (1 - p) k (s184rq sc) ^ (n - ∑ a, k a) ≤ pr p (s184Good RF sc ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set U := s062U ω with hU
  -- the outside part
  let D1 : S062Data n m (s184R sc) :=
    { s := k, a0 := sc.s, rq := s184rq sc, A := s184A RF, Good := s184Good1 RF sc }
  have h1 := s062_pr_good_ge hp hp1 D1 (s184_rq_inj sc) hω ((univ \ U) ×ˢ univ)
    (fun u hu r => mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, hu⟩, mem_univ _⟩)
    (fun ur hur _ => (mem_sdiff.1 (mem_product.1 hur).1).2)
    (fun ur hur => by
      refine Finset.disjoint_left.2 fun i hiA hiH => ?_
      simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
      obtain ⟨a, b⟩ := i
      obtain ⟨a', b', -, ha, hb⟩ := s184_mem_A.1 hiA
      simp only [D1, s062H] at hiH
      split_ifs at hiH
      · obtain ⟨h1, -⟩ := mem_product.1 hiH
        rw [mem_singleton] at h1; subst h1; exact hur (s062_sub_U ω _ ha)
      · obtain ⟨-, h2⟩ := mem_product.1 hiH
        rw [mem_singleton] at h2; subst h2; exact hur (s062_sub_U ω _ hb))
    (fun x => Iff.rfl) hε hε0 hε1
  -- independence of the two parts
  set K1 : Set (Fin n × Fin n) := ↑(s184A RF ω) ∪ {i | i.1 ∉ U ∨ i.2 ∉ U} with hK1
  set K2 : Set (Fin n × Fin n) := {i | i.1 ∈ U ∧ i.2 ∈ U ∧ i ∉ s184A RF ω} with hK2
  have hd1 : DependsOn (s184Good1 RF sc ω) K1 := by
    intro x y hxy
    have hA : ∀ i ∈ s184A RF ω, x i = y i := fun i hi => hxy i (Or.inl hi)
    have hH : ∀ ur ∈ (univ \ U) ×ˢ (univ : Finset (Fin (s184R sc))),
        ∀ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = y i := by
      intro ur hur i hi
      simp only [mem_product, mem_sdiff, mem_univ, true_and, and_true] at hur
      refine hxy i (Or.inr ?_)
      unfold s062H at hi
      split_ifs at hi
      · obtain ⟨h1, -⟩ := mem_product.1 hi; rw [mem_singleton] at h1
        exact Or.inl (h1 ▸ hur)
      · obtain ⟨-, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h2
        exact Or.inr (h2 ▸ hur)
    unfold s184Good1
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => (hA i hi) ▸ h1 i hi, fun ur hur => ?_⟩
      obtain ⟨i, hi, hx⟩ := h2 ur hur
      exact ⟨i, hi, (hH ur hur i hi) ▸ hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => (hA i hi).symm ▸ h1 i hi, fun ur hur => ?_⟩
      obtain ⟨i, hi, hx⟩ := h2 ur hur
      exact ⟨i, hi, (hH ur hur i hi).symm ▸ hx⟩
  have hd2 : DependsOn (s184Inner RF sc ω) K2 := by
    intro x y hxy
    have hH : ∀ ur ∈ s184M RF sc ω, ∀ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = y i := by
      intro ur hur i hi
      obtain ⟨hu, happ⟩ := s184_mem_M.1 hur
      refine hxy i ⟨?_, ?_, s184_H_notA hω happ hi⟩ <;>
      · unfold s062H at hi
        split_ifs at hi
        · obtain ⟨h1, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h1
          first | exact h1 ▸ hu | exact s062_sub_U ω _ h2
        · obtain ⟨h1, h2⟩ := mem_product.1 hi; rw [mem_singleton] at h2
          first | exact h2 ▸ hu | exact s062_sub_U ω _ h1
    unfold s184Inner
    constructor
    · intro h ur hur
      obtain ⟨i, hi, hx⟩ := h ur hur
      exact ⟨i, hi, (hH ur hur i hi) ▸ hx⟩
    · intro h ur hur
      obtain ⟨i, hi, hx⟩ := h ur hur
      exact ⟨i, hi, (hH ur hur i hi).symm ▸ hx⟩
  have hdisj : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    rintro i (hi | hi) ⟨h1, h2, h3⟩
    · exact h3 hi
    · rcases hi with hi | hi
      · exact hi h1
      · exact hi h2
  have hsplit : pr p (s184Good RF sc ω) =
      pr p (s184Good1 RF sc ω) * pr p (s184Inner RF sc ω) := by
    rw [pr_congr (s184_good_iff ω)]
    exact pr_and hd1 hd2 hdisj
  -- the inner part
  have hinner : 1 - (s184R sc * ∑ a, k a : ℕ) * ε ≤ pr p (s184Inner RF sc ω) := by
    have hsub : ∀ x, ¬ s184Inner RF sc ω x → ∃ ur ∈ s184M RF sc ω,
        ∀ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = false := by
      intro x hx
      unfold s184Inner at hx
      push Not at hx
      obtain ⟨ur, hur, h⟩ := hx
      exact ⟨ur, hur, fun i hi => by simpa using h i hi⟩
    have h2 := (pr_mono hp hp1 hsub).trans ((pr_exists_le hp hp1 (s184M RF sc ω)
      (fun ur x => ∀ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = false)).trans
        ((Finset.sum_le_sum (fun ur _ => by
          show pr p (fun x => ∀ i ∈ s062H (s184rq sc) ω ur.1 ur.2, x i = false) ≤ ε
          rw [pr_allFalse, s062_card_H hω]; exact hε ur.2)).trans
          (le_of_eq (by simp : ∑ _ur ∈ s184M RF sc ω, ε = (s184M RF sc ω).card * ε))))
    have hM : ((s184M RF sc ω).card : ℝ) ≤ (s184R sc * ∑ a, k a : ℕ) := by
      have : (s184M RF sc ω).card ≤ (U ×ˢ (univ : Finset (Fin (s184R sc)))).card :=
        card_le_card (filter_subset _ _)
      rw [card_product, card_univ, Fintype.card_fin, hU, s062_card_U hω] at this
      exact_mod_cast this.trans (le_of_eq (mul_comm _ _))
    have h3 := pr_add_not (p := p) (s184Inner RF sc ω)
    have : ((s184M RF sc ω).card : ℝ) * ε ≤ (s184R sc * ∑ a, k a : ℕ) * ε :=
      mul_le_mul_of_nonneg_right hM hε0
    linarith
  -- combine
  rw [hsplit]
  have h1' : q ^ (s184A RF ω).card * (1 - ε) ^ (s184R sc * ∑ a, k a) *
      s062e0 q k (s184rq sc) ^ (n - ∑ a, k a) ≤ pr p (s184Good1 RF sc ω) := h1
  have hnn : 0 ≤ q ^ (s184A RF ω).card * (1 - ε) ^ (s184R sc * ∑ a, k a) *
      s062e0 q k (s184rq sc) ^ (n - ∑ a, k a) := by
    have := s062e0_nonneg hq0 hq1 k (s184rq sc)
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have hi0 : 0 ≤ pr p (s184Inner RF sc ω) := pr_nonneg hp hp1 _
  calc q ^ (s184A RF ω).card * ((1 - ε) ^ (s184R sc * ∑ a, k a) *
        (1 - (s184R sc * ∑ a, k a : ℕ) * ε)) * s062e0 q k (s184rq sc) ^ (n - ∑ a, k a)
      = (q ^ (s184A RF ω).card * (1 - ε) ^ (s184R sc * ∑ a, k a) *
        s062e0 q k (s184rq sc) ^ (n - ∑ a, k a)) * (1 - (s184R sc * ∑ a, k a : ℕ) * ε) := by
        ring
    _ ≤ pr p (s184Good1 RF sc ω) * pr p (s184Inner RF sc ω) := by
        by_cases h0 : 0 ≤ 1 - ((s184R sc * ∑ a, k a : ℕ) : ℝ) * ε
        · exact mul_le_mul h1' hinner h0 (pr_nonneg hp hp1 _)
        · push Not at h0
          have : (q ^ (s184A RF ω).card * (1 - ε) ^ (s184R sc * ∑ a, k a) *
              s062e0 q k (s184rq sc) ^ (n - ∑ a, k a)) *
              (1 - ((s184R sc * ∑ a, k a : ℕ) : ℝ) * ε) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hnn h0.le
          exact this.trans (mul_nonneg (pr_nonneg hp hp1 _) hi0)

end Modal.Random
