import Maths.Random.S062Asym

/-!
# S062: the probability of one configuration from its requirement sets

If `G_ω` says that the forbidden arrows `A ω` are absent and that for every `(u, r)` in a set
`J` the point `u` meets requirement `r` (an arrow from `u` into `ω (rq r).1`, or from it to
`u`), where every outside point has all `R` requirements and column requirements belong only to
outside points, then `Pr(G_ω) ≥ q^{|A|} (1 - ε)^{R t} e₀^{n-t}` (`s062_pr_good_ge`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The requirement sets of different slots are disjoint. -/
lemma s062_H_disj' {s : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq) (J : Finset (Fin n × Fin R))
    (hcol : ∀ ur ∈ J, (rq ur.2).2 = false → ur.1 ∉ s062U ω) :
    ∀ ur ∈ J, ∀ ur' ∈ J, ur ≠ ur' → Disjoint (s062H rq ω ur.1 ur.2) (s062H rq ω ur'.1 ur'.2) := by
  rintro ⟨u, r⟩ hur ⟨u', r'⟩ hur' hne
  have hd := (s062_mem_cfg.1 hω).2
  have hc := hcol _ hur
  have hc' := hcol _ hur'
  simp only at hc hc'
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  unfold s062H at h1 h2
  rcases e1 : rq r with ⟨a1, b1⟩
  rcases e2 : rq r' with ⟨a2, b2⟩
  have hu : b1 = false → u ∉ s062U ω := fun h => hc (by rw [e1, h])
  have hu' : b2 = false → u' ∉ s062U ω := fun h => hc' (by rw [e2, h])
  rw [e1] at h1
  rw [e2] at h2
  simp only at h1 h2
  cases b1 <;> cases b2 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mem_product, mem_singleton] at h1 h2
  · -- two columns
    obtain ⟨h1a, rfl⟩ := h1
    obtain ⟨h2a, e⟩ := h2
    subst e
    have hr : r ≠ r' := fun h => hne (by rw [h])
    have ha : a1 ≠ a2 := fun h => hr (hrq (by rw [e1, e2, h]))
    exact Finset.disjoint_left.1 (hd a1 a2 ha) h1a h2a
  · -- a column and a row
    obtain ⟨-, e1'⟩ := h1
    obtain ⟨-, h2b⟩ := h2
    exact hu rfl (s062_mem_U.2 ⟨a2, e1' ▸ h2b⟩)
  · obtain ⟨-, h1b⟩ := h1
    obtain ⟨-, e2'⟩ := h2
    exact hu' rfl (s062_mem_U.2 ⟨a1, e2' ▸ h1b⟩)
  · -- two rows
    obtain ⟨rfl, h1b⟩ := h1
    obtain ⟨e, h2b⟩ := h2
    subst e
    have hr : r ≠ r' := fun h => hne (by rw [h])
    have ha : a1 ≠ a2 := fun h => hr (hrq (by rw [e1, e2, h]))
    exact Finset.disjoint_left.1 (hd a1 a2 ha) h1b h2b

/-- **The probability of one configuration, from below.** -/
theorem s062_pr_good_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (D : S062Data n m R)
    (hrq : Function.Injective D.rq) {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n D.s)
    (J : Finset (Fin n × Fin R)) (hJ : ∀ u, u ∉ s062U ω → ∀ r, (u, r) ∈ J)
    (hcol : ∀ ur ∈ J, (D.rq ur.2).2 = false → ur.1 ∉ s062U ω)
    (hA : ∀ ur ∈ J, Disjoint (D.A ω) (s062H D.rq ω ur.1 ur.2))
    (hgood : ∀ x, D.Good ω x ↔ (∀ i ∈ D.A ω, x i = false) ∧
      ∀ ur ∈ J, ∃ i ∈ s062H D.rq ω ur.1 ur.2, x i = true)
    {ε : ℝ} (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - p) ^ (D.A ω).card * (1 - ε) ^ (R * ∑ a, D.s a) *
      s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤ pr p (D.Good ω) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set f : Fin n × Fin R → ℝ := fun ur => 1 - q ^ (s062H D.rq ω ur.1 ur.2).card
  have hpr : pr p (D.Good ω) = q ^ (D.A ω).card * ∏ ur ∈ J, f ur := by
    rw [pr_congr hgood, pr_req (D.A ω) J (fun ur => s062H D.rq ω ur.1 ur.2) hA
      (s062_H_disj' hω hrq J hcol)]
  rw [hpr, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  have hf : ∀ ur, f ur = 1 - q ^ D.s (D.rq ur.2).1 := fun ur => by
    simp only [f, s062_card_H hω]
  have hf0 : ∀ ur, 0 ≤ f ur := fun ur => by
    rw [hf]; have := pow_le_one₀ hq0 hq1 (n := D.s (D.rq ur.2).1); linarith
  have hfε : ∀ ur, 1 - ε ≤ f ur := fun ur => by rw [hf]; linarith [hε ur.2]
  have hε0' : 0 ≤ 1 - ε := by linarith
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun ur => ur.1 ∈ s062U ω)]
  have hcard : (J.filter (fun ur => ur.1 ∈ s062U ω)).card ≤ R * ∑ a, D.s a := by
    calc (J.filter (fun ur => ur.1 ∈ s062U ω)).card
        ≤ (s062U ω ×ˢ (univ : Finset (Fin R))).card := card_le_card fun ur h => by
          simp only [mem_filter] at h; simp [h.2]
      _ = R * ∑ a, D.s a := by
          rw [card_product, s062_card_U hω, card_univ, Fintype.card_fin, mul_comm]
  have hin : (1 - ε) ^ (R * ∑ a, D.s a) ≤ ∏ ur ∈ J.filter (fun ur => ur.1 ∈ s062U ω), f ur := by
    calc (1 - ε) ^ (R * ∑ a, D.s a) ≤ (1 - ε) ^ (J.filter (fun ur => ur.1 ∈ s062U ω)).card :=
          pow_le_pow_of_le_one hε0' (by linarith) hcard
      _ = ∏ _ur ∈ J.filter (fun ur => ur.1 ∈ s062U ω), (1 - ε) := (prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hε0') fun ur _ => hfε ur
  have hout : ∏ ur ∈ J.filter (fun ur => ur.1 ∉ s062U ω), f ur =
      s062e0 q D.s D.rq ^ (n - ∑ a, D.s a) := by
    have e : J.filter (fun ur => ur.1 ∉ s062U ω) = (univ \ s062U ω) ×ˢ (univ : Finset (Fin R)) := by
      ext ⟨u, r⟩
      simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and, and_true]
      exact ⟨fun h => h.2, fun h => ⟨hJ u h r, h⟩⟩
    rw [e, Finset.prod_product]
    have hcardV : (univ \ s062U ω).card = n - ∑ a, D.s a := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, s062_card_U hω]
    have hrow : ∀ u, ∏ r, f (u, r) = s062e0 q D.s D.rq := fun u => by
      simp only [hf]; rfl
    rw [Finset.prod_congr rfl fun u _ => hrow u, prod_const, hcardV]
  rw [hout]
  exact mul_le_mul_of_nonneg_right hin (pow_nonneg (s062e0_nonneg hq0 hq1 _ _) _)

end Modal.Random
