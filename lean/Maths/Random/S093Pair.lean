import Maths.Random.S093Prob

/-!
# S93, part 3: the probability of a pair of configurations (the book's Lemma B)

Row by row: for a point of `S ∪ S'` keep only the prescribed arrows of both,
`Pr ≤ 2^{-|C_u ∪ C'_u|}`; for a point outside, `Pr(E ∧ E') ≤ Pr(E) Pr(E') (1 + 2 Pr(¬E ∧ ¬E'))`
and `Pr(¬E ∧ ¬E') ≤ δ = ∑_{X, X'} 2^{-|X ∪ X'|}`. So (`s093_pr_pair_le`)
`Pr(H_ω ∧ H_ω') ≤ π π' 2^{∑_u |C_u ∩ C'_u|} (h₀^{-2})^{|S ∪ S'|} (1 + 2δ)^n`,
`h₀ = (1 - 2^{-q})³`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- `δ = ∑_{X ∈ {R,Q,T}, X' ∈ {R',Q',T'}} 2^{-|X ∪ X'|}`. -/
noncomputable def s093δ (ω ω' : Fin 4 → Finset (Fin n)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (1 / 2 : ℝ) ^ (s093X ω i ∪ s093X ω' j).card

/-- `Pr(A ∧ B) ≤ Pr(A) Pr(B) + Pr(¬A ∧ ¬B)`. -/
lemma s093_pr_and_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr (1 / 2 : ℝ) (fun x => A x ∧ B x) ≤
      pr (1 / 2 : ℝ) A * pr (1 / 2 : ℝ) B + pr (1 / 2 : ℝ) (fun x => ¬ A x ∧ ¬ B x) := by
  have h := s200_pr_not_not (p := (1 / 2 : ℝ)) A B
  have hA := pr_add_not (p := (1 / 2 : ℝ)) A
  have hB := pr_add_not (p := (1 / 2 : ℝ)) B
  have hA' := pr_nonneg (ι := ι) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (fun x => ¬ A x)
  have hB' := pr_nonneg (ι := ι) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (fun x => ¬ B x)
  nlinarith [mul_nonneg hA' hB']

variable {q t t' : ℕ} {ω ω' : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- Outside `S`, the row event is the three hits. -/
lemma s093_row_out (hu : u ∉ s062U ω) (x : Fin n × Fin n → Bool) :
    s093Row β ω u x ↔ ∀ i : Fin 3, ¬ s200N u (s093X ω i) x := by
  have h1 : u ∉ ω 1 := fun h => hu (s093_mem_S h)
  have h2 : u ∉ ω 2 := fun h => hu (s093_mem_S h)
  have h3 : u ∉ ω 3 := fun h => hu (s093_mem_S h)
  have hI : s093I ω u = univ := by ext i; simp [s093I, h1, h2, h3]
  unfold s093Row s093Pat s093Req
  rw [s093_C_out hu, hI]
  simp

lemma s093_pr_notnot_le (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') :
    pr (1 / 2 : ℝ) (fun x => ¬ s093Row β ω u x ∧ ¬ s093Row β ω' u x) ≤ s093δ ω ω' := by
  have hsub : ∀ x : Fin n × Fin n → Bool, (¬ s093Row β ω u x ∧ ¬ s093Row β ω' u x) →
      ∃ ij ∈ (univ : Finset (Fin 3 × Fin 3)), s200N u (s093X ω ij.1 ∪ s093X ω' ij.2) x := by
    intro x ⟨h1, h2⟩
    rw [s093_row_out β hu] at h1
    rw [s093_row_out β hu'] at h2
    push Not at h1 h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    exact ⟨(i, j), mem_univ _, s200_N_union.2 ⟨hi, hj⟩⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  refine (pr_exists_le (by norm_num) (by norm_num) _ _).trans (le_of_eq ?_)
  rw [s093δ, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun ij _ => s073_pr_N u _

/-- **One row of a pair outside `S ∪ S'`.** -/
lemma s093_pr_row_out (hu : u ∉ s062U ω) (hu' : u ∉ s062U ω') {δ : ℝ}
    (hδ : s093δ ω ω' ≤ δ)
    (hhalf : 1 / 2 ≤ pr (1 / 2 : ℝ) (s093Row β ω u) * pr (1 / 2 : ℝ) (s093Row β ω' u)) :
    pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) ≤
      pr (1 / 2 : ℝ) (s093Row β ω u) * pr (1 / 2 : ℝ) (s093Row β ω' u) * (1 + 2 * δ) := by
  have h1 := s093_pr_and_le (s093Row β ω u) (s093Row β ω' u)
  have h2 := s093_pr_notnot_le β hu hu'
  have h3 := pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x => ¬ s093Row β ω u x ∧ ¬ s093Row β ω' u x)
  have hδ0 : 0 ≤ δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hhalf hδ0]

/-- **One row of a pair inside `S ∪ S'`.** -/
lemma s093_pr_row_in (u : Fin n) :
    pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) ≤
      (1 / 2 : ℝ) ^ (s093C ω u).card * (1 / 2 : ℝ) ^ (s093C ω' u).card *
        2 ^ (s093C ω u ∩ s093C ω' u).card := by
  have h := s073_pr_pat_two u (s093C ω u) (s093C ω' u) (s093val β ω u) (s093val β ω' u)
  have h1 : pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) ≤
      (1 / 2 : ℝ) ^ (s093C ω u ∪ s093C ω' u).card :=
    (pr_mono (by norm_num) (by norm_num) fun x hx => ⟨hx.1.1, hx.2.1⟩).trans h
  refine h1.trans (le_of_eq ?_)
  have hc := card_union_add_card_inter (s093C ω u) (s093C ω' u)
  have e : (1 / 2 : ℝ) ^ (s093C ω u ∪ s093C ω' u).card * (1 / 2 : ℝ) ^
      (s093C ω u ∩ s093C ω' u).card = (1 / 2 : ℝ) ^ (s093C ω u).card *
      (1 / 2 : ℝ) ^ (s093C ω' u).card := by rw [← pow_add, ← pow_add, hc]
  have e2 : (1 / 2 : ℝ) ^ (s093C ω u ∩ s093C ω' u).card *
      2 ^ (s093C ω u ∩ s093C ω' u).card = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (s093C ω u ∪ s093C ω' u).card
      = (1 / 2 : ℝ) ^ (s093C ω u ∪ s093C ω' u).card * ((1 / 2 : ℝ) ^
          (s093C ω u ∩ s093C ω' u).card * 2 ^ (s093C ω u ∩ s093C ω' u).card) := by
        rw [e2, mul_one]
    _ = _ := by rw [← mul_assoc, e]

/-- **The book's Lemma B.** -/
theorem s093_pr_pair_le (hω : ω ∈ s062Cfg n (s093sz q t)) (hω' : ω' ∈ s062Cfg n (s093sz q t'))
    (hq : 4 ≤ q) (ht : q ≤ t) (ht' : q ≤ t') {δ : ℝ} (hδ : s093δ ω ω' ≤ δ) (hδ0 : 0 ≤ δ) :
    pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) ≤
      s093pi n q t * s093pi n q t' * 2 ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) *
        (((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹ ^ (s062U ω ∪ s062U ω').card * (1 + 2 * δ) ^ n := by
  set h₀ := (1 - (1 / 2 : ℝ) ^ q) ^ 3 with hh₀
  have hq16 : (1 / 2 : ℝ) ^ q ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ q ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = 1 / 16 := by norm_num
  have hh₀ge : 3 / 4 ≤ h₀ := by
    rw [hh₀]
    have : (15 / 16 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ q := by linarith
    calc (3 / 4 : ℝ) ≤ (15 / 16) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 3
  have hX : ∀ (s : ℕ) (ν : Fin 4 → Finset (Fin n)), ν ∈ s062Cfg n (s093sz q s) → q ≤ s →
      ∀ i, q ≤ (s093X ν i).card := fun s ν hν hs i => by
    fin_cases i
    · show q ≤ (ν 1).card; rw [s093_card hν]; simp [s093sz]
    · show q ≤ (ν 2).card; rw [s093_card hν]; simp [s093sz]
    · show q ≤ (ν 3).card; rw [s093_card hν]; simpa [s093sz] using hs
  have hh : ∀ u, h₀ ≤ s093h ω u := s093_h_ge (hX t ω hω ht)
  have hh' : ∀ u, h₀ ≤ s093h ω' u := s093_h_ge (hX t' ω' hω' ht')
  have hpos : 0 < h₀ := by linarith
  -- rows
  have hdep : ∀ u, DependsOn (fun x => s093Row β ω u x ∧ s093Row β ω' u x) {i | i.1 = u} :=
    fun u => ((s093_dep_Row β u).and (s093_dep_Row β u)).mono fun i h => by
      rcases h with h | h <;> exact h
  have hH : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093H β ω' x) =
      ∏ u, pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) := by
    rw [← s073_pr_rows _ hdep]
    exact pr_congr fun x => ⟨fun h u => ⟨h.1 u, h.2 u⟩, fun h => ⟨fun u => (h u).1,
      fun u => (h u).2⟩⟩
  set D := s062U ω ∪ s062U ω' with hD
  set g : Fin n → ℝ := fun u => if u ∈ D then
    2 ^ (s093C ω u ∩ s093C ω' u).card * (h₀ ^ 2)⁻¹ else 1 + 2 * δ with hg
  have hrow : ∀ u, pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) ≤
      ((1 / 2 : ℝ) ^ (s093C ω u).card * s093h ω u) *
        ((1 / 2 : ℝ) ^ (s093C ω' u).card * s093h ω' u) * g u := by
    intro u
    by_cases hu : u ∈ D
    · simp only [hg, hu, ite_true]
      refine (s093_pr_row_in β u).trans ?_
      have h1 := hh u; have h2 := hh' u
      have hp1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s093C ω u).card := by positivity
      have hp2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s093C ω' u).card := by positivity
      have hp3 : (0 : ℝ) ≤ 2 ^ (s093C ω u ∩ s093C ω' u).card := by positivity
      have hhh : 1 ≤ s093h ω u * s093h ω' u * (h₀ ^ 2)⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity), one_mul, sq]
        exact mul_le_mul h1 h2 hpos.le (by linarith)
      calc (1 / 2 : ℝ) ^ (s093C ω u).card * (1 / 2 : ℝ) ^ (s093C ω' u).card *
            2 ^ (s093C ω u ∩ s093C ω' u).card
          ≤ (1 / 2 : ℝ) ^ (s093C ω u).card * (1 / 2 : ℝ) ^ (s093C ω' u).card *
            2 ^ (s093C ω u ∩ s093C ω' u).card * (s093h ω u * s093h ω' u * (h₀ ^ 2)⁻¹) :=
            le_mul_of_one_le_right (by positivity) hhh
        _ = _ := by ring
    · simp only [hg, hu, ite_false]
      rw [hD, mem_union, not_or] at hu
      have e1 := s093_pr_row β hω u
      have e2 := s093_pr_row β hω' u
      rw [← e1, ← e2]
      refine s093_pr_row_out β hu.1 hu.2 hδ ?_
      rw [e1, e2, s093_C_out hu.1, s093_C_out hu.2]
      have h1 := hh u; have h2 := hh' u
      simp only [card_empty, pow_zero, one_mul]
      nlinarith
  rw [hH]
  have hstep : ∏ u, pr (1 / 2 : ℝ) (fun x => s093Row β ω u x ∧ s093Row β ω' u x) ≤
      s093pi n q t * s093pi n q t' * ∏ u, g u := by
    rw [← s093_pr_H_eq β hω, ← s093_pr_H_eq β hω', s093_pr_H β hω, s093_pr_H β hω',
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun u _ => pr_nonneg (by norm_num) (by norm_num) _)
      fun u _ => hrow u
  refine hstep.trans ?_
  rw [mul_assoc (s093pi n q t * s093pi n q t'), mul_assoc (s093pi n q t * s093pi n q t')]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (s093pi_nonneg _ _ _) (s093pi_nonneg _ _ _))
  -- the product of the `g u`
  rw [hg, Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ u ∈ univ.filter (fun u => u ∈ D), (s093C ω u ∩ s093C ω' u).card =
      ∑ u, (s093C ω u ∩ s093C ω' u).card := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [hD, mem_union, not_or] at hu
    simp [s093_C_out hu.1]
  have hcD : (univ.filter fun u => u ∈ D).card = D.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcO : (univ.filter fun u => u ∉ D).card ≤ n := by
    simpa using Finset.card_filter_le (univ : Finset (Fin n)) fun u => u ∉ D
  rw [hsum, hcD]
  have h1 : (1 + 2 * δ) ^ (univ.filter fun u => u ∉ D).card ≤ (1 + 2 * δ) ^ n :=
    pow_le_pow_right₀ (by linarith) hcO
  have h2 : (0 : ℝ) ≤ 2 ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) * ((h₀ ^ 2)⁻¹) ^ D.card := by
    positivity
  calc 2 ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) * ((h₀ ^ 2)⁻¹) ^ D.card *
        (1 + 2 * δ) ^ (univ.filter fun u => u ∉ D).card
      ≤ 2 ^ (∑ u, (s093C ω u ∩ s093C ω' u).card) * ((h₀ ^ 2)⁻¹) ^ D.card * (1 + 2 * δ) ^ n :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring

end Modal.Random
