import Maths.Random.S184Size
import Maths.Random.S062A30639

/-!
# S184, part 5: the first moment at a fixed `n`

`|A(ω)| = ∑_t k_t k_{Y_t}` (`Y_s = s`, `Y_t` the source of `t`): the forbidden arrows are the
loop of the seed and one own pair per derived point (`s184_card_A`). Hence the lower bound
`E_low ≥ (1 - T²/n) ι ∏_t C(n, k_t) (2^{-k_{Y_t}})^{k_t} · e₀^n` (`s184_Elow_ge`), and the cost
of the outside points `e₀ = ∏ (1 - 2^{-k_t}) ∏_{Y with a D-child} (1 - 2^{-k_Y})`
(`s184_e0_eq`). The regrouping of the exponent (`s184_regroup`): with `h_t = 1 + ln β_{Y_t}`
(for a leaf with `β_Y ≥ 1`: `h_t = β_Y`),
`∑ h_t - ∑_{t critical} β_t - ∑_{Y with a D-child} β_Y = Φ(β)`.
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- The source of `t`, and `s` for the seed. -/
def S184Scheme.Y (sc : S184Scheme m) (t : Fin m) : Fin m := if t = sc.s then sc.s else sc.par t

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

lemma s184_par_par (hsc : S184IsScheme RF sc) {t : Fin m} (ht : t ≠ sc.s) (hp : sc.par t ≠ sc.s) :
    sc.par (sc.par t) ≠ t := by
  intro h
  have h1 := hsc.dep_lt ht
  have h2 := hsc.dep_lt hp
  rw [h] at h2
  omega

/-- **The number of forbidden arrows.** -/
theorem s184_card_A (hsc : S184IsScheme RF sc) {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) : (s184A RF ω).card = ∑ t, k t * k (sc.Y t) := by
  classical
  obtain ⟨hc, hd⟩ := s062_mem_cfg.1 hω
  rw [s184A, card_biUnion]
  swap
  · intro ab _ ab' _ hne
    rw [Function.onFun, disjoint_product]
    by_cases h1 : ab.1 = ab'.1
    · exact Or.inr (hd _ _ fun h2 => hne (Prod.ext h1 h2))
    · exact Or.inl (hd _ _ h1)
  simp only [card_product, hc]
  let i : Fin m × Fin m → Fin m := fun ab =>
    if ab.1 = sc.s ∧ ab.2 = sc.s then sc.s
    else if ab.2 ≠ sc.s ∧ sc.zk ab.2 = false ∧ sc.par ab.2 = ab.1 then ab.2 else ab.1
  let j : Fin m → Fin m × Fin m := fun t =>
    if t = sc.s then (sc.s, sc.s) else if sc.zk t then (t, sc.par t) else (sc.par t, t)
  have hjF : ∀ t, j t ∈ s184F RF := by
    intro t
    simp only [s184F, mem_filter, mem_univ, true_and, j]
    split_ifs with h1 h2
    · exact hsc.seed
    · exact hsc.ownZ h1 h2
    · exact hsc.ownD h1 (by simpa using h2)
  have hleft : ∀ ab ∈ s184F RF, j (i ab) = ab := by
    intro ab hab
    have hab' : ¬ RF (some ab.1) (some ab.2) := by simpa [s184F] using hab
    rcases hsc.absent hab' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [i, j, h1, h2, and_self, ↓reduceIte]; exact Prod.ext h1.symm h2.symm
    · have hn : ¬ (ab.1 = sc.s ∧ ab.2 = sc.s) := fun h => h1 h.2
      have hi : i ab = ab.2 := by
        simp only [i]; rw [if_neg hn, if_pos ⟨h1, h2, h3⟩]
      rw [hi]
      simp only [j, h1, h2, ↓reduceIte, Bool.false_eq_true]
      exact Prod.ext h3 rfl
    · have hn : ¬ (ab.1 = sc.s ∧ ab.2 = sc.s) := fun h => h1 h.1
      have hn2 : ¬ (ab.2 ≠ sc.s ∧ sc.zk ab.2 = false ∧ sc.par ab.2 = ab.1) := by
        rintro ⟨h4, -, h6⟩
        exact s184_par_par hsc h4 (by rw [h6]; exact h1) (by rw [h6, h3])
      have hi : i ab = ab.1 := by
        simp only [i]; rw [if_neg hn, if_neg hn2]
      rw [hi]
      simp only [j, h1, h2, ↓reduceIte]
      exact Prod.ext rfl h3
  have hright : ∀ t, i (j t) = t := by
    intro t
    by_cases ht : t = sc.s
    · simp [i, j, ht]
    · by_cases hz : sc.zk t = true
      · have hn2 : ¬ (sc.par t ≠ sc.s ∧ sc.zk (sc.par t) = false ∧ sc.par (sc.par t) = t) := by
          rintro ⟨h4, -, h6⟩; exact s184_par_par hsc ht h4 h6
        simp [i, j, ht, hz, hn2]
      · have hz' : sc.zk t = false := by simpa using hz
        simp [i, j, ht, hz']
  have hjk : ∀ t, k (j t).1 * k (j t).2 = k t * k (sc.Y t) := by
    intro t
    by_cases ht : t = sc.s
    · simp [j, S184Scheme.Y, ht]
    · by_cases hz : sc.zk t = true
      · simp [j, S184Scheme.Y, ht, hz]
      · simp [j, S184Scheme.Y, ht, hz, mul_comm]
  refine Finset.sum_nbij' i j (fun _ _ => mem_univ _) (fun t _ => hjF t) hleft
    (fun t _ => hright t) fun ab hab => ?_
  have := hjk (i ab)
  rw [hleft ab hab] at this
  exact this

/-- The cost of the outside points: the requirements by kind. -/
lemma s184_sum_rq (f : Fin m × Bool → ℝ) :
    ∑ r, f (s184rq sc r) = ∑ t, f (t, true) + ∑ t, (if sc.HasD t then f (t, false) else 0) := by
  classical
  rw [show (∑ r, f (s184rq sc r)) = ∑ tb : S184Req sc, f tb.1 from
    Fintype.sum_equiv (Fintype.equivFin (S184Req sc)).symm _ _ fun r => rfl]
  rw [show (∑ tb : S184Req sc, f tb.1) =
      ∑ tb ∈ (univ : Finset (Fin m × Bool)).filter (fun tb => tb.2 = true ∨ sc.HasD tb.1),
        f tb from (Finset.sum_subtype _ (fun tb => by simp) f).symm]
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : sc.HasD t <;> simp [h, add_comm]

lemma s184_e0_eq (k : Fin m → ℕ) (q : ℝ) :
    s062e0 q k (s184rq sc) = (∏ t, (1 - q ^ k t)) *
      ∏ t, (if sc.HasD t then 1 - q ^ k t else 1) := by
  classical
  unfold s062e0
  rw [show (∏ r, (1 - q ^ k (s184rq sc r).1)) = ∏ tb : S184Req sc, (1 - q ^ k tb.1.1) from
    Fintype.prod_equiv (Fintype.equivFin (S184Req sc)).symm _ _ fun r => rfl]
  rw [show (∏ tb : S184Req sc, (1 - q ^ k tb.1.1)) =
      ∏ tb ∈ (univ : Finset (Fin m × Bool)).filter (fun tb => tb.2 = true ∨ sc.HasD tb.1),
        (1 - q ^ k tb.1) from
        (Finset.prod_subtype _ (fun tb => by simp) (fun tb : Fin m × Bool => 1 - q ^ k tb.1)).symm]
  rw [Finset.prod_filter, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fintype.prod_bool]
  by_cases h : sc.HasD t <;> simp [h, mul_comm]

/-- **The first moment, from below, at a fixed `n`.** -/
lemma s184_Elow_ge (hsc : S184IsScheme RF sc) {k : Fin m → ℕ} (hn : 1 ≤ n)
    (ht2 : ((∑ t, k t : ℕ) : ℝ) ^ 2 ≤ n) {ι : ℝ} (hι : 0 ≤ ι) :
    (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι *
      (∏ t, (n.choose (k t) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k (sc.Y t)) ^ k t) *
      s062e0 (1 - 1 / 2) k (s184rq sc) ^ n ≤
      s062Elow (1 / 2) (s184D RF sc n k) (∑ t, k t * k (sc.Y t)) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q k (s184rq sc)
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge k hn
  unfold s062Elow
  have hα : q ^ (∑ t, k t * k (sc.Y t)) = ∏ t, (q ^ k (sc.Y t)) ^ k t := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← pow_mul, mul_comm]
  have hsum : ∑ a, (k a : ℝ) = ((∑ t, k t : ℕ) : ℝ) := by push_cast; rfl
  rw [hsum] at hcfg
  have hD : (s184D RF sc n k).s = k := rfl
  rw [hD, hα]
  have he : e0 ^ n ≤ e0 ^ (n - ∑ t, k t) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  have hP : 0 ≤ ∏ t, (q ^ k (sc.Y t)) ^ k t := by positivity
  have hprod : ∏ t, (n.choose (k t) : ℝ) * (q ^ k (sc.Y t)) ^ k t =
      (∏ t, (n.choose (k t) : ℝ)) * ∏ t, (q ^ k (sc.Y t)) ^ k t := Finset.prod_mul_distrib
  rw [hprod]
  calc (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι *
        ((∏ t, (n.choose (k t) : ℝ)) * ∏ t, (q ^ k (sc.Y t)) ^ k t) * e0 ^ n
      = ((∏ t, (n.choose (k t) : ℝ)) * (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n)) *
          ((∏ t, (q ^ k (sc.Y t)) ^ k t) * ι * e0 ^ n) := by ring
    _ ≤ _ := by
        refine mul_le_mul hcfg ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (by positivity)

/-! ## The regrouping of the exponent -/

/-- Children of a kind, by their source. -/
lemma s184_sum_child (hsc : S184IsScheme RF sc) (z : Bool) (f : Fin m → ℝ) :
    ∑ t, (if t ≠ sc.s ∧ sc.zk t = z then f (sc.par t) else 0) =
      ∑ c, (if ∃ u, u ≠ sc.s ∧ sc.par u = c ∧ sc.zk u = z then f c else 0) := by
  classical
  rw [← Finset.sum_fiberwise univ sc.par]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : ∃ u, u ≠ sc.s ∧ sc.par u = c ∧ sc.zk u = z
  · rw [if_pos h]
    obtain ⟨u, hu, hpu, hzu⟩ := h
    rw [Finset.sum_eq_single u]
    · simp [hu, hzu, hpu]
    · intro t ht htu
      simp only [mem_filter, mem_univ, true_and] at ht
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact htu (hsc.uniq h1 hu (ht.trans hpu.symm) (h2.trans hzu.symm))
    · intro hu'; simp [hpu] at hu'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨t, h1, ht, h2⟩

/-- The exponent of a cluster. -/
noncomputable def s184h (sc : S184Scheme m) (β : Fin m → ℝ) (t : Fin m) : ℝ :=
  if sc.Crit t then 1 + Real.log (β (sc.Y t))
  else if β (sc.par t) < 1 then 1 + Real.log (β (sc.par t)) else β (sc.par t)

/-- **The regrouping**: the Poisson pairing of Lemma B. -/
theorem s184_regroup (hsc : S184IsScheme RF sc) (β : Fin m → ℝ) :
    ∑ t, s184h sc β t - ∑ t, (if sc.Crit t then β t else 0) -
      ∑ t, (if sc.HasD t then β t else 0) = s184Phi sc β := by
  classical
  have hcrit : ∀ t, sc.HasZ t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hs : sc.Crit sc.s := Or.inl rfl
  -- the β of the critical points with a Z-child and with a D-child
  have hZ := s184_sum_child hsc true β
  have hD := s184_sum_child hsc false β
  have e1 : ∑ t, (if sc.Crit t then β t else 0) =
      ∑ t, (if sc.HasZ t then β t else 0) +
        ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : sc.HasZ t
    · simp [h1, hcrit t h1]
    · by_cases h2 : sc.Crit t <;> simp [h1, h2]
  have eZ : ∑ t, (if sc.HasZ t then β t else 0) =
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = true then β (sc.par t) else 0) := hZ.symm
  have eD : ∑ t, (if sc.HasD t then β t else 0) =
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = false then β (sc.par t) else 0) := hD.symm
  have epar : ∑ t, (if t ≠ sc.s ∧ sc.zk t = true then β (sc.par t) else 0) +
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = false then β (sc.par t) else 0) =
      ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases h : sc.zk t <;> by_cases ht : t = sc.s <;> simp [h, ht]
  -- the sum of `h`
  have eh : ∑ t, s184h sc β t - ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) =
      (1 + Real.log (β sc.s)) +
        ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
        ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then s184ell (β (sc.par t)) else 0) := by
    have hpt : ∀ t, s184h sc β t - (if t ≠ sc.s then β (sc.par t) else 0) =
        (if t = sc.s then 1 + Real.log (β sc.s) else 0) +
        (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
        (if t ≠ sc.s ∧ ¬ sc.Crit t then s184ell (β (sc.par t)) else 0) := by
      intro t
      by_cases ht : t = sc.s
      · subst ht; simp [s184h, S184Scheme.Y, hs]
      · by_cases hc : sc.Crit t
        · simp [s184h, S184Scheme.Y, ht, hc]
        · simp only [s184h, hc, ht, s184ell, ne_eq, not_false_eq_true, ↓reduceIte, and_true,
            and_false, true_and, zero_add]
          split_ifs <;> ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun t _ => hpt t,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  unfold s184Phi
  rw [e1, eZ, eD]
  linarith [eh, epar]

end Modal.Random
