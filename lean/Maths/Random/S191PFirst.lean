import Maths.Random.S191BMain
import Maths.Random.S185PFirst

/-!
# S191P, part 1: the first moment of Theorem 191 with leaf groups in every regime (Lemma B)

Monograph chapter 6 (`\stno{191}`, Theorem 6.63), statement file
`191-determined-schemes-with-a-pair-root.md`.

As `S191BFirst`, but with the sizes of `S185P` for the plain encoding `sc = s191bSc S`
(`s185pk`: Theorem 184's at the critical points, `⌈r (L + log₂ L)⌉` or `⌊β_Y L⌋` at a leaf
standing for a group of `r` leaves; facts `S185PFacts`). With `G'_t = C(n, k_t) 2^{-k_{Y'_t} k_t}`:

* `s191p_Elow_prod`: `E_low ≥ ¼ ∏_t G'_t exp(-(L ∑_{crit} β + L ∑_{D-parent} β + 2m) - 1)`;
* `s191p_G_root`: the root clusters, `G'_{s1} ≥ e^{L(1 + ln β_{s2}) - err}` and symmetrically;
  the other clusters by `s185p_G_ge` (the Poisson bound with `ℓ_r` for a group);
* `s191p_Xi_ge`: the unregrouped exponent is at least `Φ_r,sc(β) + bonus` (`s185pPhi` of the
  encoding: the book's `Φ` of Theorem 191 with `ℓ_r` once per group);
* `s191p_Elow_Phi`: `E_low ≥ ¼ e^{L (Φ_r,sc + bonus) - m err - 2m - 1}`;
* `s191p_Elow_Tk`: `E_low ≥ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} e^{-C L}`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m n : ℕ}

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- `err ≤ err_r`. -/
lemma s191p_err_le (a : Fin m → ℝ) (r : Fin m → ℕ) {L : ℝ} (hL : 1 ≤ L) :
    s184err a L ≤ s185perr a r L := by
  unfold s185perr
  have hR0 := s185p_R_nonneg r
  have hA1 := s184_A_pos a
  have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL
  have : 0 ≤ (s185pR r * Real.logb 2 L + 1) * (2 * s185pR r * (2 : ℝ) ^ s184Aa a) := by
    positivity
  have hK0 : 0 ≤ s185pKk a r := by unfold s185pKk; positivity
  have : 0 ≤ Real.log (s185pKk a r + 1) := Real.log_nonneg (by linarith)
  linarith

/-- **`E_low ≥ ¼ ∏ G'_t e^{-cost - 1}`** with the sizes of `S185P`. -/
theorem s191p_Elow_prod {a : Fin m → ℝ} {r : Fin m → ℕ} (F : S185PFacts (s191bSc S) a r n)
    {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk (s191bSc S) a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk (s191bSc S) a r n t) ^ 2 ≤ 1) :
    1 / 4 * (∏ t, s191bG S n (s185pk (s191bSc S) a r n) t) *
      Real.exp (-(s059L n * ∑ t, (if (s191bSc S).Crit t then s184β a t n else 0) +
          s059L n * ∑ t, (if (s191bSc S).HasD t then s184β a t n else 0) + 2 * m) - 1) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s185pk (s191bSc S) a r n))
        (∑ t, s185pk (s191bSc S) a r n t * s185pk (s191bSc S) a r n (s191bY S t)) ι := by
  set sc := s191bSc S
  set k := s185pk sc a r n
  have hn : 1 ≤ n := F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht2' : ((∑ t, k t : ℕ) : ℝ) ^ 2 ≤ n := by linarith
  have h := s191b_Elow_ge (RF := RF) (S := S) (k := k) hn ht2' (by linarith : (0 : ℝ) ≤ ι)
  refine le_trans ?_ h
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hP : ∏ t, (n.choose (k t) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k (s191bY S t)) ^ k t =
      ∏ t, s191bG S n k t := by
    rw [hq]; rfl
  rw [hP]
  have he0 := s185p_e0_pow_ge F
  have hcost := s185p_cost_le F
  set X := ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ k t +
    ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ k t else 0)
  set Y := 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k t) ^ 2
  set C := s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  have hfr : 1 / 2 ≤ 1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n := by
    have : ((∑ t, k t : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  have hP0 : 0 ≤ ∏ t, s191bG S n k t := Finset.prod_nonneg fun t _ => s191bG_nonneg S n k t
  have hexp : Real.exp (-C - 1) ≤ s062e0 (1 - 1 / 2) k (s184rq sc) ^ n :=
    le_trans (Real.exp_le_exp.2 (by linarith)) he0
  calc 1 / 4 * (∏ t, s191bG S n k t) * Real.exp (-C - 1)
      ≤ ((1 / 2) * (1 / 2)) * (∏ t, s191bG S n k t) *
          s062e0 (1 - 1 / 2) k (s184rq sc) ^ n := by
        have := mul_le_mul_of_nonneg_left hexp hP0
        nlinarith
    _ ≤ (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι * (∏ t, s191bG S n k t) *
          s062e0 (1 - 1 / 2) k (s184rq sc) ^ n := by
        have h1 : (1 / 2) * (1 / 2) ≤ (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι :=
          mul_le_mul hfr hι (by norm_num) (by linarith)
        have h2 : 0 ≤ (∏ t, s191bG S n k t) * s062e0 (1 - 1 / 2) k (s184rq sc) ^ n :=
          mul_nonneg hP0 (pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _)
        nlinarith

omit [DecidableRel RF] in
/-- **A root cluster**: `(r₀, r₀') = (s1, s2)` or `(s2, s1)`. -/
lemma s191p_G_root {a : Fin m → ℝ} {r : Fin m → ℕ} (F : S185PFacts (s191bSc S) a r n)
    {r₀ r₀' : Fin m} (hr : (s191bSc S).Crit r₀) (hr' : (s191bSc S).Crit r₀')
    (hY : s191bY S r₀ = r₀') :
    Real.exp (s059L n * (1 + Real.log (s184β a r₀' n)) - s185perr a r (s059L n)) ≤
      s191bG S n (s185pk (s191bSc S) a r n) r₀ := by
  set sc := s191bSc S
  set L := s059L n with hL
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set A := s184Aa a
  set B := s184Bb a
  have hB0 : 0 ≤ B := by unfold B s184Bb; linarith [s184_A_pos a]
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hA1 : 1 ≤ A := s184_A_pos a
  have hk1 := F.k1 r₀
  have hkn := F.k2n r₀
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨hb1, hb2⟩ := F.crit_β _ hr'
  have hβ : 0 < s184β a r₀' n := s184_β_pos hb1
  have hB := s184_abs_log_le hb1 hb2 (s184_abs_le_A a _)
  obtain ⟨hkL, hD⟩ := F.crit_L r₀ hr
  have h := s184_G_crit (x := (1 / 2 : ℝ) ^ s185pk sc a r n r₀') (by positivity) hk1 hkn hβ
    (F.crit_nx _ hr') hkL hD hB
  unfold s191bG
  rw [hY]
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have hlog : Real.log (2 * Real.exp 1 * L) ≤
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) :=
    Real.log_le_log (by positivity) (by gcongr; nlinarith)
  have he := s191p_err_le a r hL1
  have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
  have h3 : Real.logb 2 L * B + A * B + B + 3 +
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) ≤ s185perr a r L := by
    refine le_trans (le_of_eq ?_) he
    unfold s184err; simp only [B, A]; ring
  simp only [B, s184Bb] at this h3 ⊢
  nlinarith

/-- The exponents `h'`: the other root's `1 + ln β` at a root, `s185ph` elsewhere. -/
noncomputable def s191ph (S : S191Scheme m) (r : Fin m → ℕ) (β : Fin m → ℝ) (t : Fin m) : ℝ :=
  if t = S.s1 then 1 + Real.log (β S.s2) else if t = S.s2 then 1 + Real.log (β S.s1)
  else s185ph (s191bSc S) r β t

omit [DecidableRel RF] in
/-- **All clusters**: `∏ G'_t ≥ exp ∑ (L h'_t - err_r)`. -/
lemma s191p_prod_G_ge (hV : s191Valid RF S) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) (F : S185PFacts (s191bSc S) a r n) :
    Real.exp (∑ t, (s059L n * s191ph S r (fun c => s184β a c n) t - s185perr a r (s059L n))) ≤
      ∏ t, s191bG S n (s185pk (s191bSc S) a r n) t := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => ?_
  have hne := s191b_ne hV
  by_cases h1 : t = S.s1
  · subst h1
    have := s191p_G_root F (s191b_crit_s1 (S := S)) (s191b_crit_s2 hV) (by simp [s191bY])
    simpa [s191ph] using this
  by_cases h2 : t = S.s2
  · subst h2
    have := s191p_G_root F (s191b_crit_s2 hV) (s191b_crit_s1 (S := S))
      (by simp [s191bY, Ne.symm hne])
    simpa [s191ph, Ne.symm hne] using this
  have hG := s185p_G_ge hr1 F t
  have hY := s191b_Y_eq (S := S) h1 h2
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq, ← hY] at hG
  simpa [s191ph, h1, h2, s191bG] using hG

omit [DecidableRel RF] in
/-- `∑ h' = ∑ s185ph`: the two root terms are exchanged. -/
lemma s191p_sum_h (hV : s191Valid RF S) (r : Fin m → ℕ) (β : Fin m → ℝ) :
    ∑ t, s191ph S r β t = ∑ t, s185ph (s191bSc S) r β t := by
  have hne := s191b_ne hV
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  rw [← Finset.add_sum_erase _ _ (mem_univ S.s1), ← Finset.add_sum_erase _ _ (mem_univ S.s1),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩)]
  have hrest : ∑ t ∈ (univ.erase S.s1).erase S.s2, s191ph S r β t =
      ∑ t ∈ (univ.erase S.s1).erase S.s2, s185ph (s191bSc S) r β t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h2, ht'⟩ := mem_erase.1 ht
    obtain ⟨h1, -⟩ := mem_erase.1 ht'
    simp [s191ph, h1, h2]
  rw [hrest]
  have c1 : s185ph (s191bSc S) r β S.s1 = 1 + Real.log (β S.s1) := by
    unfold s185ph; simp only [s191b_crit_s1 (S := S), ↓reduceIte]; simp [S184Scheme.Y, s191bSc]
  have c2 : s185ph (s191bSc S) r β S.s2 = 1 + Real.log (β S.s2) := by
    unfold s185ph; simp only [s191b_crit_s2 hV, ↓reduceIte]
    simp [S184Scheme.Y, s191bSc, Ne.symm hne, hs2]
  rw [c1, c2]
  simp [s191ph, Ne.symm hne]
  ring

omit [DecidableRel RF] in
/-- **The unregrouped exponent is at least `Φ_r,sc + bonus`.** -/
theorem s191p_Xi_ge (hV : s191Valid RF S) (r : Fin m → ℕ) {β : Fin m → ℝ}
    (hβ : ∀ c, 0 ≤ β c) :
    s185pPhi (s191bSc S) r β + s191bBonus S β ≤
      ∑ t, s185ph (s191bSc S) r β t - ∑ t, (if (s191bSc S).Crit t then β t else 0) -
        ∑ t, (if (s191bSc S).HasD t then β t else 0) := by
  classical
  set sc := s191bSc S with hsc
  have hne := s191b_ne hV
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  have hh : ∀ t, s185ph sc r β t =
      (if t = sc.s then 1 + Real.log (β sc.s) else 0) +
      (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
      (if t ≠ sc.s ∧ ¬ sc.Crit t then s185pell (r t) (β (sc.par t)) else 0) +
      (if t ≠ sc.s then β (sc.par t) else 0) := by
    intro t
    by_cases ht : t = sc.s
    · subst ht
      simp [s185ph, S184Scheme.Crit, S184Scheme.Y]
    · by_cases hc : sc.Crit t
      · simp [s185ph, hc, ht, S184Scheme.Y]
      · simp only [s185ph, hc, ht, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          and_false, add_zero, zero_add, s185pell]
        split_ifs <;> ring
  have hsumh : ∑ t, s185ph sc r β t = s185pPhi sc r β +
      ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) +
      ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) := by
    simp only [hh, Finset.sum_add_distrib, s185pPhi]
    rw [Finset.sum_ite_eq' univ sc.s]
    simp only [mem_univ, ↓reduceIte]
    ring
  have hcritZ : ∀ t, sc.HasZ t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hcrit : ∑ t, (if sc.Crit t then β t else 0) =
      ∑ t, (if sc.HasZ t then β t else 0) +
        ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : sc.HasZ t
    · simp [h1, hcritZ t h1]
    · by_cases h2 : sc.Crit t <;> simp [h1, h2]
  set Ch : Fin m → Finset (Fin m) := fun c => (univ.erase sc.s).filter fun t => sc.par t = c
  have hfib : ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) =
      ∑ c, β c * (Ch c).card := by
    rw [← Finset.sum_filter]
    have e : univ.filter (fun t : Fin m => t ≠ sc.s) = univ.erase sc.s := by
      ext t; simp
    rw [e, ← Finset.sum_fiberwise_of_maps_to (g := sc.par) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.1 ht).2]), Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hcount : ∀ c, (if sc.HasZ c then 1 else 0) + (if sc.HasD c then 1 else 0) +
      (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2) then 1 else 0) ≤ (Ch c).card := by
    intro c
    have hsplit := Finset.card_filter_add_card_filter_not (s := Ch c)
      (fun t => sc.zk t = true)
    rw [← hsplit]
    have hZ : (if sc.HasZ c then 1 else 0) +
        (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2) then 1 else 0) ≤
        ((Ch c).filter fun t => sc.zk t = true).card := by
      by_cases hb : c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2)
      · obtain ⟨rfl, u, hu⟩ := hb
        have hZ2 : sc.HasZ S.s2 := ⟨u, fun h => by
          rw [h, show sc.s = S.s1 from rfl, (s191b_root_none hV).2 (Or.inl rfl)] at hu; simp at hu,
          (s191b_par_some hu).1, (s191b_par_some hu).2⟩
        rw [if_pos hZ2, if_pos ⟨rfl, u, hu⟩]
        have hu2 : u ≠ S.s2 := fun h => by rw [h, hs2] at hu; simp at hu
        have hsub : ({S.s2, u} : Finset (Fin m)) ⊆ (Ch S.s2).filter fun t => sc.zk t = true := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          simp only [Ch, mem_filter, mem_erase, mem_univ, and_true]
          rcases ht with rfl | rfl
          · exact ⟨⟨Ne.symm hne, (s191b_par_none hs2).1⟩, (s191b_par_none hs2).2⟩
          · refine ⟨⟨fun h => ?_, (s191b_par_some hu).1⟩, (s191b_par_some hu).2⟩
            rw [h, show sc.s = S.s1 from rfl, (s191b_root_none hV).2 (Or.inl rfl)] at hu; simp at hu
        have := card_le_card hsub
        rw [card_pair (Ne.symm hu2)] at this
        omega
      · rw [if_neg hb, add_zero]
        split_ifs with h
        · obtain ⟨u, hu, hp, hz⟩ := h
          exact Finset.card_pos.2 ⟨u, by simp [Ch, hu, hp, hz]⟩
        · exact Nat.zero_le _
    have hD : (if sc.HasD c then 1 else 0) ≤ ((Ch c).filter fun t => ¬ sc.zk t = true).card := by
      split_ifs with h
      · obtain ⟨u, hu, hp, hz⟩ := h
        exact Finset.card_pos.2 ⟨u, by simp [Ch, hu, hp, hz]⟩
      · exact Nat.zero_le _
    omega
  have hkids : ∑ t, (if sc.HasZ t then β t else 0) + ∑ t, (if sc.HasD t then β t else 0) +
      s191bBonus S β ≤ ∑ c, β c * (Ch c).card := by
    have hb : s191bBonus S β = ∑ c, (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2)
        then β c else 0) := by
      unfold s191bBonus
      by_cases h : ∃ u, S.src u = some (true, S.s2)
      · rw [if_pos h]
        rw [Finset.sum_eq_single S.s2 (fun c _ hc => by simp [hc]) (by simp)]
        simp [h]
      · rw [if_neg h]; simp [h]
    rw [hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h := hcount c
    have hc : (((if sc.HasZ c then 1 else 0) + (if sc.HasD c then 1 else 0) +
        (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2) then 1 else 0) : ℕ) : ℝ) ≤
        (Ch c).card := by exact_mod_cast h
    push_cast at hc
    have e : (if sc.HasZ c then β c else 0) + (if sc.HasD c then β c else 0) +
        (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2) then β c else 0) =
        β c * ((if sc.HasZ c then (1 : ℝ) else 0) + (if sc.HasD c then 1 else 0) +
          (if c = S.s2 ∧ ∃ u, S.src u = some (true, S.s2) then 1 else 0)) := by
      split_ifs <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hc (hβ c)
  rw [hsumh, hcrit, hfib]
  linarith

/-- **`E_low ≥ ¼ e^{L (Φ_r,sc + bonus) - m err_r - 2m - 1}`.** -/
theorem s191p_Elow_Phi (hV : s191Valid RF S) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) (F : S185PFacts (s191bSc S) a r n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk (s191bSc S) a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk (s191bSc S) a r n t) ^ 2 ≤ 1) :
    1 / 4 * Real.exp (s059L n * (s185pPhi (s191bSc S) r (fun c => s184β a c n) +
        s191bBonus S (fun c => s184β a c n)) - m * s185perr a r (s059L n) - 2 * m - 1) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s185pk (s191bSc S) a r n))
        (∑ t, s185pk (s191bSc S) a r n t * s185pk (s191bSc S) a r n (s191bY S t)) ι := by
  refine le_trans ?_ (s191p_Elow_prod F hι ht2 hsmall)
  set L := s059L n
  have hL0 : 0 ≤ L := by linarith [F.L2]
  set β := fun c => s184β a c n with hβdef
  have hβ0 : ∀ c, 0 ≤ β c := fun c => by
    simp only [hβdef, s184β]; have := s184_L_nonneg n; positivity
  have hXi := s191p_Xi_ge hV r hβ0
  have hP := s191p_prod_G_ge hV hr1 F
  have hsum : ∑ t, (L * s191ph S r β t - s185perr a r L) =
      L * ∑ t, s185ph (s191bSc S) r β t - m * s185perr a r L := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, s191p_sum_h hV, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hP
  set C := L * ∑ t, (if (s191bSc S).Crit t then β t else 0) +
    L * ∑ t, (if (s191bSc S).HasD t then β t else 0) + 2 * m
  have hexp : Real.exp (L * (s185pPhi (s191bSc S) r β + s191bBonus S β) - m * s185perr a r L -
      2 * m - 1) ≤
      Real.exp (L * ∑ t, s185ph (s191bSc S) r β t - m * s185perr a r L) *
        Real.exp (-C - 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hXi hL0
    simp only [C]
    nlinarith
  calc 1 / 4 * Real.exp (L * (s185pPhi (s191bSc S) r β + s191bBonus S β) -
        m * s185perr a r L - 2 * m - 1)
      ≤ 1 / 4 * (Real.exp (L * ∑ t, s185ph (s191bSc S) r β t - m * s185perr a r L) *
          Real.exp (-C - 1)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 4 * (∏ t, s191bG S n (s185pk (s191bSc S) a r n) t) * Real.exp (-C - 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le)
          (by norm_num)

/-- **`E_low ≥ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} e^{-C' L}`** with the sizes of `S185P`. -/
theorem s191p_Elow_Tk (hV : s191Valid RF S) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) (F : S185PFacts (s191bSc S) a r n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk (s191bSc S) a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk (s191bSc S) a r n t) ^ 2 ≤ 1)
    (herr : s185perr a r (s059L n) ≤ s059L n) :
    s191bG S n (s185pk (s191bSc S) a r n) S.s1 * s191bG S n (s185pk (s191bSc S) a r n) S.s2 *
      Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) *
        s059L n)) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s185pk (s191bSc S) a r n))
        (∑ t, s185pk (s191bSc S) a r n t * s185pk (s191bSc S) a r n (s191bY S t)) ι := by
  refine le_trans ?_ (s191p_Elow_prod F hι ht2 hsmall)
  set sc := s191bSc S
  set L := s059L n
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set k := s185pk sc a r n
  have hne := s191b_ne hV
  set G := s191bG S n k
  have hG0 : ∀ t, 0 ≤ G t := s191bG_nonneg S n k
  set R := (univ.erase S.s1).erase S.s2
  have hprod : ∏ t, G t = G S.s1 * G S.s2 * ∏ t ∈ R, G t := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ S.s1),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩)]
    ring
  have hBb0 : 0 ≤ s185pBb a r := by
    unfold s185pBb s184Bb; have := s185p_R_nonneg r; have := s184_A_pos a; positivity
  have hR : Real.exp (-((m : ℝ) * (s185pBb a r * L + L))) ≤ ∏ t ∈ R, G t := by
    have h1 : ∀ t ∈ R, Real.exp (-(s185pBb a r * L + L)) ≤ G t := by
      intro t ht
      obtain ⟨h2, ht'⟩ := mem_erase.1 ht
      obtain ⟨h1, -⟩ := mem_erase.1 ht'
      have hG := s185p_G_ge hr1 F t
      have hY := s191b_Y_eq (S := S) h1 h2
      have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hq, ← hY] at hG
      refine le_trans (Real.exp_le_exp.2 ?_) hG
      have := s185p_h_ge hr1 F t
      nlinarith
    calc Real.exp (-((m : ℝ) * (s185pBb a r * L + L)))
        ≤ Real.exp (∑ _t ∈ R, (-(s185pBb a r * L + L))) := by
          refine Real.exp_le_exp.2 ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hB : 0 ≤ s185pBb a r * L + L := by nlinarith
          have : (R.card : ℝ) ≤ m := by
            have := card_le_card (show R ⊆ univ from subset_univ _)
            rw [card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith
      _ = ∏ t ∈ R, Real.exp (-(s185pBb a r * L + L)) := Real.exp_sum _ _
      _ ≤ ∏ t ∈ R, G t := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) h1
  have hC : L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
      L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m ≤
      2 * m * (2 : ℝ) ^ s184Aa a * L + 2 * m := by
    have hL : 0 ≤ L := by linarith
    have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
    have hβA : ∀ t, sc.Crit t → s184β a t n ≤ (2 : ℝ) ^ s184Aa a := fun t hc =>
      (F.crit_β t hc).2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [s184_abs_le_A a t, le_abs_self (a t)]))
    have h1 : ∑ t, (if sc.Crit t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t h
            · positivity
        _ = _ := by simp
    have h2 : ∑ t, (if sc.HasD t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t (hcritD t h)
            · positivity
        _ = _ := by simp
    nlinarith
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  set C := L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  have hexp : Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) *
      L)) ≤ 1 / 4 * Real.exp (-((m : ℝ) * (s185pBb a r * L + L))) * Real.exp (-C - 1) := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have hG12 : 0 ≤ G S.s1 * G S.s2 := mul_nonneg (hG0 _) (hG0 _)
  calc G S.s1 * G S.s2 *
        Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L))
      ≤ G S.s1 * G S.s2 * (1 / 4 * Real.exp (-((m : ℝ) * (s185pBb a r * L + L))) *
          Real.exp (-C - 1)) := mul_le_mul_of_nonneg_left hexp hG12
    _ ≤ G S.s1 * G S.s2 * (1 / 4 * (∏ t ∈ R, G t) * Real.exp (-C - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hG12
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num))
          (Real.exp_pos _).le
    _ = 1 / 4 * (∏ t, G t) * Real.exp (-C - 1) := by rw [hprod]; ring

end Modal.Random
