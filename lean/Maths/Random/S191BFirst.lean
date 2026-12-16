import Maths.Random.S191BDefs

/-!
# S191B, part 2: the first moment (Lemma B)

With the sizes of Theorem 184 for the encoding `sc = s191bSc S` (the roots are critical and get
windows, a leaf gets `⌈L⌉` or `⌊β_Y L⌋` points; `S184Facts sc a n`), and
`G'_t = C(n, k_t) 2^{-k_{Y'_t} k_t}` (`Y'` the other root at a root):

* `s191b_Elow_ge`: `E_low ≥ (1 - T²/n) ι ∏_t G'_t e₀^n` (the book's (2): `|A| = ∑ k_t k_{Y'_t}`);
* `s191b_Elow_prod`: `E_low ≥ ¼ ∏_t G'_t exp(-(L ∑_{crit} β + L ∑_{D-parent} β + 2m) - 1)`;
* `s191b_G_root`: `G'_{s1} ≥ e^{L(1 + ln β_{s2}) - err}` and the same for `s2` (the factor
  `(β_{s2} L)^{k₁}/k₁!` of the book's Lemma B), the other clusters by `s184_G_ge`;
* `s191b_Xi_ge`: the exponent `Ξ = ∑_t h_t - ∑_{crit} β - ∑_{D-parent} β` (the unregrouped form
  of the book's `Φ`) is at least `Φ_sc(β) + [s2 has a Z-child] β_{s2}`, with `Φ_sc = s184Phi sc`
  (equality without the bonus when `s2` has no Z-child: then `Φ_sc` is the book's `Φ`);
* `s191b_Elow_Phi`: `E_low ≥ ¼ e^{L (Φ_sc(β) + bonus) - m err - 2m - 1}`;
* `s191b_Elow_Tk`: `E_low ≥ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} e^{-C L}` (`σ ≥ n^{-C}` of Lemma B).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m n : ℕ}

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- **The first moment, from below, at a fixed `n`.** -/
lemma s191b_Elow_ge {k : Fin m → ℕ} (hn : 1 ≤ n)
    (ht2 : ((∑ t, k t : ℕ) : ℝ) ^ 2 ≤ n) {ι : ℝ} (hι : 0 ≤ ι) :
    (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι *
      (∏ t, (n.choose (k t) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k (s191bY S t)) ^ k t) *
      s062e0 (1 - 1 / 2) k (s184rq (s191bSc S)) ^ n ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n k) (∑ t, k t * k (s191bY S t)) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q k (s184rq (s191bSc S))
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge k hn
  unfold s062Elow
  have hα : q ^ (∑ t, k t * k (s191bY S t)) = ∏ t, (q ^ k (s191bY S t)) ^ k t := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← pow_mul, mul_comm]
  have hsum : ∑ a, (k a : ℝ) = ((∑ t, k t : ℕ) : ℝ) := by push_cast; rfl
  rw [hsum] at hcfg
  have hD : (s184D RF (s191bSc S) n k).s = k := rfl
  rw [hD, hα]
  have he : e0 ^ n ≤ e0 ^ (n - ∑ t, k t) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  have hprod : ∏ t, (n.choose (k t) : ℝ) * (q ^ k (s191bY S t)) ^ k t =
      (∏ t, (n.choose (k t) : ℝ)) * ∏ t, (q ^ k (s191bY S t)) ^ k t := Finset.prod_mul_distrib
  rw [hprod]
  calc (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n) * ι *
        ((∏ t, (n.choose (k t) : ℝ)) * ∏ t, (q ^ k (s191bY S t)) ^ k t) * e0 ^ n
      = ((∏ t, (n.choose (k t) : ℝ)) * (1 - ((∑ t, k t : ℕ) : ℝ) ^ 2 / n)) *
          ((∏ t, (q ^ k (s191bY S t)) ^ k t) * ι * e0 ^ n) := by ring
    _ ≤ _ := by
        refine mul_le_mul hcfg ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left he (by positivity)

/-- `G'_t`. -/
noncomputable def s191bG (S : S191Scheme m) (n : ℕ) (k : Fin m → ℕ) (t : Fin m) : ℝ :=
  (n.choose (k t) : ℝ) * ((1 / 2 : ℝ) ^ k (s191bY S t)) ^ k t

lemma s191bG_nonneg (S : S191Scheme m) (n : ℕ) (k : Fin m → ℕ) (t : Fin m) :
    0 ≤ s191bG S n k t := by unfold s191bG; positivity

/-- **`E_low ≥ ¼ ∏ G'_t e^{-cost - 1}`.** -/
theorem s191b_Elow_prod {a : Fin m → ℝ} (F : S184Facts (s191bSc S) a n) {ι : ℝ}
    (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k (s191bSc S) a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k (s191bSc S) a n t) ^ 2 ≤ 1) :
    1 / 4 * (∏ t, s191bG S n (s184k (s191bSc S) a n) t) *
      Real.exp (-(s059L n * ∑ t, (if (s191bSc S).Crit t then s184β a t n else 0) +
          s059L n * ∑ t, (if (s191bSc S).HasD t then s184β a t n else 0) + 2 * m) - 1) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s184k (s191bSc S) a n))
        (∑ t, s184k (s191bSc S) a n t * s184k (s191bSc S) a n (s191bY S t)) ι := by
  set sc := s191bSc S
  set k := s184k sc a n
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
  have he0 := s184_e0_pow_ge F
  have hcost := s184_cost_le F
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

/-! ## One cluster -/

omit [DecidableRel RF] in
/-- The roots are critical. -/
lemma s191b_crit_s1 : (s191bSc S).Crit S.s1 := Or.inl rfl

omit [DecidableRel RF] in
lemma s191b_crit_s2 (hV : s191Valid RF S) : (s191bSc S).Crit S.s2 :=
  Or.inr ⟨S.s2, Ne.symm (s191b_ne hV),
    (s191b_par_none ((s191b_root_none hV).2 (Or.inr rfl))).1⟩

omit [DecidableRel RF] in
/-- At a point that is not a root, `Y' = Y` of the encoding. -/
lemma s191b_Y_eq {t : Fin m} (h1 : t ≠ S.s1) (h2 : t ≠ S.s2) :
    s191bY S t = (s191bSc S).Y t := by
  simp [s191bY, S184Scheme.Y, h1, h2, s191bSc]

omit [DecidableRel RF] in
/-- The other root: `(r, r') = (s1, s2)` or `(s2, s1)`. -/
lemma s191b_G_root {a : Fin m → ℝ} (F : S184Facts (s191bSc S) a n)
    {r r' : Fin m} (hr : (s191bSc S).Crit r) (hr' : (s191bSc S).Crit r')
    (hY : s191bY S r = r') :
    Real.exp (s059L n * (1 + Real.log (s184β a r' n)) - s184err a (s059L n)) ≤
      s191bG S n (s184k (s191bSc S) a n) r := by
  set sc := s191bSc S
  set L := s059L n with hL
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set A := s184Aa a
  set B := s184Bb a
  have hB0 : 0 ≤ B := by unfold B s184Bb; linarith [s184_A_pos a]
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hA1 : 1 ≤ A := s184_A_pos a
  have hk1 := F.k1 r
  have hkn := F.k2n r
  have hkK := F.kK r
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨hb1, hb2⟩ := F.crit_β _ hr'
  have hβ : 0 < s184β a r' n := s184_β_pos hb1
  have hB := s184_abs_log_le hb1 hb2 (s184_abs_le_A a _)
  obtain ⟨hkL, hD⟩ := F.crit_L r hr
  have h := s184_G_crit (x := (1 / 2 : ℝ) ^ s184k sc a n r') (by positivity) hk1 hkn hβ
    (F.crit_nx _ hr') hkL hD hB
  unfold s191bG
  rw [hY]
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have hlog : Real.log (2 * Real.exp 1 * L) ≤
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) :=
    Real.log_le_log (by positivity) (by gcongr; nlinarith)
  unfold s184err
  have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
  simp only [B, s184Bb] at this ⊢
  linarith

/-- The exponents `h'`: the other root's `1 + ln β` at a root, `s184h` elsewhere. -/
noncomputable def s191bh (S : S191Scheme m) (β : Fin m → ℝ) (t : Fin m) : ℝ :=
  if t = S.s1 then 1 + Real.log (β S.s2) else if t = S.s2 then 1 + Real.log (β S.s1)
  else s184h (s191bSc S) β t

omit [DecidableRel RF] in
/-- **All clusters**: `∏ G'_t ≥ exp ∑ (L h'_t - err)`. -/
lemma s191b_prod_G_ge (hV : s191Valid RF S) {a : Fin m → ℝ} (F : S184Facts (s191bSc S) a n) :
    Real.exp (∑ t, (s059L n * s191bh S (fun c => s184β a c n) t - s184err a (s059L n))) ≤
      ∏ t, s191bG S n (s184k (s191bSc S) a n) t := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => ?_
  have hne := s191b_ne hV
  by_cases h1 : t = S.s1
  · subst h1
    have := s191b_G_root F (s191b_crit_s1 (S := S)) (s191b_crit_s2 hV) (by simp [s191bY])
    simpa [s191bh] using this
  by_cases h2 : t = S.s2
  · subst h2
    have := s191b_G_root F (s191b_crit_s2 hV) (s191b_crit_s1 (S := S))
      (by simp [s191bY, Ne.symm hne])
    simpa [s191bh, Ne.symm hne] using this
  have hG := s184_G_ge F t
  have hY := s191b_Y_eq (S := S) h1 h2
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq, ← hY] at hG
  simpa [s191bh, h1, h2, s191bG] using hG

omit [DecidableRel RF] in
/-- `∑ h' = ∑ s184h`: the two root terms are exchanged. -/
lemma s191b_sum_h (hV : s191Valid RF S) (β : Fin m → ℝ) :
    ∑ t, s191bh S β t = ∑ t, s184h (s191bSc S) β t := by
  have hne := s191b_ne hV
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  rw [← Finset.add_sum_erase _ _ (mem_univ S.s1), ← Finset.add_sum_erase _ _ (mem_univ S.s1),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩),
    ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩)]
  have hrest : ∑ t ∈ (univ.erase S.s1).erase S.s2, s191bh S β t =
      ∑ t ∈ (univ.erase S.s1).erase S.s2, s184h (s191bSc S) β t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h2, ht'⟩ := mem_erase.1 ht
    obtain ⟨h1, -⟩ := mem_erase.1 ht'
    simp [s191bh, h1, h2]
  rw [hrest]
  have c1 : s184h (s191bSc S) β S.s1 = 1 + Real.log (β S.s1) := by
    unfold s184h; simp only [s191b_crit_s1 (S := S), ↓reduceIte]; simp [S184Scheme.Y, s191bSc]
  have c2 : s184h (s191bSc S) β S.s2 = 1 + Real.log (β S.s2) := by
    unfold s184h; simp only [s191b_crit_s2 hV, ↓reduceIte]
    simp [S184Scheme.Y, s191bSc, Ne.symm hne, hs2]
  rw [c1, c2]
  simp [s191bh, Ne.symm hne]
  ring

/-- The bonus of the exponent: `β_{s2}` when `s2` has a Z-child. -/
noncomputable def s191bBonus (S : S191Scheme m) (β : Fin m → ℝ) : ℝ :=
  if ∃ u, S.src u = some (true, S.s2) then β S.s2 else 0

omit [DecidableRel RF] in
/-- **The unregrouped exponent is at least `Φ_sc + bonus`.** -/
theorem s191b_Xi_ge (hV : s191Valid RF S) {β : Fin m → ℝ} (hβ : ∀ c, 0 ≤ β c) :
    s184Phi (s191bSc S) β + s191bBonus S β ≤
      ∑ t, s184h (s191bSc S) β t - ∑ t, (if (s191bSc S).Crit t then β t else 0) -
        ∑ t, (if (s191bSc S).HasD t then β t else 0) := by
  classical
  set sc := s191bSc S with hsc
  have hne := s191b_ne hV
  have hs2 : S.src S.s2 = none := (s191b_root_none hV).2 (Or.inr rfl)
  -- `∑ h = Φ + ∑_{t ≠ s} β_{par t} + ∑_{crit, no Z} β`
  have hh : ∀ t, s184h sc β t =
      (if t = sc.s then 1 + Real.log (β sc.s) else 0) +
      (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
      (if t ≠ sc.s ∧ ¬ sc.Crit t then s184ell (β (sc.par t)) else 0) +
      (if t ≠ sc.s then β (sc.par t) else 0) := by
    intro t
    by_cases ht : t = sc.s
    · subst ht
      simp [s184h, S184Scheme.Crit, S184Scheme.Y]
    · by_cases hc : sc.Crit t
      · simp [s184h, hc, ht, S184Scheme.Y]
      · simp only [s184h, hc, ht, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
          and_false, add_zero, zero_add, s184ell]
        split_ifs <;> ring
  have hsumh : ∑ t, s184h sc β t = s184Phi sc β +
      ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) +
      ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) := by
    simp only [hh, Finset.sum_add_distrib, s184Phi]
    rw [Finset.sum_ite_eq' univ sc.s]
    simp only [mem_univ, ↓reduceIte]
    ring
  -- `∑ crit = ∑ HasZ + ∑ (crit, no Z)`
  have hcritZ : ∀ t, sc.HasZ t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hcrit : ∑ t, (if sc.Crit t then β t else 0) =
      ∑ t, (if sc.HasZ t then β t else 0) +
        ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : sc.HasZ t
    · simp [h1, hcritZ t h1]
    · by_cases h2 : sc.Crit t <;> simp [h1, h2]
  -- the children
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
  -- each source has at least as many children as kinds, and `s2` one more with a Z-child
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

/-- **`E_low ≥ ¼ e^{L (Φ_sc + bonus) - m err - 2m - 1}`.** -/
theorem s191b_Elow_Phi (hV : s191Valid RF S) {a : Fin m → ℝ} (F : S184Facts (s191bSc S) a n)
    {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k (s191bSc S) a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k (s191bSc S) a n t) ^ 2 ≤ 1) :
    1 / 4 * Real.exp (s059L n * (s184Phi (s191bSc S) (fun c => s184β a c n) +
        s191bBonus S (fun c => s184β a c n)) - m * s184err a (s059L n) - 2 * m - 1) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s184k (s191bSc S) a n))
        (∑ t, s184k (s191bSc S) a n t * s184k (s191bSc S) a n (s191bY S t)) ι := by
  refine le_trans ?_ (s191b_Elow_prod F hι ht2 hsmall)
  set L := s059L n
  have hL0 : 0 ≤ L := by linarith [F.L2]
  set β := fun c => s184β a c n with hβdef
  have hβ0 : ∀ c, 0 ≤ β c := fun c => by
    simp only [hβdef, s184β]; have := s184_L_nonneg n; positivity
  have hXi := s191b_Xi_ge hV hβ0
  have hP := s191b_prod_G_ge hV F
  have hsum : ∑ t, (L * s191bh S β t - s184err a L) =
      L * ∑ t, s184h (s191bSc S) β t - m * s184err a L := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, s191b_sum_h hV, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hP
  set C := L * ∑ t, (if (s191bSc S).Crit t then β t else 0) +
    L * ∑ t, (if (s191bSc S).HasD t then β t else 0) + 2 * m
  have hexp : Real.exp (L * (s184Phi (s191bSc S) β + s191bBonus S β) - m * s184err a L -
      2 * m - 1) ≤
      Real.exp (L * ∑ t, s184h (s191bSc S) β t - m * s184err a L) * Real.exp (-C - 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hXi hL0
    simp only [C]
    nlinarith
  calc 1 / 4 * Real.exp (L * (s184Phi (s191bSc S) β + s191bBonus S β) - m * s184err a L -
        2 * m - 1)
      ≤ 1 / 4 * (Real.exp (L * ∑ t, s184h (s191bSc S) β t - m * s184err a L) *
          Real.exp (-C - 1)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 4 * (∏ t, s191bG S n (s184k (s191bSc S) a n) t) * Real.exp (-C - 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le)
          (by norm_num)

/-- **`E_low ≥ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} e^{-C' L}`.** -/
theorem s191b_Elow_Tk (hV : s191Valid RF S) {a : Fin m → ℝ} (F : S184Facts (s191bSc S) a n)
    {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k (s191bSc S) a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k (s191bSc S) a n t) ^ 2 ≤ 1)
    (herr : s184err a (s059L n) ≤ s059L n) :
    s191bG S n (s184k (s191bSc S) a n) S.s1 * s191bG S n (s184k (s191bSc S) a n) S.s2 *
      Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * s059L n)) ≤
      s062Elow (1 / 2) (s184D RF (s191bSc S) n (s184k (s191bSc S) a n))
        (∑ t, s184k (s191bSc S) a n t * s184k (s191bSc S) a n (s191bY S t)) ι := by
  refine le_trans ?_ (s191b_Elow_prod F hι ht2 hsmall)
  set L := s059L n
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set k := s184k (s191bSc S) a n
  set β := fun c => s184β a c n
  have hne := s191b_ne hV
  set G := s191bG S n k
  have hG0 : ∀ t, 0 ≤ G t := s191bG_nonneg S n k
  set R := (univ.erase S.s1).erase S.s2
  have hprod : ∏ t, G t = G S.s1 * G S.s2 * ∏ t ∈ R, G t := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ S.s1),
      ← Finset.mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hne, mem_univ S.s2⟩)]
    ring
  -- the other clusters
  have hR : Real.exp (-((m : ℝ) * (s184Bb a * L + L))) ≤ ∏ t ∈ R, G t := by
    have h1 : ∀ t ∈ R, Real.exp (-(s184Bb a * L + L)) ≤ G t := by
      intro t ht
      obtain ⟨h2, ht'⟩ := mem_erase.1 ht
      obtain ⟨h1, -⟩ := mem_erase.1 ht'
      have hG := s184_G_ge F t
      have hY := s191b_Y_eq (S := S) h1 h2
      have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [hq, ← hY] at hG
      refine le_trans (Real.exp_le_exp.2 ?_) hG
      have := s184_h_ge F t
      nlinarith
    calc Real.exp (-((m : ℝ) * (s184Bb a * L + L)))
        ≤ Real.exp (∑ _t ∈ R, (-(s184Bb a * L + L))) := by
          refine Real.exp_le_exp.2 ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hB : 0 ≤ s184Bb a * L + L := by
            have := s184_A_pos a; unfold s184Bb; nlinarith
          have : (R.card : ℝ) ≤ m := by
            have := card_le_card (show R ⊆ univ from subset_univ _)
            rw [card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith
      _ = ∏ t ∈ R, Real.exp (-(s184Bb a * L + L)) := Real.exp_sum _ _
      _ ≤ ∏ t ∈ R, G t := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) h1
  have hC := s184_C_le F
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  set C := L * ∑ t, (if (s191bSc S).Crit t then s184β a t n else 0) +
    L * ∑ t, (if (s191bSc S).HasD t then s184β a t n else 0) + 2 * m
  have hexp : Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L)) ≤
      1 / 4 * Real.exp (-((m : ℝ) * (s184Bb a * L + L))) * Real.exp (-C - 1) := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  have hG12 : 0 ≤ G S.s1 * G S.s2 := mul_nonneg (hG0 _) (hG0 _)
  calc G S.s1 * G S.s2 *
        Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L))
      ≤ G S.s1 * G S.s2 * (1 / 4 * Real.exp (-((m : ℝ) * (s184Bb a * L + L))) *
          Real.exp (-C - 1)) := mul_le_mul_of_nonneg_left hexp hG12
    _ ≤ G S.s1 * G S.s2 * (1 / 4 * (∏ t ∈ R, G t) * Real.exp (-C - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hG12
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num))
          (Real.exp_pos _).le
    _ = 1 / 4 * (∏ t, G t) * Real.exp (-C - 1) := by rw [hprod]; ring

end Modal.Random
