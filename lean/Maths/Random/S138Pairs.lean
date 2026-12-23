import Maths.Random.S138First

/-!
# S138, part 7: far and close pairs

Theorem 138 (book: appendix A1), the second moment, for one configuration `ω` with sizes `s`:

* far pairs (`s138farA`: some `8|C_i ∩ C'_i| ≤ 7M`, cases A to C; `s138farD`: `4|C_k ∩ R'| ≤ 3M`
  for `k = 0, 1, 2`, case D): by Lemma 137 (`s137_lemma137a`, `s137_lemma137b`) and
  `|U ∩ U'| ≤ |U| ≤ 5M`, `|A ∩ A'| ≤ (79/80) M |U ∩ U'|`, so `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with
  `θ = 2^{(79/80)(L+1)}` when `M ≤ L + 1` (`s138_Lam_gen`). (The book: `|U ∩ U'| ≤ 5M` and the
  same `79/80`.)
* close pairs, cases A to C (`s138_closeA`): the core sets of `ω'` lie mostly in those of `ω`;
  the cost bound of `S138Cost` with `β_a = 2^{-7M/4}`, `β_u = 2^{-7M/8}` and the determination
  of `S138Det` give at most `2 Pr(G_ω)`.
* close pairs, case D (`s138_closeD`): three rotations `k` as in Theorem 121, each with
  `β_a = 2^{-(2(r-1) - 3M/4)}`, `β_u = 2^{-(r - 2 - 3M/4)}`; at most `6 Pr(G_ω)`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-- The far pairs, cases A to C. -/
def s138farA (M : ℕ) {n : ℕ} (ω ω' : Fin 5 → Finset (Fin n)) : Prop :=
  8 * (ω 0 ∩ ω' 0).card ≤ 7 * M ∨ 8 * (ω 1 ∩ ω' 1).card ≤ 7 * M ∨
    8 * (ω 2 ∩ ω' 2).card ≤ 7 * M

instance (M n : ℕ) : DecidableRel (@s138farA M n) := fun _ _ => by
  unfold s138farA; infer_instance

/-- The far pairs, case D. -/
def s138farD (M : ℕ) {n : ℕ} (ω ω' : Fin 5 → Finset (Fin n)) : Prop :=
  4 * (ω 0 ∩ ω' 0).card ≤ 3 * M ∧ 4 * (ω 1 ∩ ω' 0).card ≤ 3 * M ∧
    4 * (ω 2 ∩ ω' 0).card ≤ 3 * M

instance (M n : ℕ) : DecidableRel (@s138farD M n) := fun _ _ => by
  unfold s138farD; infer_instance

/-! ## Far pairs -/

/-- From the inequality of Lemma 137 to `θ`. -/
lemma s138_theta {Λ σ M : ℕ}
    (h : 4 * Λ ≤ 3 * M * σ ∨ 16 * Λ + M ^ 2 ≤ 16 * M * σ)
    (hσ : σ ≤ 5 * M) (hML : (M : ℝ) ≤ s059L n + 1) :
    (2 : ℝ) ^ Λ ≤ s123θ (79 / 80) n ^ σ := by
  have hσR : (σ : ℝ) ≤ 5 * M := by exact_mod_cast hσ
  have hσ0 : (0 : ℝ) ≤ σ := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hMσ := mul_nonneg hM0 hσ0
  have h79 : (Λ : ℝ) ≤ 79 / 80 * M * σ := by
    rcases h with h | h
    · have : (4 * Λ : ℝ) ≤ 3 * M * σ := by exact_mod_cast h
      nlinarith
    · have : (16 * Λ + M ^ 2 : ℝ) ≤ 16 * M * σ := by exact_mod_cast h
      nlinarith [mul_nonneg hM0 (by linarith : (0 : ℝ) ≤ 5 * M - σ)]
  have hΛ : (Λ : ℝ) ≤ 79 / 80 * (s059L n + 1) * σ := by nlinarith
  unfold s123θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- **The far pairs**, given the inequality of Lemma 137. -/
theorem s138_Lam_gen (P : Fin 5 → Fin 5 × Fin 5) {s : Fin 5 → ℕ} {M : ℕ}
    (hsM : ∀ i, s i ≤ M) (hsum : ∑ a, s a ≤ 5 * M) (hML : (M : ℝ) ≤ s059L n + 1)
    {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s)
    (h137 : s120Disj ω → s120Disj ω' → (∀ i, (ω i).card ≤ M) → (∀ i, (ω' i).card ≤ M) →
      4 * (s120Forb P ω ∩ s120Forb P ω').card ≤ 3 * M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb P ω ∩ s120Forb P ω').card + M ^ 2 ≤ 16 * M * s120Tot (s120Cell ω ω')) :
    (2 : ℝ) ^ (s120Forb P ω ∩ s120Forb P ω').card ≤
      s123θ (79 / 80) n ^ (s062U ω ∩ s062U ω').card := by
  have hc := (s062_mem_cfg.1 hω).1
  have hc' := (s062_mem_cfg.1 hω').1
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have h := h137 hd hd' (fun i => by rw [hc i]; exact hsM i) (fun i => by rw [hc' i]; exact hsM i)
  rw [s120_tot_eq hd hd'] at h
  have hσ : (s062U ω ∩ s062U ω').card ≤ 5 * M :=
    (card_le_card inter_subset_left).trans (by rw [s062_card_U hω]; exact hsum)
  exact s138_theta h hσ hML

/-! ## Close pairs -/

lemma s138_Pc_injA : Function.Injective s123Pc := by decide

lemma s138_core_disj {ω : Fin 5 → Finset (Fin n)} (hd : ∀ i j, i ≠ j → Disjoint (ω i) (ω j)) :
    ∀ i j, i ≠ j → Disjoint (s138core s138σA ω i) (s138core s138σA ω j) := by
  intro i j hij
  refine hd _ _ fun h => hij ?_
  have := congrArg Fin.val h
  exact Fin.ext this

/-- The end of the estimate of the close pairs. -/
lemma s138_finish {P0 a ι e0 W : ℝ} {N c : ℕ} (ha : 0 ≤ a) (he00 : 0 ≤ e0)
    (hπ : a * ι * e0 ^ (N + c) ≤ P0) (hιe : 1 / 4 ≤ ι * e0 ^ c) (hW : W ≤ 1 / 4) :
    P0 + a * e0 ^ N * W ≤ 2 * P0 := by
  have h0 : 0 ≤ a * e0 ^ N := by positivity
  have h1 : a * e0 ^ N * W ≤ a * e0 ^ N * (ι * e0 ^ c) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  have e : a * e0 ^ N * (ι * e0 ^ c) = a * ι * e0 ^ (N + c) := by rw [pow_add]; ring
  linarith

/-- The cost of a close pair, cases A to C. -/
theorem s138_costA (j : Fin 3) {s : Fin 5 → ℕ} {M : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) (hcl : ¬ s138farA M ω ω') :
    (1 - 1 / 2 : ℝ) ^ (s120Forb s123Pc (s138core s138σA ω') \ s120Forb (s138PA j) ω).card ≤
      s138Wt ω s138σA (s138core s138σA ω') ((1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)))
        ((1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  simp only [s138farA, not_or, not_le] at hcl
  obtain ⟨c0, c1, c2⟩ := hcl
  refine s138_cost_of_ineq (s138PA j) s123Pc s138_Pc_injA hd (s138_core_disj hd') (s138tabA j)
    (s138_tabA_iff j) s138σA _ _ ?_
  refine s138_ineqA j (fun a i => (s138y ω (s138core s138σA ω') a i : ℝ)) M (by positivity)
    (fun a i => by positivity) ?_ ?_ ?_
  · have : s138y ω (s138core s138σA ω') 0 0 = (ω 0 ∩ ω' 0).card := rfl
    rw [this]
    have : (7 * M : ℝ) < 8 * (ω 0 ∩ ω' 0).card := by exact_mod_cast c0
    linarith
  · have : s138y ω (s138core s138σA ω') 1 1 = (ω 1 ∩ ω' 1).card := rfl
    rw [this]
    have : (7 * M : ℝ) < 8 * (ω 1 ∩ ω' 1).card := by exact_mod_cast c1
    linarith
  · have : s138y ω (s138core s138σA ω') 2 2 = (ω 2 ∩ ω' 2).card := rfl
    rw [this]
    have : (7 * M : ℝ) < 8 * (ω 2 ∩ ω' 2).card := by exact_mod_cast c2
    linarith

/-- The determination, cases A to C. -/
theorem s138_detA (j : Fin 3) {s : Fin 5 → ℕ} {x : Fin n × Fin n → Bool}
    {ω' ω'' : Fin 5 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n s) (hω'' : ω'' ∈ s062Cfg n s)
    (hG' : s138Good (s138PA j) ω' x) (hG'' : s138Good (s138PA j) ω'' x)
    (hc : s138core s138σA ω' = s138core s138σA ω'') : ω' = ω'' :=
  s138_det_gen (s138j j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    (by fin_cases j <;> decide) (by fin_cases j <;> decide) hω' hω'' hG' hG'' hc

/-- The determination, case D. -/
theorem s138_detD {s : Fin 5 → ℕ} {x : Fin n × Fin n → Bool}
    {ω' ω'' : Fin 5 → Finset (Fin n)} (hω' : ω' ∈ s062Cfg n s) (hω'' : ω'' ∈ s062Cfg n s)
    (hG' : s138Good s137Pb ω' x) (hG'' : s138Good s137Pb ω'' x)
    (hc : s138core s138σA ω' = s138core s138σA ω'') : ω' = ω'' :=
  s138_det_gen 2 (by decide) (by decide) (by decide) (by decide) hω' hω'' hG' hG'' hc

/-- **The close pairs, cases A to C**: at most `2 Pr(G_ω)`. -/
theorem s138_closeA (j : Fin 3) {s : Fin 5 → ℕ} {M : ℕ} (hM : 1 ≤ M)
    (hsM : ∀ i, s i ≤ M) {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {α : ℕ} (hα : (s120Forb (s138PA j) ω).card = α) {ι : ℝ}
    (hπ : (1 - 1 / 2 : ℝ) ^ α * ι * s062e0 (1 - 1 / 2) s s138rq ^ (n - ∑ a, s a) ≤
      pr (1 / 2) (s138Good (s138PA j) ω))
    (hnu : ∑ a, s a + ∑ i : Fin 3, s (s138σA i) ≤ n)
    (hιe : 1 / 4 ≤ ι * s062e0 (1 - 1 / 2) s s138rq ^ (∑ i : Fin 3, s (s138σA i)))
    (hW : 24 * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
      (s062U ω).card * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)))) ≤ 1 / 4) :
    ∑ ω' ∈ (s062Cfg n s).filter (fun ω' => ¬ s138farA M ω ω'),
      pr (1 / 2) (fun x => s138Good (s138PA j) ω x ∧ s138Good (s138PA j) ω' x) ≤
        2 * pr (1 / 2) (s138Good (s138PA j) ω) := by
  have hc := (s062_mem_cfg.1 hω).1
  set βa : ℝ := (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ))
  set βu : ℝ := (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))
  have hβa : 0 ≤ βa := by positivity
  have hβu : 0 ≤ βu := by positivity
  have hW0 : 0 ≤ (M : ℝ) * (n * βa + (s062U ω).card * βu) := by positivity
  have hMW : (M : ℝ) * (n * βa + (s062U ω).card * βu) ≤ 1 / 2 := by linarith
  have h := s138_close_sum s (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s138_rq_inj
    (s120Forb (s138PA j)) (s138Good (s138PA j)) hω (s138_forb_sub ω)
    (fun x hG => hG.1) (fun x hG v hv => s138_good_E hG hv) s138σA s123Pc s138σA
    (fun ω' => ¬ s138farA M ω ω')
    (fun ω' _ x hG => s138_K_gen s123Pc (s138_PA_core j) hG)
    (fun ω' hω' ω'' hω'' x hG' hG'' hc => s138_detA j hω' hω'' hG' hG'' hc) ?_ hβa hβu
    (fun ω' hω' hcl _ => s138_costA j hω hω' hcl) M hM (fun _ => 0)
    (fun i => by simp [hc]) (fun i => by rw [hc]; exact hsM _) hMW
  rotate_left
  · intro ω' hω' _ hnew x hG hG'
    have hc' := (s062_mem_cfg.1 hω').1
    have heq : s138core s138σA ω' = s138core s138σA ω := by
      funext i
      have hs := Finset.sdiff_eq_empty_iff_subset.1 (hnew i)
      refine Finset.eq_of_subset_of_card_le hs ?_
      simp only [s138core, hc', hc]
      exact le_rfl
    exact s138_detA j hω' hω hG' hG heq
  rw [hα] at h
  have hse : (M : ℝ) ^ (∑ _i : Fin 3, 0) = 1 := by simp
  rw [hse, mul_one] at h
  refine h.trans ?_
  have he00 : 0 ≤ s062e0 (1 - 1 / 2) s s138rq := s062e0_nonneg (by norm_num) (by norm_num) _ _
  refine s138_finish (by positivity) he00 ?_ hιe hW
  have e : n - (∑ a, s a + ∑ i : Fin 3, s (s138σA i)) + ∑ i : Fin 3, s (s138σA i) =
      n - ∑ a, s a := by omega
  rw [e]; exact hπ

/-- The ineq of case D for every rotation. -/
theorem s138_ineqD (k : Fin 3) (y : Fin 6 → Fin 3 → ℝ) (r M : ℝ) (h0 : ∀ a i, 0 ≤ y a i)
    (hc0 : ∑ a, y a 0 = r) (hc1 : ∑ a, y a 1 = r) (hc2 : ∑ a, y a 2 = r - 1)
    (hcl : 3 * M ≤ 4 * y (s138σD k 0).castSucc 0) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r) :
    (2 * (r - 1) - 3 / 4 * M) * ∑ i, y 5 i +
      (r - 2 - 3 / 4 * M) * ∑ i, ∑ a : Fin 5, (if a = s138σD k i then 0 else y a.castSucc i) ≤
    ∑ e, ∑ a, ∑ b, (if s138tabD a b then y a (s121Pc e).1 * y b (s121Pc e).2 else 0) := by
  fin_cases k
  · exact s138_ineqD0 y r M h0 hc0 hc1 hc2 hcl hrM hr
  · exact s138_ineqD1 y r M h0 hc0 hc1 hc2 hcl hrM hr
  · exact s138_ineqD2 y r M h0 hc0 hc1 hc2 hcl hrM hr

/-- The cost of a close pair, case D, rotation `k`. -/
theorem s138_costD (k : Fin 3) {s : Fin 5 → ℕ} {r M : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n s) (hω' : ω' ∈ s062Cfg n s) (hs0 : s 0 = r) (hs1 : s 1 = r)
    (hs2 : s 2 = r - 1) (hr1 : 1 ≤ r) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r)
    (hcl : 3 * M ≤ 4 * (ω (s138σD k 0) ∩ ω' 0).card) :
    (1 - 1 / 2 : ℝ) ^ (s120Forb s121Pc (s138core s138σA ω') \ s120Forb s137Pb ω).card ≤
      s138Wt ω (s138σD k) (s138core s138σA ω') ((1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M))
        ((1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) := by
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have hc' := (s062_mem_cfg.1 hω').1
  set c := s138core s138σA ω' with hcdef
  refine s138_cost_of_ineq s137Pb s121Pc s121_Pc_inj hd (s138_core_disj hd') s138tabD
    s138_tabD_iff (s138σD k) _ _ ?_
  have hcol : ∀ i, ∑ a, (s138y ω c a i : ℝ) = (c i).card := fun i => s138_col_sum hd c i
  have hcc : ∀ i, (c i).card = s (s138σA i) := fun i => hc' _
  refine s138_ineqD k (fun a i => (s138y ω c a i : ℝ)) r M (fun a i => by positivity) ?_ ?_ ?_
    ?_ (by exact_mod_cast hrM) (by exact_mod_cast hr)
  · rw [hcol, hcc]; exact_mod_cast hs0
  · rw [hcol, hcc]; exact_mod_cast hs1
  · rw [hcol, hcc]
    change ((s 2 : ℕ) : ℝ) = r - 1
    rw [hs2, Nat.cast_sub hr1, Nat.cast_one]
  · show (3 : ℝ) * M ≤ 4 * ((s138hat ω (s138σD k 0).castSucc ∩ c 0).card : ℝ)
    rw [s138_hat_cs]
    exact_mod_cast hcl

/-- `e` of case D. -/
def s138eD : Fin 3 → ℕ := ![0, 0, 1]

/-- **The close pairs of one rotation, case D.** -/
theorem s138_closeD_k (k : Fin 3) {s : Fin 5 → ℕ} {r M : ℕ} (hs0 : s 0 = r) (hs1 : s 1 = r)
    (hs2 : s 2 = r - 1) (hr1 : 1 ≤ r) (hrM : r ≤ M) (hr : 3 * M ≤ 4 * r)
    {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hMW : (M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) ≤ 1 / 2) :
    ∑ ω' ∈ (s062Cfg n s).filter (fun ω' => 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card),
      pr (1 / 2) (fun x => s138Good s137Pb ω x ∧ s138Good s137Pb ω' x) ≤
      pr (1 / 2) (s138Good s137Pb ω) + (1 - 1 / 2 : ℝ) ^ (s120Forb s137Pb ω).card *
        s062e0 (1 - 1 / 2) s s138rq ^ (n - (∑ a, s a + ∑ i : Fin 3, s (s138σA i))) *
        (24 * (M : ℝ) ^ (∑ i, s138eD i) * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) -
          3 / 4 * M) + (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)))) := by
  have hc := (s062_mem_cfg.1 hω).1
  have h0 : (ω 0).card = r := by rw [hc, hs0]
  have h1 : (ω 1).card = r := by rw [hc, hs1]
  have h2 : (ω 2).card = r - 1 := by rw [hc, hs2]
  refine s138_close_sum s (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) s138_rq_inj
    (s120Forb s137Pb) (s138Good s137Pb) hω (s138_forb_sub ω)
    (fun x hG => hG.1) (fun x hG v hv => s138_good_E hG hv) s138σA s121Pc (s138σD k) _
    (fun ω' _ x hG => s138_K_gen s121Pc s138_PD_core hG)
    (fun ω' hω' ω'' hω'' x hG' hG'' hc => s138_detD hω' hω'' hG' hG'' hc) ?_
    (by positivity) (by positivity)
    (fun ω' hω' hcl _ => s138_costD k hω hω' hs0 hs1 hs2 hr1 hrM hr hcl.le) M (by omega)
    s138eD ?_ ?_ hMW
  · intro ω' hω' hcl hnew x hG hG'
    have hc' := (s062_mem_cfg.1 hω').1
    have hsub : ∀ i : Fin 3, ω' (s138σA i) ⊆ ω (s138σD k i) := fun i =>
      Finset.sdiff_eq_empty_iff_subset.1 (hnew i)
    have hle : ∀ i : Fin 3, (ω' (s138σA i)).card ≤ (ω (s138σD k i)).card := fun i =>
      Finset.card_le_card (hsub i)
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · have heq : s138core s138σA ω' = s138core s138σA ω := by
        funext i
        have e : s138σD 0 i = s138σA i := by fin_cases i <;> rfl
        have hs := hsub i
        rw [e] at hs
        refine Finset.eq_of_subset_of_card_le hs ?_
        simp only [s138core]
        rw [hc', hc]
      exact s138_detD hω' hω hG' hG heq
    · have := hle 1
      have e1 : (ω' (s138σA 1)).card = r := by rw [hc']; exact hs1
      have e2 : s138σD 1 1 = 2 := rfl
      rw [e1, e2, h2] at this
      omega
    · have := hle 0
      have e1 : (ω' (s138σA 0)).card = r := by rw [hc']; exact hs0
      have e2 : s138σD 2 0 = 2 := rfl
      rw [e1, e2, h2] at this
      omega
  · intro i
    rw [hc]
    fin_cases k <;> fin_cases i <;>
      simp [s138σD, s138σA, s138eD, hs0, hs1, hs2] <;> omega
  · intro i
    rw [hc]
    fin_cases k <;> fin_cases i <;> simp [s138σD, hs0, hs1, hs2] <;> omega

end Modal.Random
