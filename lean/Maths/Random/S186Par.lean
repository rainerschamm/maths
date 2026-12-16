import Maths.Random.S186Asym

/-!
# S186 (general), part 14: the parameters of the second moment at a fixed `n`

The bounds `κ` of the overlap constant (`s186gκ`: Theorem 184's at the frame points, `ξ - 1` at
the remainder), the constants `Kt` (`T ≤ Kt L`), `KK`, and `ε = KK L/n`, `η = 2/n`,
`m₀ = ⌈2 log₂ L⌉`, `δ` (the bound of the excess of an outside point for the same seed), and at a
fixed `n` with the facts: `T ≤ Kt L` (`s186g_T_le`), `q^{k_t} ≤ ε` (`s186g_hε`), the remainder
and the children of `c` have `q^{k_t} ≤ η` (`s186g_hη`), `e₀ ≥ 1 - 2m ε` (`s186g_e0_ge`), the far
pairs `2^{|A∩A'|} ≤ θ^{|U∩U'|}` (`s186g_hΛ`, from `s184_card_AA_le`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}

/-- The bounds of the overlap constant: Theorem 184's, and `ξ - 1` for the remainder. -/
noncomputable def s186gκ (ch : S186gScheme m) (a : Fin m → ℝ) (ξ : ℝ) (i : Fin (m + 1)) : ℝ :=
  match s186gLift i with
  | some t => if ch.u = some t then ξ - 1 else s184κ ch.sc a t
  | none => if ch.u = none then ξ - 1 else 0

/-- `T ≤ Kt L`. -/
noncomputable def s186gKt (m : ℕ) (a : Fin m → ℝ) (ξ : ℝ) : ℝ :=
  2 * m * (2 : ℝ) ^ s184Aa a + ξ + 1

/-- The constant of `ε`. -/
noncomputable def s186gKK (m : ℕ) (a : Fin m → ℝ) (ξ : ℝ) : ℝ :=
  (2 : ℝ) ^ (s184Aa a + 1) + 2 + s186gKt m a ξ

noncomputable def s186gEps (m : ℕ) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  s186gKK m a ξ * s059L n / n

noncomputable def s186gM0 (n : ℕ) : ℕ := ⌈2 * Real.logb 2 (s059L n)⌉₊

/-- `δ`. -/
noncomputable def s186gDel (ch : S186gScheme m) (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
      (1 - 1 / 2 : ℝ) ^ (s186gk ch a ξ n ch.c.castSucc + s186gM0 n + 1)
    else (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc) +
    ((m + m : ℕ) : ℝ) ^ 2 * (s186gEps m a ξ n ^ 2 + 2 / n)

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {ξ : ℝ} {n : ℕ}

lemma s186g_Kt_pos (hξ : 1 < ξ) : 0 < s186gKt m a ξ := by unfold s186gKt; positivity

lemma s186g_KK_ge (hξ : 1 < ξ) : s186gKt m a ξ + 2 ≤ s186gKK m a ξ ∧
    (2 : ℝ) ^ (s184Aa a + 1) + 2 ≤ s186gKK m a ξ := by
  unfold s186gKK
  have := s186g_Kt_pos (m := m) (a := a) hξ
  constructor <;> [nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1))]; linarith]

/-- The remainder has at most `ξ L + 1` points. -/
lemma s186g_rem_le (F : S186gFacts ch a ξ n) :
    ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) ≤ ξ * s059L n + 1 := by
  have := F.bL'
  have : ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) ≤ s186gB ξ n := by
    exact_mod_cast Nat.sub_le _ _
  linarith

/-- `T ≤ Kt L`. -/
lemma s186g_T_le (F : S186gFacts ch a ξ n) (hξ : 1 < ξ) :
    ((∑ i, s186gk ch a ξ n i : ℕ) : ℝ) ≤ s186gKt m a ξ * s059L n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hA := s184_A_pos a
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ s184Aa a := Real.one_le_rpow (by norm_num) (by linarith)
  push_cast
  rw [Fin.sum_univ_castSucc]
  have hrem := s186g_rem_le F
  have h1 : ∀ t : Fin m, (s186gk ch a ξ n t.castSucc : ℝ) ≤
      (2 : ℝ) ^ s184Aa a * (s059L n + 1) + (if ch.u = some t then ξ * s059L n + 1 else 0) := by
    intro t
    rw [s186g_k_cs]
    split_ifs with h
    · have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
      push_cast at hrem ⊢; linarith
    · have := F.F.kK t; linarith
  have h2 : (s186gk ch a ξ n (Fin.last m) : ℝ) ≤
      (if ch.u = none then ξ * s059L n + 1 else 0) := by
    rw [s186g_k_last]
    split_ifs
    · exact hrem
    · simp
  have h3 : ∑ t : Fin m, (if ch.u = some t then ξ * s059L n + 1 else 0) +
      (if ch.u = none then ξ * s059L n + 1 else 0) = ξ * s059L n + 1 := by
    cases hu : ch.u with
    | none => simp
    | some u₀ =>
      simp only [Option.some_inj, reduceCtorEq, if_false, add_zero]
      rw [Finset.sum_ite_eq univ u₀]; simp
  calc ∑ t : Fin m, (s186gk ch a ξ n t.castSucc : ℝ) + s186gk ch a ξ n (Fin.last m)
      ≤ ∑ t : Fin m, ((2 : ℝ) ^ s184Aa a * (s059L n + 1) +
          (if ch.u = some t then ξ * s059L n + 1 else 0)) +
        (if ch.u = none then ξ * s059L n + 1 else 0) :=
        add_le_add (Finset.sum_le_sum fun t _ => h1 t) h2
    _ = m * ((2 : ℝ) ^ s184Aa a * (s059L n + 1)) + (ξ * s059L n + 1) := by
        rw [Finset.sum_add_distrib, add_assoc, h3]; simp
    _ ≤ s186gKt m a ξ * s059L n := by
        unfold s186gKt
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ m * (2 : ℝ) ^ s184Aa a := by positivity
        nlinarith

/-- `n q^{k_t} ≤ KK L` at every frame point. -/
lemma s186g_nx (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hξ : 1 < ξ) (t : Fin m) :
    (n : ℝ) * (1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc ≤ s186gKK m a ξ * s059L n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  obtain ⟨-, hK2⟩ := s186g_KK_ge (m := m) (a := a) hξ
  by_cases hut : ch.u = some t
  · rw [s186g_k_cs, if_pos hut]
    have h := F.rem2 (by rw [hut]; simp)
    have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.F.n1).symm
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s184k ch.sc a n ch.c) ≤ 1 := by
      rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    nlinarith
  · rw [s186g_k_t hsc hut]
    have := F.F.nx t
    have : ((2 : ℝ) ^ (s184Aa a + 1) + 2) * s059L n ≤ s186gKK m a ξ * s059L n :=
      mul_le_mul_of_nonneg_right hK2 (by linarith)
    linarith

/-- `q^{k_t} ≤ ε`. -/
lemma s186g_hε (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hξ : 1 < ξ) (t : Fin m) :
    (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc ≤ s186gEps m a ξ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.F.n1
  have h := s186g_nx hsc F hξ t
  unfold s186gEps
  rw [le_div_iff₀ hn0, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm]
  exact h

/-- The remainder and the children of `c`: `q^{k_t} ≤ 2/n`. -/
lemma s186g_hη (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (t : Fin m) (ht : ch.InSub t)
    (htc : t ≠ ch.c) : (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n t.castSucc ≤ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.F.n1
  rw [le_div_iff₀ hn0, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm]
  rcases ht with h | h | h
  · exact absurd h htc
  · have hut : ch.u ≠ some t := fun h' => by
      obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some h'
      rw [h.2] at h3; exact s186g_par_ne_self hsc hsc.c_ne h3.symm
    rw [s186g_k_t hsc hut]
    refine F.F.leaf_nx t ?_
    rintro (h' | ⟨w, hw, hpw⟩)
    · exact h.1 h'
    · exact hsc.leafC h.1 h.2 hw hpw
  · rw [s186g_k_cs, if_pos h]
    have h2 := F.rem2 (by rw [h]; simp)
    have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.F.n1).symm
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s184k ch.sc a n ch.c) ≤ 1 := by
      rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith

/-- `e₀ ≥ 1 - 2m ε`. -/
lemma s186g_e0_ge (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hξ : 1 < ξ)
    (hε1 : s186gEps m a ξ n ≤ 1) :
    1 - ((m + m : ℕ) : ℝ) * s186gEps m a ξ n ≤ s186gE ch (1 - 1 / 2) (s186gk ch a ξ n) := by
  rw [s186g_E_eq]
  refine le_trans ?_ (s186g_prod_one_sub _ _ (fun r _ => by positivity) fun r _ =>
    pow_le_one₀ (by norm_num) (by norm_num))
  have : ∑ r ∈ s186gAct ch, (1 - 1 / 2 : ℝ) ^ s186gk ch a ξ n
      (s186gCl (finSumFinEquiv.symm r)).castSucc ≤ ((m + m : ℕ) : ℝ) * s186gEps m a ξ n := by
    calc _ ≤ ∑ _r ∈ s186gAct ch, s186gEps m a ξ n :=
          Finset.sum_le_sum fun r _ => s186g_hε hsc F hξ _
      _ = (s186gAct ch).card * s186gEps m a ξ n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h0 : 0 ≤ s186gEps m a ξ n := by
            unfold s186gEps
            have h1 := (s186g_KK_ge (m := m) (a := a) hξ).2
            have h2 : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
            exact div_nonneg (mul_nonneg (by linarith) (by linarith [F.F.L2])) (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact_mod_cast s186g_card_act ch
  linarith

/-- The scale of the overlap bound. -/
noncomputable def s186gMM (a : Fin m → ℝ) (ξ : ℝ) (n : ℕ) : ℝ :=
  s059L n + 1 + (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1)

/-- The sizes are at most `κ M`. -/
lemma s186g_kκ (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (i : Fin (m + 1)) :
    (s186gk ch a ξ n i : ℝ) ≤ s186gκ ch a ξ i * s186gMM a ξ n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hξ1 : 0 < ξ - 1 := by linarith
  have hlog : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
  have hA := s184_A_pos a
  have hD : 0 ≤ (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1) := by positivity
  have hrem : ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) ≤ (ξ - 1) * s186gMM a ξ n := by
    obtain ⟨-, hkc⟩ := F.F.crit_L _ hc
    have hsub : ((s186gB ξ n - s184k ch.sc a n ch.c : ℕ) : ℝ) =
        (s186gB ξ n : ℝ) - s184k ch.sc a n ch.c := by
      rw [Nat.cast_sub (by have := F.kcb; omega)]
    rw [hsub]
    unfold s186gMM
    rw [mul_add, mul_div_cancel₀ _ hξ1.ne']
    have := F.bL'
    nlinarith
  have hκ1 : ∀ t, 1 ≤ s184κ ch.sc a t := fun t => by
    unfold s184κ; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
  rcases s186g_cases i with ⟨t, rfl⟩ | rfl
  · simp only [s186gκ, s186g_lift_cs]
    rw [s186g_k_cs]
    split_ifs with h
    · exact hrem
    · have := F.F.kκ t
      have : s184κ ch.sc a t * (s059L n + 1) ≤ s184κ ch.sc a t * s186gMM a ξ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hκ1 t])
        unfold s186gMM; linarith
      linarith
  · simp only [s186gκ, s186g_lift_last]
    rw [s186g_k_last]
    split_ifs with h
    · exact hrem
    · simp

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{cL}`. -/
lemma s186g_hΛ (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) {c : ℝ} {i₁ : ℕ}
    (hci : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n ≤ c * s059L n) :
    ∀ ω ∈ s062Cfg n (s186gk ch a ξ n), ∀ ω' ∈ s062Cfg n (s186gk ch a ξ n),
      (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁ →
        (2 : ℝ) ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤
          s184θ c n ^ (s062U ω ∩ s062U ω').card := by
  intro ω hω ω' hω' hi
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hM : 0 < s186gMM a ξ n := by
    unfold s186gMM
    have : 0 ≤ (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1) := by
      have := s184_A_pos a
      have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
      have : 0 < ξ - 1 := by linarith
      positivity
    linarith
  have h := s184_card_AA_le hω hω' ch.sc.s.castSucc hτ hτ0 hM (s186g_kκ hsc F hc hξ)
  have hi' : ((ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card : ℝ) ≤ i₁ := by exact_mod_cast hi
  have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
  have hcard : ((s186gA RF ch ω ∩ s186gA RF ch ω').card : ℝ) ≤
      c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) hU0)
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard

end Modal.GenSM
