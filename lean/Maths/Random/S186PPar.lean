import Maths.Random.S186PBnd

/-!
# S186P, part 5: the parameters of the second moment at a fixed `n`

The bounds `κ` of the overlap constant (`s186qκ`: Theorem 184's at the frame points, `ξ - 1` at
the remainder), the constants `Kt` (`T ≤ Kt L`), `KK`, and `ε = KK L/n`, `η = 2/n`,
`m₀ = ⌈2 log₂ L⌉`, `δ` (the bound of the excess of an outside point for the same seed), and at a
fixed `n` with the facts: `T ≤ Kt L` (`s186q_T_le`), `q^{k_t} ≤ ε` (`s186q_hε`), the remainder
and the children of `c` have `q^{k_t} ≤ η` (`s186q_hη`), `e₀ ≥ 1 - 2m ε` (`s186q_e0_ge`), the far
pairs `2^{|A∩A'|} ≤ θ^{|U∩U'|}` (`s186q_hΛ`, from `s184_card_AA_le`).

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Par` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Par`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}

/-- The bounds of the overlap constant: Theorem 184's, and `ξ - 1` for the remainder. -/
noncomputable def s186qκ (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (i : Fin
    (m + 1)) : ℝ :=
  match s186gLift i with
  | some t => if ch.u = some t then ξ - 1 else s185pκ ch.sc a rg t
  | none => if ch.u = none then ξ - 1 else 0

/-- `T ≤ Kt L`. -/
noncomputable def s186qKt (m : ℕ) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) : ℝ :=
  2 * m * s185pKk a rg + ξ + 1

/-- The constant of `ε`. -/
noncomputable def s186qKK (m : ℕ) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) : ℝ :=
  (2 : ℝ) ^ (s184Aa a + 1) + 2 + s186qKt m a rg ξ

noncomputable def s186qEps (m : ℕ) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  s186qKK m a rg ξ * s059L n / n

noncomputable def s186qM0 (n : ℕ) : ℕ := ⌈2 * Real.logb 2 (s059L n)⌉₊

/-- `δ`. -/
noncomputable def s186qDel (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ)
    : ℝ :=
  ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
      (1 - 1 / 2 : ℝ) ^ (s186qk ch a rg ξ n ch.c.castSucc + s186qM0 n + 1)
    else (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc) +
    ((m + m : ℕ) : ℝ) ^ 2 * (s186qEps m a rg ξ n ^ 2 + 2 / n)

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ} {n : ℕ}

lemma s186q_Kt_pos (hξ : 1 < ξ) : 0 < s186qKt m a rg ξ := by
  unfold s186qKt
  have hK : 0 ≤ s185pKk a rg := by unfold s185pKk; have := s185p_R_nonneg rg; positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith [mul_nonneg hm hK]

lemma s186q_KK_ge (hξ : 1 < ξ) : s186qKt m a rg ξ + 2 ≤ s186qKK m a rg ξ ∧
    (2 : ℝ) ^ (s184Aa a + 1) + 2 ≤ s186qKK m a rg ξ := by
  unfold s186qKK
  have := s186q_Kt_pos (m := m) (a := a) (rg := rg) hξ
  constructor <;> [nlinarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1))]; linarith]

/-- The remainder has at most `ξ L + 1` points. -/
lemma s186q_rem_le (F : S186qFacts ch a rg ξ n) :
    ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) ≤ ξ * s059L n + 1 := by
  have := F.bL'
  have : ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) ≤ s186gB ξ n := by
    exact_mod_cast Nat.sub_le _ _
  linarith

/-- `T ≤ Kt L`. -/
lemma s186q_T_le (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ) :
    ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ≤ s186qKt m a rg ξ * s059L n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hA := s184_A_pos a
  have h2A : (0 : ℝ) ≤ s185pKk a rg := by unfold s185pKk; have := s185p_R_nonneg rg; positivity
  push_cast
  rw [Fin.sum_univ_castSucc]
  have hrem := s186q_rem_le F
  have h1 : ∀ t : Fin m, (s186qk ch a rg ξ n t.castSucc : ℝ) ≤
      s185pKk a rg * (s059L n + 1) + (if ch.u = some t then ξ * s059L n + 1 else 0) := by
    intro t
    rw [s186q_k_cs]
    split_ifs with h
    · have : (0 : ℝ) ≤ s185pKk a rg * (s059L n + 1) := by positivity
      push_cast at hrem ⊢; linarith
    · have := F.F.kK t; linarith
  have h2 : (s186qk ch a rg ξ n (Fin.last m) : ℝ) ≤
      (if ch.u = none then ξ * s059L n + 1 else 0) := by
    rw [s186q_k_last]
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
  calc ∑ t : Fin m, (s186qk ch a rg ξ n t.castSucc : ℝ) + s186qk ch a rg ξ n (Fin.last m)
      ≤ ∑ t : Fin m, (s185pKk a rg * (s059L n + 1) +
          (if ch.u = some t then ξ * s059L n + 1 else 0)) +
        (if ch.u = none then ξ * s059L n + 1 else 0) :=
        add_le_add (Finset.sum_le_sum fun t _ => h1 t) h2
    _ = m * (s185pKk a rg * (s059L n + 1)) + (ξ * s059L n + 1) := by
        rw [Finset.sum_add_distrib, add_assoc, h3]; simp
    _ ≤ s186qKt m a rg ξ * s059L n := by
        unfold s186qKt
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ m * s185pKk a rg := by positivity
        nlinarith

/-- `n q^{k_t} ≤ KK L` at every frame point. -/
lemma s186q_nx (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ) (t : Fin m) :
    (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤ s186qKK m a rg ξ * s059L n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  obtain ⟨-, hK2⟩ := s186q_KK_ge (m := m) (a := a) (rg := rg) hξ
  by_cases hut : ch.u = some t
  · rw [s186q_k_cs, if_pos hut]
    have h := F.rem2 (by rw [hut]; simp)
    have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.F.n1).symm
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s185pk ch.sc a rg n ch.c) ≤ 1 := by
      rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (s184Aa a + 1) := by positivity
    nlinarith
  · rw [s186q_k_t hsc hut]
    have := F.F.nx t
    have : ((2 : ℝ) ^ (s184Aa a + 1) + 2) * s059L n ≤ s186qKK m a rg ξ * s059L n :=
      mul_le_mul_of_nonneg_right hK2 (by linarith)
    linarith

/-- `q^{k_t} ≤ ε`. -/
lemma s186q_hε (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ) (t : Fin m) :
    (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤ s186qEps m a rg ξ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.F.n1
  have h := s186q_nx hsc F hξ t
  unfold s186qEps
  rw [le_div_iff₀ hn0, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm]
  exact h

/-- The remainder and the children of `c`: `q^{k_t} ≤ 2/n`. -/
lemma s186q_hη (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (t : Fin m) (ht : ch.InSub t)
    (htc : t ≠ ch.c) : (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.F.n1
  rw [le_div_iff₀ hn0, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_comm]
  rcases ht with h | h | h
  · exact absurd h htc
  · have hut : ch.u ≠ some t := fun h' => by
      obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some h'
      rw [h.2] at h3; exact s186g_par_ne_self hsc hsc.c_ne h3.symm
    rw [s186q_k_t hsc hut]
    refine F.F.leaf_nx t ?_
    rintro (h' | ⟨w, hw, hpw⟩)
    · exact h.1 h'
    · exact hsc.leafC h.1 h.2 hw hpw
  · rw [s186q_k_cs, if_pos h]
    have h2 := F.rem2 (by rw [h]; simp)
    have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.F.n1).symm
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s185pk ch.sc a rg n ch.c) ≤ 1 := by
      rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith

/-- `e₀ ≥ 1 - 2m ε`. -/
lemma s186q_e0_ge (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ)
    (hε1 : s186qEps m a rg ξ n ≤ 1) :
    1 - ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) := by
  rw [s186g_E_eq]
  refine le_trans ?_ (s186g_prod_one_sub _ _ (fun r _ => by positivity) fun r _ =>
    pow_le_one₀ (by norm_num) (by norm_num))
  have : ∑ r ∈ s186gAct ch, (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n
      (s186gCl (finSumFinEquiv.symm r)).castSucc ≤ ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n := by
    calc _ ≤ ∑ _r ∈ s186gAct ch, s186qEps m a rg ξ n :=
          Finset.sum_le_sum fun r _ => s186q_hε hsc F hξ _
      _ = (s186gAct ch).card * s186qEps m a rg ξ n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have h0 : 0 ≤ s186qEps m a rg ξ n := by
            unfold s186qEps
            have h1 := (s186q_KK_ge (m := m) (a := a) (rg := rg) hξ).2
            have h2 : (0 : ℝ) < (2 : ℝ) ^ (s184Aa a + 1) := by positivity
            exact div_nonneg (mul_nonneg (by linarith) (by linarith [F.F.L2])) (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact_mod_cast s186g_card_act ch
  linarith

/-- The scale of the overlap bound. -/
noncomputable def s186qMM (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  s059L n + s185pG n + 1 + (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1)

/-- The sizes are at most `κ M`. -/
lemma s186q_kκ (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (i : Fin (m + 1)) :
    (s186qk ch a rg ξ n i : ℝ) ≤ s186qκ ch a rg ξ i * s186qMM a rg ξ n := by
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hξ1 : 0 < ξ - 1 := by linarith
  have hlog : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
  have hA := s184_A_pos a
  have hD : 0 ≤ (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1) := by positivity
  have hrem : ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) ≤ (ξ - 1) * s186qMM a rg ξ n := by
    obtain ⟨-, hkc⟩ := F.F.crit_L _ hc
    have hsub : ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ) =
        (s186gB ξ n : ℝ) - s185pk ch.sc a rg n ch.c := by
      rw [Nat.cast_sub (by have := F.kcb; omega)]
    rw [hsub]
    unfold s186qMM
    rw [mul_add, mul_div_cancel₀ _ hξ1.ne']
    have := F.bL'
    have := F.F.hG0
    nlinarith
  have hκ1 : ∀ t, 1 ≤ s185pκ ch.sc a rg t := fun t => by
    unfold s185pκ
    split_ifs
    · exact le_rfl
    · exact le_trans (by exact_mod_cast F.hr1 t) (le_max_left _ _)
  rcases s186g_cases i with ⟨t, rfl⟩ | rfl
  · simp only [s186qκ, s186g_lift_cs]
    rw [s186q_k_cs]
    split_ifs with h
    · exact hrem
    · have := F.F.kκ t
      have : s185pκ ch.sc a rg t * (s059L n + s185pG n + 1) ≤
          s185pκ ch.sc a rg t * s186qMM a rg ξ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [hκ1 t])
        unfold s186qMM; linarith
      linarith
  · simp only [s186qκ, s186g_lift_last]
    rw [s186q_k_last]
    split_ifs with h
    · exact hrem
    · simp

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with `θ = 2^{cL}`. -/
lemma s186q_hΛ (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186qκ ch a rg ξ) τ) {c : ℝ} {i₁ : ℕ}
    (hci : 2 * (i₁ : ℝ) + τ * s186qMM a rg ξ n ≤ c * s059L n) :
    ∀ ω ∈ s062Cfg n (s186qk ch a rg ξ n), ∀ ω' ∈ s062Cfg n (s186qk ch a rg ξ n),
      (ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card ≤ i₁ →
        (2 : ℝ) ^ (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤
          s184θ c n ^ (s062U ω ∩ s062U ω').card := by
  intro ω hω ω' hω' hi
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hM : 0 < s186qMM a rg ξ n := by
    unfold s186qMM
    have : 0 ≤ (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1) := by
      have := s184_A_pos a
      have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
      have : 0 < ξ - 1 := by linarith
      positivity
    linarith [F.F.hG0]
  have h := s184_card_AA_le hω hω' ch.sc.s.castSucc hτ hτ0 hM (s186q_kκ hsc F hc hξ)
  have hi' : ((ω ch.sc.s.castSucc ∩ ω' ch.sc.s.castSucc).card : ℝ) ≤ i₁ := by exact_mod_cast hi
  have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
  have hcard : ((s186gA RF ch ω ∩ s186gA RF ch ω').card : ℝ) ≤
      c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) hU0)
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard

end Modal.GenSM
