import Maths.Random.S186PTerm

/-!
# S186P, part 7: the remaining estimates at a fixed `n`

* `s186q_hδn`: `n δ/e₀² ≤ costD + 2m + 3 + 2R²` (the outside points of two choices with the
  same seed cost the requirements of the determined part once; `R = 2m`);
* `s186q_hP`: the sums over the sets of the children of `c'` are at most twice their main terms;
* `s186q_e0_pow`: `e₀^j ≥ 1/2` when `j R ε ≤ 1/2`.

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Glue` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Glue`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ} {n : ℕ}

/-- `e₀^j ≥ 1/2`. -/
lemma s186q_e0_pow (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ) (j : ℕ)
    (hε1 : s186qEps m a rg ξ n ≤ 1) (hRε : ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ 1 / 4)
    (hj : (j : ℝ) * (((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n) ≤ 1 / 2) :
    1 / 2 ≤ s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ j := by
  have he := s186q_e0_ge hsc F hξ hε1
  set x := ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n
  have h1 := one_add_mul_le_pow (a := -x) (by linarith) j
  have h2 : (1 - x) ^ j ≤ s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ j :=
    pow_le_pow_left₀ (by linarith) he j
  rw [show (1 : ℝ) + -x = 1 - x by ring] at h1
  nlinarith

/-- `n q^{k_t}` by kind. -/
lemma s186q_nx_kind (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (t : Fin m) :
    (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤
      (if ch.sc.Crit t then s184β a t n * s059L n else 2) := by
  have hu0 : ∀ t, ch.u = some t → ¬ ch.sc.Crit t := fun t h => by
    obtain ⟨h1, -, -, -, h5⟩ := hsc.rem_some h
    rintro (h' | ⟨w, hw, hpw⟩)
    · exact h1 h'
    · exact h5 w hw hpw
  by_cases hut : ch.u = some t
  · rw [if_neg (hu0 t hut), s186q_k_cs, if_pos hut]
    have h := F.rem2 (by rw [hut]; simp)
    have hn1 : 1 ≤ n := F.F.n1
    have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s185pk ch.sc a rg n ch.c) ≤ 1 := by
      have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L hn1).symm
      rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
  · rw [s186q_k_t hsc hut]
    split_ifs with hc'
    · exact le_of_eq (F.F.crit_nx t hc')
    · exact F.F.leaf_nx t hc'

/-- **`n δ / e₀² ≤ costD + 2m + 3 + 2R²`.** -/
lemma s186q_hδn (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hε1 : s186qEps m a rg ξ n ≤ 1)
    (hRε : ((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n ≤ 1 / 4)
    (hm0 : (2 : ℝ) ^ (s184Aa a + 1) * s059L n * (1 / 2 : ℝ) ^ s186qM0 n ≤ 1)
    (hnε : ((m + m : ℕ) : ℝ) ^ 2 * (n * s186qEps m a rg ξ n ^ 2) ≤ 1)
    (h4 : 4 * (((m + m : ℕ) : ℝ) * s186qEps m a rg ξ n) *
      (2 * m * (2 : ℝ) ^ s184Aa a * s059L n + 2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) ≤ 1) :
    (n : ℝ) * (s186qDel ch a rg ξ n / s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ 2) ≤
      s059L n * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
        s059L n * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) +
        (2 * m + 3 + 2 * ((m + m : ℕ) : ℝ) ^ 2) := by
  classical
  set L := s059L n
  set k := s186qk ch a rg ξ n with hkdef
  set ε := s186qEps m a rg ξ n
  set R : ℝ := ((m + m : ℕ) : ℝ)
  set e0 := s186gE ch (1 - 1 / 2) k
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hcritD : ∀ t, ch.sc.HasD t → ch.sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hε0 : 0 ≤ ε := le_trans (by positivity) (s186q_hε hsc F hξ ch.sc.s)
  have hβA : ∀ t, ch.sc.Crit t → s184β a t n ≤ (2 : ℝ) ^ s184Aa a := fun t h =>
    (F.F.crit_β t h).2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [s184_abs_le_A a t, le_abs_self (a t)]))
  -- the chosen point with the shift `m₀ + 1`
  have hkc : k ch.c.castSucc = s185pk ch.sc a rg n ch.c := s186q_k_c hsc
  have hcm : (n : ℝ) * (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + s186qM0 n + 1) ≤ 1 / 4 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, add_assoc, pow_add, ← mul_assoc]
    have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ k ch.c.castSucc ≤ (2 : ℝ) ^ s184Aa a * L := by
      rw [hkc, F.F.crit_nx _ hc]; exact mul_le_mul_of_nonneg_right (hβA _ hc) (by linarith)
    have e2 : (2 : ℝ) ^ (s184Aa a + 1) = 2 * (2 : ℝ) ^ s184Aa a := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [e2] at hm0
    calc (n : ℝ) * (1 / 2 : ℝ) ^ k ch.c.castSucc * (1 / 2 : ℝ) ^ (s186qM0 n + 1)
        ≤ (2 : ℝ) ^ s184Aa a * L * (1 / 2 : ℝ) ^ (s186qM0 n + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 * (2 : ℝ) ^ s184Aa a * L * (1 / 2 : ℝ) ^ s186qM0 n) / 4 := by ring
      _ ≤ 1 / 4 := by linarith
  -- the first part of `δ`
  have hsplit := s186g_sum_act ch (fun s => if s186gCl s = ch.c then
    (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + s186qM0 n + 1)
    else (1 - 1 / 2 : ℝ) ^ k (s186gCl s).castSucc)
  have hpt1 : ∀ t, (n : ℝ) * (if t = ch.c then (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc +
      s186qM0 n + 1) else (1 - 1 / 2 : ℝ) ^ k t.castSucc) ≤
      L * (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) + 2 +
        (if t = ch.c then 1 / 4 else 0) := by
    intro t
    by_cases htc : t = ch.c
    · subst htc; simp only [if_true]; simp; linarith
    · simp only [htc, if_false, ne_eq, not_false_eq_true, and_true, add_zero]
      have := s186q_nx_kind hsc F t
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      split_ifs at this ⊢ with h
      · linarith
      · linarith
  have hpt2 : ∀ t, (n : ℝ) * (if ch.sc.HasD t then (if t = ch.c then (1 - 1 / 2 : ℝ) ^
      (k ch.c.castSucc + s186qM0 n + 1) else (1 - 1 / 2 : ℝ) ^ k t.castSucc) else 0) ≤
      L * (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) +
        (if t = ch.c then 1 / 4 else 0) := by
    intro t
    by_cases hD : ch.sc.HasD t
    · by_cases htc : t = ch.c
      · subst htc; simp [hD]; linarith
      · have := s186q_nx_kind hsc F t
        rw [if_pos (hcritD t hD)] at this
        simp only [hD, htc, if_true, if_false, ne_eq, not_false_eq_true, and_self, add_zero]
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; linarith
    · simp [hD]
      split_ifs <;> norm_num
  set Δ₁ := ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
      (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + s186qM0 n + 1)
    else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc)
  have hΔ₁eq : Δ₁ = ∑ t, (if t = ch.c then (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + s186qM0 n + 1)
        else (1 - 1 / 2 : ℝ) ^ k t.castSucc) +
      ∑ t, (if ch.sc.HasD t then (if t = ch.c then (1 - 1 / 2 : ℝ) ^
        (k ch.c.castSucc + s186qM0 n + 1) else (1 - 1 / 2 : ℝ) ^ k t.castSucc) else 0) := by
    exact hsplit
  set costD := L * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
    L * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0)
  have hnΔ : (n : ℝ) * Δ₁ ≤ costD + 2 * m + 1 / 2 := by
    rw [hΔ₁eq, mul_add, Finset.mul_sum, Finset.mul_sum]
    have s1 := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin m))) => hpt1 t
    have s2 := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin m))) => hpt2 t
    have e1 : ∑ t : Fin m, (L * (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) + 2 +
        (if t = ch.c then (1 / 4 : ℝ) else 0)) =
        L * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) + 2 * m + 1 / 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' univ ch.c,
        if_pos (mem_univ _), ← Finset.mul_sum]
      simp [mul_comm]
    have e2 : ∑ t : Fin m, (L * (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) +
        (if t = ch.c then (1 / 4 : ℝ) else 0)) =
        L * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) + 1 / 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ ch.c, if_pos (mem_univ _),
        ← Finset.mul_sum]
    rw [e1] at s1
    rw [e2] at s2
    simp only [costD]
    linarith
  have hcostD : costD ≤ 2 * m * (2 : ℝ) ^ s184Aa a * L := by
    have h1 : ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) ≤
        m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t h.1
            · positivity
        _ = _ := by simp
    have h2 : ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) ≤
        m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t (hcritD t h.1)
            · positivity
        _ = _ := by simp
    simp only [costD]; nlinarith
  -- `n δ`
  have hnδ : (n : ℝ) * s186qDel ch a rg ξ n ≤ costD + 2 * m + 3 / 2 + 2 * R ^ 2 := by
    have e : s186qDel ch a rg ξ n = Δ₁ + R ^ 2 * (ε ^ 2 + 2 / n) := rfl
    rw [e, mul_add]
    have : (n : ℝ) * (R ^ 2 * (ε ^ 2 + 2 / n)) = R ^ 2 * (n * ε ^ 2) + 2 * R ^ 2 := by
      field_simp
    rw [this]; linarith
  have hδ0 : 0 ≤ s186qDel ch a rg ξ n := by
    unfold s186qDel
    have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
      (by split_ifs <;> positivity : (0 : ℝ) ≤ (if s186gCl (finSumFinEquiv.symm r) = ch.c then
        (1 - 1 / 2 : ℝ) ^ (s186qk ch a rg ξ n ch.c.castSucc + s186qM0 n + 1)
        else (1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n (s186gCl (finSumFinEquiv.symm r)).castSucc))
    positivity
  -- `1/e₀² ≤ 1 + 4Rε`
  have he := s186q_e0_ge hsc F hξ hε1
  have hinv := s186g_inv_sq_le (x := R * ε) (by positivity) hRε he
  have hnδ0 : 0 ≤ (n : ℝ) * s186qDel ch a rg ξ n := by positivity
  calc (n : ℝ) * (s186qDel ch a rg ξ n / e0 ^ 2) = (n * s186qDel ch a rg ξ n) * (1 / e0 ^ 2) := by
        ring
    _ ≤ (n * s186qDel ch a rg ξ n) * (1 + 4 * (R * ε)) := mul_le_mul_of_nonneg_left hinv hnδ0
    _ = n * s186qDel ch a rg ξ n + 4 * (R * ε) * (n * s186qDel ch a rg ξ n) := by ring
    _ ≤ (costD + 2 * m + 3 / 2 + 2 * R ^ 2) +
          4 * (R * ε) * (2 * m * (2 : ℝ) ^ s184Aa a * L + 2 * m + 3 + 2 * R ^ 2) :=
        add_le_add hnδ (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ _ := by linarith

/-- **The sums over the sets of the children of `c'`**: the product of the corrections is at
most `2`. -/
lemma s186q_hP (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hm0k : s186qM0 n + 1 ≤ s185pk ch.sc a rg n ch.c)
    (hkn2 : 4 * s185pKk a rg * s059L n ≤ n)
    (hexp : (m : ℝ) * (4 * (s185pKk a rg) ^ 3 * s059L n * (1 / 2 : ℝ) ^ s186qM0 n) ≤
      1 / 2) :
    ∏ t ∈ s186gCh ch, (1 + s186qk ch a rg ξ n t.castSucc *
      2 ^ (s186qk ch a rg ξ n ch.c.castSucc - (s186qM0 n + 1)) /
        ((n - s186qk ch a rg ξ n t.castSucc : ℕ) : ℝ)) ^ s186qk ch a rg ξ n t.castSucc ≤ 2 := by
  classical
  set L := s059L n
  set W := s185pKk a rg with hW
  set m₀ := s186qM0 n
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ s184Aa a :=
    Real.one_le_rpow (by norm_num) (by linarith [s184_A_pos a])
  have hAW : (2 : ℝ) ^ s184Aa a ≤ W := by
    rw [hW]; unfold s185pKk; have := s185p_R_nonneg rg; nlinarith
  have hW1 : 1 ≤ W := le_trans hA1 hAW
  have hkc : s186qk ch a rg ξ n ch.c.castSucc = s185pk ch.sc a rg n ch.c := s186q_k_c hsc
  -- `2^{k_c} ≤ W n / L`
  obtain ⟨hβ1, -⟩ := F.F.crit_β _ hc
  have hβc : 1 ≤ W * s184β a ch.c n := by
    have h1 : 1 ≤ (2 : ℝ) ^ (a ch.c + s184Aa a) :=
      Real.one_le_rpow (by norm_num) (by linarith [s184_abs_le_A a ch.c, neg_abs_le (a ch.c)])
    rw [Real.rpow_add (by norm_num)] at h1
    have hβ0 : 0 ≤ s184β a ch.c n := le_trans (by positivity) hβ1.le
    nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a)]
  have h2kc : (2 : ℝ) ^ s185pk ch.sc a rg n ch.c ≤ W * n / L := by
    have hnx := F.F.crit_nx _ hc
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ s185pk ch.sc a rg n ch.c := by positivity
    have e : (2 : ℝ) ^ s185pk ch.sc a rg n ch.c * (1 / 2 : ℝ) ^ s185pk ch.sc a rg n ch.c = 1 := by
      rw [← mul_pow]; norm_num
    rw [le_div_iff₀ (by linarith)]
    have : (2 : ℝ) ^ s185pk ch.sc a rg n ch.c * (s184β a ch.c n * L) = n := by
      rw [← hnx, ← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, e, mul_one]
    nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s185pk ch.sc a rg n ch.c)]
  have h2a : (2 : ℝ) ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) ≤ W * n / L * (1 / 2 : ℝ) ^ m₀ / 2
      := by
    have e : (2 : ℝ) ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) * 2 ^ (m₀ + 1) =
        2 ^ s185pk ch.sc a rg n ch.c := by rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℝ) ^ (m₀ + 1) * ((1 / 2 : ℝ) ^ m₀ / 2) = 1 := by
      rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1))
        = (2 : ℝ) ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) * 2 ^ (m₀ + 1) *
            ((1 / 2 : ℝ) ^ m₀ / 2) := by rw [mul_assoc, e2, mul_one]
      _ = 2 ^ s185pk ch.sc a rg n ch.c * ((1 / 2 : ℝ) ^ m₀ / 2) := by rw [e]
      _ ≤ W * n / L * ((1 / 2 : ℝ) ^ m₀ / 2) :=
          mul_le_mul_of_nonneg_right h2kc (by positivity)
      _ = _ := by ring
  -- each factor
  set c0 := 4 * W ^ 3 * L * (1 / 2 : ℝ) ^ m₀
  have hfac : ∀ t ∈ s186gCh ch, (1 + s186qk ch a rg ξ n t.castSucc *
      2 ^ (s186qk ch a rg ξ n ch.c.castSucc - (m₀ + 1)) /
        ((n - s186qk ch a rg ξ n t.castSucc : ℕ) : ℝ)) ^ s186qk ch a rg ξ n t.castSucc ≤
      Real.exp c0 := by
    intro t ht
    have ht' : ch.ChildC t := (mem_filter.1 ht).2
    have hut : ch.u ≠ some t := fun h => by
      obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some h
      rw [ht'.2] at h3; exact s186g_par_ne_self hsc hsc.c_ne h3.symm
    rw [s186q_k_t hsc hut, hkc]
    set kt := s185pk ch.sc a rg n t
    have hkt : (kt : ℝ) ≤ 2 * W * L := by
      have := F.F.kK t; nlinarith
    have hkt0 : (0 : ℝ) ≤ kt := Nat.cast_nonneg _
    have hnk : (n : ℝ) / 2 ≤ ((n - kt : ℕ) : ℝ) := by
      have hle : kt ≤ n := by
        have : (kt : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      rw [Nat.cast_sub hle]; nlinarith
    have hx : (kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) / ((n - kt : ℕ) : ℝ) ≤
        2 * W ^ 2 * (1 / 2 : ℝ) ^ m₀ := by
      rw [div_le_iff₀ (by linarith)]
      calc (kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1))
          ≤ (2 * W * L) * (W * n / L * (1 / 2 : ℝ) ^ m₀ / 2) :=
            mul_le_mul hkt h2a (by positivity) (by positivity)
        _ = 2 * W ^ 2 * (1 / 2 : ℝ) ^ m₀ * (n / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hnk (by positivity)
    have hx0 : 0 ≤ (kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) / ((n - kt : ℕ) : ℝ) := by
      positivity
    calc (1 + (kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) / ((n - kt : ℕ) : ℝ)) ^ kt
        ≤ Real.exp ((kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) /
            ((n - kt : ℕ) : ℝ)) ^ kt :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ((kt : ℝ) *
            2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) / ((n - kt : ℕ) : ℝ))]) _
      _ = Real.exp (kt * ((kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) /
            ((n - kt : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp c0 := by
          refine Real.exp_le_exp.2 ?_
          calc (kt : ℝ) * ((kt : ℝ) * 2 ^ (s185pk ch.sc a rg n ch.c - (m₀ + 1)) /
                ((n - kt : ℕ) : ℝ)) ≤ (2 * W * L) * (2 * W ^ 2 * (1 / 2 : ℝ) ^ m₀) :=
                mul_le_mul hkt hx hx0 (by positivity)
            _ = c0 := by simp only [c0]; ring
  have hc0 : 0 ≤ c0 := by positivity
  have hcard : ((s186gCh ch).card : ℝ) ≤ m := by
    have := Finset.card_le_univ (s186gCh ch)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  calc _ ≤ ∏ _t ∈ s186gCh ch, Real.exp c0 :=
        Finset.prod_le_prod₀ (fun t _ => by
          have : 0 ≤ (s186qk ch a rg ξ n t.castSucc : ℝ) *
              2 ^ (s186qk ch a rg ξ n ch.c.castSucc - (m₀ + 1)) /
              ((n - s186qk ch a rg ξ n t.castSucc : ℕ) : ℝ) := by positivity
          positivity) hfac
    _ = Real.exp ((s186gCh ch).card * c0) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right hcard hc0; linarith)
    _ ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]

/-! ## The error budget -/

lemma s186q_logb_le (L : ℝ) (hL : 1 ≤ L) : Real.logb 2 L ≤ 6 * L ^ (1 / 4 : ℝ) := by
  have h := s186g_log_le_q (y := L) (by linarith)
  have hl : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have : 0 ≤ L ^ (1 / 4 : ℝ) := by positivity
  nlinarith

lemma s186q_log_le_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y := by
  have := Real.log_le_sub_one_of_pos hy; linarith

/-- **The errors are `O(√L)`.** -/
theorem s186q_err_sqrt (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ)
    (hc : ch.sc.Crit ch.c) :
    s186qErr ch a rg ξ n + s186qErrH ch a rg ξ n +
        Real.log ((s186qM0 n + 1) * ((s186gB ξ n : ℝ) ^ 2) ^ s186qM0 n) +
        3 * Real.log (s059L n) ≤
      (2 * m * (s184Aa a * s184Bb a + s184Bb a + 3 + 2 * s185pR rg * (2 : ℝ) ^ s184Aa a +
        Real.log (s185pKk a rg + 1)) + (s184Aa a + 3 + Real.log (ξ + 1)) +
        2 * m + 2 + (s184Aa a + 1) + 2 + 1) +
      (2 * m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a) +
        3 * s185pR rg * (2 * s185pR rg * (2 : ℝ) ^ s184Aa a)) +
        2 * Real.sqrt (2 * Real.exp 1 * (ξ + 1)) +
        (6 + 24 * (ξ + 1) ^ (1 / 4 : ℝ) + 4 * (ξ + 1) ^ (1 / 4 : ℝ) * (s184Aa a + 1)) +
        (1 + Real.sqrt (ξ + 1)) + (12 + 104 * (ξ + 1) ^ (1 / 4 : ℝ)) + 6) *
        Real.sqrt (s059L n) := by
  set L := s059L n
  set b := s186gB ξ n
  set kc := s185pk ch.sc a rg n ch.c
  set r : ℕ := b - kc
  set A := s184Aa a
  set q := (ξ + 1) ^ (1 / 4 : ℝ)
  set Lq := L ^ (1 / 4 : ℝ)
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hA := s184_A_pos a
  have hsL : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hLq : Lq ≤ Real.sqrt L := s186g_q_le_sqrt hL1
  have hLq0 : 0 ≤ Lq := by positivity
  have hLqLq : Lq * Lq = Real.sqrt L := s186g_q_mul_q (by linarith)
  have hq0 : 0 ≤ q := by positivity
  have hb1 : (1 : ℝ) ≤ b := by have := F.kcb; exact_mod_cast (show 1 ≤ b by omega)
  have hbL : (b : ℝ) ≤ (ξ + 1) * L := by have := F.bL'; nlinarith
  have hbL' : ξ * L ≤ b := F.bL
  have hr1 : (1 : ℝ) ≤ r := by
    have := F.kcb; exact_mod_cast (show 1 ≤ r by omega)
  have hrL : (r : ℝ) ≤ (ξ + 1) * L := by
    have : (r : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b kc
    linarith
  have hkc1 : (1 : ℝ) ≤ kc := by exact_mod_cast F.F.k1 ch.c
  have hkcL : (kc : ℝ) ≤ L := (F.F.crit_L _ hc).1
  -- `y^{1/4}` for `y ≤ (ξ + 1) L`
  have hquart : ∀ y : ℝ, 0 ≤ y → y ≤ (ξ + 1) * L → y ^ (1 / 4 : ℝ) ≤ q * Lq := by
    intro y hy0 hy
    rw [← s186g_q_mul (by linarith) (by linarith)]
    exact Real.rpow_le_rpow hy0 hy (by norm_num)
  -- (1) the clusters
  have herr := s185p_err_le a rg hL1
  -- (2) `|ln(β_Y L/b)|`
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  obtain ⟨hβ1, hβ2⟩ := F.F.crit_β _ hYc
  have hβY := s184_abs_log_le hβ1 hβ2 (s184_abs_le_A a _)
  have hβ0 : 0 < s184β a ch.Y n := s184_β_pos hβ1
  have hlogLb : |Real.log (s184β a ch.Y n * L / b)| ≤ A + 3 + Real.log (ξ + 1) := by
    rw [Real.log_div (by positivity) (by linarith), Real.log_mul hβ0.ne' (by linarith)]
    have h1 : Real.log L ≤ Real.log b := Real.log_le_log (by linarith) (by nlinarith)
    have h2 : Real.log b ≤ Real.log ((ξ + 1) * L) := Real.log_le_log (by linarith) hbL
    rw [Real.log_mul (by linarith) (by linarith)] at h2
    have h3 : 0 ≤ Real.log (ξ + 1) := Real.log_nonneg (by linarith)
    have h4 : |Real.log (s184β a ch.Y n)| ≤ A + 3 := by
      have := abs_sub_abs_le_abs_sub (1 + Real.log (s184β a ch.Y n)) 1
      rw [show 1 + Real.log (s184β a ch.Y n) - 1 = Real.log (s184β a ch.Y n) by ring] at this
      have h5 := abs_le.1 hβY
      rw [abs_le]; constructor <;> linarith [abs_le.1 hβY]
    rw [abs_le] at h4 ⊢
    constructor <;> linarith
  -- (3) `ln(2 e b)`
  have hlog2eb : Real.log (2 * Real.exp 1 * b) ≤
      2 * Real.sqrt (2 * Real.exp 1 * (ξ + 1)) * Real.sqrt L := by
    refine (s184_log_le_sqrt (by positivity)).trans ?_
    rw [mul_assoc (2 : ℝ) (Real.sqrt (2 * Real.exp 1 * (ξ + 1))) (Real.sqrt L),
      ← Real.sqrt_mul (by positivity) L]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    nlinarith
  -- (4) `ErrH`
  have hlogr : Real.log r ≤ 4 * (q * Lq) :=
    (s186g_log_le_q (by linarith)).trans (by
      have := hquart r (by linarith) hrL; linarith)
  have hlogb2 := s186q_logb_le L hL1
  have hlogr0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlogb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hEH : s186qErrH ch a rg ξ n ≤ (A + 1) + 2 +
      (6 + 24 * q + 4 * q * (A + 1)) * Real.sqrt L + (1 + Real.sqrt (ξ + 1)) * Real.sqrt L := by
    unfold s186qErrH
    have hprod : (1 + Real.log r) * (Real.logb 2 L + A + 1) ≤
        (A + 1) + (6 + 24 * q + 4 * q * (A + 1)) * Real.sqrt L := by
      have h1 : (1 + Real.log r) * (Real.logb 2 L + A + 1) ≤
          (1 + 4 * (q * Lq)) * (6 * Lq + A + 1) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 : (1 + 4 * (q * Lq)) * (6 * Lq + A + 1) =
          (A + 1) + 6 * Lq + 4 * q * (A + 1) * Lq + 24 * q * (Lq * Lq) := by ring
      rw [h2, hLqLq] at h1
      have : 6 * Lq ≤ 6 * Real.sqrt L := by linarith
      have : 4 * q * (A + 1) * Lq ≤ 4 * q * (A + 1) * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hLq (by positivity)
      nlinarith
    have hsq : Real.log (√(kc : ℝ) * √(r : ℝ)) ≤ (1 + Real.sqrt (ξ + 1)) * Real.sqrt L := by
      have hk0 : 0 < √(kc : ℝ) := Real.sqrt_pos.2 (by linarith)
      have hr0 : 0 < √(r : ℝ) := Real.sqrt_pos.2 (by linarith)
      rw [Real.log_mul hk0.ne' hr0.ne']
      have e1 : Real.log √(kc : ℝ) ≤ Real.sqrt L :=
        (s186q_log_le_self hk0).trans (Real.sqrt_le_sqrt hkcL)
      have e2 : Real.log √(r : ℝ) ≤ Real.sqrt (ξ + 1) * Real.sqrt L := by
        refine (s186q_log_le_self hr0).trans ?_
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_sqrt hrL
      linarith
    linarith
  -- (5) the near choices
  have hm0 : (s186qM0 n : ℝ) ≤ 12 * Lq + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.logb 2 L by positivity)
    have : (s186qM0 n : ℝ) < 2 * Real.logb 2 L + 1 := this
    linarith
  have hm00 : (0 : ℝ) ≤ s186qM0 n := Nat.cast_nonneg _
  have hlogb : Real.log b ≤ 4 * (q * Lq) :=
    (s186g_log_le_q (by linarith)).trans (by have := hquart b (by linarith) hbL; linarith)
  have hlogb' : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hNcl : Real.log ((s186qM0 n + 1) * ((b : ℝ) ^ 2) ^ s186qM0 n) ≤
      1 + (12 + 104 * q) * Real.sqrt L := by
    rw [Real.log_mul (by positivity) (by positivity), ← pow_mul, Real.log_pow]
    have h1 : Real.log ((s186qM0 n : ℝ) + 1) ≤ s186qM0 n := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s186qM0 n + 1 by positivity)
      linarith
    have h2 : ((2 * s186qM0 n : ℕ) : ℝ) * Real.log b ≤ 2 * (12 * Lq + 1) * (4 * (q * Lq)) := by
      push_cast
      exact mul_le_mul (by linarith) hlogb hlogb' (by positivity)
    have h3 : 2 * (12 * Lq + 1) * (4 * (q * Lq)) = 96 * q * (Lq * Lq) + 8 * q * Lq := by ring
    rw [h3, hLqLq] at h2
    have : 8 * q * Lq ≤ 8 * q * Real.sqrt L := mul_le_mul_of_nonneg_left hLq (by positivity)
    nlinarith
  -- (6) `3 ln L`
  have hlogL : 3 * Real.log L ≤ 6 * Real.sqrt L := by
    have := s184_log_le_sqrt (show 0 < L by linarith); linarith
  -- assemble
  unfold s186qErr
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have herr' : 2 * m * s185perr a rg L ≤ 2 * m * (A * s184Bb a + s184Bb a + 3 +
        2 * s185pR rg * (2 : ℝ) ^ A + Real.log (s185pKk a rg + 1)) +
      2 * m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ A) +
        3 * s185pR rg * (2 * s185pR rg * (2 : ℝ) ^ A)) * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 * m by positivity)
    linarith
  nlinarith

end Modal.GenSM
