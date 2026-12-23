import Maths.Random.S186PLow
import Maths.Random.S186Asym

/-!
# S186P, part 4: the terms of the second moment at a fixed `n`

* `s186q_SigC_le`: the close sum (Lemma D), `q^{k²} Σ_close ≤ 8 C L² 2^{-k}` (a copy of
  `s077b_SigC_le` with the weights of `s186g_close_sum`);
* `s186q_EL_ge`: `N Π₀ ≥ ¼ C(b, k_c) e^{L (Φ_det + Φ_sub) - Err}` (the book's (2));
* `s186q_same_le`: the pairs with the same seed and far choices, `≤ 32 e^{-L Φ_det + Err'}`
  (the book's Lemma E);

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Bnd` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Bnd`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ} {n : ℕ}

/-- **The close sum** (Lemma D): `q^{k²} Σ_close ≤ 8 C L² 2^{-k}`. -/
lemma s186q_SigC_le {n k T i₁ : ℕ} {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ C * L) (hk : (k : ℝ) ≤ L) (hT : (T : ℝ) ≤ C * L)
    (hr : 2 * C * L ^ 2 * (1 / 2 : ℝ) ^ i₁ ≤ 1 / 4) :
    (1 - 1 / 2 : ℝ) ^ (k * k) * s186gSigC n k T i₁ ≤ 8 * C * L ^ 2 * (1 / 2 : ℝ) ^ k := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  unfold s186gSigC
  rw [Finset.mul_sum]
  set r := 2 * C * L ^ 2 * (1 / 2 : ℝ) ^ i₁ with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hterm : ∀ i ∈ Ioo i₁ k, (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
      (((n : ℝ) + T * 2 ^ k) ^ (k - i) / (k - i).factorial))) ≤
      2 * C * L ^ 2 * (1 / 2 : ℝ) ^ (k - 1) * r ^ (k - 1 - i) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ioo.1 hi
    set j := k - i with hj
    have hkij : k = i + j := by omega
    have hj1 : 1 ≤ j := by omega
    -- the powers of two
    have hA : (1 / 2 : ℝ) ^ (k * k) * 2 ^ (i * i) = ((1 / 2 : ℝ) ^ (k + i)) ^ j := by
      have e : k * k = i * i + (k + i) * j := by rw [hkij]; ring
      have h1 : (1 / 2 : ℝ) ^ (i * i) * 2 ^ (i * i) = 1 := by rw [← mul_pow]; norm_num
      rw [e, pow_add]
      calc (1 / 2 : ℝ) ^ (i * i) * (1 / 2) ^ ((k + i) * j) * 2 ^ (i * i)
          = ((1 / 2 : ℝ) ^ (i * i) * 2 ^ (i * i)) * (1 / 2) ^ ((k + i) * j) := by ring
        _ = _ := by rw [h1, one_mul, pow_mul]
    have hB : (k.choose i : ℝ) ≤ (k : ℝ) ^ j := by
      rw [← Nat.choose_symm hi2.le]
      exact_mod_cast Nat.choose_le_pow k (k - i)
    have hX : ((n : ℝ) + T * 2 ^ k) * (1 / 2 : ℝ) ^ (k + i) ≤
        2 * C * L * (1 / 2 : ℝ) ^ i := by
      have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ (k + i) ≤ C * L * (1 / 2 : ℝ) ^ i := by
        rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hU (by positivity)
      have h2 : (T : ℝ) * 2 ^ k * (1 / 2 : ℝ) ^ (k + i) ≤ C * L * (1 / 2 : ℝ) ^ i := by
        have e : (T : ℝ) * 2 ^ k * (1 / 2 : ℝ) ^ (k + i) = T * (1 / 2 : ℝ) ^ i := by
          have h1 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
          rw [pow_add]
          calc (T : ℝ) * 2 ^ k * ((1 / 2 : ℝ) ^ k * (1 / 2) ^ i)
              = T * (1 / 2 : ℝ) ^ i * ((2 : ℝ) ^ k * (1 / 2) ^ k) := by ring
            _ = _ := by rw [h1, mul_one]
        rw [e]
        exact mul_le_mul_of_nonneg_right hT (by positivity)
      have e : ((n : ℝ) + T * 2 ^ k) * (1 / 2 : ℝ) ^ (k + i) =
          (n : ℝ) * (1 / 2 : ℝ) ^ (k + i) + T * 2 ^ k * (1 / 2 : ℝ) ^ (k + i) := by ring
      rw [e]; linarith
    -- the term
    have hX0 : 0 ≤ (n : ℝ) + T * 2 ^ k := by positivity
    have hT1 : (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
        (((n : ℝ) + T * 2 ^ k) ^ j / j.factorial))) ≤
        (2 * C * L ^ 2 * (1 / 2 : ℝ) ^ i) ^ j := by
      have hf : ((n : ℝ) + T * 2 ^ k) ^ j / j.factorial ≤
          ((n : ℝ) + T * 2 ^ k) ^ j :=
        div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))
      calc (1 / 2 : ℝ) ^ (k * k) * (2 ^ (i * i) * ((k.choose i : ℝ) *
            (((n : ℝ) + T * 2 ^ k) ^ j / j.factorial)))
          = ((1 / 2 : ℝ) ^ (k * k) * 2 ^ (i * i)) * ((k.choose i : ℝ) *
            (((n : ℝ) + T * 2 ^ k) ^ j / j.factorial)) := by ring
        _ ≤ ((1 / 2 : ℝ) ^ (k + i)) ^ j * ((k : ℝ) ^ j *
            ((n : ℝ) + T * 2 ^ k) ^ j) := by
            rw [hA]; gcongr
        _ = ((k : ℝ) * (((n : ℝ) + T * 2 ^ k) * (1 / 2 : ℝ) ^ (k + i))) ^ j := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ (L * (2 * C * L * (1 / 2 : ℝ) ^ i)) ^ j := by
            gcongr
        _ = (2 * C * L ^ 2 * (1 / 2 : ℝ) ^ i) ^ j := by ring
    refine hT1.trans ?_
    -- `ij ≥ (k - 1) + (j - 1) i₁`
    have hij : (k - 1) + (j - 1) * i₁ ≤ i * j := by
      obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      have hk1 : k - 1 = i + a := by omega
      rw [ha, hk1, Nat.add_sub_cancel]
      have h1 : a * (i₁ + 1) ≤ a * i := Nat.mul_le_mul_left a hi1
      have e1 : i * (a + 1) = a * i + i := by ring
      have e2 : a * (i₁ + 1) = a * i₁ + a := by ring
      rw [e1]; rw [e2] at h1
      rw [mul_comm a i₁] at h1 ⊢
      omega
    have hkj : k - 1 - i = j - 1 := by omega
    rw [hkj, mul_pow (2 * C * L ^ 2) ((1 / 2 : ℝ) ^ i) j]
    have h7 : (2 * C * L ^ 2) ^ j = 2 * C * L ^ 2 * (2 * C * L ^ 2) ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h12 : ((1 / 2 : ℝ) ^ i) ^ j ≤ (1 / 2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ i₁) ^ (j - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [mul_comm i₁]; omega)
    rw [h7, hrdef, mul_pow (2 * C * L ^ 2) ((1 / 2 : ℝ) ^ i₁) (j - 1)]
    have : 0 ≤ 2 * C * L ^ 2 * (2 * C * L ^ 2) ^ (j - 1) := by positivity
    calc 2 * C * L ^ 2 * (2 * C * L ^ 2) ^ (j - 1) * ((1 / 2 : ℝ) ^ i) ^ j
        ≤ 2 * C * L ^ 2 * (2 * C * L ^ 2) ^ (j - 1) *
          ((1 / 2 : ℝ) ^ (k - 1) * ((1 / 2 : ℝ) ^ i₁) ^ (j - 1)) :=
          mul_le_mul_of_nonneg_left h12 this
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ i ∈ Ioo i₁ k, r ^ (k - 1 - i) ≤ 2 := by
    calc ∑ i ∈ Ioo i₁ k, r ^ (k - 1 - i) ≤ ∑ i ∈ range k, r ^ (k - 1 - i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ioo.1 hi).2)
            fun _ _ _ => by positivity
      _ = ∑ t ∈ range k, r ^ t := by
          rw [← Finset.sum_range_reflect]
          exact Finset.sum_congr rfl fun j hj => by
            rw [mem_range] at hj; congr 1; omega
      _ ≤ 2 := by
          have hr1 : r < 1 := by linarith
          rw [geom_sum_eq hr1.ne, div_le_iff_of_neg (by linarith)]
          have : 0 ≤ r ^ k := by positivity
          nlinarith
  have hk1 : 1 ≤ k ∨ k = 0 := by omega
  rcases hk1 with hk1 | hk0
  · have e : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      rw [show k = (k - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    rw [e]
    have : 0 ≤ 2 * C * L ^ 2 * (2 * (1 / 2 : ℝ) ^ k) := by positivity
    nlinarith
  · rw [hk0, Finset.Ioo_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity


/-- The error of the first moment. -/
noncomputable def s186qErr (ch : S186gScheme m) (a : Fin m → ℝ) (rg : Fin m → ℕ) (ξ : ℝ) (n : ℕ)
    : ℝ :=
  2 * m * s185perr a rg (s059L n) + |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
    Real.log (2 * Real.exp 1 * s186gB ξ n) + 2 * m + 2

/-- **The first moment** (the book's (2)): `N Π₀ ≥ ¼ C(b, k_c) e^{L (Φ_det + Φ_sub) - Err}`. -/
theorem s186q_EL_ge (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsm : 4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc) ^ 2 ≤ 1) :
    1 / 4 * ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) *
        Real.exp (s059L n * (s186qPhiD ch rg ξ (fun t => s184β a t n) +
          s186qPhiS ch rg (fun t => s184β a t n)) - s186qErr ch a rg ξ n) ≤
      ((s062Cfg n (s186qk ch a rg ξ n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch (s186qk ch a rg ξ n) *
          s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ (n - ∑ i, s186qk ch a rg ξ n i)) := by
  classical
  set k := s186qk ch a rg ξ n with hkdef
  set L := s059L n
  set β : Fin m → ℝ := fun t => s184β a t n
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the number of configurations
  have hcard := s062_card_cfg_ge k hn1
  have hsum : ∑ i, (k i : ℝ) = ((∑ i, k i : ℕ) : ℝ) := by push_cast; rfl
  rw [hsum] at hcard
  have hfr : 1 / 2 ≤ 1 - ((∑ i, k i : ℕ) : ℝ) ^ 2 / n := by
    have : ((∑ i, k i : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hPC0 : 0 ≤ ∏ i, (n.choose (k i) : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
  have hcard2 : 1 / 2 * ∏ i, (n.choose (k i) : ℝ) ≤ ((s062Cfg n k).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hfr hPC0 |>.trans_eq (mul_comm _ _)) hcard
  -- the product of the clusters
  have hkc : k ch.c.castSucc = s185pk ch.sc a rg n ch.c := s186q_k_c hsc
  have hb : k ch.c.castSucc + k (s186gRi ch) = s186gB ξ n := by
    rw [hkc, hkdef, s186q_k_R]; have := F.kcb; omega
  have hmain := s186g_main_ge (RF := RF) hsc n hb s186q_k_Q
  rw [hkc] at hmain
  -- the outside points
  have hk1 : ∀ t : Fin m, 1 ≤ k t.castSucc := by
    intro t
    by_cases hut : ch.u = some t
    · rw [hkdef, s186q_k_cs, if_pos hut]; have := F.kcb; omega
    · rw [hkdef, s186q_k_t hsc hut]; exact F.F.k1 t
  have he0 := s186q_e0_pow_ge (ch := ch) (n := n) k hk1
  have hcost := s186q_cost_le (RF := RF) hsc F hc
  set costD := L * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then β t else 0) +
    L * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0)
  set costS := L * β ch.c + L * (if ch.sc.HasD ch.c then β ch.c else 0)
  have hE : Real.exp (-(costD + costS) - (2 * m + 1)) ≤
      s186gE ch (1 - 1 / 2) k ^ (n - ∑ i, k i) := by
    obtain ⟨he00, he01⟩ := s186g_E_bounds ch k
    refine le_trans ?_ (pow_le_pow_of_le_one he00 he01 (Nat.sub_le n _))
    refine le_trans (Real.exp_le_exp.2 ?_) he0
    linarith
  -- (E1), (E2)
  have h1 := s186q_E1 (RF := RF) hsc F hξ hb2
  have h2 := s186q_E2 (RF := RF) hsc F
  set Gd := ∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)
  set Gs := ∏ t, (if ch.ChildC t then s186gG1 ch n k t else 1)
  set X := (n.choose (s186gB ξ n) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k ch.Y.castSucc) ^ s186gB ξ n
  have hGd : 0 ≤ Gd := Finset.prod_nonneg fun t _ => by unfold s186gG1; split_ifs <;> positivity
  have hGs : 0 ≤ Gs := Finset.prod_nonneg fun t _ => by unfold s186gG1; split_ifs <;> positivity
  have hX : 0 ≤ X := by positivity
  have hCb : 0 ≤ ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) := by positivity
  have herr := s186q_err_nonneg a rg (show 1 ≤ L by linarith [F.F.L2])
  calc 1 / 4 * ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) *
        Real.exp (L * (s186qPhiD ch rg ξ β + s186qPhiS ch rg β) - s186qErr ch a rg ξ n)
      ≤ 1 / 2 * ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) *
          (Real.exp (L * s186qPhiD ch rg ξ β - (m * s185perr a rg L +
            |Real.log (β ch.Y * L / s186gB ξ n)| + Real.log (2 * Real.exp 1 * s186gB ξ n))) *
          Real.exp (L * s186qPhiS ch rg β - m * s185perr a rg L) *
          Real.exp (-(2 * m + 1))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : Real.exp (L * (s186qPhiD ch rg ξ β + s186qPhiS ch rg β) - s186qErr ch a rg ξ n) ≤
            Real.exp (L * s186qPhiD ch rg ξ β - (m * s185perr a rg L +
              |Real.log (β ch.Y * L / s186gB ξ n)| + Real.log (2 * Real.exp 1 * s186gB ξ n)) +
              (L * s186qPhiS ch rg β - m * s185perr a rg L) + -(2 * m + 1)) := by
          refine Real.exp_le_exp.2 ?_
          unfold s186qErr; nlinarith
        nlinarith [Real.exp_pos (L * (s186qPhiD ch rg ξ β + s186qPhiS ch rg β) - s186qErr ch a rg
            ξ n)]
    _ ≤ 1 / 2 * ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) *
          ((Gd * X * Real.exp (-costD)) * (Gs * Real.exp (-costS)) *
          Real.exp (-(2 * m + 1))) := by
        gcongr
    _ = 1 / 2 * (Gd * Gs * X * ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ)) *
          Real.exp (-(costD + costS) - (2 * m + 1)) := by
        rw [show -(costD + costS) - (2 * m + 1) = -costD + -costS + -(2 * m + 1) by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ 1 / 2 * ((∏ i, (n.choose (k i) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k) *
          s186gE ch (1 - 1 / 2) k ^ (n - ∑ i, k i) := by
        gcongr
    _ ≤ _ := by
        have hq0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k *
            s186gE ch (1 - 1 / 2) k ^ (n - ∑ i, k i) := by
          have := (s186g_E_bounds ch k).1; positivity
        calc 1 / 2 * ((∏ i, (n.choose (k i) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k) *
              s186gE ch (1 - 1 / 2) k ^ (n - ∑ i, k i)
            = (1 / 2 * ∏ i, (n.choose (k i) : ℝ)) * ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k *
              s186gE ch (1 - 1 / 2) k ^ (n - ∑ i, k i)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard2 hq0

/-- `Σ_D ≤ C(n,d) (1 + d 2^a/(n-d))^d`. -/
lemma s186q_SigD_le {n d a : ℕ} (hdn : d < n) :
    s186gSigD n d a ≤ (n.choose d : ℝ) * (1 + d * 2 ^ a / ((n - d : ℕ) : ℝ)) ^ d := by
  have h := s077b_SigD_le (n := n) (m := a + 1) (d := d) (m₀ := 0) hdn
  have e : s186gSigD n d a = s077bSigD n (a + 1) d 0 := by
    unfold s186gSigD s077bSigD; simp
  rw [e]; simpa using h

/-- **The pairs with the same seed and far choices** (Lemma E):
`≤ 32 e^{C₂ - L Φ_det + ErrD}`. -/
theorem s186q_same_le (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) (hb2 : 2 * s186gB ξ n ^ 2 ≤ n)
    (hT2 : ((∑ i, s186qk ch a rg ξ n i : ℕ) : ℝ) ^ 2 ≤ n / 2) {δ ι C₂ : ℝ} (m₀ : ℕ) (hδ0 : 0 ≤ δ)
    (hι : 1 / 2 ≤ ι)
    (he : 1 / 2 ≤ s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^
      (2 * ∑ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc))
    (hδn : (n : ℝ) * (δ / s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ 2) ≤
      s059L n * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
        s059L n * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) + C₂)
    (hkn : ∀ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc < n)
    (hP : ∏ t ∈ s186gCh ch, (1 + s186qk ch a rg ξ n t.castSucc *
      2 ^ (s186qk ch a rg ξ n ch.c.castSucc - (m₀ + 1)) /
        ((n - s186qk ch a rg ξ n t.castSucc : ℕ) : ℝ)) ^ s186qk ch a rg ξ n t.castSucc ≤ 2) :
    2 ^ (s186gAl RF ch (s186qk ch a rg ξ n) - s186gAlc ch (s186qk ch a rg ξ n)) *
        (1 + δ / s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^ 2) ^ n *
        ((s186qk ch a rg ξ n ch.c.castSucc + s186qk ch a rg ξ n (s186gRi ch)).choose
          (s186qk ch a rg ξ n ch.c.castSucc) : ℝ) *
        (∏ t ∈ s186gCh ch, s186gSigD n (s186qk ch a rg ξ n t.castSucc)
          (s186qk ch a rg ξ n ch.c.castSucc - (m₀ + 1))) /
        ((s062Cfg n (s186qk ch a rg ξ n)).card *
          s186gE ch (1 - 1 / 2) (s186qk ch a rg ξ n) ^
            (2 * ∑ t ∈ s186gCh ch, s186qk ch a rg ξ n t.castSucc) * ι ^ 2) ≤
      32 * Real.exp (C₂ - s059L n * s186qPhiD ch rg ξ (fun t => s184β a t n) +
        (m * s185perr a rg (s059L n) + |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
          Real.log (2 * Real.exp 1 * s186gB ξ n))) := by
  classical
  set k := s186qk ch a rg ξ n with hkdef
  set L := s059L n
  set β : Fin m → ℝ := fun t => s184β a t n
  have hn1 : 1 ≤ n := F.F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set e0 := s186gE ch (1 - 1 / 2) k
  obtain ⟨he00, he01⟩ := s186g_E_bounds ch k
  -- the number of configurations
  have hcard := s062_card_cfg_ge k hn1
  have hsum : ∑ i, (k i : ℝ) = ((∑ i, k i : ℕ) : ℝ) := by push_cast; rfl
  rw [hsum] at hcard
  have hfr : 1 / 2 ≤ 1 - ((∑ i, k i : ℕ) : ℝ) ^ 2 / n := by
    have : ((∑ i, k i : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hPC0 : 0 ≤ ∏ i, (n.choose (k i) : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
  have hcard2 : 1 / 2 * ∏ i, (n.choose (k i) : ℝ) ≤ ((s062Cfg n k).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hfr hPC0 |>.trans_eq (mul_comm _ _)) hcard
  -- the same-seed product
  have hkc : k ch.c.castSucc = s185pk ch.sc a rg n ch.c := s186q_k_c hsc
  have hb : k ch.c.castSucc + k (s186gRi ch) = s186gB ξ n := by
    rw [hkc, hkdef, s186q_k_R]; have := F.kcb; omega
  have hsame := s186g_same_ge (RF := RF) hsc n hb s186q_k_Q
  set Gd := ∏ t, (if ¬ ch.InSub t then s186gG1 ch n k t else 1)
  set X := (n.choose (s186gB ξ n) : ℝ) * ((1 - 1 / 2 : ℝ) ^ k ch.Y.castSucc) ^ s186gB ξ n
  set Cb := ((s186gB ξ n).choose (k ch.c.castSucc) : ℝ)
  set PCh := ∏ t ∈ s186gCh ch, (n.choose (k t.castSucc) : ℝ)
  set Q := (1 - 1 / 2 : ℝ) ^ (s186gAl RF ch k - s186gAlc ch k)
  have hQ0 : 0 < Q := by positivity
  have hCb : 0 < Cb := by
    have : 0 < (s186gB ξ n).choose (k ch.c.castSucc) := Nat.choose_pos (by omega)
    show (0 : ℝ) < ((s186gB ξ n).choose (k ch.c.castSucc) : ℝ)
    exact_mod_cast this
  have hPCh : 0 < PCh := Finset.prod_pos fun t ht => by
    have : 0 < n.choose (k t.castSucc) := Nat.choose_pos (hkn t ht).le
    exact_mod_cast this
  -- (E1)
  have h1 := s186q_E1 (RF := RF) hsc F hξ hb2
  set costD := L * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then β t else 0) +
    L * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0)
  set ErrD := m * s185perr a rg L + |Real.log (β ch.Y * L / s186gB ξ n)| +
    Real.log (2 * Real.exp 1 * s186gB ξ n)
  have hGdX : Real.exp (L * s186qPhiD ch rg ξ β - ErrD + costD) ≤ Gd * X := by
    have e : Gd * X = Gd * X * Real.exp (-costD) * Real.exp costD := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [e, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  -- the sums over the children's sets
  have hSD : ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1)) ≤
      PCh * 2 := by
    calc _ ≤ ∏ t ∈ s186gCh ch, ((n.choose (k t.castSucc) : ℝ) *
          (1 + k t.castSucc * 2 ^ (k ch.c.castSucc - (m₀ + 1)) /
            ((n - k t.castSucc : ℕ) : ℝ)) ^ k t.castSucc) :=
          Finset.prod_le_prod₀ (fun t _ => s186g_SigD_nonneg _ _ _)
            fun t ht => s186q_SigD_le (hkn t ht)
      _ = PCh * ∏ t ∈ s186gCh ch, (1 + k t.castSucc * 2 ^ (k ch.c.castSucc - (m₀ + 1)) /
            ((n - k t.castSucc : ℕ) : ℝ)) ^ k t.castSucc := Finset.prod_mul_distrib
      _ ≤ PCh * 2 := mul_le_mul_of_nonneg_left hP (by linarith)
  -- `(1 + δ/e₀²)^n ≤ e^{costD + C₂}`
  have hpowδ : (1 + δ / e0 ^ 2) ^ n ≤ Real.exp (costD + C₂) := by
    have hx : 0 ≤ δ / e0 ^ 2 := by positivity
    calc (1 + δ / e0 ^ 2) ^ n ≤ Real.exp (δ / e0 ^ 2) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (δ / e0 ^ 2)]) n
      _ = Real.exp (n * (δ / e0 ^ 2)) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.2 hδn
  -- assemble
  have hden : 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ * (1 / 2) * (1 / 4) ≤
      ((s062Cfg n k).card : ℝ) * e0 ^ (2 * ∑ t ∈ s186gCh ch, k t.castSucc) * ι ^ 2 := by
    have h2 : Gd * X * Cb * PCh ≤ (∏ i, (n.choose (k i) : ℝ)) * Q := hsame
    have hι2 : 1 / 4 ≤ ι ^ 2 := by nlinarith
    have h3 : 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ ≤ ((s062Cfg n k).card : ℝ) := by
      calc 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ ≤ 1 / 2 * ((∏ i, (n.choose (k i) : ℝ)) * Q) * Q⁻¹ :=
            by gcongr
        _ = 1 / 2 * ∏ i, (n.choose (k i) : ℝ) := by field_simp
        _ ≤ _ := hcard2
    have hGX0 : 0 ≤ Gd * X := le_trans (Real.exp_pos _).le hGdX
    have : 0 ≤ 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ := by positivity
    calc 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ * (1 / 2) * (1 / 4)
        ≤ ((s062Cfg n k).card : ℝ) * (1 / 2) * (1 / 4) := by gcongr
      _ ≤ _ := by gcongr
  have hGX : 0 < Gd * X := lt_of_lt_of_le (Real.exp_pos _) hGdX
  have hdpos : 0 < 1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ * (1 / 2) * (1 / 4) := by
    positivity
  have hnum0 : 0 ≤ 2 ^ (s186gAl RF ch k - s186gAlc ch k) * (1 + δ / e0 ^ 2) ^ n * Cb *
      ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1)) := by
    have := Finset.prod_nonneg fun t (_ : t ∈ s186gCh ch) =>
      s186g_SigD_nonneg n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1))
    have : 0 ≤ δ / e0 ^ 2 := by positivity
    positivity
  have hQinv : (2 : ℝ) ^ (s186gAl RF ch k - s186gAlc ch k) = Q⁻¹ := by
    simp only [Q]; rw [← inv_pow]; norm_num
  rw [show ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) = Cb by
    rw [hb]]
  calc 2 ^ (s186gAl RF ch k - s186gAlc ch k) * (1 + δ / e0 ^ 2) ^ n * Cb *
        (∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1))) /
        (((s062Cfg n k).card : ℝ) * e0 ^ (2 * ∑ t ∈ s186gCh ch, k t.castSucc) * ι ^ 2)
      ≤ 2 ^ (s186gAl RF ch k - s186gAlc ch k) * (1 + δ / e0 ^ 2) ^ n * Cb *
        (∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1))) /
        (1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ * (1 / 2) * (1 / 4)) :=
        div_le_div_of_nonneg_left hnum0 hdpos hden
    _ ≤ Q⁻¹ * Real.exp (costD + C₂) * Cb * (PCh * 2) /
        (1 / 2 * (Gd * X * Cb * PCh) * Q⁻¹ * (1 / 2) * (1 / 4)) := by
        rw [hQinv]
        gcongr
        exact Finset.prod_nonneg fun t _ => s186g_SigD_nonneg _ _ _
    _ = 32 * Real.exp (costD + C₂) / (Gd * X) := by
        field_simp
        ring
    _ ≤ 32 * Real.exp (costD + C₂) / Real.exp (L * s186qPhiD ch rg ξ β - ErrD + costD) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hGdX
    _ = _ := by
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2; ring

end Modal.GenSM
