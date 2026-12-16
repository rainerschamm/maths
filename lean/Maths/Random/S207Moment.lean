import Maths.Random.S207Pair

/-!
# S207: the second-moment inequality, assembled for a fixed `n`

`s207_fixed`: for `1 ≤ k < n` and naturals `m, M` with `m < μ`, `2μ - m ≤ M`
(`μ = (n-k) 2^{-k}/β`) and `ε < 1`, `ε` the bound of `pr_bad_le`,

  `P(no point of the random frame has the type t) ≤ R / (1 - ε)² - 1`,

`R = (∑_{i ≤ k} C(k,i) C(n-k,k-i) b(i)) / (C(n,k) P²)`, `P = 2^{-k²} β^{n-k}`. The book's
`P(Y* > 0) ≥ E[Y]² P(G | D)² / E[Y²]`, in the form `P(Y* = 0) ≤ E[Y*²]/E[Y*]² - 1` with
`Y* ≤ Y` and `E[Y*] ≥ (1 - ε) E[Y]`.
-/

namespace Modal.S207

open Modal.Random Modal.S236 Modal.S209 Finset

variable {n : ℕ}

/-- Realising `t` on the frame of a state. -/
def RealisesT (x : St n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (Rx x) V w = typeT

/-- `ε` of `pr_bad_le` for `|S| = k`, `|Sᶜ| = n - k`. -/
noncomputable def epsB (n k m M : ℕ) : ℝ :=
  ((n - k : ℕ) * piK k) / ((n - k : ℕ) * piK k - m) ^ 2 + n * (1 / 2) ^ m +
    n * (1 / 2) ^ ((n - k) - M) + k * (1 / (2 * beta k)) ^ (n - k)

/-- The ratio `E[Y²]/E[Y]²` bound. -/
noncomputable def ratioR (n k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * bnd n k i) /
    (n.choose k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) ^ 2)

open Classical in
/-- **The second moment for a fixed `n`.** -/
theorem s207_fixed (k m M : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (hm : (m : ℝ) < (n - k : ℕ) * piK k) (hM : 2 * ((n - k : ℕ) * piK k) - m ≤ M)
    (hε : epsB n k m M < 1) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT x) ≤ ratioR n k / (1 - epsB n k m M) ^ 2 - 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set ε := epsB n k m M with hεdef
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  set P : ℝ := (1 / 2) ^ (k ^ 2) * beta k ^ (n - k) with hP
  have hPpos : 0 < P := by have := beta_pos k; positivity
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the good count `W ≤ Y`
  let W : St n → ℝ := fun x =>
    ∑ S ∈ 𝒮, ∑ w ∈ S, if (Dev S w x ∧ Gev S x) then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x =>
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ Ycount k x := fun x => Finset.sum_le_sum fun S _ =>
    Finset.sum_le_sum fun w _ => by
      by_cases h1 : Dev S w x <;> by_cases h2 : Gev S x <;> simp [h1, h2]
  -- `E[W] ≥ (1 - ε) E[Y]`
  have hbad : ∀ S ∈ 𝒮, ∀ w ∈ S,
      (1 - ε) * pr (1 / 2) (Dev S w) ≤ pr (1 / 2) (fun x => Dev S w x ∧ Gev S x) := by
    intro S hS w hw
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    have hSc : Sᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hSk]
    have hb := pr_bad_le hw m M (by rw [hSc, hSk]; exact hm) (by rw [hSc, hSk]; exact hM)
    rw [hSc, hSk] at hb
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Dev S w x ∧ Gev S x)
      (fun x => Dev S w x ∧ ¬ Gev S x)
    have h2 : pr (1 / 2) (fun x => (Dev S w x ∧ Gev S x) ∧ Dev S w x ∧ ¬ Gev S x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2) (fun x => (Dev S w x ∧ Gev S x) ∨ Dev S w x ∧ ¬ Gev S x) =
        pr (1 / 2) (Dev S w) := pr_congr fun x => by tauto
    have : ε = ((n - k : ℕ) * piK k) / ((n - k : ℕ) * piK k - m) ^ 2 + n * (1 / 2) ^ m +
        n * (1 / 2) ^ ((n - k) - M) + k * (1 / (2 * beta k)) ^ (n - k) := rfl
    rw [← this] at hb
    nlinarith
  have hEY := ex_Y_eq (n := n) k
  have hEW : (1 - ε) * ex (1 / 2) (Ycount (n := n) k) ≤ ex (1 / 2) W := by
    have e1 : ex (1 / 2) W = ∑ S ∈ 𝒮, ∑ w ∈ S, pr (1 / 2) (fun x => Dev S w x ∧ Gev S x) := by
      simp only [W]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun w _ => s055_ex_ind _
    have e2 : ex (1 / 2) (Ycount (n := n) k) = ∑ S ∈ 𝒮, ∑ w ∈ S, pr (1 / 2) (Dev S w) := by
      unfold Ycount
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun w _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw => hbad S hS w hw
  have h1ε : 0 < 1 - ε := by linarith
  have hEYpos : 0 < ex (1 / 2) (Ycount (n := n) k) := by rw [hEY]; positivity
  have hEWpos : 0 < ex (1 / 2) W := lt_of_lt_of_le (mul_pos h1ε hEYpos) hEW
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  -- no realisation implies `W = 0`
  have hsub : pr (1 / 2) (fun x : St n => ¬ RealisesT x) ≤ pr (1 / 2) (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun S _ => Finset.sum_nonpos fun w hw => ?_
    split_ifs with h
    · exact absurd ⟨Val S x, w, lemma1 hw h.1 h.2⟩ hx
    · exact le_refl 0
  have hW2 : ex (1 / 2) (fun x => W x ^ 2) ≤ ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWY x) 2
  have hY2 := ex_Y2_le (n := n) k
  have hnum0 : 0 ≤ ex (1 / 2) (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have hden : ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 ≤ ex (1 / 2) W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW 2
  have hratio : ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2 ≤
      ratioR n k / (1 - ε) ^ 2 := by
    calc ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2
        ≤ ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) /
            ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 :=
          div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
      _ ≤ (k * n.choose k * ∑ i ∈ range (k + 1),
            (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (k * bnd n k i)) /
            ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 :=
          div_le_div_of_nonneg_right hY2 (by positivity)
      _ = ratioR n k / (1 - ε) ^ 2 := by
          rw [hEY, ratioR, ← hP]
          have e : ∑ i ∈ range (k + 1),
              (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (k * bnd n k i) =
              k * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
                bnd n k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [e]
          field_simp
  linarith [hsub, hmain, hratio]

end Modal.S207
