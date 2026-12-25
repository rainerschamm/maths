import Maths.Statements.S199cTau

/-!
# S199(c), the lower tail of the pattern counts (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean`: for a set `P` of patterns let
`q_P = 2^{-h} ∑_{a ∈ P} 2^{-γ(a)}` (`s199cq`), the book's `τ μ(P)`. Then for every `m`

`pr(Ω ∧ #{v ∈ W₀ | pattern of v in P} < m) ≤ 2^m e^{-(k-s) q_P/2} pr(Ω)`   (`s199c_tail`).

This is the book's Chernoff step (`P(X ≤ EX/2) ≤ e^{-EX/8}` under `μ`) in the form of an
exponential moment: `pr(Ω ∧ X < m) = 2^{-k-s+1} ∑_{|T| < m} q_P^{|T|} (τ - q_P)^{n₀-|T|}`
(`s199c_pr_split`, exactly, by `s199c_pr_gen`), which is at most
`2^{-k-s+1} 2^m (τ - q_P/2)^{n₀}` by the binomial theorem, and
`τ - q_P/2 ≤ τ e^{-q_P/2}` as `τ ≤ 1`. No Chernoff bound from the library is used.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

open Classical in
/-- `q_P = 2^{-h} ∑_{a ∈ P} 2^{-γ(a)}`. -/
noncomputable def s199cq (s h : ℕ) (cvB : ℕ → Fin h → Bool) (P : (Fin h → Bool) → Prop) : ℝ :=
  (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool, if P a then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0

open Classical in
lemma s199c_τ_sub_q (P : (Fin h → Bool) → Prop) :
    s199cτ s h cvB - s199cq s h cvB P =
      (1 / 2 : ℝ) ^ h *
        ∑ a : Fin h → Bool, if ¬ P a then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0 := by
  unfold s199cτ s199cq
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases hP : P a <;> simp [hP]

lemma s199c_q_nonneg (P : (Fin h → Bool) → Prop) : 0 ≤ s199cq s h cvB P := by
  unfold s199cq
  refine mul_nonneg (by positivity) (sum_nonneg fun a _ => ?_)
  split_ifs <;> positivity

lemma s199c_q_le (P : (Fin h → Bool) → Prop) : s199cq s h cvB P ≤ s199cτ s h cvB := by
  classical
  have := s199c_τ_sub_q (s := s) (cvB := cvB) P
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool,
      if ¬ P a then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0 :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ => by split_ifs <;> positivity)
  linarith

open Classical in
/-- The probability of `Ω` with a prescribed set `T ⊆ W₀` of the points whose pattern lies in
`P`. -/
lemma s199c_pr_split (hk : h ≤ k) (hs : s ≤ k) (hs1 : 1 ≤ s) (P : (Fin h → Bool) → Prop)
    {T : Finset (Fin k)} (hT : T ⊆ s199cW0 s) :
    pr (1 / 2) (fun e => s199cF0 s e ∧ ∀ v ∈ s199cW0 s,
        s199cCond s cvB hk v e ∧ (P (s199cPat hk e v) ↔ v ∈ T)) =
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) * (s199cq s h cvB P ^ T.card *
        (s199cτ s h cvB - s199cq s h cvB P) ^ (k - s - T.card)) := by
  rw [s199c_pr_gen hk hs hs1 (fun v a => P a ↔ v ∈ T)]
  congr 1
  calc _ = ∏ v ∈ s199cW0 (k := k) s,
        (if v ∈ T then s199cq s h cvB P else s199cτ s h cvB - s199cq s h cvB P) :=
        prod_congr rfl fun v _ => by
          rw [s199c_τ_sub_q]
          by_cases hvT : v ∈ T
          · simp only [hvT, iff_true, ↓reduceIte, s199cq]
          · simp only [hvT, iff_false, ↓reduceIte]
    _ = _ := ?_
  rw [prod_ite, prod_const, prod_const]
  have h1 : (s199cW0 (k := k) s).filter (fun v => v ∈ T) = T := by
    ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hT h
  have h2 : ((s199cW0 (k := k) s).filter (fun v => ¬ v ∈ T)).card = k - s - T.card := by
    rw [filter_not, h1, card_sdiff_of_subset hT, s199c_card_W0]
  rw [h1, h2]

open Classical in
/-- **The lower tail**: `pr(Ω ∧ #{v ∈ W₀ | pattern in P} < m) ≤ 2^m e^{-(k-s) q_P/2} pr(Ω)`. -/
theorem s199c_tail (hk : h ≤ k) (hs : s ≤ k) (hs1 : 1 ≤ s) (P : (Fin h → Bool) → Prop) (m : ℕ) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
        ((s199cW0 s).filter fun v => P (s199cPat hk e v)).card < m) ≤
      2 ^ m * exp (-((k - s : ℕ) : ℝ) * s199cq s h cvB P / 2) * pr (1 / 2) (s199cΩ s cvB hk) := by
  set q := s199cq s h cvB P
  set τ := s199cτ s h cvB
  set C := (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1)
  have hC : 0 ≤ C := by positivity
  have hq0 : 0 ≤ q := s199c_q_nonneg P
  have hqτ : q ≤ τ := s199c_q_le P
  have hτ1 : τ ≤ 1 := s199c_τ_le
  have hτ0 : 0 < τ := s199c_τ_pos
  let W := s199cW0 (k := k) s
  -- the split by the set of points with pattern in `P`
  rw [s199_pr_partition (fun e => W.filter fun v => P (s199cPat hk e v))]
  have hterm : ∀ T : Finset (Fin k), pr (1 / 2) (fun e =>
      (W.filter fun v => P (s199cPat hk e v)) = T ∧ s199cΩ s cvB hk e ∧
        (W.filter fun v => P (s199cPat hk e v)).card < m) =
      if T ∈ W.powerset ∧ T.card < m then C * (q ^ T.card * (τ - q) ^ (k - s - T.card))
      else 0 := by
    intro T
    by_cases hT : T ∈ W.powerset ∧ T.card < m
    · rw [ite_eq_left hT, ← s199c_pr_split hk hs hs1 P (mem_powerset.1 hT.1)]
      refine pr_congr fun e => ?_
      constructor
      · rintro ⟨hg, ⟨hF, hc⟩, -⟩
        refine ⟨hF, fun v hv => ⟨hc v hv, ?_⟩⟩
        rw [← hg]; simp only [mem_filter]; exact ⟨fun hP => ⟨hv, hP⟩, fun h => h.2⟩
      · rintro ⟨hF, hc⟩
        have hg : (W.filter fun v => P (s199cPat hk e v)) = T := by
          ext v
          simp only [mem_filter]
          constructor
          · rintro ⟨hv, hP⟩; exact ((hc v hv).2).1 hP
          · intro hv
            have hvW := mem_powerset.1 hT.1 hv
            exact ⟨hvW, ((hc v hvW).2).2 hv⟩
        exact ⟨hg, ⟨hF, fun v hv => (hc v hv).1⟩, hg ▸ hT.2⟩
    · rw [ite_eq_right hT]
      rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)]
      · exact pr_false
      · intro e
        refine ⟨fun ⟨hg, _, hc⟩ => hT ⟨mem_powerset.2 (hg ▸ filter_subset _ _), hg ▸ hc⟩,
          False.elim⟩
  rw [sum_congr rfl fun T _ => hterm T, ← sum_filter]
  have hfilt : (univ.filter fun T : Finset (Fin k) => T ∈ W.powerset ∧ T.card < m) =
      W.powerset.filter fun T => T.card < m := by
    ext T; simp
  rw [hfilt]
  -- the exponential moment
  have hmono : ∑ T ∈ W.powerset.filter (fun T => T.card < m),
      C * (q ^ T.card * (τ - q) ^ (k - s - T.card)) ≤
      ∑ T ∈ W.powerset, C * (2 ^ m * ((q / 2) ^ T.card * (τ - q) ^ (W.card - T.card))) := by
    rw [sum_filter]
    refine sum_le_sum fun T hT => ?_
    have hWc : W.card = k - s := s199c_card_W0 s
    split_ifs with hm
    · rw [hWc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have hb : 0 ≤ q ^ T.card * (τ - q) ^ (k - s - T.card) :=
        mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
      have h2 : (1 : ℝ) ≤ 2 ^ m * (1 / 2) ^ T.card := by
        rw [show m = (m - T.card) + T.card by omega, pow_add, mul_assoc, ← mul_pow]
        norm_num
        exact one_le_pow₀ (by norm_num)
      calc q ^ T.card * (τ - q) ^ (k - s - T.card)
          ≤ (2 ^ m * (1 / 2) ^ T.card) * (q ^ T.card * (τ - q) ^ (k - s - T.card)) :=
            le_mul_of_one_le_left hb h2
        _ = _ := by rw [div_pow, div_pow]; ring
    · refine mul_nonneg hC (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) _)
        (pow_nonneg (by linarith) _)))
  refine hmono.trans ?_
  rw [← mul_sum, ← mul_sum, sum_pow_mul_eq_add_pow, s199c_card_W0, s199c_pr_Ω hk hs hs1]
  -- `τ - q/2 ≤ τ e^{-q/2}`
  have hbase : q / 2 + (τ - q) ≤ τ * exp (-q / 2) := by
    have h1 : 1 - q / 2 ≤ exp (-q / 2) := by linarith [add_one_le_exp (-q / 2)]
    have h2 : q / 2 + (τ - q) ≤ τ * (1 - q / 2) := by nlinarith
    calc _ ≤ τ * (1 - q / 2) := h2
      _ ≤ τ * exp (-q / 2) := mul_le_mul_of_nonneg_left h1 hτ0.le
  have hpow : (q / 2 + (τ - q)) ^ (k - s) ≤ τ ^ (k - s) * exp (-((k - s : ℕ) : ℝ) * q / 2) := by
    calc (q / 2 + (τ - q)) ^ (k - s) ≤ (τ * exp (-q / 2)) ^ (k - s) :=
          pow_le_pow_left₀ (by linarith) hbase _
      _ = τ ^ (k - s) * exp (-((k - s : ℕ) : ℝ) * q / 2) := by
          rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc C * (2 ^ m * (q / 2 + (τ - q)) ^ (k - s))
      ≤ C * (2 ^ m * (τ ^ (k - s) * exp (-((k - s : ℕ) : ℝ) * q / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow h2m) hC
    _ = _ := by ring

end Modal
