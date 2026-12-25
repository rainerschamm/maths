import Maths.Statements.S199cSimple

/-!
# S199(c), the probability of the simple frames (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean` to `S199cSimple.lean`.

* `s199c_pr_simple`: `pr(simple) ≥ (1 - δ - s k 2^{-m₀} - 1/10 - 1/31) pr(Ω)` at `p = 1/2`, with
  `δ = 2^h 2^{m₀} e^{-(k-s)/(4·4^h)} + 2^{κ₀} e^{-(k-s)/32}`, for `m₀ ≥ 1`, `κ₀ ≥ 2^30`,
  `32 k (k+1) 2^h 4^u ≤ 2^k` for all `8u ≤ k`, and `2^13 (k+1) ≤ 2^{s-h}`;
* `s199c_count`: the same for the number `S_k` of simple labelled frames:
  `S_k ≥ (1 - δ - s k 2^{-m₀} - 1/10 - 1/31) 2^{k² - k - (s-1)} τ^{k-s}`.

This is the book's "Simple frames" and the first two inequalities of "The count"; the book
has `1/k`, `1/8` and `2^{-k/8}` in place of `δ + s k 2^{-m₀}`, `1/10` and `1/31`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225 Real

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

lemma s199c_pr_cases {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr (1 / 2) A = pr (1 / 2) (fun e => A e ∧ B e) + pr (1 / 2) (fun e => A e ∧ ¬ B e) := by
  classical
  unfold pr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hA : A e <;> by_cases hB : B e <;> simp [hA, hB]

/-- **The probability of the simple frames.** -/
theorem s199c_pr_simple (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀) (hκ : 2 ^ 30 ≤ κ₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) :
    (1 - (2 ^ h * 2 ^ m₀ * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ κ₀ * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        1 / 10 - 1 / 31) * pr (1 / 2) (s199cΩ s cvB hk) ≤
      pr (1 / 2) (fun e : Fin k × Fin k → Bool => S225Simple (s198Frame e) none) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hng := s199c_pr_not_good (cvB := cvB) hk hs hhs hh hinj m₀ κ₀
  have h3 := s199c_pr_bad3_avg (cvB := cvB) hk hhs hh hc1 hinj m₀ κ₀
  have h4 := s199c_pr_bad4_avg (cvB := cvB) hk hhs hh m₀ κ₀ hκ
  have hw := s199c_pr_wit_avg (cvB := cvB) hk hhs hs hC1 hC2
    (fun c => s199cGood s hh m₀ κ₀ c)
  have hsplit1 := s199c_pr_cases (s199cΩ s cvB hk)
    (fun e => s199cGood s hh m₀ κ₀ (s199cConf s hk e))
  have hsplit2 := s199c_pr_cases
    (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e))
    (fun e => s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s199cWit s h e)
  have hor1 := pr_or_le hp hp1
    (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad3 s cvB hk e)
    (fun e => (s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad4 s cvB hk e) ∨ (s199cΩ s cvB hk e ∧
        s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧ s199cWit s h e))
  have hor2 := pr_or_le hp hp1
    (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad4 s cvB hk e)
    (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧ s199cWit s h e)
  have hmono := pr_mono hp hp1 (A := fun e => (s199cΩ s cvB hk e ∧
      s199cGood s hh m₀ κ₀ (s199cConf s hk e)) ∧
      (s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s199cWit s h e))
    (B := fun e => (s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad3 s cvB hk e) ∨ ((s199cΩ s cvB hk e ∧
        s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧ s199cBad4 s cvB hk e) ∨
        (s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧ s199cWit s h e)))
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rcases h3 with h3 | h3 | h3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have hgood := pr_mono hp hp1 (A := fun e => (s199cΩ s cvB hk e ∧
      s199cGood s hh m₀ κ₀ (s199cConf s hk e)) ∧
      ¬ (s199cBad3 s cvB hk e ∨ s199cBad4 s cvB hk e ∨ s199cWit s h e))
    (B := fun e : Fin k × Fin k → Bool => S225Simple (s198Frame e) none)
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rw [not_or, not_or] at h3
      exact s199c_simple hk hs hhs hh hc0 hm₀ h1 h2 h3.1 h3.2.1 h3.2.2)
  linarith

/-- **The count**: `S_k ≥ (1 - δ - s k 2^{-m₀} - 1/10 - 1/31) 2^{k²} 2^{-k} 2^{-(s-1)} τ^{k-s}`. -/
theorem s199c_count (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc0 : ∀ i, cvB i ⟨0, by omega⟩ = false) (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} (hm₀ : 1 ≤ m₀) (hκ : 2 ^ 30 ≤ κ₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ h * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) :
    (1 - (2 ^ h * 2 ^ m₀ * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ κ₀ * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        1 / 10 - 1 / 31) * (2 ^ (k * k) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) *
        s199cτ s h cvB ^ (k - s)) ≤ (s198S k : ℝ) := by
  classical
  have h1 := s199c_pr_simple hk hs hhs hh hc0 hc1 hinj hm₀ hκ hC1 hC2
  rw [s199c_pr_Ω hk hs (by omega)] at h1
  have h2 := s198_pr_half (ι := Fin k × Fin k) (fun e => S225Simple (s198Frame e) none)
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  have hS : (s198S k : ℝ) = 2 ^ (k * k) *
      pr (1 / 2) (fun e : Fin k × Fin k → Bool => S225Simple (s198Frame e) none) := by
    rw [h2]; unfold s198S; field_simp
  rw [hS]
  have hpos : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
  calc _ = 2 ^ (k * k) * ((1 - (2 ^ h * 2 ^ m₀ * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ κ₀ * exp (-((k - s : ℕ) : ℝ) / 32)) - (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ -
        1 / 10 - 1 / 31) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1) *
        s199cτ s h cvB ^ (k - s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos

end Modal
