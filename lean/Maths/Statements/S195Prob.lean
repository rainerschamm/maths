import Maths.Statements.S195Simple

/-!
# S195(b), the count with abstract parameters (monograph Theorem 10.33(b))

With the notation of `Maths/Statements/S195Omega.lean` to `S195Simple.lean`.

* `s195T`: the event counted: a frame of `ℬ` (`Ω` and (E3)) that is simple and in which no point
  of `W₀` has arrows to all points `≥ h + 6` (`¬ s195BadH`, used only for Theorem 197(c)).
* `s195_pr_T`: `pr(T) ≥ (1 - δ) pr(Ω)` with
  `δ = s 2^{m₀} e^{-n₀/(88 · 2^h)} + s k 2^{-m₀} + 1/31 + k 2^{-(k-h-6)}`, for `m₀ ≥ 1` and the
  arithmetic hypotheses of `s195_pr_wit` (the book: `1/k + 2^{-k/8}` and the bad configurations
  `≤ 1/2`, against `|Ω_c|`).
* `s195_count`: the number of labelled frames `e : Fin k × Fin k → Bool` with `T` is at least
  `(1 - δ) 2^{k²} 2^{-(6k+6s)} τ^{k-s-6}`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Modal.S225 Real

variable {k h s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}
  {G : Fin 6 → Fin 6 → Bool}

/-- The event counted: a simple frame of `ℬ` with (H) for the points of `W₀`. -/
def s195T (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool)
    (G : Fin 6 → Fin 6 → Bool) (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) : Prop :=
  (s195Ω s b cv G hk e ∧ s195E3 s b cv hk e) ∧ S225Simple (s198Frame e) none ∧
    ¬ s195BadH s h e

lemma s195_pr_cases (A B : (Fin k × Fin k → Bool) → Prop) :
    pr (1 / 2) A = pr (1 / 2) (fun e => A e ∧ B e) + pr (1 / 2) (fun e => A e ∧ ¬ B e) := by
  classical
  unfold pr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hA : A e <;> by_cases hB : B e <;> simp [hA, hB]

open Classical in
/-- A good configuration and no bad event of (E3) give (E3). -/
lemma s195_E3_of (hk : h + 6 ≤ k) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {e : Fin k × Fin k → Bool}
    (hg : s195Good s b cv m₀ (s195Conf s hk e)) (h3 : ¬ s195Bad3 s b cv hk e) :
    s195E3 s b cv hk e := by
  intro j hj
  refine ⟨?_, fun w hw6 hwj => ?_⟩
  · obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hm₀ (hg j hj))
    obtain ⟨hvW, hvin⟩ := mem_filter.1 hv
    refine ⟨v, mem_filter.2 ⟨hvW, ?_⟩⟩
    rw [← s195Conf_pat hk e (mem_filter.1 hvW).2]
    exact hvin
  · by_contra hno
    push Not at hno
    exact h3 ⟨j, hj, w, mem_univ _, hw6, hwj, fun c hc => by simpa using hno c hc⟩

/-- **The probability of the counted frames.** -/
theorem s195_pr_T (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hy : s195Hyp h s b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ (h + 6) * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) :
    (1 - (s * 2 ^ m₀ * exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) +
        (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ + 1 / 31 + (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)))) *
        pr (1 / 2) (s195Ω s b cv G hk) ≤ pr (1 / 2) (s195T s b cv G hk) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set Ω := s195Ω s b cv G hk
  set gd := fun e => s195Good s b cv m₀ (s195Conf s hk e)
  have hng := s195_pr_not_good (G := G) hk hs hy m₀
  have h3 := s195_pr_bad3_avg (G := G) hk hhs.le hy m₀
  have hw := s195_pr_wit_avg (b := b) (cv := cv) (G := G) hk hhs hs hC1 hC2
    (fun c => s195Good s b cv m₀ c)
  have hH := s195_pr_badH_avg (s := s) (b := b) (cv := cv) (G := G) hk
    (fun c => s195Good s b cv m₀ c)
  have hsplit1 := s195_pr_cases Ω gd
  have hsplit2 := s195_pr_cases (fun e => Ω e ∧ gd e)
    (fun e => s195Bad3 s b cv hk e ∨ s199cWit (s + 6) (h + 6) e ∨ s195BadH s h e)
  have hor1 := pr_or_le hp hp1 (fun e => Ω e ∧ gd e ∧ s195Bad3 s b cv hk e)
    (fun e => (Ω e ∧ gd e ∧ s199cWit (s + 6) (h + 6) e) ∨ (Ω e ∧ gd e ∧ s195BadH s h e))
  have hor2 := pr_or_le hp hp1 (fun e => Ω e ∧ gd e ∧ s199cWit (s + 6) (h + 6) e)
    (fun e => Ω e ∧ gd e ∧ s195BadH s h e)
  have hmono := pr_mono hp hp1 (A := fun e => (Ω e ∧ gd e) ∧
      (s195Bad3 s b cv hk e ∨ s199cWit (s + 6) (h + 6) e ∨ s195BadH s h e))
    (B := fun e => (Ω e ∧ gd e ∧ s195Bad3 s b cv hk e) ∨
      ((Ω e ∧ gd e ∧ s199cWit (s + 6) (h + 6) e) ∨ (Ω e ∧ gd e ∧ s195BadH s h e)))
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rcases h3 with h3 | h3 | h3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have hgood := pr_mono hp hp1 (A := fun e => (Ω e ∧ gd e) ∧
      ¬ (s195Bad3 s b cv hk e ∨ s199cWit (s + 6) (h + 6) e ∨ s195BadH s h e))
    (B := s195T s b cv G hk)
    (fun e ⟨⟨h1, h2⟩, h3⟩ => by
      rw [not_or, not_or] at h3
      have hE3 := s195_E3_of hk hm₀ h2 h3.1
      exact ⟨⟨h1, hE3⟩, s195_simple hk hhs hs hy hy2 hG h1 hE3 h3.2.1, h3.2.2⟩)
  linarith

open Classical in
/-- **The count**: the number of labelled frames with `T` is at least
`(1 - δ) 2^{k²} 2^{-(6k+6s)} τ^{k-s-6}`. -/
theorem s195_count (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hy : s195Hyp h s b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ (h + 6) * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) :
    (1 - (s * 2 ^ m₀ * exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) +
        (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ + 1 / 31 + (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)))) *
        (2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s) * s195τ s b cv ^ (k - (s + 6)))) ≤
      ((univ.filter fun e : Fin k × Fin k → Bool => s195T s b cv G hk e).card : ℝ) := by
  classical
  have h1 := s195_pr_T hk hhs hs hy hy2 hG hm₀ hC1 hC2
  rw [s195_pr_Ω G hk hs] at h1
  have h2 := s198_pr_half (ι := Fin k × Fin k) (s195T s b cv G hk)
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  have hS : ((univ.filter fun e : Fin k × Fin k → Bool => s195T s b cv G hk e).card : ℝ) =
      2 ^ (k * k) * pr (1 / 2) (s195T s b cv G hk) := by
    rw [h2]; field_simp
  rw [hS]
  have hpos : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
  calc _ = 2 ^ (k * k) * ((1 - (s * 2 ^ m₀ * exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) +
        (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ + 1 / 31 + (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)))) *
        ((1 / 2 : ℝ) ^ (6 * k + 6 * s) * s195τ s b cv ^ (k - (s + 6)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos

end Modal
