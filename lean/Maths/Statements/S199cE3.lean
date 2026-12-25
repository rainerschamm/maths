import Maths.Statements.S199cConf

/-!
# S199(c), condition (E3) (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean` and `S199cConf.lean`. For a special
index `1 ≤ i < s` (the book's `j = i + 1`) let `C_{i+1}` (`s199cCset e i`) be the set of the points
of `W₀` whose pattern lies in `C_{i+1}`, and `X_{i+1}` (`s199cX i v`) the points `0, …, i` if
`i ≤ h` and the points `0, 1, i` otherwise. The bad event of (E3) (`s199cBad3`): some `i` and some
point `v ∉ X_{i+1}` with no arrow into `C_{i+1}`.

* `s199c_wit`: for such `i, v` there is a pattern `a` in `C_{i+1}` that is not in `C_{v+1}` if `v`
  is special (`0^h`, the unit pattern `e_i`, or `cvB i`, as in the book's case analysis); the
  arrows from `v` to the points of `W₀` with pattern `a` are free in `Ω_c`.
* `s199c_pr_bad3`: for a good configuration (`s199cGood` with `m₀`),
  `pr(Ω_c ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω_c)`; `s199c_pr_bad3_avg`: the same for
  `pr(Ω ∧ good ∧ bad (E3))` against `pr(Ω)`. The book has `8 log k` free arrows and the bound
  `s k · k^{-8}`; here `m₀` free arrows.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

open Classical in
/-- The set `C_{i+1}` of a frame. -/
noncomputable def s199cCset (s : ℕ) (cvB : ℕ → Fin h → Bool) (hk : h ≤ k)
    (e : Fin k × Fin k → Bool) (i : ℕ) : Finset (Fin k) :=
  (s199cW0 s).filter fun w => s199cIn h cvB i (s199cPat hk e w)

/-- The set `X_{i+1}`: the points `0, …, i` if `i ≤ h`, the points `0, 1, i` otherwise. -/
def s199cX (h i : ℕ) (v : Fin k) : Prop :=
  if i ≤ h then v.val ≤ i else (v.val = 0 ∨ v.val = 1 ∨ v.val = i)

/-- The bad event of (E3). -/
def s199cBad3 (s : ℕ) (cvB : ℕ → Fin h → Bool) (hk : h ≤ k) (e : Fin k × Fin k → Bool) :
    Prop :=
  ∃ i ∈ Ico 1 s, ∃ v ∈ (univ : Finset (Fin k)), ¬ s199cX h i v ∧
    ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false

/-- **The witness pattern** of the book's case analysis. -/
lemma s199c_wit (hh : 2 ≤ h)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {i : ℕ} (hi : i ∈ Ico 1 s) {v : Fin k} (hv : ¬ s199cX h i v) :
    ∃ a : Fin h → Bool, s199cIn h cvB i a ∧ (v.val < s → ¬ s199cIn h cvB v.val a) := by
  have hi' := mem_Ico.1 hi
  unfold s199cX at hv
  by_cases hih : i ≤ h
  · rw [ite_eq_left hih] at hv
    by_cases hvh : v.val ≤ h
    · -- the unit pattern `e_i`
      refine ⟨fun t => decide (t.val = i), ?_, fun _ => ?_⟩
      · unfold s199cIn
        rw [ite_eq_left hih]
        intro t ht
        simp only [decide_eq_false_iff_not]
        omega
      · unfold s199cIn
        rw [ite_eq_left hvh]
        intro H
        have := H ⟨i, by omega⟩ (by simp; omega)
        simp at this
    · -- the pattern `0^h`
      refine ⟨fun _ => false, ?_, fun _ => ?_⟩
      · unfold s199cIn
        rw [ite_eq_left hih]
        intro t _; rfl
      · unfold s199cIn
        rw [ite_eq_right hvh]
        intro H
        have := congr_fun H ⟨1, by omega⟩
        rw [hc1] at this
        exact Bool.noConfusion this
  · rw [ite_eq_right hih] at hv
    -- the pattern `cvB i`
    refine ⟨cvB i, ?_, fun hvs => ?_⟩
    · unfold s199cIn
      rw [ite_eq_right hih]
    · unfold s199cIn
      split_ifs with hvh
      · intro H
        have := H ⟨1, by omega⟩ (by simp; omega)
        rw [hc1] at this
        exact Bool.noConfusion this
      · intro H
        have := hinj i (mem_Ico.2 ⟨by omega, hi'.2⟩) v.val (mem_Ico.2 ⟨by omega, hvs⟩) H
        omega

open Classical in
/-- **(E3) for one `i` and one `v`**, given a good configuration. -/
lemma s199c_pr_miss (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} {c : Fin k → Fin h → Bool} (hc : s199cGood s hh m₀ κ₀ c)
    {i : ℕ} (hi : i ∈ Ico 1 s) {v : Fin k} (hv : ¬ s199cX h i v) :
    pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) ≤
      (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cA s cvB hk c) := by
  obtain ⟨a, ha, hva⟩ := s199c_wit hh hc1 hinj hi hv
  have hi' := mem_Ico.1 hi
  have hv0 : v.val ≠ 0 := by
    intro h0; unfold s199cX at hv; split_ifs at hv <;> omega
  let T := (s199cW0 s).filter fun w => c w = a
  have hT : m₀ ≤ T.card := hc.1 a
  -- on `Ω_c` the set `C_{i+1}` contains `T`
  have hsub : ∀ e, s199cA s cvB hk c e → T ⊆ s199cCset s cvB hk e i := by
    intro e he w hw
    obtain ⟨hwW, hwa⟩ := mem_filter.1 hw
    refine mem_filter.2 ⟨hwW, ?_⟩
    rw [← s199cConf_pat hk e (mem_filter.1 hwW).2, he.1, hwa]
    exact ha
  calc pr (1 / 2) (fun e => s199cA s cvB hk c e ∧
          ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false)
      ≤ pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ ∀ w ∈ T, e ((fun w => (v, w)) w) = false) :=
        pr_mono (by norm_num) (by norm_num) fun e ⟨he, hm⟩ => ⟨he, fun w hw => hm w (hsub e he hw)⟩
    _ = pr (1 / 2) (s199cA s cvB hk c) * (1 / 2 : ℝ) ^ T.card := by
        rw [s199c_pr_A_and hk c (K' := {q | q.1 = v ∧ q.2 ∈ T})]
        · rw [s199_pr_forall_single T (fun w => (v, w)) (fun w _ w' _ h => (Prod.mk.inj h).2)]
        · intro e e' he
          refine forall₂_congr fun w hw => ?_
          rw [he _ ⟨rfl, hw⟩]
        · rw [Set.disjoint_left]
          rintro q hq ⟨hq1, hq2⟩
          obtain ⟨hqW, hqa⟩ := mem_filter.1 hq2
          have hqs : s ≤ q.2.val := (mem_filter.1 hqW).2
          rcases hq with ((hq | ⟨-, -, hq⟩) | ⟨-, hq⟩) | ⟨hq1', hq2', -, hq⟩
          · exact hv0 (hq1 ▸ hq)
          · omega
          · omega
          · rw [hqa] at hq
            exact hva (hq1 ▸ hq2') (hq1 ▸ hq)
    _ ≤ (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cA s cvB hk c) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT)
          (pr_nonneg (by norm_num) (by norm_num) _)

/-- **(E3) fails rarely, given a good configuration**:
`pr(Ω_c ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω_c)`. -/
theorem s199c_pr_bad3 (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i')
    {m₀ κ₀ : ℕ} {c : Fin k → Fin h → Bool} (hc : s199cGood s hh m₀ κ₀ c) :
    pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s199cBad3 s cvB hk e) ≤
      (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cA s cvB hk c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set X := (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cA s cvB hk c)
  have hX : 0 ≤ X := mul_nonneg (by positivity) (pr_nonneg hp hp1 _)
  have h1 : ∀ i ∈ Ico 1 s, pr (1 / 2) (fun e => ∃ v ∈ (univ : Finset (Fin k)),
      s199cA s cvB hk c e ∧ ¬ s199cX h i v ∧
        ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) ≤ k * X := by
    intro i hi
    refine (pr_exists_le hp hp1 _ _).trans ?_
    calc _ ≤ ∑ _v : Fin k, X := sum_le_sum fun v _ => by
          by_cases hv : s199cX h i v
          · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
              (fun e => ⟨fun ⟨_, h2, _⟩ => h2 hv, False.elim⟩), pr_false]
            exact hX
          · exact (pr_mono hp hp1 fun e ⟨h1, _, h3⟩ => ⟨h1, h3⟩).trans
              (s199c_pr_miss hk hhs hh hc1 hinj hc hi hv)
      _ = k * X := by simp
  calc pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ s199cBad3 s cvB hk e)
      ≤ pr (1 / 2) (fun e => ∃ i ∈ Ico 1 s, ∃ v ∈ (univ : Finset (Fin k)),
          s199cA s cvB hk c e ∧ ¬ s199cX h i v ∧
            ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) :=
        pr_mono hp hp1 fun e ⟨he, i, hi, v, hv, h2, h3⟩ => ⟨i, hi, v, hv, he, h2, h3⟩
    _ ≤ ∑ i ∈ Ico 1 s, pr (1 / 2) (fun e => ∃ v ∈ (univ : Finset (Fin k)),
          s199cA s cvB hk c e ∧ ¬ s199cX h i v ∧
            ∀ w ∈ s199cCset s cvB hk e i, e (v, w) = false) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _i ∈ Ico 1 s, (k : ℝ) * X := sum_le_sum h1
    _ ≤ (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cA s cvB hk c) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
        have hkX : 0 ≤ (k : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX
        calc ((s - 1 : ℕ) : ℝ) * (k * X) ≤ s * (k * X) := mul_le_mul_of_nonneg_right this hkX
          _ = _ := by simp only [X]; ring

/-- **(E3), averaged**: `pr(Ω ∧ good ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω)`. -/
theorem s199c_pr_bad3_avg (hk : h ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hc1 : ∀ i, cvB i ⟨1, by omega⟩ = true)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i') (m₀ κ₀ : ℕ) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cGood s hh m₀ κ₀ (s199cConf s hk e) ∧
      s199cBad3 s cvB hk e) ≤ (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s199cΩ s cvB hk) :=
  s199c_cond_bound hk _ _ (by positivity) fun _ hc => s199c_pr_bad3 hk hhs hh hc1 hinj hc

end Modal
