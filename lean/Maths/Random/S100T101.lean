import Maths.Random.S100F11Lim
import Maths.Random.S100F215

/-!
# S101 (Theorem 101, one of its three classes; Lemma 101(b)) via Lemma 100 (file `S100T101`)

Statement file `101-three-joins-present.md`; monograph chapter 7.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `S101b` (`Maths/Random/S100F11Lim.lean`): **Lemma 101(b)**, frame 11 satisfies (Y), for every
  `0 < p < 1`, with the witnesses of total size at most `β_n = ⌈L⌉²` (so also Lemma 164(b) for
  frame 11), uniformly in `|U| ≤ s_n` for any `s_n ≤ L²`.
* `s100f215X`, `s100f215_X3` (`Maths/Random/S100F215.lean`): **frame 215 satisfies (X) at
  `p = 1/2`** (Lemma 100, "When the hypotheses hold" (a), the (X) half; Theorem 101 uses it): the
  configurations `(S, C, P)` of Theorem 45 with (X1) checked requirement by requirement, (X2),
  and (X3) from S045's second moment by Chebyshev.
* `S101_16121823` (**Theorem 101 for the class 16121823**, `p = 1/2`): the six-point class
  16121823 (absent arrows `21 43 45 55`) is the join of frame 215 (on `y₃, y₄, y₅`) and frame 11
  (on `y₁, y₂`) (`s101_iso`, by `decide`-style case checks), and it is present by Lemma 100.
  `S101_16121823_chi`: `χ_ℱ ∉ ML^as`.
* `S101_16121823_plus` (**Corollary 165, row of Lemmas 100/101, for this class**): with any number
  `r` of complete points the class stays present (Lemma 164(a) with Lemma 81: the join partition
  has non-central clusters of at most `s_n + β_n = O(L²)` points).

## Not verified

* Lemma 101(a) (frame 5: (X) and (Y), which need Lemma 33 on `n - |U|` points uniformly in `U`)
  and Lemma 101(c) (frame 221: (Y), the five steps of Lemma 34 avoiding `U`); hence the classes
  16121789 (frame 5 and frame 215) and 16244669 (frame 5 and frame 221) of Theorem 101 are not
  verified. Lemma 164(b) for frames 5, 221, 46973, 40699; Lemma 164(c).
-/

namespace Modal

open Modal.Random Modal.S045 Finset Filter Topology Real

/-- `L` at `p = 1/2` is S045's `LL`. -/
lemma s101_coverL_half (n : ℕ) : coverL (1 / 2) n = LL n := by
  simp only [coverL, LL]; norm_num

/-- `(a L² + b L + c)/n → 0`. -/
lemma s101_poly_div_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b c : ℝ) :
    Tendsto (fun n : ℕ => (a * coverL p n ^ 2 + b * coverL p n + c) / n) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  set ℓ := log (1 / (1 - p)) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hL := tendsto_coverL hp0 hp1
  have hj : ∀ j : ℕ, Tendsto (fun n : ℕ => coverL p n ^ j / n) atTop (𝓝 0) := by
    intro j
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop hℓ0)).const_mul ((ℓ ^ j)⁻¹)
    rw [mul_zero] at h
    refine (h.comp hL).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hexp : exp (ℓ * coverL p n) = n := by
      rw [coverL, Real.logb, ← hℓ, mul_div_cancel₀ _ hℓ0.ne', Real.exp_log hn0]
    simp only [Function.comp, id]
    rw [Real.exp_neg, hexp, mul_pow]
    field_simp
  have := (((hj 2).const_mul a).add ((hj 1).const_mul b)).add ((hj 0).const_mul c)
  simp only [mul_zero, add_zero, pow_one, pow_zero] at this
  refine this.congr fun n => ?_
  ring

/-- The class 16121823 is the join of frame 215 and frame 11: `y₁, y₂` are `y₁, y₂` of frame 11,
`y₃, y₄, y₅` are `y₁, y₂, y₃` of frame 215. -/
def s101e : Option (Fin 5) → Option (Fin 3 ⊕ Fin 2)
  | none => none
  | some i => if h : i.val < 2 then some (.inr ⟨i.val, h⟩)
      else some (.inl ⟨i.val - 2, by have := i.isLt; omega⟩)

def s101e' : Option (Fin 3 ⊕ Fin 2) → Option (Fin 5)
  | none => none
  | some (.inl i) => some ⟨i.val + 2, by have := i.isLt; omega⟩
  | some (.inr i) => some ⟨i.val, by have := i.isLt; omega⟩

def s101equiv : Option (Fin 5) ≃ Option (Fin 3 ⊕ Fin 2) where
  toFun := s101e
  invFun := s101e'
  left_inv := by decide
  right_inv := by decide

set_option maxHeartbeats 1000000 in
theorem s101_iso (a b : Option (Fin 5)) :
    s017codeFrame 5 16121823 a b ↔ s100Join frame215 (pattern2 11) (s101equiv a) (s101equiv b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [s017codeFrame, s017codeB, s101equiv, s101e, s100Join]
  · simp only [s101equiv, Equiv.coe_fn_mk, s101e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · simp only [s101equiv, Equiv.coe_fn_mk, s101e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · fin_cases a <;> fin_cases b <;>
      simp [s101equiv, s101e, s017codeFrame, s017codeB, s100Join, frame215, pattern2] <;> decide

/-- The sizes: `s_n = k + c + j` (S045's sizes), `β_n = ⌈L⌉²`. -/
noncomputable def s101s (n : ℕ) : ℕ := s100k n + s100c n + s100j n

lemma s101_s_le : ∀ᶠ n : ℕ in atTop, (s101s n : ℝ) ≤ 3 * coverL (1 / 2) n + 3 := by
  filter_upwards [facts_eventually] with n F
  have h1 := F.hk
  have h2 := F.hk.trans F.hkc
  have h3 := F.hk.trans F.hkj
  have e : s101s n = kk n + cc n + jj n := by
    simp only [s101s, s100k, s100c, s100j, max_eq_left h1, max_eq_left h2, max_eq_left h3]
  rw [e, s101_coverL_half]
  exact F.ht

lemma s101_sβ_le : ∀ᶠ n : ℕ in atTop,
    ((s101s n : ℝ) + s100β (1 / 2) n) ≤ coverL (1 / 2) n ^ 2 + 5 * coverL (1 / 2) n + 4 := by
  filter_upwards [s101_s_le, (tendsto_coverL (p := 1 / 2) (by norm_num) (by norm_num)).eventually
    (eventually_ge_atTop 0)] with n hs hL
  have hβ : (s100β (1 / 2) n : ℝ) ≤ (coverL (1 / 2) n + 1) ^ 2 := by
    rw [s100β]; push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.ceil_lt_add_one hL).le 2
  nlinarith

/-- **Theorem 101 for the class 16121823** (`p = 1/2`): the join of frame 215 ((X), Theorem 45)
and frame 11 ((Y), Lemma 101(b)) is present by Lemma 100. -/
theorem S101_join : Present (1 / 2) (s100Join frame215 (pattern2 11)) := by
  have hpoly := s101_poly_div_tendsto (p := 1 / 2) (by norm_num) (by norm_num) 1 5 4
  have hsβ : ∀ᶠ n : ℕ in atTop, ((s101s n + s100β (1 / 2) n : ℕ) : ℝ) ≤ 1 / 2 / 2 * n := by
    filter_upwards [s101_sβ_le, hpoly.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 1] with n h1 h2 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hn0] at h2
    push_cast
    linarith
  have hs : ∀ᶠ n : ℕ in atTop, (s101s n : ℝ) ≤ coverL (1 / 2) n ^ 2 := by
    filter_upwards [s101_s_le, (tendsto_coverL (p := 1 / 2) (by norm_num) (by norm_num)).eventually
      (eventually_ge_atTop 4)] with n h1 h2
    nlinarith
  obtain ⟨hM, hX3⟩ := s100f215_X3
  exact S100 (p := 1 / 2) (by norm_num) (by norm_num) s101s (s100β (1 / 2)) hsβ s100d215
    s100M215 (c := 1 / 2) (by norm_num) (hM.mono fun n hn => ⟨hn, le_rfl⟩) hX3
    (fun n => s100g (1 / 2) (coverL (1 / 2) n)) (S101b (by norm_num) (by norm_num) s101s hs)
    ((s100g_tendsto (by norm_num) (by norm_num)).comp
      (tendsto_coverL (by norm_num) (by norm_num)))

/-- **Theorem 101, the class 16121823**: present at `p = 1/2`. -/
theorem S101_16121823 : Present (1 / 2) (s017codeFrame 5 16121823) :=
  s081_present_iso s101equiv s101_iso S101_join

/-- `χ_ℱ ∉ ML^as` for the class 16121823 at `p = 1/2`. -/
theorem S101_16121823_chi : chi (s017codeFrame 5 16121823) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) (s017codeFrame 5 16121823)).1 h
  have := tendsto_nhds_unique hab S101_16121823
  norm_num at this

/-- **Corollary 165 for the class 16121823** (Lemma 164(a) with Lemma 81): with `r` further
complete points it stays present at `p = 1/2`. -/
theorem S101_16121823_plus (r : ℕ) :
    Present (1 / 2) (s081Plus (s017codeFrame 5 16121823) r) := by
  have hpoly := s101_poly_div_tendsto (p := 1 / 2) (by norm_num) (by norm_num) 1 5 4
  have hsβ : ∀ᶠ n : ℕ in atTop, ((s101s n + s100β (1 / 2) n : ℕ) : ℝ) ≤ 1 / 2 / 2 * n := by
    filter_upwards [s101_sβ_le, hpoly.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 1] with n h1 h2 hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hn0] at h2
    push_cast
    linarith
  have hs : ∀ᶠ n : ℕ in atTop, (s101s n : ℝ) ≤ coverL (1 / 2) n ^ 2 := by
    filter_upwards [s101_s_le, (tendsto_coverL (p := 1 / 2) (by norm_num) (by norm_num)).eventually
      (eventually_ge_atTop 4)] with n h1 h2
    nlinarith
  have hsmall : Tendsto (fun n => ((s101s n : ℝ) + s100β (1 / 2) n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [s101_sβ_le] with n h
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  obtain ⟨hM, hX3⟩ := s100f215_X3
  have hJ := S164a_plus (p := 1 / 2) (by norm_num) (by norm_num) s101s (s100β (1 / 2)) hsβ hsmall
    s100d215 s100M215 (c := 1 / 2) (by norm_num) (hM.mono fun n hn => ⟨hn, le_rfl⟩) hX3
    (fun n => s100g (1 / 2) (coverL (1 / 2) n)) (S101b (by norm_num) (by norm_num) s101s hs)
    ((s100g_tendsto (by norm_num) (by norm_num)).comp
      (tendsto_coverL (by norm_num) (by norm_num))) r
  refine s081_present_iso (Equiv.sumCongr s101equiv (Equiv.refl _)) (fun a b => ?_) hJ
  rcases a with a | a <;> rcases b with b | b
  · exact s101_iso a b
  all_goals simp [s081Plus]

end Modal
