import Maths.Random.S101BF5
import Maths.Random.S101BF221

/-!
# S101 (Lemma and Theorem 7.30 of the monograph: three joins are present), the remaining parts

Statement file `thesis/statements/101-three-joins-present.md`; monograph chapter 7
(`07-presence-by-construction.tex`, label `st:101`). Lemma 101(b) and the class 16121823 are in
`Maths/Random/S100T101.lean`; this file adds Lemma 101(a), (c) and the other two classes.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **Lemma 101(a)**, frame 5 (`pattern2 5`), every `0 < p < 1`:
  the (Y) half `S101Ba_Y` (`Maths/Random/S101BF5.lean`): `Pr(¬H^β_U) ≤ δ_n → 0` uniformly in
  `|U| ≤ L²`, with witnesses of at most `β_n = ⌈L⌉²` points (so also Lemma 164(b) for frame 5);
  the (X) half `s101bX5` ((X1), (X2)) and `S101Ba_X3` ((X3) with `M_n = C(n,k) q^{k²}`,
  `c = 1/4`), with `|U_ω| ≤ k + m₂ ≤ L²`.
* **Lemma 101(c)**, frame 221, `q = 1 - p > 1/e`: `S101Bc` (`Maths/Random/S101BF221.lean`):
  `Pr(¬H^β_U) ≤ δ_n → 0` uniformly in `|U| ≤ L²`, with `β_n = k + m₂ + ⌈(3/2) n q^{m₁}⌉ = o(n)`.
* **Theorem 101**: `S101B_16121789` (the class 16121789 = 215 ⋈ 5 is present at `p = 1/2`:
  (X) frame 215, `s100f215_X3`; (Y) frame 5), `S101B_16244669` (the class 16244669 = 5 ⋈ 221
  is present for every `p` with `q > 1/e`, in particular `p = 1/2`: (X) frame 5, (Y) frame 221),
  with `χ ∉ ML^as` (`S101B_16121789_chi`, `S101B_16244669_chi`) and with `r` further complete
  points (`S101B_16121789_plus`, `S101B_16244669_plus`; Lemma 164(a) with Lemma 81).
  `S101B`: the three classes of Theorem 101 are present at `p = 1/2`.

## How the proof differs from the book's

* The sizes of the class `C` of frame 5 are `⌈6L/5⌉ ≤ |C| ≤ ⌈3L/q⌉` (the book: `3L/2 ≤ |C| ≤
  3L/q`), by Chebyshev instead of Chernoff; the union of a configuration has at most `L²` points
  and `s_n` is any bound `≤ L²` (the book: `s_n = (log n)^C`, `C > 1`).
* Lemma 33 on `V \ U` is the second moment on a block (`S041.pr_IW_le`) with explicit bounds,
  uniform in `|U| ≤ L²` (`s101b_lemma33`); the book's explicit form of `E[I]` is not used.
* For frame 221 the bound `|Q| ≤ (3/2) n q^{m₁}` replaces the book's `2 n^{1-a}`, and the total
  size is bounded by `β_n = o(n)` instead of `pn/8`.
* (X2) for frame 5 does not need the event `D`.
-/

namespace Modal

open Modal.Random Modal.S045 Finset Filter Topology Real

/-! ## The class 16121789 = 215 ⋈ 5 at `p = 1/2` -/

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- 25 cases, each unfolding the code of a six-point frame
/-- The class 16121789 is the join of frame 215 (on `y₃, y₄, y₅`) and frame 5 (on
`y₁, y₂`). -/
theorem s101b_iso_16121789 (a b : Option (Fin 5)) :
    s017codeFrame 5 16121789 a b ↔
      s100Join frame215 (pattern2 5) (s101equiv a) (s101equiv b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [s017codeFrame, s017codeB, s101equiv, s101e, s100Join]
  · simp only [s101equiv, Equiv.coe_fn_mk, s101e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · simp only [s101equiv, Equiv.coe_fn_mk, s101e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · fin_cases a <;> fin_cases b <;>
      simp [s101equiv, s101e, s017codeFrame, s017codeB, s100Join, frame215, pattern2] <;> decide

lemma s101b_hsβ_half : ∀ᶠ n : ℕ in atTop,
    ((s101s n + s100β (1 / 2) n : ℕ) : ℝ) ≤ 1 / 2 / 2 * n := by
  have hpoly := s101_poly_div_tendsto (p := 1 / 2) (by norm_num) (by norm_num) 1 5 4
  filter_upwards [s101_sβ_le, hpoly.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 1] with n h1 h2 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hn0] at h2
  push_cast
  linarith

lemma s101b_hs_half : ∀ᶠ n : ℕ in atTop, (s101s n : ℝ) ≤ coverL (1 / 2) n ^ 2 := by
  filter_upwards [s101_s_le, (tendsto_coverL (p := 1 / 2) (by norm_num) (by norm_num)).eventually
    (eventually_ge_atTop 4)] with n h1 h2
  nlinarith

/-- The join of frame 215 ((X), Theorem 45) and frame 5 ((Y), Lemma 101(a)) is present at
`p = 1/2`, by Lemma 100. -/
theorem S101B_join_215_5 : Present (1 / 2) (s100Join frame215 (pattern2 5)) := by
  obtain ⟨hM, hX3⟩ := s100f215_X3
  obtain ⟨δ, hδ0, hδ⟩ := S101Ba_Y (p := 1 / 2) (by norm_num) (by norm_num)
  exact S100 (p := 1 / 2) (by norm_num) (by norm_num) s101s (s100β (1 / 2)) s101b_hsβ_half
    s100d215 s100M215 (c := 1 / 2) (by norm_num) (hM.mono fun n hn => ⟨hn, le_rfl⟩) hX3 δ
    (s101b_hs_half.mono fun n hn U hU =>
      hδ n U (le_trans (by exact_mod_cast hU) hn)) hδ0

/-- **Theorem 101, the class 16121789**: present at `p = 1/2`. -/
theorem S101B_16121789 : Present (1 / 2) (s017codeFrame 5 16121789) :=
  s081_present_iso s101equiv s101b_iso_16121789 S101B_join_215_5

/-- `χ_ℱ ∉ ML^as` for the class 16121789 at `p = 1/2`. -/
theorem S101B_16121789_chi :
    chi (s017codeFrame 5 16121789) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) (s017codeFrame 5 16121789)).1 h
  have := tendsto_nhds_unique hab S101B_16121789
  norm_num at this

/-- **Corollary 165 for the class 16121789** (Lemma 164(a) with Lemma 81): with `r` further
complete points it stays present at `p = 1/2`. -/
theorem S101B_16121789_plus (r : ℕ) :
    Present (1 / 2) (s081Plus (s017codeFrame 5 16121789) r) := by
  have hpoly := s101_poly_div_tendsto (p := 1 / 2) (by norm_num) (by norm_num) 1 5 4
  have hsmall : Tendsto (fun n => ((s101s n : ℝ) + s100β (1 / 2) n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [s101_sβ_le] with n h
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  obtain ⟨hM, hX3⟩ := s100f215_X3
  obtain ⟨δ, hδ0, hδ⟩ := S101Ba_Y (p := 1 / 2) (by norm_num) (by norm_num)
  have hJ := S164a_plus (p := 1 / 2) (by norm_num) (by norm_num) s101s (s100β (1 / 2))
    s101b_hsβ_half hsmall s100d215 s100M215 (c := 1 / 2) (by norm_num)
    (hM.mono fun n hn => ⟨hn, le_rfl⟩) hX3 δ
    (s101b_hs_half.mono fun n hn U hU =>
      hδ n U (le_trans (by exact_mod_cast hU) hn)) hδ0 (RY := pattern2 5) r
  refine s081_present_iso (Equiv.sumCongr s101equiv (Equiv.refl _)) (fun a b => ?_) hJ
  rcases a with a | a <;> rcases b with b | b
  · exact s101b_iso_16121789 a b
  all_goals simp [s081Plus]

/-! ## The class 16244669 = 5 ⋈ 221 for `q > 1/e` -/

/-- `y₁, y₂` are `y₁, y₂` of frame 5, `y₃, y₄, y₅` are `y₁, y₂, y₃` of frame 221. -/
def s101be : Option (Fin 5) → Option (Fin 2 ⊕ Fin 3)
  | none => none
  | some i => if h : i.val < 2 then some (.inl ⟨i.val, h⟩)
      else some (.inr ⟨i.val - 2, by have := i.isLt; omega⟩)

def s101be' : Option (Fin 2 ⊕ Fin 3) → Option (Fin 5)
  | none => none
  | some (.inl i) => some ⟨i.val, by have := i.isLt; omega⟩
  | some (.inr i) => some ⟨i.val + 2, by have := i.isLt; omega⟩

def s101bequiv : Option (Fin 5) ≃ Option (Fin 2 ⊕ Fin 3) where
  toFun := s101be
  invFun := s101be'
  left_inv := by decide
  right_inv := by decide

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- 25 cases, each unfolding the code of a six-point frame
/-- The class 16244669 is the join of frame 5 (on `y₁, y₂`) and frame 221 (on
`y₃, y₄, y₅`). -/
theorem s101b_iso_16244669 (a b : Option (Fin 5)) :
    s017codeFrame 5 16244669 a b ↔
      s100Join (pattern2 5) frame221 (s101bequiv a) (s101bequiv b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [s017codeFrame, s017codeB, s101bequiv, s101be, s100Join]
  · simp only [s101bequiv, Equiv.coe_fn_mk, s101be]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · simp only [s101bequiv, Equiv.coe_fn_mk, s101be]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · fin_cases a <;> fin_cases b <;>
      simp [s101bequiv, s101be, s017codeFrame, s017codeB, s100Join, frame221, pattern2] <;>
      decide

section General

variable {p : ℝ}

/-- `s_n = k + m₂` (frame 5). -/
noncomputable def s101bs (p : ℝ) (n : ℕ) : ℕ := s101bk p n + s101bm₂ p n

lemma s101b_s_le (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, (s101bs p n : ℝ) ≤ coverL p n ^ 2 := by
  filter_upwards [s101b_f5_facts hp0 hp1] with n ⟨_, _, _, _, _, _, _, h, _⟩
  exact h

lemma s101b_small (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Tendsto (fun n => ((s101bs p n : ℝ) + s101bβ221 p n) / n) atTop (𝓝 0) := by
  have h1 := s101_poly_div_tendsto hp0 hp1 1 0 0
  have h2 := s101b_β221_tendsto hp0 hp1 hq
  have h12 := h1.add h2
  rw [add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [s101b_s_le hp0 hp1] with n hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

lemma s101b_hsβ (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    ∀ᶠ n : ℕ in atTop, ((s101bs p n + s101bβ221 p n : ℕ) : ℝ) ≤ p / 2 * n := by
  filter_upwards [(s101b_small hp0 hp1 hq).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < p / 2)), eventually_ge_atTop 1] with n h hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hn0] at h
  push_cast
  linarith

/-- The join of frame 5 ((X), Lemma 101(a)) and frame 221 ((Y), Lemma 101(c)) is present for
`q > 1/e`, by Lemma 100. -/
theorem S101B_join_5_221 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Present p (s100Join (pattern2 5) frame221) := by
  obtain ⟨hM, hX3⟩ := S101Ba_X3 hp0 hp1
  obtain ⟨δ, hδ0, hδ⟩ := S101Bc hp0 hp1 hq
  exact S100 hp0 hp1.le (s101bs p) (s101bβ221 p) (s101b_hsβ hp0 hp1 hq) (s101bd5 p)
    (s101bM5 p) (c := 1 / 4) (by norm_num) hM hX3 δ
    ((s101b_s_le hp0 hp1).mono fun n hn U hU =>
      hδ n U (le_trans (by exact_mod_cast hU) hn)) hδ0

/-- **Theorem 101, the class 16244669**: present for every `0 < p < 1` with `q > 1/e`. -/
theorem S101B_16244669 (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Present p (s017codeFrame 5 16244669) :=
  s081_present_iso s101bequiv s101b_iso_16244669 (S101B_join_5_221 hp0 hp1 hq)

/-- `χ_ℱ ∉ ML^as` for the class 16244669, `q > 1/e`. -/
theorem S101B_16244669_chi (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    chi (s017codeFrame 5 16244669) ∉ MLas p (Option (Fin 5)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le (s017codeFrame 5 16244669)).1 h
  have := tendsto_nhds_unique hab (S101B_16244669 hp0 hp1 hq)
  norm_num at this

/-- **Corollary 165 for the class 16244669** (Lemma 164(a) with Lemma 81): with `r` further
complete points it stays present, `q > 1/e`. -/
theorem S101B_16244669_plus (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p))
    (r : ℕ) : Present p (s081Plus (s017codeFrame 5 16244669) r) := by
  obtain ⟨hM, hX3⟩ := S101Ba_X3 hp0 hp1
  obtain ⟨δ, hδ0, hδ⟩ := S101Bc hp0 hp1 hq
  have hJ := S164a_plus hp0 hp1.le (s101bs p) (s101bβ221 p) (s101b_hsβ hp0 hp1 hq)
    (s101b_small hp0 hp1 hq) (s101bd5 p) (s101bM5 p) (c := 1 / 4) (by norm_num) hM hX3 δ
    ((s101b_s_le hp0 hp1).mono fun n hn U hU =>
      hδ n U (le_trans (by exact_mod_cast hU) hn)) hδ0 (RY := frame221) r
  refine s081_present_iso (Equiv.sumCongr s101bequiv (Equiv.refl _)) (fun a b => ?_) hJ
  rcases a with a | a <;> rcases b with b | b
  · exact s101b_iso_16244669 a b
  all_goals simp [s081Plus]

end General

/-! ## Theorem 101 -/

lemma s101b_half_gt : (1 : ℝ) < Real.exp 1 * (1 - 1 / 2) := by
  have := Real.exp_one_gt_d9
  linarith

/-- **Theorem 101** (`p = 1/2`): the six-point classes 16121789, 16121823 and 16244669 are
present. -/
theorem S101B : Present (1 / 2) (s017codeFrame 5 16121789) ∧
    Present (1 / 2) (s017codeFrame 5 16121823) ∧ Present (1 / 2) (s017codeFrame 5 16244669) :=
  ⟨S101B_16121789, S101_16121823,
    S101B_16244669 (by norm_num) (by norm_num) s101b_half_gt⟩

end Modal
