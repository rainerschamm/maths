import Maths.Random.S190Y
import Maths.Statements.S190
import Maths.Random.S100T101

/-!
# S192 = Proposition 192 (joins of frames with determined schemes and of out-forests),
monograph chapter 7

Source: `thesis/statements/192-joins-of-schemes-and-out-forests.md`; monograph chapter 7
(`\stno{192}`); Lemma 100 is `S100` (`Maths/Statements/S100.lean`).

## The statement (book)

(a) `p = 1/2`: a frame satisfying the hypotheses of Theorem 184, 185 or 191 with a scheme in
which every non-central point is small satisfies (X) and (Y). (b) `0 < p < 1`: an out-forest
(Theorem 85) in which every non-central point has a parent or a child satisfies (Y). (c)
`p = 1/2`: if `ℱ_X` is as in (a) and `ℱ_Y` as in (a) or (b), the join `ℱ_X ⋈ ℱ_Y` is present.

## Formal statements (verified; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`S192b`** (book form) and `S192b_data` (`Maths/Random/S190Y.lean`): for every `0 < p < 1`, a
  frame `ℱ_Y` on `Option Y` (central `none`) that is an out-forest **with hosts** (Theorem 190's
  definition, `OutForestHosts`; this contains the out-forests of Theorem 85, where a root with a
  single child is a host) in which every non-central point misses or is missed by another
  non-central point satisfies (Y): for every `s_n = o(n)` there is `δ_n → 0` with
  `Pr(¬H^{β_n}_U) ≤ δ_n` for all `|U| ≤ s_n`, where `β_n = |Option Y| ⌈p n / (8|Option Y|)⌉`
  (`≤ pn/8 + |Option Y|`; the book: `pn/8`). Slightly more general than the book's (b) (hosts
  allowed). The proof: the construction of Theorem 190 on fixed blocks, `⌈σ n⌉`-subsets of the
  residue classes outside `U` (`fixed_eventually`, `yeqs_of_not_fail`), not the book's
  re-run of Theorem 85's stages, but the same construction.
* **`S192c_forest`**: (c) with the out-forest half: if `ℱ_X` satisfies (X) of Lemma 100 (`s100X`,
  with (X3) and the sizes `s_n = o(n)`) — **stated as a hypothesis** — and `ℱ_Y` is as in (b),
  then `ℱ_X ⋈ ℱ_Y` is present, for every `0 < p < 1`. When both parts are scheme frames, (c) is
  `S100` itself with (X) and (Y) as hypotheses.
* **`S192_33688637439`**: the seven-point class 33688637439 (missing arrows 31 32 54 56 66, the
  first of the 15 classes of the statement file) is `319 ⋈ 215` and is present at `p = 1/2`:
  (X) for frame 215 from `s100d215`, `s100f215_X3` (Lemma 100's section (a), already in Lean),
  (Y) for frame 319 from (b).

## Not formalised

* **(a)** — (X) and (Y) for the frames of Theorems 184, 185 and 191 — depends on Theorem 184,
  formalised concurrently by another session (`Maths/Statements/S184.lean` not yet available).
  In `S192c_forest` the property of the scheme part is the hypothesis `d : ∀ n, s100X RX p n (s n)`
  with `hM`, `hX3`, i.e. exactly conditions (X1)–(X3) of Lemma 100, to be discharged later.
* The other 14 classes of the statement file, the counts (52 joins, 15 = 4 + 9 + 2), the
  consistency checks, and the classifier rule `joinOfSchemes`.
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Modal.S045 Finset Filter Topology

variable {p : ℝ}

/-! ## (b), book form -/

/-- **Proposition 192 (b)**, book form. -/
theorem S192b (hp0 : 0 < p) (hp1 : p < 1) {Y : Type*} [Fintype Y] [DecidableEq Y]
    {RY : Option Y → Option Y → Prop} (hx : IsCentral RY none)
    (H : OutForestHosts RY none (fun _ => True))
    (hconn : ∀ u : Y, ∃ v : Y, v ≠ u ∧ (¬ RY (some u) (some v) ∨ ¬ RY (some v) (some u)))
    (s : ℕ → ℕ) (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H RY (βY p Y n) U x) ≤ δ n := by
  obtain ⟨D, hD⟩ := bdata_of_book hx H
  have HY : YData RY D := by
    refine ⟨hx, fun a b => hD.arrows a b trivial trivial, hD.ok, fun u hf => ?_⟩
    obtain ⟨v, _, hv⟩ := hconn u
    rcases hv with hv | hv
    · rcases (hD.arrows _ _ trivial trivial).1 hv with h | h
      · exact hf.2.2.1 ⟨_, h⟩
      · exact hf.1 ⟨_, h⟩
    · rcases (hD.arrows _ _ trivial trivial).1 hv with h | h
      · exact absurd (h.symm.trans hf.2.1) (by simp)
      · exact hf.2.2.2 ⟨_, h⟩
  obtain ⟨h1, h2⟩ := S192b_data hp0 hp1 HY s hs
  exact ⟨_, h2, h1⟩

/-! ## (c), the out-forest half -/

/-- **Proposition 192 (c)** with `ℱ_Y` an out-forest (with hosts) as in (b) and (X) for `ℱ_X`
as a hypothesis (conditions (X1)–(X3) of Lemma 100). -/
theorem S192c_forest (hp0 : 0 < p) (hp1 : p < 1) {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {RX : Option X → Option X → Prop}
    {RY : Option Y → Option Y → Prop} (s : ℕ → ℕ)
    (hs : Tendsto (fun n => (s n : ℝ) / n) atTop (𝓝 0))
    (d : ∀ n, s100X RX p n (s n)) (M : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ᶠ n in atTop, 0 < M n ∧ ∑ ω ∈ (d n).Ωs, pr p (fun x => (d n).A ω x ∧ (d n).I ω x)
      ≤ M n)
    (hX3 : Tendsto (fun n => pr p (fun x => (d n).W x < c * M n)) atTop (𝓝 0))
    {D : HData (Option Y)} (HY : YData RY D) : Present p (s100Join RX RY) := by
  obtain ⟨hδ, hδ0⟩ := S192b_data hp0 hp1 HY s hs
  set m := Fintype.card (Option Y) with hm
  have hm0 : 0 < m := Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hsβ : ∀ᶠ n : ℕ in atTop, ((s n + βY p Y n : ℕ) : ℝ) ≤ p / 2 * n := by
    filter_upwards [(tendsto_order.1 hs).2 (p / 8) (by positivity),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 * m / p), eventually_gt_atTop 0]
      with n h1 h2 hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hnR] at h1
    have hβ : (βY p Y n : ℝ) ≤ p / 8 * n + m := by
      rw [βY]; push_cast
      have := Nat.ceil_lt_add_one (show 0 ≤ σY p Y * n by rw [σY]; positivity)
      have e : (m : ℝ) * (σY p Y * n) = p / 8 * n := by rw [σY, ← hm]; field_simp
      nlinarith
    have hm8 : (m : ℝ) ≤ p / 8 * n := by
      rw [div_le_iff₀ hp0] at h2; nlinarith
    push_cast
    linarith
  exact S100 hp0 hp1.le s (βY p Y) hsβ d M hc hM hX3 (δY p RY s)
    (Eventually.of_forall hδ) hδ0

/-! ## The class 33688637439 = 319 ⋈ 215 -/

/-- Frame 319 as an out-forest: `y₃` the parent of `y₁, y₂`. -/
def d319 : HData (Option (Fin 3)) where
  par := fun a => match a with
    | some 0 => some (some 2)
    | some 1 => some (some 2)
    | _ => none
  gst := fun _ => none
  rank := fun a => match a with
    | some 0 => 1
    | some 1 => 1
    | _ => 0
  rank_lt := by decide

theorem yData319 : YData (s017codeFrame 3 319) d319 :=
  ⟨s017codeFrame_central 3 319, by decide,
    ⟨by decide, by unfold HasHost; decide, by unfold HasChild; decide⟩,
    by unfold Free IsHostD HasChild HasHost; decide⟩

/-- The class 33688637439: `y₁, y₂, y₃` are frame 319, `y₄, y₅, y₆` frame 215. -/
def s192e : Option (Fin 6) → Option (Fin 3 ⊕ Fin 3)
  | none => none
  | some i => if h : i.val < 3 then some (.inr ⟨i.val, h⟩)
      else some (.inl ⟨i.val - 3, by have := i.isLt; omega⟩)

def s192e' : Option (Fin 3 ⊕ Fin 3) → Option (Fin 6)
  | none => none
  | some (.inl i) => some ⟨i.val + 3, by have := i.isLt; omega⟩
  | some (.inr i) => some ⟨i.val, by have := i.isLt; omega⟩

def s192equiv : Option (Fin 6) ≃ Option (Fin 3 ⊕ Fin 3) where
  toFun := s192e
  invFun := s192e'
  left_inv := by decide
  right_inv := by decide

set_option maxHeartbeats 2000000 in
theorem s192_iso (a b : Option (Fin 6)) :
    s017codeFrame 6 33688637439 a b ↔
      s100Join frame215 (s017codeFrame 3 319) (s192equiv a) (s192equiv b) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp [s017codeFrame, s017codeB, s192equiv, s192e, s100Join]
  · simp only [s192equiv, Equiv.coe_fn_mk, s192e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · simp only [s192equiv, Equiv.coe_fn_mk, s192e]
    split_ifs <;> simp [s017codeFrame, s017codeB, s100Join]
  · fin_cases a <;> fin_cases b <;>
      simp [s192equiv, s192e, s017codeFrame, s017codeB, s100Join, frame215] <;> decide

/-- **The class 33688637439 is present at `p = 1/2`** (Proposition 192 (c): frame 215 with (X),
frame 319 an out-forest with (Y)). -/
theorem S192_33688637439 : Present (1 / 2) (s017codeFrame 6 33688637439) := by
  have hpoly := s101_poly_div_tendsto (p := 1 / 2) (by norm_num) (by norm_num) 0 3 3
  have hs : Tendsto (fun n => (s101s n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [s101_s_le] with n h
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  obtain ⟨hM, hX3⟩ := s100f215_X3
  have hJ : Present (1 / 2) (s100Join frame215 (s017codeFrame 3 319)) :=
    S192c_forest (by norm_num) (by norm_num) s101s hs s100d215 s100M215 (c := 1 / 2)
      (by norm_num) (hM.mono fun n hn => ⟨hn, le_rfl⟩) hX3 yData319
  exact s081_present_iso s192equiv s192_iso hJ

theorem S192_33688637439_chi :
    chi (s017codeFrame 6 33688637439) ∉ MLas (1 / 2) (Option (Fin 6)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent (by norm_num) (by norm_num)
    (s017codeFrame 6 33688637439)).1 h
  have := tendsto_nhds_unique hab S192_33688637439
  norm_num at this

end Modal.S190
