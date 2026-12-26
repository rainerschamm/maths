import Maths.Statements.S092

/-!
# Theorem 92 (book 5.32) with the book's definition of "sharply bounded with equality"

Source: the monograph, chapter 5, `def:sharply-bounded-equality` and `thm:ties-almost-absent`
(`st:92`). The book's definition asks, besides equality in (S), that "for at least one core
point `t` the cost `δ_t` is taken from the line for a capped leaf or from the line for a tied
leaf". The Lean `s092SharpEq` (Maths/Statements/S092.lean) asks instead that `t ∉ d.Pl p`, i.e.
that `δ_t` is not *also* the value of the line `Θ_t < 1`; the STATUS row of S92 records the
"narrow gap": a capped leaf whose cost line ties with the `Θ`-line (`q^{d_ℓ} = 3/4`) is not
covered.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s092SharpEqBook`: the book's definition (a core point `t ∉ Mg` whose cost `δ_t` equals the
  value of the capped line, with its conditions, or of the tied line, with its conditions;
  nothing is said about the `Θ`-line).
* `s092SharpEqBook.toW`: for `0 < p < 1` it implies the weight form `s092SharpEqW` of
  `S092W`. Three cases:
  - `t ∉ Pl`: the weight of `t` is `1/2` by definition;
  - the tied line equals the `Θ`-line: then `q^{d_ℓ} = 1/2` (from `4x(1-x) = 1`), so the
    weight `1 - Θ_t` is `1/2`;
  - **the tie case** (the capped line equals the `Θ`-line, so `q^{d_ℓ} = 3/4` and `d_ℓ ≥ 1`):
    one pair given to the capped leaf `ℓ` is **taken back** (it is simply not given;
    `s092_drop`). All conditions of "sharply bounded with leaves" except (S) still hold
    (`s092_drop_validE`), the equality is unchanged (no paid point's count changes), and now
    `Θ'_t = q^{d_ℓ - 1} = 3/(4q) ≠ 3/4`, so `t ∉ Pl` and its weight is `1/2`.
* **`S092_book`** and its consequences `S092_book_sizes`, `S092_book_almostAbsent`,
  `S092_book_MLd`: Theorem 92 under the book's hypothesis, for every `0 < p < 1`, with no
  exception. The gap of the STATUS row is closed.

## Not formalised

* Nothing of Theorem 92 beyond what `S092` already lacks (see its module docstring: other sets
  only by Theorems 88 and 90, not 108–110; the rate `n^{-ε_S}` not tracked).

By an AI session (26 December 2026), not reviewed by a person.
-/

set_option linter.unusedSectionVars false

namespace Modal.Random

open Finset Filter Topology

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- **Sharply bounded with equality, the book's definition**: not excluded, choices satisfying
everything of "sharply bounded with leaves" except (S), equality in (S), and a core point
`t ∉ Mg` whose cost is taken from the line for a capped leaf or from the line for a tied leaf. -/
def s092SharpEqBook (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ d : S090Data V, d.ValidE RF p S ∧
    ∑ t ∈ d.R0, d.δ t = ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card ∧
    ∃ t ∈ d.R0, t ∉ d.Mg ∧
      ((∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
          d.δ t = s090lg (1 - p) 4 - d.dcnt l))

/-- **The hypothesis of Theorem 92, the book's form.** -/
def s092CriterionBook (p : ℝ) : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S ∨
    s092SharpEqBook RF p S

end defs

section drop

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The choices `d` with the given pair `e₀` taken back. -/
def s092_drop (d : S090Data V) (e0 : V × V) : S090Data V := { d with Gv := d.Gv.erase e0 }

lemma s092_drop_dcnt (d : S090Data V) {e0 : V × V} {u : V} (hu : d.rcv e0 ≠ u) :
    (s092_drop d e0).dcnt u = d.dcnt u := by
  unfold S090Data.dcnt s090cnt s092_drop
  simp only
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [hu]

lemma s092_drop_dcnt_self (d : S090Data V) {e0 : V × V} (he : e0 ∈ d.Gv) :
    (s092_drop d e0).dcnt (d.rcv e0) + 1 = d.dcnt (d.rcv e0) := by
  unfold S090Data.dcnt s090cnt s092_drop
  simp only
  rw [Finset.filter_erase, Finset.card_erase_add_one]
  simp [he]

lemma s092_drop_mcnt (d : S090Data V) {e0 : V × V} (hP : d.rcv e0 ∉ d.Pd) (u : V) :
    (s092_drop d e0).mcnt u = d.mcnt u := by
  unfold S090Data.mcnt s090mcnt s092_drop
  simp only
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [hP]

lemma s092_drop_Θ (d : S090Data V) {e0 : V × V} (q : ℝ) {t : V} (ht : d.α (d.rcv e0) ≠ t) :
    (s092_drop d e0).Θ q t = d.Θ q t := by
  unfold S090Data.Θ
  have hl : s090leaves (s092_drop d e0).Lf (s092_drop d e0).α t = s090leaves d.Lf d.α t := rfl
  rw [hl]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : d.α u = t := (Finset.mem_filter.1 hu).2
  rw [s092_drop_dcnt d (fun h => ht (h ▸ hu'))]

lemma s092_drop_pins (d : S090Data V) (e0 : V × V) (S : Finset V) (u : V) :
    (s092_drop d e0).pins RF S u = d.pins RF S u := rfl

lemma s092_drop_J (d : S090Data V) {e0 : V × V} {p : ℝ} {S : Finset V}
    (hd : d.ValidE RF p S) (hL : d.rcv e0 ∈ d.Lf) (he : e0 ∈ d.Gv) {t : V} (ht : t ∈ d.Mg) :
    (s092_drop d e0).J t = d.J t := by
  unfold S090Data.J s092_drop
  simp only
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  intro hmem
  have h1 := (Finset.mem_filter.1 hmem).2
  have hrep := (hd.merged t ht).2.2.2.2.1
  have h2 := ((hd.merged t ht).2.2.2.1 e0 he (by rcases h1 with h | h <;> [left; right] <;>
    rw [h] <;> exact hrep)).1
  exact Finset.disjoint_left.1 hd.disj_LP hL h2

/-- Taking back a pair given to a leaf keeps all conditions except (S). -/
lemma s092_drop_validE {d : S090Data V} {p : ℝ} {S : Finset V} (hd : d.ValidE RF p S)
    {e0 : V × V} (he : e0 ∈ d.Gv) (hL : d.rcv e0 ∈ d.Lf) {t : V} (ht : t ∈ d.R0)
    (hαt : d.α (d.rcv e0) = t)
    (hcap : t ∉ d.Mg ∧ ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) :
    (s092_drop d e0).ValidE RF p S := by
  have hP : d.rcv e0 ∉ d.Pd := fun h => Finset.disjoint_left.1 hd.disj_LP hL h
  have hsub : (s092_drop d e0).Gv ⊆ d.Gv := Finset.erase_subset _ _
  refine
    { core_sub := hd.core_sub, cycles := hd.cycles, roles := hd.roles, disj_LU := hd.disj_LU,
      disj_LP := hd.disj_LP, disj_UP := hd.disj_UP, leaf := hd.leaf, pend := hd.pend,
      pend_inj := hd.pend_inj, pend_noReturn := hd.pend_noReturn, own_mem := hd.own_mem,
      own_abs := hd.own_abs,
      given := fun e h => hd.given e (hsub h),
      rcv_end := fun e h => hd.rcv_end e (hsub h),
      rcv_ok := fun e h => hd.rcv_ok e (hsub h),
      paid_two := ?_, Mg_sub := hd.Mg_sub, merged := ?_, cost := ?_ }
  · intro u hu
    rw [s092_drop_dcnt d (fun h => hP (h ▸ hu))]
    exact hd.paid_two u hu
  · intro t' ht'
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hd.merged t' ht'
    refine ⟨m1, m2, m3, ?_, m5, ?_, ?_⟩
    · intro e heG hel
      obtain ⟨r1, r2, r3⟩ := m4 e (hsub heG) hel
      refine ⟨r1, fun hr l hl => ?_, fun hr l hl => ?_⟩
      · obtain ⟨g1, g2⟩ := r2 hr l hl
        refine ⟨Finset.mem_erase.2 ⟨fun h => ?_, g1⟩, g2⟩
        rw [← h] at hP; rw [g2] at hP; exact hP (hr ▸ r1)
      · obtain ⟨g1, g2⟩ := r3 hr l hl
        refine ⟨Finset.mem_erase.2 ⟨fun h => ?_, g1⟩, g2⟩
        rw [← h] at hP; rw [g2] at hP; exact hP (hr ▸ r1)
    · rw [s092_drop_J d hd hL he ht']; exact m6
    · rw [s092_drop_J d hd hL he ht']; exact m7
  · intro t' ht'
    by_cases htt : t' = t
    · subst htt
      exact Or.inr ⟨hcap.1, Or.inr (Or.inr (Or.inl hcap.2))⟩
    · have hΘ := s092_drop_Θ d (1 - p) (fun h => htt (hαt ▸ h).symm)
      have hlv : s090leaves (s092_drop d e0).Lf (s092_drop d e0).α t' =
          s090leaves d.Lf d.α t' := rfl
      have hdl : ∀ l ∈ s090leaves d.Lf d.α t', (s092_drop d e0).dcnt l = d.dcnt l := by
        intro l hl
        refine s092_drop_dcnt d fun h => htt ?_
        have := (Finset.mem_filter.1 hl).2
        rw [← this, ← h, hαt]
      rcases hd.cost t' ht' with h | ⟨hM, h⟩
      · exact Or.inl h
      · refine Or.inr ⟨hM, ?_⟩
        rw [hlv, hΘ]
        rcases h with h | h | h | ⟨l, hl1, hl2, hl3, hl4, hl5⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · have hl : l ∈ s090leaves d.Lf d.α t' := by rw [hl1]; exact Finset.mem_singleton_self l
          refine Or.inr (Or.inr (Or.inr ⟨l, hl1, hl2, ?_, ?_, ?_⟩))
          · rw [hdl l hl, s092_drop_mcnt d hP]; exact hl3
          · rw [hdl l hl, s092_drop_mcnt d hP]; exact hl4
          · rw [hdl l hl]; exact hl5

end drop

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- `s090lg q x = s090lg q y` with `x, y > 0` forces `x = y`. -/
lemma s092_lg_inj {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hy : 0 < y)
    (h : s090lg q x = s090lg q y) : x = y := by
  have hω : 0 < Real.log (1 / q) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hq0 |>.2 hq1)
  unfold s090lg at h
  have h' : Real.log x = Real.log y := by
    have := congrArg (· * Real.log (1 / q)) h
    simp only [div_mul_cancel₀ _ hω.ne'] at this
    exact this
  exact Real.log_injOn_pos hx hy h'

lemma s092_lg_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : ℝ) (hx : 0 < x) (d : ℕ) :
    s090lg q x - d = s090lg q (x * q ^ d) := by
  have hl : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  unfold s090lg
  rw [Real.log_mul hx.ne' (pow_pos hq0 d).ne', Real.log_pow, one_div, Real.log_inv]
  field_simp
  ring

/-- **The book's definition implies the weight form** of `S092W`. -/
theorem s092SharpEqBook.toW {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (h : s092SharpEqBook RF p S) : s092SharpEqW RF p S := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  obtain ⟨hnex, d, hd, heq, t, ht, hM, hline⟩ := h
  by_cases hP : t ∈ d.Pl p
  · obtain ⟨-, -, hΘ1, hδ⟩ := Finset.mem_filter.1 hP
    rcases hline with ⟨l, hl1, hl2, hl3, hl4⟩ | ⟨l, hl1, hl2, hl3, hl4, hl5⟩
    · -- the capped line ties with the `Θ`-line: take back one pair given to `l`
      have hΘl : d.Θ (1 - p) t = (1 - p) ^ d.dcnt l := by
        unfold S090Data.Θ; rw [hl1, Finset.sum_singleton]
      have hΘ34 : d.Θ (1 - p) t = 3 / 4 := by
        have hpos : 0 < 1 - d.Θ (1 - p) t := by linarith
        have := s092_lg_inj hq0 hq1 (by positivity) (by norm_num) (hl4.symm.trans hδ).symm
        rw [div_eq_iff hpos.ne'] at this
        linarith
      have hd1 : d.dcnt l ≠ 0 := by
        intro h0; rw [hΘl, h0, pow_zero] at hΘ34; norm_num at hΘ34
      obtain ⟨e0, he0⟩ : ∃ e0, e0 ∈ d.Gv.filter fun e => d.rcv e = l := by
        apply Finset.card_pos.1
        have : 0 < d.dcnt l := Nat.pos_of_ne_zero hd1
        unfold S090Data.dcnt s090cnt at this; exact this
      obtain ⟨he, hrl⟩ := Finset.mem_filter.1 he0
      have hlmem : l ∈ s090leaves d.Lf d.α t := by rw [hl1]; exact Finset.mem_singleton_self l
      have hlL : l ∈ d.Lf := (Finset.mem_filter.1 hlmem).1
      have hαl : d.α l = t := (Finset.mem_filter.1 hlmem).2
      have hval := s092_drop_validE hd he (hrl ▸ hlL) ht (hrl ▸ hαl) ⟨hM, l, hl1, hl2, hl3, hl4⟩
      have hPd : d.rcv e0 ∉ d.Pd := fun h => Finset.disjoint_left.1 hd.disj_LP (hrl ▸ hlL) h
      refine ⟨hnex, s092_drop d e0, hval, ?_, t, ht, ?_⟩
      · rw [show (s092_drop d e0).R0 = d.R0 from rfl, show (s092_drop d e0).Pd = d.Pd from rfl,
          show (s092_drop d e0).δ = d.δ from rfl]
        rw [heq]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [s092_drop_dcnt d (fun h => hPd (h ▸ hu)), s092_drop_pins]
      · -- `t ∉ Pl` for the new choices
        have hcnt := s092_drop_dcnt_self d he
        rw [hrl] at hcnt
        have hΘ' : (s092_drop d e0).Θ (1 - p) t = (1 - p) ^ (s092_drop d e0).dcnt l := by
          unfold S090Data.Θ
          rw [show s090leaves (s092_drop d e0).Lf (s092_drop d e0).α t = {l} from hl1,
            Finset.sum_singleton]
        have hnP : t ∉ (s092_drop d e0).Pl p := by
          intro hP'
          obtain ⟨-, -, h1, h2⟩ := Finset.mem_filter.1 hP'
          have hpos : 0 < 1 - (s092_drop d e0).Θ (1 - p) t := by linarith
          have h3 := s092_lg_inj hq0 hq1 (by norm_num) (by positivity)
            (hl4.symm.trans (show d.δ t = (s092_drop d e0).δ t from rfl) |>.trans h2)
          rw [eq_div_iff hpos.ne'] at h3
          have h4 : (s092_drop d e0).Θ (1 - p) t = 3 / 4 := by linarith
          rw [hΘl, ← hcnt, pow_succ] at hΘ34
          rw [hΘ'] at h4
          rw [h4] at hΘ34
          nlinarith
        unfold S090Data.ρc
        rw [if_neg (show t ∉ (s092_drop d e0).Mg from hM), if_neg hnP]
    · -- the tied line ties with the `Θ`-line: then `Θ_t = 1/2`
      have hΘl : d.Θ (1 - p) t = (1 - p) ^ d.dcnt l := by
        unfold S090Data.Θ; rw [hl1, Finset.sum_singleton]
      set x := d.Θ (1 - p) t with hx
      have hx0 : 0 < x := by rw [hΘl]; positivity
      have hpos : 0 < 1 - x := by linarith
      have h1 : s090lg (1 - p) (1 / (1 - x)) = s090lg (1 - p) (4 * x) := by
        rw [← hδ, hl5, s092_lg_sub hq0 hq1 4 (by norm_num), ← hΘl]
      have h2 := s092_lg_inj hq0 hq1 (by positivity) (by positivity) h1
      rw [div_eq_iff hpos.ne'] at h2
      have h3 : x = 1 / 2 := by nlinarith [sq_nonneg (2 * x - 1)]
      refine ⟨hnex, d, hd, heq, t, ht, ?_⟩
      unfold S090Data.ρc
      rw [if_neg hM, if_pos hP, ← hx, h3]; norm_num
  · refine ⟨hnex, d, hd, heq, t, ht, ?_⟩
    unfold S090Data.ρc
    rw [if_neg hM, if_neg hP]

theorem s092CriterionBook.toW {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : s092CriterionBook RF p) : s092CriterionW RF p := by
  intro S hS
  rcases h S hS with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h.toW hp0 hp1)))

/-- The Lean form `s092SharpEq` is a special case of the book's definition. -/
theorem s092SharpEq.toBook {p : ℝ} {S : Finset V} (h : s092SharpEq RF p S) :
    s092SharpEqBook RF p S := by
  obtain ⟨hnex, d, hd, heq, t, ht, hM, hP⟩ := h
  exact ⟨hnex, d, hd, heq, t, ht, hM, s092_cost_of_eq hd ht hM hP⟩

/-- **Theorem 92 (book 5.32), the book's hypothesis.** Let `0 < p < 1` and let `ℱ` be a finite
frame such that every `S ⊊ V` is excluded, crudely bounded, sharply bounded with leaves, or
sharply bounded with equality in the book's sense. Then there are `c₅ > 0` and `C` with
`Pr(𝒢_n ↠ ℱ) ≤ (log n)^C e^{-K g(n)}` for all large `n`. -/
theorem S092_book {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionBook RF p) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) :=
  S092W hp0 hp1 (hcrit.toW hp0 hp1)

/-- **Theorem 92, the sizes**, under the book's hypothesis. -/
theorem S092_book_sizes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionBook RF p) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ,
      (∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n))) ∧
      Tendsto (fun n => prob p (fun E : Config n => MapsOnto (rel E) RF))
        (atTop ⊓ 𝓟 {n | 2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n ≤
          s092g (1 - p) c5 n}) (𝓝 0) ∧
      DensityZero {n | s092g (1 - p) c5 n <
        2 * ((C : ℝ) + 1) * Real.log (s087L (1 - p) n) / s087L (1 - p) n} := by
  obtain ⟨c5, hc5, C, hb⟩ := S092_book hp0 hp1 hcrit
  exact ⟨c5, hc5, C, hb, s092_sizes_of_bound hp0 hp1 hc5 hb⟩

/-- Under the book's hypothesis, `ℱ` is almost absent for `p`. -/
theorem S092_book_almostAbsent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : s092CriterionBook RF p) : s071AlmostAbsent p RF :=
  S092W_almostAbsent hp0 hp1 (hcrit.toW hp0 hp1)

end main

section logic

variable {V : Type} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- Under the book's hypothesis, `χ_ℱ ∈ ML^d` for `p`. -/
theorem S092_book_MLd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s092CriterionBook RF p) :
    Modal.chi RF ∈ MLd p V :=
  S092W_MLd hp0 hp1 (hcrit.toW hp0 hp1)

end logic

end Modal.Random
