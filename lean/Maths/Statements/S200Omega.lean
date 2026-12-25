import Maths.Statements.S199cParams

/-!
# S200, the frames with (T) (monograph Theorem 10.49, `thm:non-simple-count`)

With the notation of `Maths/Statements/S199cOmega.lean` (Theorem 199(c)). The point `t` of the
book is the point `s` (`s200t s hsk`, the least point of `W₀`). Its pattern is
`a_t = (0, 1, …, 1)` (`s200a h`). Condition (T) (`s200T`): `t` has the pattern `a_t` and an arrow
to every point `y ≥ h` other than itself (`s200Row`); with the pattern this is the book's "no
arrow to `u_1` and an arrow to every non-central point other than `u_1` and `t`". The loop at
`t` and the arrows into `t` are free.

* `s200_row_dep`, `s200_pr_row`: `(Row)` depends on the arrows `t → y`, `y ≥ h`, `y ≠ t`
  (`s200Rt`), and has probability `2^{-(k-h-1)}`.
* `s200_Ω_dep`: `Ω ∧ X(conf)` depends only on the rows of the special points and on the patterns
  of the points of `W₀` (`s200KΩ`), for every property `X` of configurations.
* `s200_ratio`: if `X` does not depend on the pattern of `t`, then
  `pr(Ω ∧ pat t = a ∧ X(conf)) τ = 2^{-h} 2^{-γ(a)} pr(Ω ∧ X(conf))` (the patterns are
  independent under the weights `2^{-γ}`).
* `s200_pr_ΩT`: hence `pr(Ω ∧ T ∧ X(conf)) τ = 2^{-h} 2^{-γ(a_t)} 2^{-(k-h-1)} pr(Ω ∧ X(conf))`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- The pattern `a_t = (0, 1, …, 1)`. -/
def s200a (h : ℕ) : Fin h → Bool := fun t => decide (t.val ≠ 0)

/-- The point `t`: the point `s`, the least point of `W₀`. -/
def s200t (s : ℕ) (hsk : s < k) : Fin k := ⟨s, hsk⟩

/-- The arrows `t → y` with `y ≥ h`, `y ≠ t`. -/
def s200Rt (h : ℕ) (t : Fin k) : Set (Fin k × Fin k) := {q | q.1 = t ∧ h ≤ q.2.val ∧ q.2 ≠ t}

open Classical in
/-- The points `y ≥ h`, `y ≠ t`. -/
noncomputable def s200RowSet (h : ℕ) (t : Fin k) : Finset (Fin k) :=
  univ.filter fun y => h ≤ y.val ∧ y ≠ t

/-- `t` has an arrow to every point `y ≥ h` other than itself. -/
def s200Row (h : ℕ) (t : Fin k) (e : Fin k × Fin k → Bool) : Prop :=
  ∀ y ∈ s200RowSet h t, e (t, y) = true

/-- Condition (T). -/
def s200T (s : ℕ) (hk : h ≤ k) (hsk : s < k) (e : Fin k × Fin k → Bool) : Prop :=
  s199cPat hk e (s200t s hsk) = s200a h ∧ s200Row h (s200t s hsk) e

/-- The rows of the special points and the patterns of the points of `W₀`. -/
def s200KΩ (s h : ℕ) : Set (Fin k × Fin k) :=
  {q | q.1.val < s} ∪ {q | s ≤ q.1.val ∧ q.2.val < h}

/-- The weight `2^{-h} 2^{-γ(a)}` of a pattern. -/
noncomputable def s200w (s h : ℕ) (cvB : ℕ → Fin h → Bool) (a : Fin h → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ s199cγ s h cvB a

lemma s200_row_dep (t : Fin k) : Random.DependsOn (s200Row h t) (s200Rt h t) := by
  intro e e' he
  refine forall₂_congr fun y hy => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hy).2
  rw [he _ ⟨rfl, h1, h2⟩]

lemma s200_card_row {t : Fin k} (ht : h ≤ t.val) : (s200RowSet h t).card = k - h - 1 := by
  classical
  have h1 : s200RowSet h t = (univ.filter fun y : Fin k => h ≤ y.val).erase t := by
    ext y; simp [s200RowSet, and_comm]
  rw [h1, card_erase_of_mem (by simp [ht]), s199c_card_fin (fun i => h ≤ i)]
  have : (range k).filter (fun i => h ≤ i) = Ico h k := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

lemma s200_pr_row {t : Fin k} (ht : h ≤ t.val) :
    pr (1 / 2) (s200Row h t) = (1 / 2 : ℝ) ^ (k - h - 1) := by
  unfold s200Row
  rw [s199_pr_forall_single (s200RowSet h t) (fun y => (t, y))
    (fun _ _ _ _ hy => (Prod.mk.inj hy).2) (fun _ => true), s200_card_row ht]

lemma s200_disj {t : Fin k} (ht : t.val = s) : Disjoint (s200KΩ s h) (s200Rt h t) := by
  rw [Set.disjoint_left]
  rintro q (hq | ⟨-, hq⟩) ⟨h1, h2, -⟩
  · have : q.1.val < s := hq
    rw [h1, ht] at this; omega
  · have : q.2.val < h := hq
    omega

/-- **`Ω ∧ X(conf)` depends on `KΩ`.** -/
lemma s200_Ω_dep (hk : h ≤ k) (hs1 : 1 ≤ s) (X : (Fin k → Fin h → Bool) → Prop) :
    Random.DependsOn (fun e => s199cΩ s cvB hk e ∧ X (s199cConf s hk e)) (s200KΩ s h) := by
  intro e e' he
  have hconf : s199cConf s hk e = s199cConf s hk e' := by
    funext v t
    unfold s199cConf
    split_ifs with hv
    · exact he _ (Or.inr ⟨hv, by simp⟩)
    · rfl
  set c := s199cConf s hk e
  have hK : s199cK s cvB c ⊆ s200KΩ s h := by
    rintro q (((hq | hq) | hq) | hq)
    · left; change q.1.val < s; have : q.1.val = 0 := hq; omega
    · left; exact hq.2.1
    · right; exact hq
    · left; exact hq.2.1
  have hA := s199cA_dep (cvB := cvB) hk c e e' fun q hq => he q (hK hq)
  constructor
  · rintro ⟨hΩ, hX⟩
    have hc' : s199cConf s hk e = s199cConf s hk e' := hconf
    exact ⟨(hA.1 ⟨rfl, hΩ⟩).2, by rw [← hc']; exact hX⟩
  · rintro ⟨hΩ, hX⟩
    have hc' : s199cConf s hk e = s199cConf s hk e' := hconf
    exact ⟨(hA.2 ⟨hconf.symm, hΩ⟩).2, by rw [hc']; exact hX⟩

open Classical in
/-- **The ratio**: the pattern of `t` is independent of the other patterns, with the weights
`2^{-h} 2^{-γ}`. -/
theorem s200_ratio (hk : h ≤ k) (hs : s ≤ k) (hs1 : 1 ≤ s) (hsk : s < k)
    (X : (Fin k → Fin h → Bool) → Prop)
    (hX : ∀ c c', (∀ v, v ≠ s200t s hsk → c v = c' v) → (X c ↔ X c')) (a : Fin h → Bool) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cPat hk e (s200t s hsk) = a ∧
        X (s199cConf s hk e)) * s199cτ s h cvB =
      s200w s h cvB a * pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ X (s199cConf s hk e)) := by
  set t := s200t s hsk with htdef
  have htW : t ∈ s199cW0 s := by simp [s199cW0, t, s200t]
  let g : (Fin k × Fin k → Bool) → (Fin k → Fin h → Bool) :=
    fun e => Function.update (s199cConf s hk e) t fun _ => false
  let valid : (Fin k → Fin h → Bool) → Prop :=
    fun d => d t = (fun _ => false) ∧ ∀ v : Fin k, v.val < s → d v = fun _ => false
  let C : ℝ := (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (s - 1)
  let M : (Fin k → Fin h → Bool) → ℝ := fun d =>
    if valid d ∧ X d then C * ∏ v ∈ (s199cW0 s).erase t, s200w s h cvB (d v) else 0
  have hgX : ∀ e, X (s199cConf s hk e) ↔ X (g e) := fun e =>
    hX _ _ fun v hv => by simp [g, Function.update_of_ne hv]
  -- one term
  have hF : ∀ d b, pr (1 / 2) (fun e => g e = d ∧ s199cΩ s cvB hk e ∧
      s199cPat hk e t = b ∧ X (s199cConf s hk e)) = s200w s h cvB b * M d := by
    intro d b
    by_cases hd : valid d ∧ X d
    · have hiff : ∀ e, (g e = d ∧ s199cΩ s cvB hk e ∧ s199cPat hk e t = b ∧
          X (s199cConf s hk e)) ↔ (s199cF0 s e ∧ ∀ v ∈ s199cW0 s, s199cCond s cvB hk v e ∧
            (fun v a => if v = t then a = b else a = d v) v (s199cPat hk e v)) := by
        intro e
        constructor
        · rintro ⟨hg, ⟨hF0, hc⟩, hb, -⟩
          refine ⟨hF0, fun v hv => ⟨hc v hv, ?_⟩⟩
          by_cases hvt : v = t
          · simp only [hvt, ↓reduceIte]; exact hb
          · simp only [hvt, ↓reduceIte]
            rw [← hg]
            simp only [g, Function.update_of_ne hvt]
            rw [s199cConf_pat hk e (mem_filter.1 hv).2]
        · rintro ⟨hF0, hc⟩
          have hb : s199cPat hk e t = b := by
            have := (hc t htW).2; simpa using this
          have hg : g e = d := by
            funext v
            by_cases hvt : v = t
            · rw [hvt]; simp only [g, Function.update_self]; exact hd.1.1.symm
            · simp only [g, Function.update_of_ne hvt]
              by_cases hvs : s ≤ v.val
              · have hvW : v ∈ s199cW0 s := by simp [s199cW0, hvs]
                have := (hc v hvW).2
                simp only [hvt, ↓reduceIte] at this
                rw [s199cConf_pat hk e hvs, this]
              · push Not at hvs
                rw [hd.1.2 v hvs]
                simp [s199cConf, show ¬ s ≤ v.val by omega]
          refine ⟨hg, ⟨hF0, fun v hv => (hc v hv).1⟩, hb, ?_⟩
          rw [hgX, hg]; exact hd.2
      rw [pr_congr hiff, s199c_pr_gen (cvB := cvB) hk hs hs1
        (fun v a => if v = t then a = b else a = d v), ← mul_prod_erase _ _ htW]
      have hsum : ∀ c : Fin h → Bool, (1 / 2 : ℝ) ^ h * ∑ a : Fin h → Bool,
          (if a = c then (1 / 2 : ℝ) ^ s199cγ s h cvB a else 0) = s200w s h cvB c := by
        intro c
        rw [Fintype.sum_ite_eq']; rfl
      simp only [M, hd, and_self, ↓reduceIte]
      rw [hsum b]
      rw [prod_congr rfl (g := fun v => s200w s h cvB (d v)) ?_]
      · simp only [C]; ring
      · intro v hv
        have hvt : v ≠ t := ne_of_mem_erase hv
        simp only [hvt, ↓reduceIte, s200w]
        congr 1
        rw [Fintype.sum_eq_single (d v) (fun a ha => by simp [ha])]
        simp
    · simp only [M, hd, ↓reduceIte, mul_zero]
      rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)]
      · exact pr_false
      · intro e
        refine ⟨fun ⟨hg, _, _, hXe⟩ => hd ⟨?_, ?_⟩, False.elim⟩
        · refine ⟨by rw [← hg]; simp [g], fun v hv => ?_⟩
          have hvt : v ≠ t := by intro h'; rw [h'] at hv; simp [t, s200t] at hv
          rw [← hg]
          simp [g, Function.update_of_ne hvt, s199cConf, show ¬ s ≤ v.val by omega]
        · rw [← hg, ← hgX]; exact hXe
  -- the two sums
  have hA : ∀ b, pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cPat hk e t = b ∧
      X (s199cConf s hk e)) = s200w s h cvB b * ∑ d, M d := by
    intro b
    rw [s199_pr_partition g, mul_sum]
    exact sum_congr rfl fun d _ => hF d b
  have hB : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ X (s199cConf s hk e)) =
      ∑ b, pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cPat hk e t = b ∧
        X (s199cConf s hk e)) := by
    rw [s199_pr_partition (fun e => s199cPat hk e t)]
    exact sum_congr rfl fun b _ => pr_congr fun e =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hτ : s199cτ s h cvB = ∑ b, s200w s h cvB b := by
    unfold s199cτ s200w; rw [mul_sum]
  rw [hB, sum_congr rfl fun b _ => hA b, hA a, hτ, ← sum_mul]
  ring

/-- **`pr(Ω ∧ T ∧ X(conf))`**, for `X` that does not depend on the pattern of `t`. -/
theorem s200_pr_ΩT (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hsk : s < k)
    (X : (Fin k → Fin h → Bool) → Prop)
    (hX : ∀ c c', (∀ v, v ≠ s200t s hsk → c v = c' v) → (X c ↔ X c')) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s200T s hk hsk e ∧ X (s199cConf s hk e)) *
        s199cτ s h cvB =
      s200w s h cvB (s200a h) * (1 / 2 : ℝ) ^ (k - h - 1) *
        pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ X (s199cConf s hk e)) := by
  set t := s200t s hsk
  have hts : t.val = s := rfl
  let X' : (Fin k → Fin h → Bool) → Prop := fun c => c t = s200a h ∧ X c
  have hconf_t : ∀ e, s199cConf s hk e t = s199cPat hk e t := fun e =>
    s199cConf_pat hk e (le_of_eq hts.symm)
  have hiff : ∀ e, (s199cΩ s cvB hk e ∧ s200T s hk hsk e ∧ X (s199cConf s hk e)) ↔
      ((s199cΩ s cvB hk e ∧ X' (s199cConf s hk e)) ∧ s200Row h t e) := by
    intro e
    simp only [X', hconf_t, s200T]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩
  rw [pr_congr hiff, pr_and (s200_Ω_dep hk (by omega) X') (s200_row_dep t)
    (s200_disj hts), s200_pr_row (by rw [hts]; omega)]
  have hr := s200_ratio (cvB := cvB) hk hs (by omega) hsk X hX (s200a h)
  have hc : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ X' (s199cConf s hk e)) =
      pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cPat hk e t = s200a h ∧
        X (s199cConf s hk e)) := by
    refine pr_congr fun e => ?_
    simp only [X', hconf_t]
  rw [hc]
  calc _ = pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ s199cPat hk e t = s200a h ∧
        X (s199cConf s hk e)) * s199cτ s h cvB * (1 / 2 : ℝ) ^ (k - h - 1) := by ring
    _ = _ := by rw [hr]; ring

end Modal
