import Maths.Statements.S195Conf

/-!
# S195(b), the bad events: (E3), the congruences, and (H) (monograph Theorem 10.33(b) and the
proof of Theorem 10.47(c))

With the notation of `Maths/Statements/S195Omega.lean` to `S195Conf.lean`.

* (E3): `C_j(e)` (`s195Cset e j`) is the set of the points of `W₀` whose pattern lies in `C_j`;
  the bad event (`s195Bad3`): some `1 ≤ j ≤ s` and some point `w ≥ 6` of `W` other than `u_j`
  with no arrow into `C_j(e)`. `s195_pr_bad3`: for a good configuration,
  `pr(Ω_c ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω_c)`: the arrows from `w` to `C_j` are free (if `w = u_i`
  its fixed arrows go to `C_i`, disjoint from `C_j`, `s195_In_unique`); the book has
  `s n k^{-3}`. `s195_pr_bad3_avg`: averaged.
* The congruences: the witness events of `Maths/Statements/S199cTheta.lean` with the parameters
  `s + 6` (the points that are blocks on their own: the gadget and the special points) and
  `h + 6` (the points whose rows are fixed: the gadget and the coordinates), `s199cWit (s+6)
  (h+6)`. `s195_pr_wit`: `pr(Ω_c ∧ some witness event) ≤ pr(Ω_c)/31` under the arithmetic
  hypotheses of `s199c_pr_wit` (the proof of `s199c_pr_wit` with `Ω_c` of this family; the
  arrows of a witness go from `W₀` to points `≥ h + 6`, so they are free). This is the book's
  "computation of regime 1 of Theorem 189(b)", here a union bound over witnesses (`σ ≥ K₀` and
  `σ ≥ k - h - 6 - 2|U|`).
* (H) (proof of Theorem 197(c)): `s195BadH`: some `y ∈ W₀` has arrows to all points `≥ h + 6`.
  `s195_pr_badH`: `pr(Ω_c ∧ bad (H)) ≤ k 2^{-(k-h-6)} pr(Ω_c)` (the book's `n₀ 2^{-(n-h)}`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

variable {k h s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}
  {G : Fin 6 → Fin 6 → Bool}

/-! ## (E3) -/

open Classical in
/-- The set `C_j` of a frame. -/
noncomputable def s195Cset (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool)
    (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) (j : ℕ) : Finset (Fin k) :=
  (s199cW0 (s + 6)).filter fun w => s195In b cv j (s195Pat hk e w)

/-- The bad event of (E3). -/
def s195Bad3 (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (hk : h + 6 ≤ k)
    (e : Fin k × Fin k → Bool) : Prop :=
  ∃ j ∈ Icc 1 s, ∃ w ∈ (univ : Finset (Fin k)), 6 ≤ w.val ∧ w.val ≠ j + 5 ∧
    ∀ c ∈ s195Cset s b cv hk e j, e (w, c) = false

open Classical in
/-- **(E3) for one `j` and one `w`**, given a good configuration. -/
lemma s195_pr_miss (hk : h + 6 ≤ k) (hhs : h ≤ s) (hy : s195Hyp h s b cv) {m₀ : ℕ}
    {c : Fin k → s195P h} (hc : s195Good s b cv m₀ c) {j : ℕ} (hj : j ∈ Icc 1 s) {w : Fin k}
    (hw6 : 6 ≤ w.val) (hwj : w.val ≠ j + 5) :
    pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
        ∀ c' ∈ s195Cset s b cv hk e j, e (w, c') = false) ≤
      (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195A s b cv G hk c) := by
  let T := (s199cW0 (s + 6)).filter fun v => s195In b cv j (c v)
  have hT : m₀ ≤ T.card := hc j hj
  have hsub : ∀ e, s195A s b cv G hk c e → T ⊆ s195Cset s b cv hk e j := by
    intro e he v hv
    obtain ⟨hvW, hva⟩ := mem_filter.1 hv
    refine mem_filter.2 ⟨hvW, ?_⟩
    rw [← s195Conf_pat hk e (mem_filter.1 hvW).2, he.1]
    exact hva
  calc pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
          ∀ c' ∈ s195Cset s b cv hk e j, e (w, c') = false)
      ≤ pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
          ∀ v ∈ T, e ((fun v => (w, v)) v) = (fun _ => false) v) :=
        pr_mono (by norm_num) (by norm_num) fun e ⟨he, hm⟩ =>
          ⟨he, fun v hv => hm v (hsub e he hv)⟩
    _ = pr (1 / 2) (s195A s b cv G hk c) * (1 / 2 : ℝ) ^ T.card := by
        rw [s195_pr_A_and hk c (K' := {q | q.1 = w ∧ q.2 ∈ T})]
        · rw [s199_pr_forall_single T (fun v => (w, v)) (fun v _ v' _ h => (Prod.mk.inj h).2)]
        · intro e e' he
          refine forall₂_congr fun v hv => ?_
          rw [he _ ⟨rfl, hv⟩]
        · rw [Set.disjoint_left]
          rintro q hq ⟨hq1, hq2⟩
          obtain ⟨hqW, hqa⟩ := mem_filter.1 hq2
          have hqs : s + 6 ≤ q.2.val := (mem_filter.1 hqW).2
          rcases hq with (hq | ⟨-, hq⟩) | ⟨hq1', hq2', -, hq⟩
          · rcases s195_mem_KF hq with h1 | ⟨-, -, h1⟩
            · rw [hq1] at h1; omega
            · omega
          · omega
          · have := s195_In_unique hy (mem_Icc.2 ⟨by omega, by omega⟩) hj hq hqa
            rw [hq1] at this
            omega
    _ ≤ (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195A s b cv G hk c) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT)
          (pr_nonneg (by norm_num) (by norm_num) _)

/-- **(E3) fails rarely, given a good configuration**:
`pr(Ω_c ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω_c)`. -/
theorem s195_pr_bad3 (hk : h + 6 ≤ k) (hhs : h ≤ s) (hy : s195Hyp h s b cv) {m₀ : ℕ}
    {c : Fin k → s195P h} (hc : s195Good s b cv m₀ c) :
    pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s195Bad3 s b cv hk e) ≤
      (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195A s b cv G hk c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set X := (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195A s b cv G hk c)
  have hX : 0 ≤ X := mul_nonneg (by positivity) (pr_nonneg hp hp1 _)
  have h1 : ∀ j ∈ Icc 1 s, pr (1 / 2) (fun e => ∃ w ∈ (univ : Finset (Fin k)),
      s195A s b cv G hk c e ∧ 6 ≤ w.val ∧ w.val ≠ j + 5 ∧
        ∀ c' ∈ s195Cset s b cv hk e j, e (w, c') = false) ≤ k * X := by
    intro j hj
    refine (pr_exists_le hp hp1 _ _).trans ?_
    calc _ ≤ ∑ _w : Fin k, X := sum_le_sum fun w _ => by
          by_cases hw : 6 ≤ w.val ∧ w.val ≠ j + 5
          · exact (pr_mono hp hp1 fun e ⟨h1, _, _, h3⟩ => ⟨h1, h3⟩).trans
              (s195_pr_miss hk hhs hy hc hj hw.1 hw.2)
          · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
              (fun e => ⟨fun ⟨_, h2, h2', _⟩ => hw ⟨h2, h2'⟩, False.elim⟩), pr_false]
            exact hX
      _ = k * X := by simp
  calc pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s195Bad3 s b cv hk e)
      ≤ pr (1 / 2) (fun e => ∃ j ∈ Icc 1 s, ∃ w ∈ (univ : Finset (Fin k)),
          s195A s b cv G hk c e ∧ 6 ≤ w.val ∧ w.val ≠ j + 5 ∧
            ∀ c' ∈ s195Cset s b cv hk e j, e (w, c') = false) :=
        pr_mono hp hp1 fun e ⟨he, j, hj, w, hw, h2, h3, h4⟩ => ⟨j, hj, w, hw, he, h2, h3, h4⟩
    _ ≤ ∑ j ∈ Icc 1 s, pr (1 / 2) (fun e => ∃ w ∈ (univ : Finset (Fin k)),
          s195A s b cv G hk c e ∧ 6 ≤ w.val ∧ w.val ≠ j + 5 ∧
            ∀ c' ∈ s195Cset s b cv hk e j, e (w, c') = false) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ _j ∈ Icc 1 s, (k : ℝ) * X := sum_le_sum h1
    _ = (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195A s b cv G hk c) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [X, add_tsub_cancel_right]
        ring

/-- **(E3), averaged**: `pr(Ω ∧ good ∧ bad (E3)) ≤ s k 2^{-m₀} pr(Ω)`. -/
theorem s195_pr_bad3_avg (hk : h + 6 ≤ k) (hhs : h ≤ s) (hy : s195Hyp h s b cv) (m₀ : ℕ) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ s195Good s b cv m₀ (s195Conf s hk e) ∧
      s195Bad3 s b cv hk e) ≤
      (s * k : ℝ) * (1 / 2 : ℝ) ^ m₀ * pr (1 / 2) (s195Ω s b cv G hk) :=
  s195_cond_bound hk _ _ (by positivity) fun _ hc => s195_pr_bad3 hk hhs hy hc

/-! ## (H) -/

/-- The bad event of (H): some point of `W₀` has arrows to all points `≥ h + 6`. -/
def s195BadH (s h : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ y ∈ s199cW0 (s + 6), ∀ q : Fin k, h + 6 ≤ q.val → e (y, q) = true

open Classical in
/-- **(H) fails rarely**: `pr(Ω_c ∧ bad (H)) ≤ k 2^{-(k-h-6)} pr(Ω_c)`. -/
theorem s195_pr_badH (hk : h + 6 ≤ k) (c : Fin k → s195P h) :
    pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s195BadH s h e) ≤
      (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)) * pr (1 / 2) (s195A s b cv G hk c) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let Qh : Finset (Fin k) := univ.filter fun q => h + 6 ≤ q.val
  have hQh : Qh.card = k - (h + 6) := by
    rw [s199c_card_fin (fun i => h + 6 ≤ i)]
    have : (range k).filter (fun i => h + 6 ≤ i) = Ico (h + 6) k := by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this, Nat.card_Ico]
  have hone : ∀ y ∈ s199cW0 (k := k) (s + 6), pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
      ∀ q ∈ Qh, e ((fun q => (y, q)) q) = (fun _ => true) q) =
      pr (1 / 2) (s195A s b cv G hk c) * (1 / 2 : ℝ) ^ (k - (h + 6)) := by
    intro y hy
    have hy' : s + 6 ≤ y.val := (mem_filter.1 hy).2
    rw [s195_pr_A_and hk c (K' := {q | q.1 = y ∧ h + 6 ≤ q.2.val})]
    · rw [s199_pr_forall_single Qh (fun q => (y, q)) (fun q _ q' _ h => (Prod.mk.inj h).2),
        hQh]
    · intro e e' he
      refine forall₂_congr fun q hq => ?_
      rw [he _ ⟨rfl, (mem_filter.1 hq).2⟩]
    · rw [Set.disjoint_left]
      rintro q hq ⟨hq1, hq2⟩
      rcases hq with (hq | ⟨-, hq⟩) | ⟨-, hq1', -, -⟩
      · rcases s195_mem_KF hq with h1 | ⟨-, h1, -⟩ <;> rw [hq1] at h1 <;> omega
      · omega
      · rw [hq1] at hq1'; omega
  calc pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s195BadH s h e)
      ≤ pr (1 / 2) (fun e => ∃ y ∈ s199cW0 (k := k) (s + 6), s195A s b cv G hk c e ∧
          ∀ q ∈ Qh, e ((fun q => (y, q)) q) = (fun _ => true) q) :=
        pr_mono hp hp1 fun e ⟨he, y, hy, hall⟩ =>
          ⟨y, hy, he, fun q hq => hall q (mem_filter.1 hq).2⟩
    _ ≤ ∑ y ∈ s199cW0 (k := k) (s + 6), pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
          ∀ q ∈ Qh, e ((fun q => (y, q)) q) = (fun _ => true) q) := pr_exists_le hp hp1 _ _
    _ = ∑ _y ∈ s199cW0 (k := k) (s + 6),
          pr (1 / 2) (s195A s b cv G hk c) * (1 / 2 : ℝ) ^ (k - (h + 6)) := sum_congr rfl hone
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, s199c_card_W0]
        have : ((k - (s + 6) : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
        have h0 : 0 ≤ pr (1 / 2) (s195A s b cv G hk c) * (1 / 2 : ℝ) ^ (k - (h + 6)) :=
          mul_nonneg (pr_nonneg hp hp1 _) (by positivity)
        nlinarith

/-- **(H), averaged.** -/
theorem s195_pr_badH_avg (hk : h + 6 ≤ k) (Gd : (Fin k → s195P h) → Prop) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ Gd (s195Conf s hk e) ∧ s195BadH s h e) ≤
      (k : ℝ) * (1 / 2 : ℝ) ^ (k - (h + 6)) * pr (1 / 2) (s195Ω s b cv G hk) :=
  s195_cond_bound hk _ _ (by positivity) fun c _ => s195_pr_badH hk c

/-! ## The congruences -/

/-- **The union bound over the witnesses**: `pr(Ω_c ∧ some witness event) ≤ pr(Ω_c)/31`. -/
theorem s195_pr_wit (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ (h + 6) * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (c : Fin k → s195P h) :
    pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s199cWit (s + 6) (h + 6) e) ≤
      1 / 31 * pr (1 / 2) (s195A s b cv G hk c) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsh : s + 6 - (h + 6) = s - h := by omega
  set PA := pr (1 / 2) (s195A s b cv G hk c)
  have hPA : 0 ≤ PA := pr_nonneg hp hp1 _
  let 𝒰 := (s199cW0 (k := k) (s + 6)).powerset.filter Finset.Nonempty
  have hone : ∀ U ∈ 𝒰, ∀ t ∈ s199cT (s + 6) U, pr (1 / 2) (fun e => s195A s b cv G hk c e ∧
      s199cEv (h + 6) U t e) = PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ (h + 6) U t).card) := by
    intro U hU t ht
    have hUW : U ⊆ s199cW0 (s + 6) := mem_powerset.1 (mem_filter.1 hU).1
    rw [s195_pr_A_and hk c (K' := {p | s + 6 ≤ p.1.val ∧ h + 6 ≤ p.2.val})]
    · unfold s199cEv
      rw [s199c_pr_copy U _ t fun u hu r hr => (s199c_mem_T ht hu hr).2]
    · intro e e' he
      refine forall₂_congr fun u hu => forall₂_congr fun q hq => ?_
      have hq' : h + 6 ≤ q.val := (mem_filter.1 hq).2.1
      have hus : s + 6 ≤ u.val := (mem_filter.1 (hUW hu)).2
      rw [he (u, q) ⟨hus, hq'⟩]
      cases htu : t u with
      | none => rfl
      | some r =>
        have hrs : s + 6 ≤ r.val := (mem_filter.1 (s199c_mem_T ht hu htu).1).2
        simp only [Option.elim]
        rw [he (r, q) ⟨hrs, hq'⟩]
    · rw [Set.disjoint_left]
      rintro q hq ⟨hq1, hq2⟩
      rcases hq with (hq | ⟨-, hq⟩) | ⟨-, hq', -, -⟩
      · rcases s195_mem_KF (s := s) (mem_coe.1 hq) with h1 | ⟨-, h1, -⟩ <;> omega
      · omega
      · omega
  have hU1 : ∀ U ∈ 𝒰, ∑ t ∈ s199cT (s + 6) U,
      PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ (h + 6) U t).card) ≤
      PA * ((k + 1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card *
        max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card))) := by
    intro U hU
    have hUW : U ⊆ s199cW0 (s + 6) := mem_powerset.1 (mem_filter.1 hU).1
    calc ∑ t ∈ s199cT (s + 6) U, PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ (h + 6) U t).card)
        ≤ ∑ _t ∈ s199cT (s + 6) U, PA * (1 / 2 : ℝ) ^ (U.card *
            max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card)) := by
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ ?_)) hPA
          obtain ⟨h1, h2⟩ := s199c_card_Q (h := h + 6) (by omega) hs hUW ht
          exact max_le h1 h2
      _ = (s199cT (s + 6) U).card * (PA * (1 / 2 : ℝ) ^ (U.card *
            max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k + 1 : ℝ) ^ U.card * (PA * (1 / 2 : ℝ) ^ (U.card *
            max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast s199c_card_T U
      _ = _ := by ring
  let F : ℕ → ℝ := fun u => if 1 ≤ u then
    (k + 1 : ℝ) ^ u * (1 / 2 : ℝ) ^ (u * max (s + 6 - (h + 6)) (k - (h + 6) - 2 * u)) else 0
  have hsumU : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
      (1 / 2 : ℝ) ^ (U.card * max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card)) ≤ 1 / 31 := by
    have h1 : ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card *
        (1 / 2 : ℝ) ^ (U.card * max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card)) =
        ∑ U ∈ (s199cW0 (k := k) (s + 6)).powerset, F U.card := by
      rw [sum_filter]
      refine sum_congr rfl fun U _ => ?_
      simp only [F, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero, ← not_nonempty_iff_eq_empty,
        not_not]
    rw [h1, sum_powerset_apply_card, s199c_card_W0]
    have h2 : ∀ u ∈ range (k - (s + 6) + 1), (k - (s + 6)).choose u • F u ≤
        if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0 := by
      intro u _
      simp only [F, nsmul_eq_mul]
      split_ifs with hu
      · exact s199c_term hs hC1 (hsh ▸ hC2) hu _ (le_max_left _ _) (le_max_right _ _)
      · simp
    refine (sum_le_sum h2).trans ?_
    have h3 : ∑ u ∈ range (k - (s + 6) + 1), (if 1 ≤ u then (1 / 32 : ℝ) ^ u else 0) =
        ∑ u ∈ range (k - (s + 6) + 1), (1 / 32 : ℝ) ^ u - 1 := by
      rw [sum_range_succ', sum_range_succ']
      simp
    rw [h3, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 32) ^ (k - (s + 6) + 1) := by positivity
    rw [div_sub_one (by norm_num)]
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  calc pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ s199cWit (s + 6) (h + 6) e)
      ≤ pr (1 / 2) (fun e => ∃ U ∈ 𝒰, ∃ t ∈ s199cT (s + 6) U,
          s195A s b cv G hk c e ∧ s199cEv (h + 6) U t e) :=
        pr_mono hp hp1 fun e ⟨he, U, hU, t, ht, hev⟩ => ⟨U, hU, t, ht, he, hev⟩
    _ ≤ ∑ U ∈ 𝒰, pr (1 / 2) (fun e => ∃ t ∈ s199cT (s + 6) U,
          s195A s b cv G hk c e ∧ s199cEv (h + 6) U t e) := pr_exists_le hp hp1 _ _
    _ ≤ ∑ U ∈ 𝒰, ∑ t ∈ s199cT (s + 6) U,
          PA * (1 / 2 : ℝ) ^ (U.card * (s199cQ (h + 6) U t).card) := by
        refine sum_le_sum fun U hU => (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
        exact sum_congr rfl fun t ht => hone U hU t ht
    _ ≤ ∑ U ∈ 𝒰, PA * ((k + 1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card *
          max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card))) := sum_le_sum hU1
    _ = PA * ∑ U ∈ 𝒰, (k + 1 : ℝ) ^ U.card * (1 / 2 : ℝ) ^ (U.card *
          max (s + 6 - (h + 6)) (k - (h + 6) - 2 * U.card)) := by rw [mul_sum]
    _ ≤ PA * (1 / 31) := mul_le_mul_of_nonneg_left hsumU hPA
    _ = 1 / 31 * PA := mul_comm _ _

/-- **The witnesses, averaged.** -/
theorem s195_pr_wit_avg (hk : h + 6 ≤ k) (hhs : h < s) (hs : s + 6 ≤ k)
    (hC1 : ∀ u, 8 * u ≤ k → 32 * k * (k + 1) * 2 ^ (h + 6) * 4 ^ u ≤ 2 ^ k)
    (hC2 : 2 ^ 13 * (k + 1) ≤ 2 ^ (s - h)) (Gd : (Fin k → s195P h) → Prop) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ Gd (s195Conf s hk e) ∧
      s199cWit (s + 6) (h + 6) e) ≤ 1 / 31 * pr (1 / 2) (s195Ω s b cv G hk) :=
  s195_cond_bound hk Gd _ (by norm_num) fun c _ => s195_pr_wit hk hhs hs hC1 hC2 c

end Modal
