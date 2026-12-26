import Maths.Statements.S195Tau

/-!
# S195(b), the lower tail, configurations and good configurations (monograph Theorem 10.33(b))

With the notation of `Maths/Statements/S195Omega.lean` and `S195Tau.lean`; `n₀ = k - s - 6`.

* `s195_tail`: for a set `P` of patterns and every `m`,
  `pr(Ω ∧ #{v ∈ W₀ | pattern of v in P} < m) ≤ 2^m e^{-n₀ q_P/(2τ)} pr(Ω)`: the exact formula of
  `s195_pr_gen` split by the set of these points, the binomial theorem with weight `1/2` on them,
  and `q/2 + (τ - q) = τ (1 - q/(2τ)) ≤ τ e^{-q/(2τ)}`. This is the book's Chernoff step
  (`P(|C_j| < μ/2) ≤ e^{-μ/8}`) in the form of an exponential moment.
* The *configuration* (`s195Conf`) is the family of the patterns of the points of `W₀`; `Ω_c`
  (`s195A c`) is "configuration `c` and `Ω`". `s195A_dep`: `Ω_c` depends only on the coordinates
  `K(c)` (`s195K c`): (F0), the patterns of the points of `W₀`, and the arrows from a special point
  `u_j` to the points of `W₀` whose pattern lies in `C_j` (the book's fixed arrows; the others are
  the book's *free* arrows). `s195_pr_A_and`: an event on coordinates outside `K(c)` is
  independent of `Ω_c`. `s195_cond_bound`: the averaging over the configurations.
* `s195Good m₀ c`: every `C_j` has at least `m₀` points (the book's `|C_j| ≥ n₀π_j/2`, here with
  `m₀` free); `s195_pr_not_good`: `pr(Ω ∧ ¬good) ≤ s 2^{m₀} e^{-n₀/(88 · 2^h)} pr(Ω)`, as
  `q_j/(2τ) ≥ 2^{-(h+7)}/(11/16)`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

variable {k h s : ℕ} {b : Fin 4 → Fin 6 → Bool} {cv : ℕ → Fin h → Bool}
  {G : Fin 6 → Fin 6 → Bool}

/-! ## The lower tail -/

open Classical in
lemma s195_τ_sub_q (P : s195P h → Prop) :
    s195τ s b cv - s195q s b cv P = (1 / 2 : ℝ) ^ (h + 6) *
      ∑ a : s195P h, if s195Al a ∧ ¬ P a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0 := by
  unfold s195τ s195q
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases hA : s195Al a <;> by_cases hP : P a <;> simp [hA, hP]

lemma s195_q_nonneg (P : s195P h → Prop) : 0 ≤ s195q s b cv P := by
  unfold s195q
  refine mul_nonneg (by positivity) (sum_nonneg fun a _ => ?_)
  split_ifs <;> positivity

lemma s195_q_le (P : s195P h → Prop) : s195q s b cv P ≤ s195τ s b cv := by
  classical
  have := s195_τ_sub_q (s := s) (b := b) (cv := cv) P
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ (h + 6) * ∑ a : s195P h,
      if s195Al a ∧ ¬ P a then (1 / 2 : ℝ) ^ s195γ s b cv a else 0 :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ => by split_ifs <;> positivity)
  linarith

open Classical in
/-- `Ω` with a prescribed set `T ⊆ W₀` of the points whose pattern lies in `P`. -/
lemma s195_pr_split (hk : h + 6 ≤ k) (hs : s + 6 ≤ k) (P : s195P h → Prop)
    {T : Finset (Fin k)} (hT : T ⊆ s199cW0 (s + 6)) :
    pr (1 / 2) (fun e => s195F0 s b G e ∧ ∀ v ∈ s199cW0 (s + 6),
        s195Cond s b cv hk v e ∧ (s195Al (s195Pat hk e v) ∧ (P (s195Pat hk e v) ↔ v ∈ T))) =
      (1 / 2 : ℝ) ^ (6 * k + 6 * s) * (s195q s b cv P ^ T.card *
        (s195τ s b cv - s195q s b cv P) ^ (k - (s + 6) - T.card)) := by
  rw [s195_pr_gen G hk hs (fun v a => s195Al a ∧ (P a ↔ v ∈ T))]
  congr 1
  calc _ = ∏ v ∈ s199cW0 (k := k) (s + 6),
        (if v ∈ T then s195q s b cv P else s195τ s b cv - s195q s b cv P) :=
        prod_congr rfl fun v _ => by
          rw [s195_τ_sub_q]
          by_cases hvT : v ∈ T
          · simp only [hvT, iff_true, ↓reduceIte, s195q]
          · simp only [hvT, iff_false, ↓reduceIte]
    _ = _ := ?_
  rw [prod_ite, prod_const, prod_const]
  have h1 : (s199cW0 (k := k) (s + 6)).filter (fun v => v ∈ T) = T := by
    ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hT h
  have h2 : ((s199cW0 (k := k) (s + 6)).filter (fun v => ¬ v ∈ T)).card =
      k - (s + 6) - T.card := by
    rw [filter_not, h1, card_sdiff_of_subset hT, s199c_card_W0]
  rw [h1, h2]

open Classical in
/-- **The lower tail**: `pr(Ω ∧ #{v ∈ W₀ | pattern in P} < m) ≤ 2^m e^{-n₀ q_P/(2τ)} pr(Ω)`. -/
theorem s195_tail (hk : h + 6 ≤ k) (hs : s + 6 ≤ k) (hy : s195Hyp h s b cv)
    (P : s195P h → Prop) (m : ℕ) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧
        ((s199cW0 (s + 6)).filter fun v => P (s195Pat hk e v)).card < m) ≤
      2 ^ m * exp (-((k - (s + 6) : ℕ) : ℝ) * s195q s b cv P / (2 * s195τ s b cv)) *
        pr (1 / 2) (s195Ω s b cv G hk) := by
  set q := s195q s b cv P
  set τ := s195τ s b cv
  set C := (1 / 2 : ℝ) ^ (6 * k + 6 * s)
  set n := k - (s + 6)
  have hC : 0 ≤ C := by positivity
  have hq0 : 0 ≤ q := s195_q_nonneg P
  have hqτ : q ≤ τ := s195_q_le P
  have hτ0 : 0 < τ := s195_τ_pos hy
  let W := s199cW0 (k := k) (s + 6)
  rw [s199_pr_partition (fun e => W.filter fun v => P (s195Pat hk e v))]
  have hterm : ∀ T : Finset (Fin k), pr (1 / 2) (fun e =>
      (W.filter fun v => P (s195Pat hk e v)) = T ∧ s195Ω s b cv G hk e ∧
        (W.filter fun v => P (s195Pat hk e v)).card < m) =
      if T ∈ W.powerset ∧ T.card < m then C * (q ^ T.card * (τ - q) ^ (n - T.card))
      else 0 := by
    intro T
    by_cases hT : T ∈ W.powerset ∧ T.card < m
    · rw [ite_eq_left hT, ← s195_pr_split hk hs P (mem_powerset.1 hT.1)]
      refine pr_congr fun e => ?_
      constructor
      · rintro ⟨hg, ⟨hF, hc⟩, -⟩
        refine ⟨hF, fun v hv => ⟨(hc v hv).1, (hc v hv).2, ?_⟩⟩
        rw [← hg]; simp only [mem_filter]; exact ⟨fun hP => ⟨hv, hP⟩, fun h => h.2⟩
      · rintro ⟨hF, hc⟩
        have hg : (W.filter fun v => P (s195Pat hk e v)) = T := by
          ext v
          simp only [mem_filter]
          constructor
          · rintro ⟨hv, hP⟩; exact ((hc v hv).2.2).1 hP
          · intro hv
            have hvW := mem_powerset.1 hT.1 hv
            exact ⟨hvW, ((hc v hvW).2.2).2 hv⟩
        exact ⟨hg, ⟨hF, fun v hv => ⟨(hc v hv).1, (hc v hv).2.1⟩⟩, hg ▸ hT.2⟩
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
  have hWc : W.card = n := s199c_card_W0 (s + 6)
  have hmono : ∑ T ∈ W.powerset.filter (fun T => T.card < m),
      C * (q ^ T.card * (τ - q) ^ (n - T.card)) ≤
      ∑ T ∈ W.powerset, C * (2 ^ m * ((q / 2) ^ T.card * (τ - q) ^ (W.card - T.card))) := by
    rw [sum_filter]
    refine sum_le_sum fun T hT => ?_
    split_ifs with hm
    · rw [hWc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have hb : 0 ≤ q ^ T.card * (τ - q) ^ (n - T.card) :=
        mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
      have h2 : (1 : ℝ) ≤ 2 ^ m * (1 / 2) ^ T.card := by
        rw [show m = (m - T.card) + T.card by omega, pow_add, mul_assoc, ← mul_pow]
        norm_num
        exact one_le_pow₀ (by norm_num)
      calc q ^ T.card * (τ - q) ^ (n - T.card)
          ≤ (2 ^ m * (1 / 2) ^ T.card) * (q ^ T.card * (τ - q) ^ (n - T.card)) :=
            le_mul_of_one_le_left hb h2
        _ = _ := by rw [div_pow, div_pow]; ring
    · refine mul_nonneg hC (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith) _)
        (pow_nonneg (by linarith) _)))
  refine hmono.trans ?_
  rw [← mul_sum, ← mul_sum, sum_pow_mul_eq_add_pow, hWc, s195_pr_Ω G hk hs]
  have hbase : q / 2 + (τ - q) ≤ τ * exp (-q / (2 * τ)) := by
    have h1 : 1 - q / (2 * τ) ≤ exp (-q / (2 * τ)) := by
      have := add_one_le_exp (-q / (2 * τ)); rw [neg_div] at this ⊢; linarith
    have h2 : q / 2 + (τ - q) = τ * (1 - q / (2 * τ)) := by field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hτ0.le
  have hpow : (q / 2 + (τ - q)) ^ n ≤ τ ^ n * exp (-(n : ℝ) * q / (2 * τ)) := by
    calc (q / 2 + (τ - q)) ^ n ≤ (τ * exp (-q / (2 * τ))) ^ n :=
          pow_le_pow_left₀ (by linarith) hbase _
      _ = τ ^ n * exp (-(n : ℝ) * q / (2 * τ)) := by
          rw [mul_pow, ← exp_natCast_mul]; congr 2; ring
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc C * (2 ^ m * (q / 2 + (τ - q)) ^ n)
      ≤ C * (2 ^ m * (τ ^ n * exp (-(n : ℝ) * q / (2 * τ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow h2m) hC
    _ = _ := by ring

/-! ## Configurations -/

/-- The configuration: the patterns of the points of `W₀`. -/
def s195Conf (s : ℕ) (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) : Fin k → s195P h :=
  fun v => if s + 6 ≤ v.val then s195Pat hk e v else (fun _ => false, fun _ => false)

/-- `Ω_c`: the configuration `c` and `Ω`. -/
def s195A (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (G : Fin 6 → Fin 6 → Bool)
    (hk : h + 6 ≤ k) (c : Fin k → s195P h) (e : Fin k × Fin k → Bool) : Prop :=
  s195Conf s hk e = c ∧ s195Ω s b cv G hk e

/-- The fixed coordinates of `Ω_c`. -/
def s195K (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (c : Fin k → s195P h) :
    Set (Fin k × Fin k) :=
  ↑(s195KF k s) ∪ {q | s + 6 ≤ q.1.val ∧ q.2.val < h + 6} ∪
    {q | 6 ≤ q.1.val ∧ q.1.val < s + 6 ∧ s + 6 ≤ q.2.val ∧ s195In b cv (q.1.val - 5) (c q.2)}

lemma s195Conf_pat (hk : h + 6 ≤ k) (e : Fin k × Fin k → Bool) {v : Fin k}
    (hv : s + 6 ≤ v.val) : s195Conf s hk e v = s195Pat hk e v := by
  simp [s195Conf, hv]

lemma s195A_dep (hk : h + 6 ≤ k) (c : Fin k → s195P h) :
    Random.DependsOn (s195A s b cv G hk c) (s195K s b cv c) := by
  intro e e' he
  have hpat : ∀ v : Fin k, s + 6 ≤ v.val → s195Pat hk e v = s195Pat hk e' v := fun v hv =>
    s195Pat_congr hk fun t => he _ (Or.inl (Or.inr ⟨hv, s195pt_lt hk t⟩))
  have hconf : s195Conf s hk e = s195Conf s hk e' := by
    funext v
    unfold s195Conf
    split_ifs with hv
    · exact hpat v hv
    · rfl
  unfold s195A
  rw [hconf]
  refine and_congr_right fun hc => ?_
  unfold s195Ω s195F0
  refine and_congr ?_ ?_
  · refine forall₂_congr fun q hq => ?_
    rw [he q (Or.inl (Or.inl hq))]
  · refine forall₂_congr fun v hv => ?_
    have hv' : s + 6 ≤ v.val := (mem_filter.1 hv).2
    have hp : s195Pat hk e v = c v := by rw [← hc, ← hconf, s195Conf_pat hk e hv']
    have hp' : s195Pat hk e' v = c v := by rw [← hc, s195Conf_pat hk e' hv']
    unfold s195Cond
    rw [hp, hp']
    refine and_congr_left fun _ => forall_congr' fun u => forall₃_congr fun h1 h2 hin => ?_
    rw [he _ (Or.inr ⟨h1, h2, hv', hin⟩)]

/-- **Independence of `Ω_c`** and an event on the free coordinates. -/
lemma s195_pr_A_and (hk : h + 6 ≤ k) (c : Fin k → s195P h)
    {B : (Fin k × Fin k → Bool) → Prop} {K' : Set (Fin k × Fin k)}
    (hB : Random.DependsOn B K') (hd : Disjoint (s195K s b cv c) K') :
    pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ B e) =
      pr (1 / 2) (s195A s b cv G hk c) * pr (1 / 2) B :=
  pr_and (s195A_dep hk c) hB hd

/-- **Averaging over the configurations.** -/
theorem s195_cond_bound (hk : h + 6 ≤ k) (Gd : (Fin k → s195P h) → Prop)
    (B : (Fin k × Fin k → Bool) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ c, Gd c → pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ B e) ≤
      ε * pr (1 / 2) (s195A s b cv G hk c)) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ Gd (s195Conf s hk e) ∧ B e) ≤
      ε * pr (1 / 2) (s195Ω s b cv G hk) := by
  classical
  rw [s199_pr_partition (s195Conf s hk), s199_pr_partition (s195Conf s hk) (s195Ω s b cv G hk),
    mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hG : Gd c
  · calc pr (1 / 2) (fun e => s195Conf s hk e = c ∧ s195Ω s b cv G hk e ∧
          Gd (s195Conf s hk e) ∧ B e)
        = pr (1 / 2) (fun e => s195A s b cv G hk c e ∧ B e) :=
          pr_congr fun e => ⟨fun ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩,
            fun ⟨⟨h1, h2⟩, h4⟩ => ⟨h1, h2, h1 ▸ hG, h4⟩⟩
      _ ≤ ε * pr (1 / 2) (s195A s b cv G hk c) := hc c hG
      _ = _ := rfl
  · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
      (fun e => ⟨fun ⟨h1, _, h3, _⟩ => hG (h1 ▸ h3), False.elim⟩), pr_false]
    exact mul_nonneg hε (pr_nonneg (by norm_num) (by norm_num) _)

/-! ## Good configurations -/

open Classical in
/-- **Good configurations**: every set `C_j` has at least `m₀` points. -/
def s195Good (s : ℕ) (b : Fin 4 → Fin 6 → Bool) (cv : ℕ → Fin h → Bool) (m₀ : ℕ)
    (c : Fin k → s195P h) : Prop :=
  ∀ j ∈ Icc 1 s, m₀ ≤ ((s199cW0 (s + 6)).filter fun v => s195In b cv j (c v)).card

open Classical in
/-- **Configurations that are not good are rare**:
`pr(Ω ∧ ¬good) ≤ s 2^{m₀} e^{-n₀/(88 · 2^h)} pr(Ω)`. -/
theorem s195_pr_not_good (hk : h + 6 ≤ k) (hs : s + 6 ≤ k) (hy : s195Hyp h s b cv) (m₀ : ℕ) :
    pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ ¬ s195Good s b cv m₀ (s195Conf s hk e)) ≤
      s * 2 ^ m₀ * exp (-((k - (s + 6) : ℕ) : ℝ) / (88 * 2 ^ h)) *
        pr (1 / 2) (s195Ω s b cv G hk) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set n : ℝ := ((k - (s + 6) : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hΩ : 0 ≤ pr (1 / 2) (s195Ω s b cv G hk) := pr_nonneg hp hp1 _
  have hτ0 := s195_τ_pos hy
  have hτ1 := s195_τ_le (s := s) (b := b) (cv := cv)
  -- one set `C_j`
  have hone : ∀ j ∈ Icc 1 s, pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧
      ((s199cW0 (s + 6)).filter fun v => s195In b cv j (s195Pat hk e v)).card < m₀) ≤
      2 ^ m₀ * exp (-n / (88 * 2 ^ h)) * pr (1 / 2) (s195Ω s b cv G hk) := by
    intro j _
    refine (s195_tail hk hs hy _ m₀).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)) hΩ)
    have hq := s195_q_ge hy (s := s) j
    have h2 : (1 / 2 : ℝ) ^ (h + 7) = 1 / (128 * 2 ^ h) := by
      rw [pow_add, one_div_pow, one_div_pow]; field_simp; norm_num
    rw [h2] at hq
    have hpos : (0 : ℝ) < 2 ^ h := by positivity
    -- `n q / (2τ) ≥ n / (88 · 2^h)`
    have key : n / (88 * 2 ^ h) ≤ n * s195q s b cv (s195In b cv j) / (2 * s195τ s b cv) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 2 * s195τ s b cv ≤ 88 * 2 ^ h * (1 / (128 * 2 ^ h)) := by
        field_simp; nlinarith
      have h4 : 88 * 2 ^ h * (1 / (128 * 2 ^ h)) ≤ 88 * 2 ^ h * s195q s b cv (s195In b cv j) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      nlinarith
    rw [neg_div, neg_mul, neg_div]
    exact neg_le_neg key
  calc pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧ ¬ s195Good s b cv m₀ (s195Conf s hk e))
      ≤ pr (1 / 2) (fun e => ∃ j ∈ Icc 1 s, s195Ω s b cv G hk e ∧
          ((s199cW0 (s + 6)).filter fun v => s195In b cv j (s195Pat hk e v)).card < m₀) := by
        refine pr_mono hp hp1 fun e ⟨hΩe, hng⟩ => ?_
        unfold s195Good at hng
        push Not at hng
        obtain ⟨j, hj, hlt⟩ := hng
        refine ⟨j, hj, hΩe, lt_of_le_of_lt (le_of_eq ?_) hlt⟩
        congr 1
        refine filter_congr fun v hv => ?_
        rw [s195Conf_pat hk e (mem_filter.1 hv).2]
    _ ≤ ∑ j ∈ Icc 1 s, pr (1 / 2) (fun e => s195Ω s b cv G hk e ∧
          ((s199cW0 (s + 6)).filter fun v => s195In b cv j (s195Pat hk e v)).card < m₀) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _j ∈ Icc 1 s, 2 ^ m₀ * exp (-n / (88 * 2 ^ h)) * pr (1 / 2) (s195Ω s b cv G hk) :=
        sum_le_sum hone
    _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

end Modal
