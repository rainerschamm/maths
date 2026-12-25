import Maths.Statements.S199cTail

/-!
# S199(c), configurations and good configurations (monograph Theorem 10.41(c))

With the notation of `Maths/Statements/S199cOmega.lean`. The *configuration* of a frame
(`s199cConf`) is the family of the patterns of the points of `W₀` (the other points get the
pattern `0`). `Ω_c` (`s199cA c`) is the event "configuration `c` and `Ω`".

* `s199cA_dep`: `Ω_c` depends only on the coordinates `K(c)` (`s199cK c`): the row of `u_1`, the
  arrows from the special points to `u_1`, the patterns of the points of `W₀`, and the arrows
  from a special point `u` to the points of `W₀` whose pattern lies in `C_{u+1}` (the book's
  fixed arrows). The other arrows are the book's *free* arrows.
* `s199c_pr_A_and`: an event that depends on coordinates outside `K(c)` is independent of `Ω_c`.
* `s199c_cond_bound`: if `pr(Ω_c ∧ B) ≤ ε pr(Ω_c)` for every configuration `c` with a property
  `G`, then `pr(Ω ∧ G(conf) ∧ B) ≤ ε pr(Ω)` (the book's averaging over `c`).
* `s199cGood m₀ κ₀ c`: every pattern occurs at least `m₀` times in `W₀`, and at least `κ₀` points
  of `W₀` have a pattern with `a 0 = 0`, `a 1 = 1`.
* `s199c_pr_not_good`: `pr(Ω ∧ ¬ good) ≤ (2^h 2^{m₀} e^{-(k-s) 4^{-h}/4} +
  2^{κ₀} e^{-(k-s)/32}) pr(Ω)`, by `s199c_tail` for each single pattern
  (`q ≥ 2^{-2h-1}`, from `γ ≤ h + 1`) and for the patterns with `a 0 = 0`, `a 1 = 1`
  (`q ≥ 1/16`, from `γ ≤ 2`). The book's "good" asks for `|C_j|`, `|C_j ∖ C_{j+1}| ≥ 8 log k`
  and `|C_2| ≥ n₀/16`; here every single pattern is required, which gives the same sets.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random Real

variable {k s h : ℕ} {cvB : ℕ → Fin h → Bool}

/-- The configuration: the patterns of the points of `W₀`. -/
def s199cConf (s : ℕ) (hk : h ≤ k) (e : Fin k × Fin k → Bool) : Fin k → Fin h → Bool :=
  fun v => if s ≤ v.val then s199cPat hk e v else fun _ => false

/-- `Ω_c`: the configuration `c` and `Ω`. -/
def s199cA (s : ℕ) (cvB : ℕ → Fin h → Bool) (hk : h ≤ k) (c : Fin k → Fin h → Bool)
    (e : Fin k × Fin k → Bool) : Prop :=
  s199cConf s hk e = c ∧ s199cΩ s cvB hk e

/-- The fixed coordinates of `Ω_c`. -/
def s199cK (s : ℕ) (cvB : ℕ → Fin h → Bool) (c : Fin k → Fin h → Bool) : Set (Fin k × Fin k) :=
  {q | q.1.val = 0} ∪ {q | 1 ≤ q.1.val ∧ q.1.val < s ∧ q.2.val = 0} ∪
    {q | s ≤ q.1.val ∧ q.2.val < h} ∪
    {q | 1 ≤ q.1.val ∧ q.1.val < s ∧ s ≤ q.2.val ∧ s199cIn h cvB q.1.val (c q.2)}

lemma s199cConf_pat (hk : h ≤ k) (e : Fin k × Fin k → Bool) {v : Fin k} (hv : s ≤ v.val) :
    s199cConf s hk e v = s199cPat hk e v := by
  simp [s199cConf, hv]

lemma s199cA_dep (hk : h ≤ k) (c : Fin k → Fin h → Bool) :
    Random.DependsOn (s199cA s cvB hk c) (s199cK s cvB c) := by
  intro e e' he
  have hconf : s199cConf s hk e = s199cConf s hk e' := by
    funext v t
    unfold s199cConf
    split_ifs with hv
    · exact he _ (Or.inl (Or.inr ⟨hv, by simp⟩))
    · rfl
  unfold s199cA
  rw [hconf]
  refine and_congr_right fun hc => ?_
  unfold s199cΩ s199cF0
  refine and_congr (and_congr ?_ ?_) ?_
  · refine forall₂_congr fun q hq => ?_
    rw [he q (Or.inl (Or.inl (Or.inl (mem_filter.1 (mem_product.1 hq).1).2)))]
  · refine forall₂_congr fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have h1 := (mem_filter.1 hq1).2
    have h2 := (mem_filter.1 hq2).2
    rw [he q (Or.inl (Or.inl (Or.inr ⟨h1.1, h1.2, h2⟩)))]
  · refine forall₂_congr fun v hv => ?_
    have hv' : s ≤ v.val := (mem_filter.1 hv).2
    have hp : s199cPat hk e v = c v := by rw [← hc, ← hconf, s199cConf_pat hk e hv']
    have hp' : s199cPat hk e' v = c v := by rw [← hc, s199cConf_pat hk e' hv']
    unfold s199cCond
    rw [hp, hp']
    refine forall₂_congr fun u hu => imp_congr_right fun hin => ?_
    have hu' := (mem_filter.1 hu).2
    rw [he _ (Or.inr ⟨hu'.1, hu'.2, hv', hin⟩)]

/-- **Independence of `Ω_c`** and an event on the free coordinates. -/
lemma s199c_pr_A_and (hk : h ≤ k) (c : Fin k → Fin h → Bool) {B : (Fin k × Fin k → Bool) → Prop}
    {K' : Set (Fin k × Fin k)} (hB : Random.DependsOn B K') (hd : Disjoint (s199cK s cvB c) K') :
    pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ B e) =
      pr (1 / 2) (s199cA s cvB hk c) * pr (1 / 2) B :=
  pr_and (s199cA_dep hk c) hB hd

/-- **Averaging over the configurations.** -/
theorem s199c_cond_bound (hk : h ≤ k) (G : (Fin k → Fin h → Bool) → Prop)
    (B : (Fin k × Fin k → Bool) → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ c, G c → pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ B e) ≤
      ε * pr (1 / 2) (s199cA s cvB hk c)) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ G (s199cConf s hk e) ∧ B e) ≤
      ε * pr (1 / 2) (s199cΩ s cvB hk) := by
  classical
  rw [s199_pr_partition (s199cConf s hk), s199_pr_partition (s199cConf s hk) (s199cΩ s cvB hk),
    mul_sum]
  refine sum_le_sum fun c _ => ?_
  by_cases hG : G c
  · calc pr (1 / 2) (fun e => s199cConf s hk e = c ∧ s199cΩ s cvB hk e ∧
          G (s199cConf s hk e) ∧ B e)
        = pr (1 / 2) (fun e => s199cA s cvB hk c e ∧ B e) :=
          pr_congr fun e => ⟨fun ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩,
            fun ⟨⟨h1, h2⟩, h4⟩ => ⟨h1, h2, h1 ▸ hG, h4⟩⟩
      _ ≤ ε * pr (1 / 2) (s199cA s cvB hk c) := hc c hG
      _ = _ := rfl
  · rw [pr_congr (B := fun _ : Fin k × Fin k → Bool => False)
      (fun e => ⟨fun ⟨h1, _, h3, _⟩ => hG (h1 ▸ h3), False.elim⟩), pr_false]
    exact mul_nonneg hε (pr_nonneg (by norm_num) (by norm_num) _)

/-! ## Good configurations -/

open Classical in
lemma s199c_q_filter (P : (Fin h → Bool) → Prop) :
    s199cq s h cvB P = (1 / 2 : ℝ) ^ h * ∑ b ∈ univ.filter P, (1 / 2 : ℝ) ^ s199cγ s h cvB b := by
  unfold s199cq
  rw [sum_filter]

open Classical in
lemma s199c_q_single (a : Fin h → Bool) :
    s199cq s h cvB (· = a) = (1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ s199cγ s h cvB a := by
  unfold s199cq
  congr 1
  rw [Fintype.sum_eq_single a (fun b hb => by simp [hb])]
  simp

open Classical in
/-- **Good configurations**: every pattern occurs at least `m₀` times in `W₀`, and at least `κ₀`
points of `W₀` have a pattern with `a 0 = 0` and `a 1 = 1`. -/
def s199cGood (s : ℕ) (hh : 2 ≤ h) (m₀ κ₀ : ℕ) (c : Fin k → Fin h → Bool) : Prop :=
  (∀ a : Fin h → Bool, m₀ ≤ ((s199cW0 s).filter fun v => c v = a).card) ∧
    κ₀ ≤ ((s199cW0 s).filter fun v => c v ⟨0, by omega⟩ = false ∧ c v ⟨1, by omega⟩ = true).card

open Classical in
/-- **Configurations that are not good are rare**:
`pr(Ω ∧ ¬good) ≤ (2^h 2^{m₀} e^{-(k-s)/(4·4^h)} + 2^{κ₀} e^{-(k-s)/32}) pr(Ω)`. -/
theorem s199c_pr_not_good (hk : h ≤ k) (hs : s ≤ k) (hhs : h < s) (hh : 2 ≤ h)
    (hinj : ∀ i ∈ Ico (h + 1) s, ∀ i' ∈ Ico (h + 1) s, cvB i = cvB i' → i = i') (m₀ κ₀ : ℕ) :
    pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧ ¬ s199cGood s hh m₀ κ₀ (s199cConf s hk e)) ≤
      (2 ^ h * 2 ^ m₀ * exp (-((k - s : ℕ) : ℝ) / (4 * 4 ^ h)) +
        2 ^ κ₀ * exp (-((k - s : ℕ) : ℝ) / 32)) * pr (1 / 2) (s199cΩ s cvB hk) := by
  have hs1 : 1 ≤ s := by omega
  set n : ℝ := ((k - s : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hΩ : 0 ≤ pr (1 / 2) (s199cΩ s cvB hk) := pr_nonneg (by norm_num) (by norm_num) _
  let P : (Fin h → Bool) → Prop := fun a => a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = true
  -- the counts in `W₀` through the configuration are the counts through the patterns
  have hcnt : ∀ e (Q : (Fin h → Bool) → Prop),
      ((s199cW0 s).filter fun v => Q (s199cConf s hk e v)) =
        (s199cW0 s).filter fun v => Q (s199cPat hk e v) := by
    intro e Q
    refine filter_congr fun v hv => ?_
    rw [s199cConf_pat hk e (mem_filter.1 hv).2]
  -- `q` for a single pattern
  have hq1 : ∀ a : Fin h → Bool, (1 / 2 : ℝ) / 4 ^ h ≤ s199cq s h cvB (· = a) := by
    intro a
    rw [s199c_q_single]
    have hγ : (1 / 2 : ℝ) ^ (h + 1) ≤ (1 / 2 : ℝ) ^ s199cγ s h cvB a :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (s199c_γ_le hhs hinj a)
    have heq : (1 / 2 : ℝ) ^ h * (1 / 2) ^ (h + 1) = (1 / 2) * (1 / 4 ^ h) := by
      rw [pow_succ, one_div_pow, show (4 : ℝ) ^ h = 2 ^ h * 2 ^ h by
        rw [← mul_pow]; norm_num]
      field_simp
    calc (1 / 2 : ℝ) / 4 ^ h = (1 / 2) * (1 / 4 ^ h) := by ring
      _ = (1 / 2 : ℝ) ^ h * (1 / 2) ^ (h + 1) := heq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hγ (by positivity)
  -- `q` for `P`
  have hqP : (1 / 16 : ℝ) ≤ s199cq s h cvB P := by
    rw [s199c_q_filter]
    have hcard : (((univ : Finset (Fin h → Bool)).filter P).card : ℝ) = 2 ^ h / 4 := by
      convert s199c_card_P hh
    have hsum : (((univ : Finset (Fin h → Bool)).filter P).card : ℝ) * (1 / 4) ≤
        ∑ b ∈ univ.filter P, (1 / 2 : ℝ) ^ s199cγ s h cvB b := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun b hb => ?_
      have hb' := (mem_filter.1 hb).2
      have := s199c_γ_le_two hhs hh hinj hb'.1 hb'.2
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    rw [hcard] at hsum
    have h2 : (1 / 2 : ℝ) ^ h * (2 ^ h / 4 * (1 / 4)) = 1 / 16 := by
      rw [one_div_pow]; field_simp; norm_num
    exact le_trans h2.symm.le
      (by convert mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (1 / 2) ^ h))
  -- the union bound
  have hsplit : ∀ e, s199cΩ s cvB hk e ∧ ¬ s199cGood s hh m₀ κ₀ (s199cConf s hk e) →
      (∃ a ∈ (univ : Finset (Fin h → Bool)), s199cΩ s cvB hk e ∧
        ((s199cW0 s).filter fun v => s199cPat hk e v = a).card < m₀) ∨
      (s199cΩ s cvB hk e ∧ ((s199cW0 s).filter fun v => P (s199cPat hk e v)).card < κ₀) := by
    rintro e ⟨hΩe, hng⟩
    unfold s199cGood at hng
    rw [not_and_or] at hng
    rcases hng with hng | hng
    · push Not at hng
      obtain ⟨a, ha⟩ := hng
      refine Or.inl ⟨a, mem_univ a, hΩe, ?_⟩
      convert ha using 2
      ext v
      simp only [mem_filter]
      exact and_congr_right fun hv => by rw [s199cConf_pat hk e (mem_filter.1 hv).2]
    · push Not at hng
      refine Or.inr ⟨hΩe, ?_⟩
      convert hng using 2
      ext v
      simp only [mem_filter, P]
      exact and_congr_right fun hv => by rw [s199cConf_pat hk e (mem_filter.1 hv).2]
  refine (pr_mono (by norm_num) (by norm_num) hsplit).trans ((pr_or_le (by norm_num)
    (by norm_num) _ _).trans ?_)
  have hA := pr_exists_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (univ : Finset (Fin h → Bool)) (fun a e => s199cΩ s cvB hk e ∧
      ((s199cW0 s).filter fun v => s199cPat hk e v = a).card < m₀)
  have hA' : ∀ a : Fin h → Bool, pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
      ((s199cW0 s).filter fun v => s199cPat hk e v = a).card < m₀) ≤
      2 ^ m₀ * exp (-n / (4 * 4 ^ h)) * pr (1 / 2) (s199cΩ s cvB hk) := by
    intro a
    have ht := s199c_tail (cvB := cvB) hk hs hs1 (· = a) m₀
    refine le_trans (by convert ht) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)) hΩ)
    have h1 : n * (1 / 2 / 4 ^ h) ≤ n * s199cq s h cvB (· = a) :=
      mul_le_mul_of_nonneg_left (hq1 a) hn
    have e1 : -n / (4 * 4 ^ h) = -(n * (1 / 2 / 4 ^ h)) / 2 := by field_simp; ring
    change -n * s199cq s h cvB (· = a) / 2 ≤ -n / (4 * 4 ^ h)
    rw [e1]
    linarith
  have hB : pr (1 / 2) (fun e => s199cΩ s cvB hk e ∧
      ((s199cW0 s).filter fun v => P (s199cPat hk e v)).card < κ₀) ≤
      2 ^ κ₀ * exp (-n / 32) * pr (1 / 2) (s199cΩ s cvB hk) := by
    have ht := s199c_tail (cvB := cvB) hk hs hs1 P κ₀
    refine le_trans (by convert ht) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)) hΩ)
    nlinarith
  have hsumA : ∑ a : Fin h → Bool, 2 ^ m₀ * exp (-n / (4 * 4 ^ h)) *
      pr (1 / 2) (s199cΩ s cvB hk) =
      2 ^ h * 2 ^ m₀ * exp (-n / (4 * 4 ^ h)) * pr (1 / 2) (s199cΩ s cvB hk) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  calc _ ≤ ∑ a : Fin h → Bool, 2 ^ m₀ * exp (-n / (4 * 4 ^ h)) * pr (1 / 2) (s199cΩ s cvB hk) +
        2 ^ κ₀ * exp (-n / 32) * pr (1 / 2) (s199cΩ s cvB hk) :=
        add_le_add (hA.trans (sum_le_sum fun a _ => hA' a)) hB
    _ = _ := by rw [hsumA]; ring

end Modal
