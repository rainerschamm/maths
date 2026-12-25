import Maths.Statements.S189
import Maths.Statements.S099

/-!
# S189, part (c) (monograph Theorem 10.32(c), `thm:gadget-two-log-k`): the construction fails
below `log₂ k` gadget points

Notation of `Maths/Statements/S189Frame.lean`: a member of `𝒲(𝓕, n)` is `e : W × (V ⊕ W) → Bool`
and its frame is `s189G RF e`. The *pattern* of `w ∈ W` is `a_w = (e (w, v))_{v ∈ V}`
(`s189Pat`), the *cell* of `a ∈ {0,1}^V` is `C_a = {w : a_w = a}` (`s189Cell`).

**Theorem 189(c).** Let `m ≥ 1`, `n ≥ 4` with `2^m · 16 log n ≤ n`, and `𝓕` any frame with `m`
non-central points. Then all but at most `2^{nk} · 2/n` frames of `𝒲(𝓕, n)` have a proper
congruence whose quotient has no sink, and so are not axiom frames, for any `p`.

**Formal statements.**
* `s189c_cong`: if every cell has at least `L ≥ 2` points and every point of `W` has an arrow into
  every cell (`s189Good L e`), the division into `{x}`, the `{v}` and the cells (`s189Div' e`)
  is a proper congruence (`s197Proper`) whose quotient has no sink (every block other than that of
  `x` is missed by some block other than that of `x`).
* `s189c_not_axiom`: then the frame is not an axiom frame (`s168Axiom`) for any `0 < p < 1`
  (Theorem 99 for the quotient, `S099`).
* `s189c_count`: with `L = 4 ⌈log₂ n⌉`, at most `2^{nk} · 2/n` maps `e` are not `s189Good L`.
* `S189c`: the theorem: for any `RF` (any arrows among `V`), `V ≠ ∅`, `n ≥ 4`,
  `2^m · 16 log₂ n ≤ n`, the number of `e` for which `s189G RF e` has no proper congruence with a
  sink-free quotient is at most `2^{nk} · 2/n`; `S189c_axiom`: so is the number of `e` for which
  it is an axiom frame, for every `0 < p < 1`.

**Proof, and how it differs from the book's.** The congruence and its quotient are the book's.
The book bounds `P(|C_a| < μ/2) ≤ e^{-μ/8}` (Chernoff) and then, given the cells, the probability
that a point misses a cell with at least `8 log n` points. Here: `P(|C_a| < L) ≤ 2^L E[2^{-|C_a|}]
= 2^L (1 - 2^{-m-1})^n ≤ 2^L e^{-n/2^{m+1}}` (an exponential moment, computed row by row), and
`P(|C_a| ≥ L, w misses C_a) ≤ 2^{-L}` by splitting `e` into its arrows to `V` and to `W`; with
`L = 4 ⌈log₂ n⌉` the two sums are at most `16/n³` and `1/n²`.

**Not formalised.** The last sentence of (c), that the condition holds for
`m ≤ log k - log log k - 5`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225 Modal.Random

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pattern of `w`: its arrows to the gadget. -/
def s189Pat (e : W × (V ⊕ W) → Bool) (w : W) : V → Bool := fun v => e (w, .inl v)

/-- The cell of the pattern `a`. -/
def s189Cell (e : W × (V ⊕ W) → Bool) (a : V → Bool) : Finset W :=
  univ.filter fun w => s189Pat e w = a

/-- Every cell has at least `L` points, and every point of `W` sees every cell. -/
def s189Good (L : ℕ) (e : W × (V ⊕ W) → Bool) : Prop :=
  (∀ a, L ≤ (s189Cell e a).card) ∧ ∀ w a, ∃ w' ∈ s189Cell e a, e (w, .inr w') = true

/-- The blocks: `{x}`, the `{v}`, and the cells. -/
def s189CellMap (e : W × (V ⊕ W) → Bool) : Option (V ⊕ W) → Option (V ⊕ (V → Bool))
  | none => none
  | some (.inl v) => some (.inl v)
  | some (.inr w) => some (.inr (s189Pat e w))

/-- The division into `{x}`, the `{v}` and the cells. -/
def s189Div' (e : W × (V ⊕ W) → Bool) : Setoid (Option (V ⊕ W)) := s197Div (s189CellMap e)

lemma s189CellMap_inl {e : W × (V ⊕ W) → Bool} {c : Option (V ⊕ W)} {v : V}
    (h : s189CellMap e c = s189CellMap e (some (.inl v))) : c = some (.inl v) := by
  rcases c with _ | u | w <;> simp_all [s189CellMap]

lemma s189CellMap_inr {e : W × (V ⊕ W) → Bool} {c : Option (V ⊕ W)} {w : W}
    (h : s189CellMap e c = s189CellMap e (some (.inr w))) :
    ∃ w', c = some (.inr w') ∧ s189Pat e w' = s189Pat e w := by
  rcases c with _ | u | w' <;> simp_all [s189CellMap]

section det

variable {RF : Option V → Option V → Prop} {e : W × (V ⊕ W) → Bool}

/-- **The division into cells is a proper congruence with a sink-free quotient.** -/
theorem s189c_cong [Nonempty V] {L : ℕ} (hL : 2 ≤ L) (hg : s189Good L e) :
    IsCongruence (s189G RF e) (s189Div' e) ∧ s197Proper (s189Div' e) ∧
      ∀ B : Quotient (s189Div' e), B ≠ Quotient.mk _ none →
        ∃ C, C ≠ Quotient.mk _ none ∧ ¬ quotRel (s189G RF e) (s189Div' e) C B := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hcell : ∀ a, ∃ w, s189Pat e w = a := fun a => by
    obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (hg.1 a))
    exact ⟨w, (mem_filter.1 hw).2⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro u u' v huu' huv
    change s189CellMap e u = s189CellMap e u' at huu'
    show ∃ v', _ ∧ s189CellMap e v = s189CellMap e v'
    rcases u with _ | a | w <;> rcases u' with _ | b | w' <;>
      simp only [s189CellMap, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq]
        at huu'
    · exact ⟨v, huv, rfl⟩
    · subst huu'; exact ⟨v, huv, rfl⟩
    · rcases v with _ | x | t
      · exact ⟨none, trivial, rfl⟩
      · refine ⟨some (.inl x), ?_, rfl⟩
        have h1 : e (w, .inl x) = true := huv
        have h2 : s189Pat e w x = s189Pat e w' x := by rw [huu']
        exact (h2.symm.trans h1 :)
      · obtain ⟨t', ht', h⟩ := hg.2 w' (s189Pat e t)
        refine ⟨some (.inr t'), h, ?_⟩
        simp only [s189CellMap, (mem_filter.1 ht').2]
  · intro h
    have := h none (some (.inl v0))
    change s189CellMap e none = s189CellMap e (some (.inl v0)) at this
    simp [s189CellMap] at this
  · intro h
    obtain ⟨w1, hw1, w2, hw2, hne⟩ := one_lt_card.1 (lt_of_lt_of_le (by omega)
      (hg.1 (fun _ => false)))
    apply hne
    have := h (some (.inr w1)) (some (.inr w2)) (by
      show s189CellMap e _ = s189CellMap e _
      simp only [s189CellMap, (mem_filter.1 hw1).2, (mem_filter.1 hw2).2])
    simpa using this
  · intro B hB
    induction B using Quotient.inductionOn with
    | h u =>
      rcases u with _ | v | w
      · exact absurd rfl hB
      · obtain ⟨w, hw⟩ := hcell (fun _ => false)
        refine ⟨Quotient.mk _ (some (.inr w)), fun h => ?_, ?_⟩
        · have h' : s189CellMap e _ = s189CellMap e _ := Quotient.exact h
          simp [s189CellMap] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s189CellMap e _ = s189CellMap e _ := Quotient.exact hc
          have hb' : s189CellMap e _ = s189CellMap e _ := Quotient.exact hb
          rw [s189CellMap_inl hb'] at hcb
          obtain ⟨w', rfl, hpat⟩ := s189CellMap_inr hc'
          have : s189Pat e w' v = false := by rw [hpat, hw]
          have hcb' : e (w', .inl v) = true := hcb
          have : e (w', .inl v) = false := this
          rw [hcb'] at this
          exact absurd this (by decide)
      · refine ⟨Quotient.mk _ (some (.inl v0)), fun h => ?_, ?_⟩
        · have h' : s189CellMap e _ = s189CellMap e _ := Quotient.exact h
          simp [s189CellMap] at h'
        · rintro ⟨c, b, hc, hb, hcb⟩
          have hc' : s189CellMap e _ = s189CellMap e _ := Quotient.exact hc
          have hb' : s189CellMap e _ = s189CellMap e _ := Quotient.exact hb
          rw [s189CellMap_inl hc'] at hcb
          obtain ⟨w', rfl, -⟩ := s189CellMap_inr hb'
          exact hcb

/-- **Not an axiom frame**: a proper congruence whose quotient has no sink. -/
theorem s189c_not_axiom_of {Wf : Type*} [Finite Wf] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {G : Wf → Wf → Prop} {x : Wf} (hx : IsCentral G x) {θ : Setoid Wf}
    (hθ : IsCongruence G θ) (hpr : s197Proper θ)
    (hns : ∀ B : Quotient θ, B ≠ Quotient.mk _ x → ∃ C, C ≠ Quotient.mk _ x ∧ ¬ quotRel G θ C B) :
    ¬ s168Axiom p G := by
  classical
  intro hax
  have := Fintype.ofFinite (Quotient θ)
  have hc := s197_card_of_proper hpr
  have hne : ∃ B : Quotient θ, B ≠ Quotient.mk _ x := by
    by_contra h
    push Not at h
    have : Nat.card (Quotient θ) ≤ 1 := Finite.card_le_one_iff_subsingleton.2
      ⟨fun a b => (h a).trans (h b).symm⟩
    omega
  have hA : Absent p (quotRel G θ) := S099 hp0 hp1 (hx.quotient) hne (fun s ⟨hsx, hs⟩ => by
    obtain ⟨C, hC, hn⟩ := hns s hsx
    exact hn (hs C hC))
  exact hax.not_absent hp0.le hp1.le hc.2 hθ.mapsOnto hA

theorem s189c_not_axiom [Nonempty V] {L : ℕ} (hL : 2 ≤ L) (hg : s189Good L e) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : ¬ s168Axiom p (s189G RF e) := by
  obtain ⟨h1, h2, h3⟩ := s189c_cong (RF := RF) hL hg
  exact s189c_not_axiom_of hp0 hp1 s189G_central h1 h2 h3

end det

/-! ## The count -/

section count

/-- The arrows to `V` and to `W`. -/
def s189Split : (W × (V ⊕ W) → Bool) ≃ (W × V → Bool) × (W × W → Bool) where
  toFun e := (fun p => e (p.1, .inl p.2), fun p => e (p.1, .inr p.2))
  invFun xy := fun p => match p.2 with
    | .inl v => xy.1 (p.1, v)
    | .inr w => xy.2 (p.1, w)
  left_inv e := by funext ⟨w, c⟩; rcases c <;> rfl
  right_inv xy := by rcases xy with ⟨x, y⟩; rfl

/-- **A point misses a large cell**: at most `2^{nk} 2^{-L}` maps. -/
theorem s189c_miss (L : ℕ) (w : W) (a : V → Bool) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      L ≤ (s189Cell e a).card ∧ ∀ w' ∈ s189Cell e a, e (w, .inr w') = false).card : ℝ) ≤
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) * (1 / 2) ^ L := by
  classical
  set cellx : (W × V → Bool) → Finset W := fun x =>
    univ.filter fun w' => (fun v => x (w', v)) = a
  have hcard : (univ.filter fun e : W × (V ⊕ W) → Bool =>
      L ≤ (s189Cell e a).card ∧ ∀ w' ∈ s189Cell e a, e (w, .inr w') = false).card =
      (univ.filter fun xy : (W × V → Bool) × (W × W → Bool) =>
        L ≤ (cellx xy.1).card ∧ ∀ w' ∈ cellx xy.1, xy.2 (w, w') = false).card := by
    refine card_equiv s189Split fun e => ?_
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hprod := s189_card_prod_filter (α := W × V → Bool) (β := W × W → Bool)
    (fun x y => L ≤ (cellx x).card ∧ ∀ w' ∈ cellx x, y (w, w') = false)
  beta_reduce at hprod
  rw [hcard, hprod]
  push_cast
  have hinner : ∀ x : W × V → Bool, ((univ.filter fun y : W × W → Bool =>
      L ≤ (cellx x).card ∧ ∀ w' ∈ cellx x, y (w, w') = false).card : ℝ) ≤
      2 ^ (Fintype.card W * Fintype.card W) * (1 / 2) ^ L := by
    intro x
    by_cases hL : L ≤ (cellx x).card
    · have h := s189_card_le_real ((cellx x).image fun w' => (w, w')) (fun _ _ => false)
        (fun _ _ _ _ _ => rfl) (fun y => L ≤ (cellx x).card ∧ ∀ w' ∈ cellx x, y (w, w') = false)
        (by
          intro y hy j hj
          obtain ⟨w', hw', rfl⟩ := mem_image.1 hj
          exact hy.2 w' hw')
      rw [Fintype.card_prod] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    · have : (univ.filter fun y : W × W → Bool =>
          L ≤ (cellx x).card ∧ ∀ w' ∈ cellx x, y (w, w') = false) = ∅ :=
        filter_eq_empty_iff.2 fun y _ h => hL h.1
      rw [this, card_empty, Nat.cast_zero]
      positivity
  refine (sum_le_sum fun x _ => hinner x).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  rw [mul_add, pow_add]
  ring

/-- **A small cell**: at most `2^L 2^{nk} (1 - 2^{-m-1})^n` maps. -/
theorem s189c_small (L : ℕ) (a : V → Bool) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => (s189Cell e a).card < L).card : ℝ) ≤
      2 ^ L * (2 ^ (Fintype.card V + Fintype.card W) *
        (1 - (1 / 2) ^ (Fintype.card V + 1))) ^ Fintype.card W := by
  classical
  set k := Fintype.card V + Fintype.card W
  -- the exponential moment
  set h : (V ⊕ W → Bool) → ℝ := fun r => if (fun v => r (.inl v)) = a then 1 / 2 else 1
  have hmom : ∑ e : W × (V ⊕ W) → Bool, (1 / 2 : ℝ) ^ (s189Cell e a).card =
      (∑ r, h r) ^ Fintype.card W := by
    rw [← s189_sum_prod h]
    refine Fintype.sum_equiv (Equiv.curry W (V ⊕ W) Bool) _ _ fun e => ?_
    show (1 / 2 : ℝ) ^ (univ.filter fun w => s189Pat e w = a).card = _
    rw [← s189_prod_ite]
    rfl
  have hrow : ∑ r, h r ≤ 2 ^ k * (1 - (1 / 2) ^ (Fintype.card V + 1)) := by
    have hA : 2 ^ Fintype.card W ≤ (univ.filter fun r : V ⊕ W → Bool =>
        (fun v => r (.inl v)) = a).card := by
      have := card_le_card_of_injOn (fun t : W → Bool => (Sum.elim a t : V ⊕ W → Bool))
        (s := univ) (t := univ.filter fun r : V ⊕ W → Bool => (fun v => r (.inl v)) = a)
        (fun t _ => by simp) (fun t _ t' _ htt => by
          funext x; exact congrFun htt (.inr x))
      simpa [Fintype.card_fun] using this
    have hsplit : ∑ r, h r = 2 ^ k - (1 / 2) * (univ.filter fun r : V ⊕ W → Bool =>
        (fun v => r (.inl v)) = a).card := by
      have : ∀ r, h r = 1 - (1 / 2) * (if (fun v => r (.inl v)) = a then 1 else 0) := by
        intro r; simp only [h]; split_ifs <;> norm_num
      rw [sum_congr rfl fun r _ => this r, sum_sub_distrib, ← mul_sum, sum_boole]
      simp [Fintype.card_sum, k]
    rw [hsplit]
    have hA' : (2 : ℝ) ^ Fintype.card W ≤ (univ.filter fun r : V ⊕ W → Bool =>
        (fun v => r (.inl v)) = a).card := by exact_mod_cast hA
    have e1 : (2 : ℝ) ^ k * (1 / 2) ^ (Fintype.card V + 1) = (1 / 2) * 2 ^ Fintype.card W := by
      simp only [k, pow_add, one_div_pow]
      field_simp
    rw [mul_sub, mul_one, e1]
    linarith
  have hlow : ((univ.filter fun e : W × (V ⊕ W) → Bool => (s189Cell e a).card < L).card : ℝ) *
      (1 / 2) ^ L ≤ ∑ e : W × (V ⊕ W) → Bool, (1 / 2 : ℝ) ^ (s189Cell e a).card := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun e _ _ => by positivity)
    have := (mem_filter.1 he).2
    simp only [Nat.cast_one, one_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this.le
  rw [hmom] at hlow
  have h2L : (0 : ℝ) < (1 / 2) ^ L := by positivity
  have hfin : ((univ.filter fun e : W × (V ⊕ W) → Bool => (s189Cell e a).card < L).card : ℝ) ≤
      2 ^ L * (∑ r, h r) ^ Fintype.card W := by
    have e2 : (1 / 2 : ℝ) ^ L * 2 ^ L = 1 := by rw [← mul_pow]; norm_num
    set c := ((univ.filter fun e : W × (V ⊕ W) → Bool => (s189Cell e a).card < L).card : ℝ)
    calc c = c * ((1 / 2) ^ L * 2 ^ L) := by rw [e2, mul_one]
      _ = (c * (1 / 2) ^ L) * 2 ^ L := by ring
      _ ≤ (∑ r, h r) ^ Fintype.card W * 2 ^ L :=
          mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = 2 ^ L * (∑ r, h r) ^ Fintype.card W := by ring
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : 0 ≤ ∑ r, h r := sum_nonneg fun r _ => by simp only [h]; split_ifs <;> norm_num
  exact pow_le_pow_left₀ h0 hrow _

/-- The real inequalities of (c). -/
lemma s189c_real {m n : ℕ} (hn : 4 ≤ n) (hcond : (2 : ℝ) ^ m * 16 * Real.logb 2 n ≤ n) :
    (2 : ℝ) ^ m * (2 ^ (4 * Nat.clog 2 n) * (1 - (1 / 2) ^ (m + 1)) ^ n) +
      n * 2 ^ m * (1 / 2) ^ (4 * Nat.clog 2 n) ≤ 2 / n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set L := Nat.clog 2 n
  have hL1 : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
  have hL2 : 2 ^ L ≤ 2 * n := by
    have h : 2 ^ L.pred < n := Nat.pow_pred_clog_lt_self 2 (x := n) (by omega)
    have hLpos : 0 < L := Nat.clog_pos (by norm_num) (by omega)
    have hL' : L = L.pred + 1 := (Nat.succ_pred_eq_of_pos hLpos).symm
    have : 2 ^ L = 2 * 2 ^ L.pred := by
      conv_lhs => rw [hL']
      rw [pow_succ, mul_comm]
    omega
  have hL1r : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hL1
  have hL2r : (2 : ℝ) ^ L ≤ 2 * n := by exact_mod_cast hL2
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have h2m : (2 : ℝ) ^ m ≤ n := by
    have : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith
  -- `exp(-n/2^{m+1}) ≤ n^{-8}`
  have hq : (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ n ≤ 1 / (n : ℝ) ^ 8 := by
    set q := (1 / 2 : ℝ) ^ (m + 1)
    have h1 : (1 - q) ^ n ≤ Real.exp (-(n * q)) := by
      rw [show -((n : ℝ) * q) = n * (-q) by ring, Real.exp_natCast_mul]
      have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) n
    have hnq : 8 * Real.log n ≤ n * q := by
      have hlogb : Real.log n ≤ Real.logb 2 n := by
        rw [Real.logb]
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hl2' : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
        rw [le_div_iff₀ hl2]; nlinarith
      have : (n : ℝ) * q = n / (2 * 2 ^ m) := by
        rw [show q = 1 / (2 * 2 ^ m) by simp only [q]; rw [one_div_pow, pow_succ, mul_comm]]
        ring
      rw [this, le_div_iff₀ (by positivity)]
      calc 8 * Real.log n * (2 * 2 ^ m) = 2 ^ m * 16 * Real.log n := by ring
        _ ≤ 2 ^ m * 16 * Real.logb 2 n := by gcongr
        _ ≤ n := hcond
    have h2 : Real.exp (-(n * q)) ≤ Real.exp (-(8 * Real.log n)) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(8 * Real.log n)) = 1 / (n : ℝ) ^ 8 := by
      rw [Real.exp_neg, show (8 : ℝ) * Real.log n = (8 : ℕ) * Real.log n by norm_num,
        Real.exp_natCast_mul, Real.exp_log hnpos, one_div]
    linarith
  have hT1 : (2 : ℝ) ^ m * (2 ^ (4 * L) * (1 - (1 / 2) ^ (m + 1)) ^ n) ≤ 1 / n := by
    have h4L : (2 : ℝ) ^ (4 * L) ≤ 16 * (n : ℝ) ^ 4 := by
      rw [mul_comm, pow_mul]
      calc ((2 : ℝ) ^ L) ^ 4 ≤ (2 * n) ^ 4 := by gcongr
        _ = 16 * (n : ℝ) ^ 4 := by ring
    have hQ : 0 ≤ (1 - (1 / 2 : ℝ) ^ (m + 1)) ^ n :=
      pow_nonneg (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))) n
    have hn2 : (16 : ℝ) ≤ n ^ 2 := by nlinarith
    calc (2 : ℝ) ^ m * (2 ^ (4 * L) * (1 - (1 / 2) ^ (m + 1)) ^ n)
        ≤ n * (16 * (n : ℝ) ^ 4 * (1 / (n : ℝ) ^ 8)) :=
          mul_le_mul h2m (mul_le_mul h4L hq hQ (by positivity)) (by positivity)
            (by positivity)
      _ = 16 / (n : ℝ) ^ 3 := by field_simp
      _ ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) hnpos]
          have : (n : ℝ) ^ 3 = n * n ^ 2 := by ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hn2 hnpos.le]
  have hT2 : (n : ℝ) * 2 ^ m * (1 / 2) ^ (4 * L) ≤ 1 / n := by
    have h4L : (1 / 2 : ℝ) ^ (4 * L) ≤ 1 / (n : ℝ) ^ 4 := by
      rw [mul_comm, pow_mul, one_div_pow, one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    calc (n : ℝ) * 2 ^ m * (1 / 2) ^ (4 * L) ≤ n * n * (1 / (n : ℝ) ^ 4) := by gcongr
      _ = 1 / (n : ℝ) ^ 2 := by field_simp
      _ ≤ 1 / n := by
          rw [div_le_div_iff₀ (by positivity) hnpos]
          nlinarith
  have : (2 : ℝ) / n = 1 / n + 1 / n := by ring
  linarith

open Classical in
/-- **The count of (c)**: at most `2^{nk} · 2/n` maps `e` are not `s189Good (4 ⌈log₂ n⌉)`. -/
theorem s189c_count (hn : 4 ≤ Fintype.card W)
    (hcond : (2 : ℝ) ^ Fintype.card V * 16 * Real.logb 2 (Fintype.card W) ≤ Fintype.card W) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      ¬ s189Good (4 * Nat.clog 2 (Fintype.card W)) e).card : ℝ) ≤
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) * (2 / Fintype.card W) := by
  classical
  set L := 4 * Nat.clog 2 (Fintype.card W)
  set N := Fintype.card W * (Fintype.card V + Fintype.card W)
  set A := fun a : V → Bool => univ.filter fun e : W × (V ⊕ W) → Bool => (s189Cell e a).card < L
  set B := fun wa : W × (V → Bool) => univ.filter fun e : W × (V ⊕ W) → Bool =>
    L ≤ (s189Cell e wa.2).card ∧ ∀ w' ∈ s189Cell e wa.2, e (wa.1, .inr w') = false
  have hsub : (univ.filter fun e : W × (V ⊕ W) → Bool => ¬ s189Good L e) ⊆
      (univ.biUnion A) ∪ (univ.biUnion B) := by
    intro e he
    have he' := (mem_filter.1 he).2
    unfold s189Good at he'
    push Not at he'
    by_cases h1 : ∃ a, (s189Cell e a).card < L
    · obtain ⟨a, ha⟩ := h1
      exact mem_union_left _ (mem_biUnion.2 ⟨a, mem_univ _, by simp [A, ha]⟩)
    · push Not at h1
      obtain ⟨w, a, hwa⟩ := he' h1
      refine mem_union_right _ (mem_biUnion.2 ⟨(w, a), mem_univ _, ?_⟩)
      simp only [B, mem_filter, mem_univ, true_and]
      exact ⟨h1 a, fun w' hw' => by simpa using hwa w' hw'⟩
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add card_biUnion_le card_biUnion_le))
  have hcardR : ((univ.filter fun e : W × (V ⊕ W) → Bool => ¬ s189Good L e).card : ℝ) ≤
      ∑ a, ((A a).card : ℝ) + ∑ wa, ((B wa).card : ℝ) := by exact_mod_cast hcard
  have hA : ∑ a, ((A a).card : ℝ) ≤ 2 ^ Fintype.card V *
      (2 ^ L * (2 ^ (Fintype.card V + Fintype.card W) *
        (1 - (1 / 2) ^ (Fintype.card V + 1))) ^ Fintype.card W) := by
    refine (sum_le_sum fun a _ => s189c_small L a).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  have hB : ∑ wa, ((B wa).card : ℝ) ≤
      Fintype.card W * 2 ^ Fintype.card V * (2 ^ N * (1 / 2) ^ L) := by
    refine (sum_le_sum fun wa _ => s189c_miss L wa.1 wa.2).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast; ring
  have hR := s189c_real (m := Fintype.card V) hn hcond
  have hpow : ((2 : ℝ) ^ L * (2 ^ (Fintype.card V + Fintype.card W) *
      (1 - (1 / 2) ^ (Fintype.card V + 1))) ^ Fintype.card W) =
      2 ^ N * (2 ^ L * (1 - (1 / 2) ^ (Fintype.card V + 1)) ^ Fintype.card W) := by
    rw [mul_pow, ← pow_mul]; simp only [N]; ring
  rw [hpow] at hA
  have hN0 : (0 : ℝ) ≤ 2 ^ N := by positivity
  calc ((univ.filter fun e : W × (V ⊕ W) → Bool => ¬ s189Good L e).card : ℝ)
      ≤ 2 ^ N * ((2 : ℝ) ^ Fintype.card V * (2 ^ L * (1 - (1 / 2) ^ (Fintype.card V + 1))
          ^ Fintype.card W) + Fintype.card W * 2 ^ Fintype.card V * (1 / 2) ^ L) := by
        nlinarith
    _ ≤ 2 ^ N * (2 / Fintype.card W) := mul_le_mul_of_nonneg_left hR hN0

end count

/-! ## Theorem 189(c) -/

open Classical in
/-- **Theorem 189(c)**: for any frame `RF` with `m ≥ 1` non-central points and `n ≥ 4` with
`2^m · 16 log₂ n ≤ n`, all but at most `2^{nk} · 2/n` frames of `𝒲(𝓕, n)` have a proper
congruence whose quotient has no sink. -/
theorem S189c [Nonempty V] (RF : Option V → Option V → Prop) (hn : 4 ≤ Fintype.card W)
    (hcond : (2 : ℝ) ^ Fintype.card V * 16 * Real.logb 2 (Fintype.card W) ≤ Fintype.card W) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      ¬ ∃ θ : Setoid (Option (V ⊕ W)), IsCongruence (s189G RF e) θ ∧ s197Proper θ ∧
        ∀ B : Quotient θ, B ≠ Quotient.mk _ none →
          ∃ C, C ≠ Quotient.mk _ none ∧ ¬ quotRel (s189G RF e) θ C B).card : ℝ) ≤
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) * (2 / Fintype.card W) := by
  have hL : 2 ≤ 4 * Nat.clog 2 (Fintype.card W) := by
    have : 0 < Nat.clog 2 (Fintype.card W) := Nat.clog_pos (by norm_num) (by omega)
    omega
  refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (s189c_count hn hcond)
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  intro hg
  exact he ⟨_, s189c_cong hL hg⟩

open Classical in
/-- **Theorem 189(c)**, the consequence: for every `0 < p < 1` at most `2^{nk} · 2/n` frames of
`𝒲(𝓕, n)` are axiom frames. -/
theorem S189c_axiom [Nonempty V] (RF : Option V → Option V → Prop) (hn : 4 ≤ Fintype.card W)
    (hcond : (2 : ℝ) ^ Fintype.card V * 16 * Real.logb 2 (Fintype.card W) ≤ Fintype.card W)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => s168Axiom p (s189G RF e)).card : ℝ) ≤
      2 ^ (Fintype.card W * (Fintype.card V + Fintype.card W)) * (2 / Fintype.card W) := by
  have hL : 2 ≤ 4 * Nat.clog 2 (Fintype.card W) := by
    have : 0 < Nat.clog 2 (Fintype.card W) := Nat.clog_pos (by norm_num) (by omega)
    omega
  refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (s189c_count hn hcond)
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  intro hg
  exact s189c_not_axiom hL hg hp0 hp1 he

end Modal
