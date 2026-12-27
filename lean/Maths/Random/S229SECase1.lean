import Maths.Random.S229SECond
import Maths.Random.S229SECount

/-!
# S229SE: case (i) of the book's Lemma 3 (Theorem 14.29), reduced to one fixed set `E`

Case (i) is `D' = D`, `t' ≠ t`; then `E' = E`. This file reduces `s229se_Piece1` of
`S229SEPlan.lean` to a statement about one fixed set `a` (the value of `E`):

* `s229se_Case1Set` (the sub-piece, **not proved here**): for `r ≠ y`, `r' ≠ y'` in `a`,
  `(r', y') ≠ (r, y)`, `P(Q₀(a∖{r,y}) r y ∧ Q₀(a∖{r',y'}) r' y') ≤ c · f(|a|)` with
  `c = 16 · 2^{-|a|}` if `r' = r` or `y' = y`, and `c = 64 · 4^{-|a|}` otherwise
  (`s229se_c1w`). Here `Q₀` is (C3), (C4) on the set `a` (Stage A's `s229sa_Q0`) and
  `f(|a|) = P(Q₀(a∖{r,y}) r y)`.
* `s229se_piece1_of` (**proved**): `s229se_Case1Set → s229se_Piece1`, with `C = 288`.
* `s229se_pr_Ev` (**proved**): `P(ℰ_t) = E[1_{PatC ∧ (W)} f(|E|)]` for an admissible triple.
* `s229se_stageE_of_open` (**proved**): `Case1Set`, `Piece2`, `Piece3Ratio` and `Piece3C` give
  `s229s_StageE` (with the proved pieces `Cond`, `F`, `Count` and the assembly).

## Proof of the reduction

Condition on the arrows into `D` (`s229se_pr_cond`): `ℰ_t ∧ ℰ_{t'}` implies `PatC ∧ (W)`,
`r', y' ∈ E` and `Q₀(E∖{r,y}) r y ∧ Q₀(E∖{r',y'}) r' y'`, whose probability given the pattern is
at most `c(r',y',|E|) f(|E|)` by `Case1Set`. Summed over the pairs `(r', y') ∈ E × E`,
`∑ c ≤ 2|E| · 16 · 2^{-|E|} + |E|² · 64 · 4^{-|E|} ≤ 96 |E| 2^{-|E|} ≤ 288 k 2^{-m₀}` under (W);
and `E[1_{PatC ∧ (W)} f(|E|)] = P(ℰ_t)`.

## The book's route for `Case1Set` (to be formalised)

`r' = r`: the factor of `v = y'` in `Q₀(a∖{r,y})` becomes `P(y ↛ y', r → y', y' misses a) =
2^{-|a|}/4` instead of `(1 + 2^{-|a|})/4`. `r' ≠ r`, `y' = y`: keep the blocks of Stage A for
`v ∉ {r, y, r'}`, enlarged by the arrow `r' → v` (`P = (1 + 3·2^{-m})/8` instead of
`(1+2^{-m})/4`), drop the condition "`r ↛ r'` or `r'` misses `a`", and add `r' ↛ r'`, `r' → y`.
`r' ≠ r`, `y' ≠ y`: moreover `y'` misses `a` (`2^{-m}`). `r' = y` or `y' = r`: probability `0`.

## Not formalised

`s229se_Case1Set` itself.
-/

namespace Modal.S229S

open Finset Real Modal.Random Modal.S228

variable {n : ℕ}

/-- The weight of case (i): `16 · 2^{-m}` if `r' = r` or `y' = y`, else `64 · 4^{-m}`. -/
noncomputable def s229se_c1w (r y r' y' : Fin n) (m : ℕ) : ℝ :=
  if r' = r ∨ y' = y then 16 * (1 / 2 : ℝ) ^ m else 64 * (1 / 4 : ℝ) ^ m

/-- **Case (i) on one set** (the sub-piece left open). -/
def s229se_Case1Set : Prop :=
  ∀ n : ℕ, ∀ (a : Finset (Fin n)) (r y r' y' : Fin n), r ∈ a → y ∈ a → r ≠ y → r' ∈ a →
    y' ∈ a → r' ≠ y' → (r', y') ≠ (r, y) →
      pr (1 / 2) (fun x => s229sa_Q0 (a \ {r, y}) r y x ∧ s229sa_Q0 (a \ {r', y'}) r' y' x) ≤
        s229se_c1w r y r' y' a.card * s229se_f a.card

/-! ## Generic facts -/

lemma s229se_c1w_nonneg (r y r' y' : Fin n) (m : ℕ) : 0 ≤ s229se_c1w r y r' y' m := by
  unfold s229se_c1w; split_ifs <;> positivity

lemma s229se_ex_sum {α : Type*} (s : Finset α) (f : α → (Fin n × Fin n → Bool) → ℝ) :
    ex (1 / 2) (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ex (1 / 2) (f i) := by
  unfold ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma s229se_ex_const_mul (c : ℝ) (f : (Fin n × Fin n → Bool) → ℝ) :
    ex (1 / 2) (fun x => c * f x) = c * ex (1 / 2) f := by
  unfold ex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma s229se_ex_nonneg' {f : (Fin n × Fin n → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ ex (1 / 2) f := by
  unfold ex
  exact Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x) (h x)

/-- The pattern conditions and (W) read only the arrows into `D`. -/
lemma s229se_dep_PatW {k m0 : ℕ} (t : s229se_T n) (P : Finset (Fin n) → Prop) :
    Modal.Random.DependsOn (fun x => s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ P (s229s_ED t.1 x))
      {i | i.2 ∈ t.1} := by
  intro x y h
  have hE : s229s_ED t.1 x = s229s_ED t.1 y := by
    ext v
    rw [s229se_mem_ED, s229se_mem_ED]
    exact and_congr Iff.rfl (forall₂_congr fun d hd => by rw [h (v, d) hd])
  have e : ∀ u, ∀ d ∈ t.1, x (u, d) = y (u, d) := fun u d hd => h (u, d) hd
  show (s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ P (s229s_ED t.1 x)) ↔
    (s229se_PatC t y ∧ s229s_W m0 k t.1 y ∧ P (s229s_ED t.1 y))
  unfold s229s_W
  rw [hE]
  refine and_congr ?_ Iff.rfl
  unfold s229se_PatC
  constructor
  · rintro ⟨a1, a2⟩
    refine ⟨fun u hu v hv => ?_, fun d hd => ?_⟩
    · rw [← e u v hv]; exact a1 u hu v hv
    · rw [← e _ d hd, ← e _ d hd]; exact a2 d hd
  · rintro ⟨a1, a2⟩
    refine ⟨fun u hu v hv => ?_, fun d hd => ?_⟩
    · rw [e u v hv]; exact a1 u hu v hv
    · rw [e _ d hd, e _ d hd]; exact a2 d hd

lemma s229se_E_dep (t : s229se_T n) :
    ∀ x y : Fin n × Fin n → Bool, (∀ i ∈ {i : Fin n × Fin n | i.2 ∈ t.1}, x i = y i) →
      s229s_ED t.1 x = s229s_ED t.1 y := by
  intro x y h
  ext v
  rw [s229se_mem_ED, s229se_mem_ED]
  exact and_congr Iff.rfl (forall₂_congr fun d hd => by rw [h (v, d) hd])

/-- `Q₀(E∖{r,y}) r y` reads only arrows with heads outside `D`. -/
lemma s229se_dep_Q0E {t : s229se_T n} (_ha : s229se_Adm t) {r' y' : Fin n} (hr' : r' ∉ t.1)
    (hy' : y' ∉ t.1) (x : Fin n × Fin n → Bool) :
    Modal.Random.DependsOn (s229sa_Q0 (s229s_ED t.1 x \ {r', y'}) r' y')
      {i : Fin n × Fin n | i.2 ∈ t.1}ᶜ := by
  refine (s229se_dep_Q0 _ _ _).mono ?_
  intro i hi
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
  rcases mem_Sx.1 (show i.2 ∈ Sx (s229s_ED t.1 x \ {r', y'}) r' y' from hi) with h | h | h
  · rw [h]; exact hr'
  · rw [h]; exact hy'
  · exact s229se_ED_inter _ _ (Finset.mem_sdiff.1 h).1

/-- (C1)–(C4) from the pattern conditions and the weakened conditions on `E` itself. -/
lemma s229se_C14_of {t : s229se_T n} (ha : s229se_Adm t) {x : Fin n × Fin n → Bool}
    (hp : s229se_PatC t x) (hq : s229sa_Q0 (s229s_ED t.1 x \ {t.2.1, t.2.2}) t.2.1 t.2.2 x) :
    s229s_C14 t.1 t.2.1 t.2.2 x := by
  have hr := s229se_r_mem ha hp
  have hy := s229se_y_mem ha hp
  have hS := s229se_Sx_eq hr hy
  obtain ⟨⟨hb0, hb1⟩, hQS⟩ := hq
  refine ⟨ha.1, ha.2.1, ha.2.2, hp.1, hp.2, ⟨hb0 _ (by simp), hb1 _ (by simp), fun w hw => ?_⟩,
    fun v hv hvr hvy hrv w hw => ?_⟩
  · by_cases h1 : w = t.2.1
    · rw [h1]; exact hb0 _ (by simp)
    by_cases h2 : w = t.2.2
    · rw [h2]; exact hb0 _ (by simp)
    have hw' : w ∈ s229s_ED t.1 x \ {t.2.1, t.2.2} := by simp [hw, h1, h2]
    exact (hQS w hw').1 _ (by simp)
  · have hv' : v ∈ s229s_ED t.1 x \ {t.2.1, t.2.2} := by simp [hv, hvr, hvy]
    rcases (hQS v hv').2 with h | h
    · rw [h _ (by simp)] at hrv; exact absurd hrv Bool.false_ne_true
    · rw [hS] at h
      exact h (v, w) (Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hw⟩)

/-! ## `P(ℰ_t)` by conditioning -/

open Classical in
/-- **`P(ℰ_t) = E[1_{PatC ∧ (W)} f(|E|)]`** for an admissible triple. -/
theorem s229se_pr_Ev {k m0 : ℕ} {t : s229se_T n} (ha : s229se_Adm t) :
    pr (1 / 2) (s229se_Ev k m0 t) = ex (1 / 2) (fun x =>
      if s229se_PatC t x ∧ s229s_W m0 k t.1 x then s229se_f (s229s_ED t.1 x).card else 0) := by
  have hiff : ∀ x, s229se_Ev k m0 t x ↔ (s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ True) ∧
      s229sa_Q0 (s229s_ED t.1 x \ {t.2.1, t.2.2}) t.2.1 t.2.2 x := by
    intro x
    constructor
    · rintro ⟨hC, hW⟩
      have hp : s229se_PatC t x := ⟨hC.2.2.2.1, hC.2.2.2.2.1⟩
      exact ⟨⟨hp, hW, trivial⟩, s229se_Q0_of hC subset_rfl (s229se_r_mem ha hp)
        (s229se_y_mem ha hp)⟩
    · rintro ⟨⟨hp, hW, -⟩, hq⟩
      exact ⟨s229se_C14_of ha hp hq, hW⟩
  rw [pr_congr hiff, s229se_pr_cond _ (fun x => s229s_ED t.1 x)
    (fun a x => s229sa_Q0 (a \ {t.2.1, t.2.2}) t.2.1 t.2.2 x)
    (s229se_dep_PatW (k := k) (m0 := m0) t (fun _ => True)) (s229se_E_dep t)
    (fun x => s229se_dep_Q0E ha ha.1 ha.2.1 x)]
  unfold ex
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  by_cases h : s229se_PatC t x ∧ s229s_W m0 k t.1 x
  · rw [if_pos (show s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ True from ⟨h.1, h.2, trivial⟩),
      if_pos h, one_mul, s229se_pr_Q0H (s229se_r_mem ha h.1) (s229se_y_mem ha h.1) ha.2.2]
  · rw [if_neg (show ¬ (s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ True) from
      fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h, zero_mul]

/-! ## One pair -/

open Classical in
/-- The weight of one pair `(r', y')` in case (i). -/
noncomputable def s229se_phi (k m0 : ℕ) (t : s229se_T n) (p : Fin n × Fin n)
    (x : Fin n × Fin n → Bool) : ℝ :=
  if s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧ p.1 ∈ s229s_ED t.1 x ∧ p.2 ∈ s229s_ED t.1 x ∧
      p.1 ≠ p.2 ∧ p ≠ t.2 then
    s229se_c1w t.2.1 t.2.2 p.1 p.2 (s229s_ED t.1 x).card * s229se_f (s229s_ED t.1 x).card
  else 0

lemma s229se_phi_nonneg (k m0 : ℕ) (t : s229se_T n) (p : Fin n × Fin n) (x) :
    0 ≤ s229se_phi k m0 t p x := by
  unfold s229se_phi
  split_ifs
  · exact mul_nonneg (s229se_c1w_nonneg _ _ _ _ _) (s229se_f_nonneg _)
  · exact le_refl 0

open Classical in
/-- One pair of case (i). -/
lemma s229se_pp1_le (h1 : s229se_Case1Set) {k m0 : ℕ} {t : s229se_T n} (ha : s229se_Adm t)
    (p : Fin n × Fin n) (hpt : p ≠ t.2) :
    s229se_pp k m0 t (t.1, p) ≤ ex (1 / 2) (s229se_phi k m0 t p) := by
  by_cases ha' : s229se_Adm (t.1, p)
  · have hiff : ∀ x, s229se_Ev k m0 t x ∧ s229se_Ev k m0 (t.1, p) x →
        (s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧
          (p.1 ∈ s229s_ED t.1 x ∧ p.2 ∈ s229s_ED t.1 x)) ∧
        (s229sa_Q0 (s229s_ED t.1 x \ {t.2.1, t.2.2}) t.2.1 t.2.2 x ∧
          s229sa_Q0 (s229s_ED t.1 x \ {p.1, p.2}) p.1 p.2 x) := by
      rintro x ⟨⟨hC, hW⟩, ⟨hC', -⟩⟩
      have hp : s229se_PatC t x := ⟨hC.2.2.2.1, hC.2.2.2.2.1⟩
      have hp' : s229se_PatC (t.1, p) x := ⟨hC'.2.2.2.1, hC'.2.2.2.2.1⟩
      have hr' := s229se_r_mem ha' hp'
      have hy' := s229se_y_mem ha' hp'
      exact ⟨⟨hp, hW, hr', hy'⟩, s229se_Q0_of hC subset_rfl (s229se_r_mem ha hp)
        (s229se_y_mem ha hp), s229se_Q0_of hC' subset_rfl hr' hy'⟩
    have hFdep : ∀ x, Modal.Random.DependsOn (fun x_1 =>
        s229sa_Q0 (s229s_ED t.1 x \ {t.2.1, t.2.2}) t.2.1 t.2.2 x_1 ∧
          s229sa_Q0 (s229s_ED t.1 x \ {p.1, p.2}) p.1 p.2 x_1) {i | i.2 ∈ t.1}ᶜ := fun x =>
      ((s229se_dep_Q0E ha ha.1 ha.2.1 x).and (s229se_dep_Q0E (t := t) ha ha'.1 ha'.2.1 x)).mono
        (fun i hi => by rcases hi with h | h <;> exact h)
    unfold s229se_pp
    refine (pr_mono (by norm_num) (by norm_num) hiff).trans ?_
    rw [s229se_pr_cond _ (fun x => s229s_ED t.1 x)
      (fun a x => s229sa_Q0 (a \ {t.2.1, t.2.2}) t.2.1 t.2.2 x ∧
        s229sa_Q0 (a \ {p.1, p.2}) p.1 p.2 x)
      (s229se_dep_PatW (k := k) (m0 := m0) t (fun a => p.1 ∈ a ∧ p.2 ∈ a)) (s229se_E_dep t)
      hFdep]
    refine s229se_ex_le fun x => ?_
    unfold s229se_phi
    by_cases h : s229se_PatC t x ∧ s229s_W m0 k t.1 x ∧
        (p.1 ∈ s229s_ED t.1 x ∧ p.2 ∈ s229s_ED t.1 x)
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ha'.2.2, hpt⟩, one_mul]
      exact h1 n _ t.2.1 t.2.2 p.1 p.2 (s229se_r_mem ha h.1) (s229se_y_mem ha h.1) ha.2.2
        h.2.2.1 h.2.2.2 ha'.2.2 hpt
    · rw [if_neg h, zero_mul]
      exact s229se_phi_nonneg k m0 t p x
  · rw [s229se_pp_zero fun h => ha' h.2]
    exact s229se_ex_nonneg' (s229se_phi_nonneg k m0 t p)

/-! ## The sum over the pairs -/

/-- `m 2^{-m} ≤ 1`. -/
lemma s229se_m_half (m : ℕ) : (m : ℝ) * (1 / 2) ^ m ≤ 1 := by
  have : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (m : ℝ) * (1 / 2) ^ m ≤ 2 ^ m * (1 / 2) ^ m := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

/-- `∑_{(r',y') ∈ E × E} c ≤ 96 |E| 2^{-|E|}`. -/
lemma s229se_c1w_sum (E : Finset (Fin n)) (r y : Fin n) :
    ∑ p ∈ E ×ˢ E, s229se_c1w r y p.1 p.2 E.card ≤ 96 * E.card * (1 / 2 : ℝ) ^ E.card := by
  classical
  set m := E.card
  have hpt : ∀ p : Fin n × Fin n, s229se_c1w r y p.1 p.2 m ≤
      16 * (1 / 2 : ℝ) ^ m * ((if p.1 = r then 1 else 0) + (if p.2 = y then 1 else 0)) +
        64 * (1 / 4 : ℝ) ^ m := by
    intro p
    unfold s229se_c1w
    have h0 : (0 : ℝ) ≤ 16 * (1 / 2) ^ m := by positivity
    have h0' : (0 : ℝ) ≤ 64 * (1 / 4) ^ m := by positivity
    split_ifs with h h1 h2 h2 <;> first | linarith | (rcases h with h | h <;> contradiction)
  have hs1 : ∑ p ∈ E ×ˢ E, (if p.1 = r then (1 : ℝ) else 0) ≤ m := by
    rw [Finset.sum_product]
    have hm : (0 : ℝ) ≤ m := by positivity
    calc ∑ a ∈ E, ∑ b ∈ E, (if (a, b).1 = r then (1 : ℝ) else 0)
        = ∑ a ∈ E, (if a = r then (1 : ℝ) else 0) * m := by
          refine Finset.sum_congr rfl fun a _ => ?_
          show (∑ b ∈ E, if a = r then (1 : ℝ) else 0) = _
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (∑ a ∈ E, if a = r then (1 : ℝ) else 0) * m := by rw [Finset.sum_mul]
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right (by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num) hm
      _ = m := one_mul _
  have hs2 : ∑ p ∈ E ×ˢ E, (if p.2 = y then (1 : ℝ) else 0) ≤ m := by
    rw [Finset.sum_product]
    have : ∀ a ∈ E, ∑ b ∈ E, (if (a, b).2 = y then (1 : ℝ) else 0) ≤ 1 := fun a _ => by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    calc ∑ a ∈ E, ∑ b ∈ E, (if (a, b).2 = y then (1 : ℝ) else 0) ≤ ∑ a ∈ E, (1 : ℝ) :=
          Finset.sum_le_sum this
      _ = m := by simp [m]
  have hq : (m : ℝ) ^ 2 * (1 / 4) ^ m ≤ m * (1 / 2) ^ m := by
    have h1 := s229se_m_half m
    have e : (m : ℝ) ^ 2 * (1 / 4) ^ m = (m * (1 / 2) ^ m) * (m * (1 / 2) ^ m) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]; ring
    rw [e]
    have : (0 : ℝ) ≤ m * (1 / 2) ^ m := by positivity
    nlinarith
  calc ∑ p ∈ E ×ˢ E, s229se_c1w r y p.1 p.2 m
      ≤ ∑ p ∈ E ×ˢ E, (16 * (1 / 2 : ℝ) ^ m *
          ((if p.1 = r then 1 else 0) + (if p.2 = y then 1 else 0)) + 64 * (1 / 4 : ℝ) ^ m) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = 16 * (1 / 2 : ℝ) ^ m * (∑ p ∈ E ×ˢ E, (if p.1 = r then (1 : ℝ) else 0) +
          ∑ p ∈ E ×ˢ E, (if p.2 = y then (1 : ℝ) else 0)) +
          64 * (m : ℝ) ^ 2 * (1 / 4) ^ m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_product, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 16 * (1 / 2 : ℝ) ^ m * (m + m) + 64 * (m * (1 / 2) ^ m) := by
        have : (0 : ℝ) ≤ 16 * (1 / 2) ^ m := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) this
        nlinarith
    _ = 96 * m * (1 / 2 : ℝ) ^ m := by ring

open Classical in
/-- The pointwise bound of the sum over the pairs. -/
lemma s229se_phi_sum {k m0 : ℕ} (t : s229se_T n) (x : Fin n × Fin n → Bool) :
    ∑ p : Fin n × Fin n, s229se_phi k m0 t p x ≤
      if s229se_PatC t x ∧ s229s_W m0 k t.1 x then
        96 * (s229s_ED t.1 x).card * (1 / 2 : ℝ) ^ (s229s_ED t.1 x).card *
          s229se_f (s229s_ED t.1 x).card else 0 := by
  set E := s229s_ED t.1 x
  by_cases h : s229se_PatC t x ∧ s229s_W m0 k t.1 x
  · rw [if_pos h]
    have hle : ∀ p : Fin n × Fin n, s229se_phi k m0 t p x ≤
        if p ∈ E ×ˢ E then s229se_c1w t.2.1 t.2.2 p.1 p.2 E.card * s229se_f E.card else 0 := by
      intro p
      unfold s229se_phi
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact absurd (Finset.mem_product.2 ⟨h1.2.2.1, h1.2.2.2.1⟩) h2
      · exact mul_nonneg (s229se_c1w_nonneg _ _ _ _ _) (s229se_f_nonneg _)
      · exact le_refl _
    refine (Finset.sum_le_sum fun p _ => hle p).trans ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (s229se_c1w_sum E t.2.1 t.2.2) (s229se_f_nonneg _)
  · rw [if_neg h]
    refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
    unfold s229se_phi
    exact if_neg fun h' => h ⟨h'.1, h'.2.1⟩

/-! ## The reduction -/

open Classical in
/-- **`Case1Set` gives `s229se_Piece1`**, with `C = 288`. -/
theorem s229se_piece1_of (h1 : s229se_Case1Set) : s229se_Piece1 := by
  refine ⟨288, fun n k m0 _hm0 _hk _hn t ht => ?_⟩
  have hDk : t.1 ∈ powersetCard k (univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 ht).2⟩
  -- the sum over the triples is a sum over the pairs `(r', y')`
  have hsum : (∑ t' ∈ s229s_Trip n k, if s229se_Case1 t t' then s229se_pp k m0 t t' else 0) ≤
      ∑ p : Fin n × Fin n, if p ≠ t.2 then s229se_pp k m0 t (t.1, p) else 0 := by
    rw [s229se_trip_sum_eq]
    rw [Finset.sum_eq_single_of_mem t.1 hDk]
    · refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
      unfold s229se_Case1
      by_cases hp : p = t.2
      · rw [if_neg (fun h => h.2 (by rw [hp])), if_neg (not_not.2 hp)]
      · rw [if_pos ⟨rfl, fun h => hp (by rw [← h])⟩, if_pos hp]
    · intro D _ hD
      exact Finset.sum_eq_zero fun p _ => if_neg fun h => hD h.1
  refine hsum.trans ?_
  by_cases ha : s229se_Adm t
  · have hpair : ∀ p : Fin n × Fin n, (if p ≠ t.2 then s229se_pp k m0 t (t.1, p) else 0) ≤
        ex (1 / 2) (s229se_phi k m0 t p) := by
      intro p
      split_ifs with hp
      · exact s229se_pp1_le h1 ha p hp
      · exact s229se_ex_nonneg' (s229se_phi_nonneg k m0 t p)
    refine (Finset.sum_le_sum fun p _ => hpair p).trans ?_
    rw [← s229se_ex_sum, s229se_pr_Ev ha, ← s229se_ex_const_mul]
    refine s229se_ex_le fun x => (s229se_phi_sum t x).trans ?_
    split_ifs with h
    · have hW := h.2
      unfold s229s_W at hW
      set m := (s229s_ED t.1 x).card
      have hf := s229se_f_nonneg m
      have hm : (m : ℝ) ≤ 3 * k := by exact_mod_cast hW.2
      have hp : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ m0 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hW.1
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have : (m : ℝ) * (1 / 2) ^ m ≤ 3 * k * (1 / 2) ^ m0 :=
        mul_le_mul hm hp h0 (by positivity)
      calc 96 * (m : ℝ) * (1 / 2) ^ m * s229se_f m = 96 * ((m : ℝ) * (1 / 2) ^ m) * s229se_f m := by
            ring
        _ ≤ 96 * (3 * k * (1 / 2) ^ m0) * s229se_f m := by gcongr
        _ = 288 * k * (1 / 2) ^ m0 * s229se_f m := by ring
    · simp
  · have hz : ∀ p : Fin n × Fin n, (if p ≠ t.2 then s229se_pp k m0 t (t.1, p) else 0) = 0 := by
      intro p
      split_ifs
      · exact s229se_pp_zero fun h => ha h.1
      · rfl
    rw [Finset.sum_congr rfl fun p _ => hz p, Finset.sum_const_zero]
    have : pr (1 / 2) (s229se_Ev k m0 t) = 0 := by
      unfold pr
      exact Finset.sum_eq_zero fun x _ => if_neg (s229se_not_Ev ha x)
    rw [this, mul_zero]

/-- **Stage E from the four open pieces**: `Case1Set`, case (ii), the likelihood ratio of
case (iii) and the coincidences of case (iii). -/
theorem s229se_stageE_of_open (h1 : s229se_Case1Set) (h2 : s229se_Piece2)
    (hr : s229se_Piece3Ratio) (h4 : s229se_Piece3C) : s229s_StageE :=
  s229se_stageE_of' (s229se_piece1_of h1) h2 s229se_piece3Cond s229se_piece3F hr
    s229se_piece3Count h4

end Modal.S229S
