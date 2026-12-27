import Maths.Random.S229SECoinc

/-!
# S229SE: one pair of case (ii) of the book's Lemma 3 (Theorem 14.29), a crude bound

Case (ii) of the second moment of `Y₀` (`S229SEPlan.lean`): ordered pairs of triples
`t = (D, r, y)`, `t' = (D', r', y')` with `D' ≠ D` and `i = |D ∩ D'| > i₀`. This file proves a
bound for one such pair that is good enough to be summed (`S229SEBigSum.lean`).

## The bound (`s229sb_pp_num`)

For admissible triples with `|D| = |D'| = k ≥ 1` and `i ≥ i₀ + 1`, with `A = D' \ D`,
`T = D ∪ {r, y}`, `b = 2^{-(i₀+1)}`, `φ(v) = 2^{-(k+2)} (1 if v ∈ {r, y}, else b)` and
`g(v) = 1 if v ∈ T, else b`:

`P(ℰ_t ∧ ℰ_{t'}) ≤ 4 · 2^{-(k²+2k)} · (1 - (3/4) 2^{-k})^{n-2k-4} · ∏_{v ∈ A} φ(v) · g(r') g(y')`.

## Proof

As `s229sc_pp_le` of `S229SECoinc.lean` (condition on the arrows into `D ∪ D'`, weaken (C3),
(C4) to `H₁`, `H₂`, drop (W)), but keeping the **full** patterns of both triples: no arrow from
`D ∪ {r, y}` into `D` and none from `D' ∪ {r', y'}` into `D'` (`s229sb_FR`; the reduced pattern
of `S229SECoinc.lean` drops the arrows from `r, y` into `D ∩ D'`, which costs `16^i`, too much
when `i` is close to `k`). Then `E[1_{Pat} 4^{-N}] = 2^{-|FR|} ∏_{v ∈ G}(1 - (3/4) P(v ∈ E ∪ E'))`
(`s229sb_ex_eq`), `P(v ∈ E ∪ E') ≥ 2^{-k}`, `|G| ≥ n - 2k - 4`, and `FR` contains the disjoint
sets `T × D` (`k(k+2)` arrows), `(D' ∪ {r', y'}) × A` (`(k+2)l`) and `X × (D ∩ D')` with
`X = (A ∪ {r', y'}) \ T`, `|X| ≥ |A \ {r, y}| + |{r', y'} \ T|` (`s229sb_card_FR`).

This is not the book's route (the events `ℰ^B_t` on `V \ (B \ D)` and `∑_t P(ℰ^B_t) ≤ C 2^{|B|}`);
the window (W) is dropped altogether. That suffices because the sum over the triples of the
remaining bound is of order `(2/√e)^k poly(k)`, while the second triple costs `2^{-k} poly(k)`.

## Not formalised

Nothing is left out of the statements here.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

variable {n : ℕ}

/-! ## The full patterns -/

/-- The prescribed absent arrows: none from `D ∪ {r, y}` into `D`, none from `D' ∪ {r', y'}`
into `D'`. -/
def s229sb_FR (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Finset (Fin n × Fin n) :=
  insert r (insert y D) ×ˢ D ∪ insert r' (insert y' D') ×ˢ D'

/-- The full pattern condition. -/
def s229sb_Pat (D D' : Finset (Fin n)) (r y r' y' : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i ∈ s229sb_FR D D' r y r' y', x i = false

lemma s229sb_dep_Pat (D D' : Finset (Fin n)) (r y r' y' : Fin n) :
    Modal.Random.DependsOn (s229sb_Pat D D' r y r' y') {i | i.2 ∈ D ∪ D'} := by
  refine (Modal.S217.dep_allEq (s229sb_FR D D' r y r' y') false).mono ?_
  intro i hi
  obtain ⟨u, w⟩ := i
  simp only [s229sb_FR, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product] at hi
  show w ∈ D ∪ D'
  rcases hi with h | h
  · exact Finset.mem_union_left _ h.2
  · exact Finset.mem_union_right _ h.2

open Classical in
/-- **One pair**: `P(ℰ_t ∧ ℰ_{t'}) ≤ 4 E[1_{Pat} 4^{-N}]` with the full patterns. -/
theorem s229sb_pp_le {k m0 : ℕ} {t t' : s229se_T n} (ha : s229se_Adm t) (ha' : s229se_Adm t') :
    s229se_pp k m0 t t' ≤ 4 * ex (1 / 2) (fun x =>
      if s229sb_Pat t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 x then
        (1 / 4 : ℝ) ^ s229sc_N t.1 t'.1 t.2.1 t.2.2 t'.2.1 t'.2.2 x else 0) := by
  obtain ⟨D, r, y⟩ := t
  obtain ⟨D', r', y'⟩ := t'
  obtain ⟨hr, hy, hry⟩ := ha
  obtain ⟨hr', hy', hry'⟩ := ha'
  dsimp only at hr hy hry hr' hy' hry' ⊢
  have himp : ∀ x, s229se_Ev k m0 (D, r, y) x ∧ s229se_Ev k m0 (D', r', y') x →
      s229sb_Pat D D' r y r' y' x ∧
        (fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
          (s229sc_H1 D D' r' y' x, s229sc_H2 D D' x) x := by
    rintro x ⟨⟨hC, -⟩, ⟨hC', -⟩⟩
    refine ⟨fun i hi => ?_, s229sc_Lite_of hC Finset.sdiff_subset,
      s229sc_Lite_of hC' Finset.sdiff_subset⟩
    obtain ⟨u, w⟩ := i
    simp only [s229sb_FR, Finset.mem_union, Finset.mem_product, Finset.mem_insert] at hi
    rcases hi with ⟨h | h | h, h2⟩ | ⟨h | h | h, h2⟩
    · rw [h]; exact (hC.2.2.2.2.1 w h2).1
    · rw [h]; exact (hC.2.2.2.2.1 w h2).2
    · exact hC.2.2.2.1 u h w h2
    · rw [h]; exact (hC'.2.2.2.2.1 w h2).1
    · rw [h]; exact (hC'.2.2.2.2.1 w h2).2
    · exact hC'.2.2.2.1 u h w h2
  unfold s229se_pp
  refine (pr_mono (by norm_num) (by norm_num) himp).trans ?_
  have hF : ∀ x, Modal.Random.DependsOn
      ((fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
        (s229sc_H1 D D' r' y' x, s229sc_H2 D D' x)) {i : Fin n × Fin n | i.2 ∈ D ∪ D'}ᶜ := by
    intro x
    refine ((s229sc_dep_Lite _ r y).and (s229sc_dep_Lite _ r' y')).mono ?_
    intro i hi
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff] at hi ⊢
    rcases hi with h | h
    · exact s229sc_H1_out x h
    · exact s229sc_H2_out x h
  rw [s229se_pr_cond (s229sb_Pat D D' r y r' y') (fun x => (s229sc_H1 D D' r' y' x,
      s229sc_H2 D D' x)) (fun a x => s229sc_Lite a.1 r y x ∧ s229sc_Lite a.2 r' y' x)
    (s229sb_dep_Pat D D' r y r' y') (fun x z h => by
      obtain ⟨e1, e2⟩ := s229sc_E_dep2 D D' x z h
      simp only [s229sc_H1, s229sc_H2, e1, e2]) hF]
  rw [← s229se_ex_const_mul]
  refine s229se_ex_le fun x => ?_
  dsimp only
  split_ifs with hP
  · rw [one_mul, pr_and (s229sc_dep_Lite _ r y) (s229sc_dep_Lite _ r' y') (by
      rw [Set.disjoint_left]
      intro i h1 h2
      exact Finset.disjoint_left.1 (s229sc_H12_disj (r' := r') (y' := y') x) h1 h2)]
    have h1 := s229sc_pr_Lite (s229sc_H1 D D' r' y' x) hry
    have h2 := s229sc_pr_Lite (s229sc_H2 D D' x) hry'
    have hN := s229sc_N_le (D := D) (D' := D') (r := r) (y := y) (r' := r') (y' := y') x
    calc pr (1 / 2) (s229sc_Lite (s229sc_H1 D D' r' y' x) r y) *
          pr (1 / 2) (s229sc_Lite (s229sc_H2 D D' x) r' y')
        ≤ (2 * (1 / 4 : ℝ) ^ (s229sc_H1 D D' r' y' x \ {r, y}).card) *
          (2 * (1 / 4 : ℝ) ^ (s229sc_H2 D D' x \ {r', y'}).card) :=
          mul_le_mul h1 h2 (pr_nonneg (by norm_num) (by norm_num) _) (by positivity)
      _ = 4 * (1 / 4 : ℝ) ^ ((s229sc_H1 D D' r' y' x \ {r, y}).card +
          (s229sc_H2 D D' x \ {r', y'}).card) := by rw [pow_add]; ring
      _ ≤ 4 * (1 / 4 : ℝ) ^ s229sc_N D D' r y r' y' x :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
            (by norm_num)
  · rw [zero_mul, mul_zero]

open Classical in
/-- `E[1_{Pat} 4^{-N}] = 2^{-|FR|} (1 - 3p/4)^{|G|}`, with the full patterns. -/
lemma s229sb_ex_eq (D D' : Finset (Fin n)) (r y r' y' : Fin n) :
    ex (1 / 2) (fun x => if s229sb_Pat D D' r y r' y' x then
      (1 / 4 : ℝ) ^ s229sc_N D D' r y r' y' x else 0) =
      (1 / 2 : ℝ) ^ (s229sb_FR D D' r y r' y').card *
        (1 - 3 / 4 * ((1 / 2 : ℝ) ^ D'.card +
          (1 / 2 : ℝ) ^ D.card * (1 - (1 / 2 : ℝ) ^ (D' \ D).card))) ^
            (s229sc_Gs D D' r y r' y').card := by
  have h := s229sc_ex_prod (s229sb_Pat D D' r y r' y') ↑(s229sb_FR D D' r y r' y')
    (Modal.S217.dep_allEq _ false) (s229sc_Gs D D' r y r' y') (fun v => s229sc_A D D' v)
    (fun v => {i : Fin n × Fin n | i.1 = v})
    (fun v _ x z h => by
      unfold s229sc_A
      refine or_congr (forall₂_congr fun d _ => ?_) (forall₂_congr fun d _ => ?_) <;>
        rw [h (v, d) rfl])
    (fun v hv => by
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Set.mem_ofPred_eq] at h2
      subst h2
      simp only [s229sc_Gs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp only [s229sb_FR, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_product,
        Finset.mem_insert] at h1
      rcases h1 with ⟨h | h | h, -⟩ | ⟨h | h | h, -⟩
      · exact hv.2.1 h
      · exact hv.2.2.1 h
      · exact hv.1.1 h
      · exact hv.2.2.2.1 h
      · exact hv.2.2.2.2 h
      · exact hv.1.2 h)
    (fun v _ v' _ hvv' => by
      rw [Set.disjoint_left]
      intro i h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hvv' (h1.symm.trans h2))
  unfold s229sc_N
  rw [h, show pr (1 / 2) (s229sb_Pat D D' r y r' y') =
    (1 / 2 : ℝ) ^ (s229sb_FR D D' r y r' y').card
    by unfold s229sb_Pat; rw [pr_allFalse, S228.half_sub]]
  congr 1
  rw [Finset.prod_congr rfl fun v _ => by rw [s229sc_pr_A], Finset.prod_const]

/-! ## The size of the full pattern -/

/-- `X = (A ∪ {r', y'}) \ T` with `A = D' \ D`, `T = D ∪ {r, y}`. -/
def s229sb_X (D D' : Finset (Fin n)) (r y r' y' : Fin n) : Finset (Fin n) :=
  ((D' \ D) ∪ {r', y'}) \ insert r (insert y D)

lemma s229sb_card_X {D D' : Finset (Fin n)} {r y r' y' : Fin n} (hr' : r' ∉ D')
    (hy' : y' ∉ D') :
    ((D' \ D) \ {r, y}).card + ({r', y'} \ insert r (insert y D)).card ≤
      (s229sb_X D D' r y r' y').card := by
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun v hv => ?_
    simp only [s229sb_X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hv ⊢
    rcases hv with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, h3, h4, h2⟩
    · exact ⟨Or.inr h1, h2⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h2.1 with rfl | rfl
    · exact hr' h1.1.1
    · exact hy' h1.1.1

/-- `|FR| ≥ k(k+2) + (k+2) l + i |X|`. -/
lemma s229sb_card_FR {D D' : Finset (Fin n)} {r y r' y' : Fin n} {k : ℕ} (hD : D.card = k)
    (hD' : D'.card = k) (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) (hr' : r' ∉ D')
    (hy' : y' ∉ D') (hry' : r' ≠ y') :
    k * (k + 2) + (k + 2) * (D' \ D).card +
        (s229sb_X D D' r y r' y').card * (D ∩ D').card ≤
      (s229sb_FR D D' r y r' y').card := by
  set P1 := insert r (insert y D) ×ˢ D
  set P2 := insert r' (insert y' D') ×ˢ (D' \ D)
  set P3 := s229sb_X D D' r y r' y' ×ˢ (D ∩ D')
  have hT : (insert r (insert y D)).card = k + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hry, hr]), Finset.card_insert_of_notMem hy, hD]
  have hT' : (insert r' (insert y' D')).card = k + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hry', hr']), Finset.card_insert_of_notMem hy',
      hD']
  have d12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P1, P2, Finset.mem_product, Finset.mem_sdiff] at h1 h2
    exact h2.2.2 h1.2
  have d3 : Disjoint (P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_inter, s229sb_X] at h1 h2
    rcases h1 with h | h
    · exact h2.1.2 h.1
    · exact h.2.2 h2.2.1
  have hsub : P1 ∪ P2 ∪ P3 ⊆ s229sb_FR D D' r y r' y' := by
    rintro ⟨a, b⟩ h
    simp only [P1, P2, P3, s229sb_FR, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_inter, s229sb_X, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2.1⟩
    · refine Or.inr ⟨?_, h.2.2⟩
      rcases h.1.1 with h' | h' | h'
      · exact Or.inr (Or.inr h'.1)
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12,
    Finset.card_product, Finset.card_product, Finset.card_product, hT, hT', hD] at this
  linarith

/-! ## One pair, with numbers -/

/-- `∏_{v ∈ A} (if v ∈ S then 1 else b) = b^{|A \ S|}`. -/
lemma s229sb_prod_ite (A S : Finset (Fin n)) (b : ℝ) :
    ∏ v ∈ A, (if v ∈ S then (1 : ℝ) else b) = b ^ (A \ S).card := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.sdiff_eq_filter]

/-- The weight of a point of `A = D' \ D`. -/
noncomputable def s229sb_phi (k i0 : ℕ) (r y : Fin n) (v : Fin n) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 2) * (if v ∈ ({r, y} : Finset (Fin n)) then 1 else (1 / 2 : ℝ) ^ (i0 + 1))

/-- The weight of the special points `r'`, `y'`. -/
noncomputable def s229sb_g (i0 : ℕ) (D : Finset (Fin n)) (r y : Fin n) (v : Fin n) : ℝ :=
  if v ∈ insert r (insert y D) then 1 else (1 / 2 : ℝ) ^ (i0 + 1)

lemma s229sb_phi_nonneg (k i0 : ℕ) (r y v : Fin n) : 0 ≤ s229sb_phi k i0 r y v := by
  unfold s229sb_phi; split_ifs <;> positivity

lemma s229sb_g_nonneg (i0 : ℕ) (D : Finset (Fin n)) (r y v : Fin n) :
    0 ≤ s229sb_g i0 D r y v := by
  unfold s229sb_g; split_ifs <;> positivity

/-- The base `c₁ = 1 - (3/4) 2^{-k}`. -/
noncomputable def s229sb_c1 (k : ℕ) : ℝ := 1 - 3 / 4 * (1 / 2 : ℝ) ^ k

lemma s229sb_c1_nonneg (k : ℕ) : 0 ≤ s229sb_c1 k := by
  unfold s229sb_c1
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- **One pair of case (ii), with numbers.** -/
theorem s229sb_pp_num {k m0 i0 : ℕ} {t t' : s229se_T n} (ha : s229se_Adm t) (ha' : s229se_Adm t')
    (hD : t.1.card = k) (hD' : t'.1.card = k) (hk : 1 ≤ k) (hi : i0 + 1 ≤ (t.1 ∩ t'.1).card) :
    s229se_pp k m0 t t' ≤ 4 * (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * s229sb_c1 k ^ (n - (2 * k + 4)) *
      ((∏ v ∈ t'.1 \ t.1, s229sb_phi k i0 t.2.1 t.2.2 v) *
        (s229sb_g i0 t.1 t.2.1 t.2.2 t'.2.1 * s229sb_g i0 t.1 t.2.1 t.2.2 t'.2.2)) := by
  obtain ⟨D, r, y⟩ := t
  obtain ⟨D', r', y'⟩ := t'
  have ha0 := ha
  have ha0' := ha'
  obtain ⟨hr, hy, hry⟩ := ha
  obtain ⟨hr', hy', hry'⟩ := ha'
  dsimp only at hr hy hry hr' hy' hry' hD hD' hi ⊢
  set A := D' \ D
  set T := insert r (insert y D)
  set b : ℝ := (1 / 2 : ℝ) ^ (i0 + 1)
  have hpp := s229sb_pp_le (k := k) (m0 := m0) (t := (D, r, y)) (t' := (D', r', y')) ha0 ha0'
  dsimp only at hpp
  rw [s229sb_ex_eq, hD, hD'] at hpp
  -- the product over the ordinary points
  set p := (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ A.card)
  have hh1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hA1 : (1 / 2 : ℝ) ^ A.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ A.card := by positivity
  have hk0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hp1 : (1 / 2 : ℝ) ^ k ≤ p := by simp only [p]; nlinarith
  have hp2 : p ≤ 1 := by simp only [p]; nlinarith
  have hc0 : 0 ≤ 1 - 3 / 4 * p := by linarith
  have hc1 : 1 - 3 / 4 * p ≤ s229sb_c1 k := by unfold s229sb_c1; linarith
  have hc2 : s229sb_c1 k ≤ 1 := by unfold s229sb_c1; linarith
  have hG := s229sc_card_Gs (r := r) (y := y) (r' := r') (y' := y') hD hD'
  have hpow2 : (1 - 3 / 4 * p) ^ (s229sc_Gs D D' r y r' y').card ≤
      s229sb_c1 k ^ (n - (2 * k + 4)) :=
    (pow_le_pow_left₀ hc0 hc1 _).trans
      (pow_le_pow_of_le_one (s229sb_c1_nonneg k) hc2 hG)
  -- the size of the pattern
  have hFR := s229sb_card_FR hD hD' hr hy hry hr' hy' hry'
  have hX := s229sb_card_X (D := D) (r := r) (y := y) hr' hy'
  set a1 := (A \ {r, y}).card
  set a2 := ({r', y'} \ T).card
  have hexp : k ^ 2 + 2 * k + (k + 2) * A.card + (i0 + 1) * (a1 + a2) ≤
      (s229sb_FR D D' r y r' y').card := by
    have h1 : (i0 + 1) * (a1 + a2) ≤ (s229sb_X D D' r y r' y').card * (D ∩ D').card := by
      rw [mul_comm]; exact Nat.mul_le_mul hX hi
    have h2 : k ^ 2 + 2 * k = k * (k + 2) := by ring
    have h3 : (k + 2) * A.card = (k + 2) * (D' \ D).card := rfl
    omega
  have hpowFR : (1 / 2 : ℝ) ^ (s229sb_FR D D' r y r' y').card ≤
      (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * ((1 / 2 : ℝ) ^ (k + 2)) ^ A.card * b ^ a1 * b ^ a2 := by
    calc (1 / 2 : ℝ) ^ (s229sb_FR D D' r y r' y').card
        ≤ (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + (k + 2) * A.card + (i0 + 1) * (a1 + a2)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      _ = _ := by
          simp only [b]
          rw [pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_add, pow_add]
          ring
  -- the weights as products
  have hphi : ∏ v ∈ A, s229sb_phi k i0 r y v = ((1 / 2 : ℝ) ^ (k + 2)) ^ A.card * b ^ a1 := by
    unfold s229sb_phi
    rw [Finset.prod_mul_distrib, Finset.prod_const, s229sb_prod_ite]
  have hg : s229sb_g i0 D r y r' * s229sb_g i0 D r y y' = b ^ a2 := by
    rw [← s229sb_prod_ite {r', y'} T b, Finset.prod_pair hry']
    rfl
  rw [hphi, hg]
  refine hpp.trans ?_
  have hQ : (0 : ℝ) ≤ (1 - 3 / 4 * p) ^ (s229sc_Gs D D' r y r' y').card := pow_nonneg hc0 _
  calc 4 * ((1 / 2 : ℝ) ^ (s229sb_FR D D' r y r' y').card *
        (1 - 3 / 4 * p) ^ (s229sc_Gs D D' r y r' y').card)
      ≤ 4 * (((1 / 2 : ℝ) ^ (k ^ 2 + 2 * k) * ((1 / 2 : ℝ) ^ (k + 2)) ^ A.card * b ^ a1 *
          b ^ a2) * s229sb_c1 k ^ (n - (2 * k + 4))) := by
        gcongr
    _ = _ := by ring

end Modal.S229S
