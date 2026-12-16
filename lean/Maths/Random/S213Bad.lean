import Maths.Random.S213Event

/-!
# S213: the conditions `G` given `E` (the book's "The conditions `G`, given `E`")

`pr_bad_le`: for a pair `(D, r)` with `|D| = s`, `S = D ∪ {r}`, `N = |Sᶜ|`,
`π = 2^{-(s+1)}/β` (the book's `q`), `μ = Nπ`, a natural `m < μ` and a natural `M ≥ 2μ - m`,

  `P(E_τ ∧ ¬G_τ) ≤ P(E_τ) (μ/(μ-m)² + n 2^{-m} + n 2^{-(N-M)} + (s+1) (1/(2β))^N)`.

As in S207 (`Maths/Random/S207Bad.lean`): Chebyshev for `|U' \ {r}|` restricted to `E_τ`
(`s207_cheb`) in place of the book's Chernoff bound; the "fair coins given `U'`" step by
conditioning (`s055_pr_condition_mul`); the book's bound for (g2) by the upper deviation of
`|U'|` and the event that a point of `S` has no arrow out of `S`.
-/

namespace Modal.S213

open Modal.Random Modal.S236 Modal.S209 Finset
open Modal.S207 (St Rx Kfull Uset Tset Gev Val inU mem_Uset mem_Tset beta beta_pos dep_inU
  pr_inU Kin Uset_dep Uset_sub pr_noArrow_le dep_noArrow s207_cheb dep_col)

variable {n : ℕ} {D : Finset (Fin n)} {r : Fin n}

/-- `π = 2^{-(s+1)}/β`. -/
noncomputable def piS (s : ℕ) : ℝ := (1 / 2) ^ (s + 1) / beta s

lemma pr_Ev_inU_one (hr : r ∉ D) {v : Fin n} (hv : v ∈ (Sg D r)ᶜ) :
    pr (1 / 2) (fun x => Ev D r x ∧ inU (Sg D r) v x) = piS D.card * pr (1 / 2) (Ev D r) := by
  have h := pr_Ev_inU (D := D) (r := r) {v} (by simpa using hv)
  rw [pr_congr (B := fun x => Ev D r x ∧ ∀ u ∈ ({v} : Finset _), inU (Sg D r) u x)
    (fun x => by simp), h, pr_Ev, piS, card_Sg hr]
  have hN : 1 ≤ (Sg D r)ᶜ.card := Finset.card_pos.2 ⟨v, hv⟩
  have hb := (beta_pos D.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (Sg D r)ᶜ.card = N' + 1 := ⟨(Sg D r)ᶜ.card - 1, by omega⟩
  rw [card_singleton, hN', Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

lemma pr_Ev_inU_two (hr : r ∉ D) {v v' : Fin n} (hv : v ∈ (Sg D r)ᶜ) (hv' : v' ∈ (Sg D r)ᶜ)
    (h : v ≠ v') :
    pr (1 / 2) (fun x => Ev D r x ∧ inU (Sg D r) v x ∧ inU (Sg D r) v' x) =
      piS D.card ^ 2 * pr (1 / 2) (Ev D r) := by
  have hsub : ({v, v'} : Finset (Fin n)) ⊆ (Sg D r)ᶜ := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
  have h2 := pr_Ev_inU (D := D) (r := r) {v, v'} hsub
  rw [pr_congr (B := fun x => Ev D r x ∧ ∀ u ∈ ({v, v'} : Finset _), inU (Sg D r) u x)
    (fun x => by simp), h2, pr_Ev, piS, card_Sg hr]
  have hN : 2 ≤ (Sg D r)ᶜ.card := by
    have := Finset.card_le_card hsub; rwa [card_pair h] at this
  have hb := (beta_pos D.card).ne'
  obtain ⟨N', hN'⟩ : ∃ N', (Sg D r)ᶜ.card = N' + 2 := ⟨(Sg D r)ᶜ.card - 2, by omega⟩
  rw [card_pair h, hN', Nat.add_sub_cancel, pow_add]
  field_simp
  ring

lemma dep_Ev : Modal.Random.DependsOn (Ev D r) (Kin (Sg D r)) := by
  intro x y h
  simp only [Ev, pre, cnd]
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun v _ => not_congr
    (and_congr ?_ ?_))
  · rw [h i (Or.inl (mem_product.1 hi).1)]
  · rw [h (r, v) (Or.inl r_mem_Sg)]
  · exact forall₂_congr fun d hd => by rw [h (v, d) (Or.inr (D_sub_Sg hd))]

/-- `P(E ∧ |U| ≥ m ∧ some v ∉ S misses U) ≤ P(E) n 2^{-m}`. -/
lemma pr_F3 (m : ℕ) :
    pr (1 / 2) (fun x => Ev D r x ∧ m ≤ (Uset (Sg D r) x).card ∧
      ∃ v ∈ (Sg D r)ᶜ, ∀ u ∈ Uset (Sg D r) x, x (v, u) = false) ≤
      pr (1 / 2) (Ev D r) * (n * (1 / 2) ^ m) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin (Sg D r)) (Ev D r) dep_Ev
    (Uset (Sg D r)) (fun x y h => Uset_dep h) (fun Q => m ≤ Q.card ∧ Q ⊆ (Sg D r)ᶜ)
    (fun Q x => ∃ v ∈ (Sg D r)ᶜ, ∀ u ∈ Q, x (v, u) = false)
    (fun Q hQ => dep_noArrow Q hQ.2) (ε := n * (1 / 2) ^ m) (by positivity)
    (fun Q hQ => (pr_noArrow_le Q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ.1) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Uset_sub x⟩, hx.2.2⟩

/-- `P(E ∧ |U| ≤ M ∧ some v ∉ S misses T) ≤ P(E) n 2^{-(N-M)}`. -/
lemma pr_F4 (M : ℕ) :
    pr (1 / 2) (fun x => Ev D r x ∧ (Uset (Sg D r) x).card ≤ M ∧
      ∃ v ∈ (Sg D r)ᶜ, ∀ t ∈ (Sg D r)ᶜ \ Uset (Sg D r) x, x (v, t) = false) ≤
      pr (1 / 2) (Ev D r) * (n * (1 / 2) ^ ((Sg D r)ᶜ.card - M)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key := s055_pr_condition_mul hp hp1 (K := Kin (Sg D r)) (Ev D r) dep_Ev
    (Uset (Sg D r)) (fun x y h => Uset_dep h) (fun Q => Q.card ≤ M ∧ Q ⊆ (Sg D r)ᶜ)
    (fun Q x => ∃ v ∈ (Sg D r)ᶜ, ∀ t ∈ (Sg D r)ᶜ \ Q, x (v, t) = false)
    (fun Q _ => dep_noArrow ((Sg D r)ᶜ \ Q) sdiff_subset)
    (ε := n * (1 / 2) ^ ((Sg D r)ᶜ.card - M)) (by positivity)
    (fun Q hQ => (pr_noArrow_le ((Sg D r)ᶜ \ Q)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by rw [card_sdiff_of_subset hQ.2]; omega)) (by positivity)))
  refine le_trans (pr_mono hp hp1 fun x hx => ?_) key
  exact ⟨hx.1, ⟨hx.2.1, Uset_sub x⟩, hx.2.2⟩

/-- `P(E ∧ some point of S has no arrow out of S) ≤ P(E) (s+1) (1/(2β))^N`. -/
lemma pr_F5 :
    pr (1 / 2) (fun x => Ev D r x ∧ ∃ s0 ∈ Sg D r, ∀ v ∈ (Sg D r)ᶜ, x (s0, v) = false) ≤
      pr (1 / 2) (Ev D r) * ((Sg D r).card * (1 / (2 * beta D.card)) ^ (Sg D r)ᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hb := beta_pos D.card
  set S := Sg D r
  calc pr (1 / 2) (fun x => Ev D r x ∧ ∃ s0 ∈ S, ∀ v ∈ Sᶜ, x (s0, v) = false)
      ≤ pr (1 / 2) (fun x => ∃ s0 ∈ S, Ev D r x ∧ ∀ v ∈ Sᶜ, x (s0, v) = false) :=
        pr_mono hp hp1 fun x ⟨h1, s0, hs0, h2⟩ => ⟨s0, hs0, h1, h2⟩
    _ ≤ ∑ s0 ∈ S, pr (1 / 2) (fun x => Ev D r x ∧ ∀ v ∈ Sᶜ, x (s0, v) = false) :=
        pr_exists_le hp hp1 _ _
    _ ≤ ∑ _s0 ∈ S, (1 / 2) ^ (S.card ^ 2) * (1 / 2) ^ Sᶜ.card := by
        refine Finset.sum_le_sum fun s0 hs0 => ?_
        rw [pr_congr (B := fun x => (∀ i ∈ S ×ˢ S, x i = pat r i) ∧
          ∀ v ∈ Sᶜ, cnd D r v x ∧ x (s0, v) = false)
          (fun x => by simp only [Ev, pre]; constructor
                       · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun v hv => ⟨h2 v hv, h3 v hv⟩⟩
                       · rintro ⟨h1, h2⟩
                         exact ⟨⟨h1, fun v hv => (h2 v hv).1⟩, fun v hv => (h2 v hv).2⟩)]
        rw [pr_prod S (pat r) _ (fun v _ =>
          ((dep_cnd v).and (dep_col s0 hs0 v)).mono (Set.union_subset le_rfl le_rfl))]
        gcongr
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v _ => ?_
        refine (pr_mono hp hp1 fun x hx => hx.2).trans (le_of_eq ?_)
        rw [pr_congr (B := fun x : St n => ∀ i ∈ ({(s0, v)} : Finset _), x i = false)
          (fun x => by simp), pr_allFalse]
        norm_num
    _ = pr (1 / 2) (Ev D r) * (S.card * (1 / (2 * beta D.card)) ^ Sᶜ.card) := by
        have hC : (1 / (2 * beta D.card)) ^ Sᶜ.card * beta D.card ^ Sᶜ.card =
            (1 / 2) ^ Sᶜ.card := by
          rw [← mul_pow]; congr 1; field_simp
        rw [pr_Ev, Finset.sum_const, nsmul_eq_mul]
        linear_combination (-((S.card : ℝ) * (1 / 2 : ℝ) ^ (S.card ^ 2))) * hC

open Classical in
/-- **The conditions `G` given `E`.** -/
theorem pr_bad_le (hr : r ∉ D) (m M : ℕ)
    (hm : (m : ℝ) < (Sg D r)ᶜ.card * piS D.card)
    (hM : 2 * ((Sg D r)ᶜ.card * piS D.card) - m ≤ M) :
    pr (1 / 2) (fun x => Ev D r x ∧ ¬ Gev (Sg D r) x) ≤ pr (1 / 2) (Ev D r) *
      (((Sg D r)ᶜ.card * piS D.card) / ((Sg D r)ᶜ.card * piS D.card - m) ^ 2 +
        n * (1 / 2) ^ m + n * (1 / 2) ^ ((Sg D r)ᶜ.card - M) +
        (Sg D r).card * (1 / (2 * beta D.card)) ^ (Sg D r)ᶜ.card) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set S := Sg D r with hS
  set μ := (Sᶜ.card : ℝ) * piS D.card with hμ
  have hpi0 : 0 ≤ piS D.card := div_nonneg (by positivity) (beta_pos _).le
  have hs : 0 < μ - m := by linarith
  have hC := s207_cheb (Sᶜ) (Ev D r) (fun v x => inU S v x) hpi0
    (fun v hv => pr_Ev_inU_one hr hv)
    (fun v hv v' hv' h => pr_Ev_inU_two hr hv hv' h) hs
  have hUcard : ∀ x, (Uset S x).card = (Sᶜ.filter fun v => inU S v x).card := by
    intro x; simp only [Modal.S207.Uset]
  have hsplit : ∀ x, (Ev D r x ∧ ¬ Gev S x) →
      ((Ev D r x ∧ μ - m ≤ |((Sᶜ.filter fun v => inU S v x).card : ℝ) - Sᶜ.card * piS D.card|) ∨
       (Ev D r x ∧ m ≤ (Uset S x).card ∧ ∃ v ∈ Sᶜ, ∀ u ∈ Uset S x, x (v, u) = false)) ∨
      ((Ev D r x ∧ (Uset S x).card ≤ M ∧ ∃ v ∈ Sᶜ, ∀ t ∈ Sᶜ \ Uset S x, x (v, t) = false) ∨
       (Ev D r x ∧ ∃ s0 ∈ S, ∀ v ∈ Sᶜ, x (s0, v) = false)) := by
    rintro x ⟨hD, hG⟩
    by_cases hdev : μ - m ≤ |((Sᶜ.filter fun v => inU S v x).card : ℝ) - Sᶜ.card * piS D.card|
    · exact Or.inl (Or.inl ⟨hD, hdev⟩)
    push Not at hdev
    rw [← hUcard, ← hμ] at hdev
    have habs := abs_lt.1 hdev
    have hlo : m ≤ (Uset S x).card := by
      have : (m : ℝ) < (Uset S x).card := by linarith [habs.1]
      exact_mod_cast this.le
    have hhi : (Uset S x).card ≤ M := by
      have : ((Uset S x).card : ℝ) < M := by linarith [habs.2]
      exact_mod_cast this.le
    simp only [Gev, not_and_or, not_forall, not_exists, exists_prop] at hG
    rcases hG with hG | hG
    · obtain ⟨v, hv, hno⟩ := hG
      refine Or.inl (Or.inr ⟨hD, hlo, v, hv, fun u hu => ?_⟩)
      rcases hno u with h | h
      · exact absurd hu h
      · simpa using h
    · obtain ⟨v, hno⟩ := hG
      by_cases hvS : v ∈ S
      · refine Or.inr (Or.inr ⟨hD, v, hvS, fun v' hv' => ?_⟩)
        by_contra hx
        have hx' : x (v, v') = true := by simpa using hx
        have hT : v' ∈ Tset S x := mem_Tset.2 ⟨mem_compl.1 hv', fun hU => by
          have := hU v hvS; rw [this] at hx'; exact Bool.noConfusion hx'⟩
        rcases hno v' with h | h
        · exact h hT
        · exact h hx'
      · refine Or.inr (Or.inl ⟨hD, hhi, v, mem_compl.2 hvS, fun t ht => ?_⟩)
        have ht' : t ∈ Tset S x := by
          rw [mem_sdiff] at ht
          exact mem_Tset.2 ⟨mem_compl.1 ht.1, fun h => ht.2 (mem_Uset.2 ⟨mem_compl.1 ht.1, h⟩)⟩
        rcases hno t with h | h
        · exact absurd ht' h
        · simpa using h
  refine (pr_mono hp hp1 hsplit).trans ?_
  refine (pr_or_le hp hp1 _ _).trans ?_
  have hF3 := pr_F3 (D := D) (r := r) m
  have hF4 := pr_F4 (D := D) (r := r) M
  have hF5 := pr_F5 (D := D) (r := r)
  rw [← hS] at hF3 hF4 hF5
  have h12 := (pr_or_le hp hp1 _ _).trans (add_le_add hC hF3)
  have h34 := (pr_or_le hp hp1 _ _).trans (add_le_add hF4 hF5)
  have : pr (1 / 2) (Ev D r) * (Sᶜ.card * piS D.card / (μ - m) ^ 2) =
      pr (1 / 2) (Ev D r) * (μ / (μ - m) ^ 2) := by rw [hμ]
  rw [this] at h12
  nlinarith [h12, h34]

end Modal.S213
