import Maths.Random.S093Dev2

/-!
# S93, part 9: the sum over the near (or swapped) pairs

`s093_dev_one`: for one pair of sets `(R', Q')`, the sum over `v'` of
`Pr(H_ω ∧ N(R', Q') ∧ Anc(v', R', Q'))` is at most
`π h₀^{-(4q+2)} (4q + 3 + n 2^{-(2q+1)}) 2^{-|𝒜|}`
(points `v'` in `U ∪ V`: the anchor arrows are dropped; the others: they cost `2^{-(2q+1)}`).

`s093_dev_sum`: summed over the `R'` with `1 ≤ |R' \ X| ≤ m₁` and all `Q'` disjoint from `R'`,
at most `π h₀^{-(4q+2)} (4q + 3 + n 2^{-(2q+1)}) (2 M W_q) (2 M)` if `M W_q ≤ 1/2` and
`M 16^{m₁} W_r ≤ 1/2`, `W_k = n 4^{-k} + (t+1) 2^{-k}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

section One

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- **One pair of sets `(R', Q')`.** -/
theorem s093_dev_one (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {R' Q' : Finset (Fin n)}
    (hRQ : Disjoint R' Q') (hR' : R'.card = q + 1) (hQ' : Q'.card = q) {h₀ : ℝ} (hh0 : 0 < h₀)
    (hh1 : h₀ ≤ 1) (hh : ∀ u, h₀ ≤ s093h ω u) :
    ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) *
          h₀ ^ (4 * q + 2) ≤
      s093pi n q t * (4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
        (1 / 2 : ℝ) ^ (s093A ω (ω a) (ω b) R' Q').card := by
  classical
  set U := ω 1 ∪ ω 2 ∪ R' ∪ Q' with hU
  set Wd := U ∪ ω 0 with hWd
  set 𝒜 := s093A ω (ω a) (ω b) R' Q' with h𝒜
  have c1 := s093_card hω 1; have c2 := s093_card hω 2; have c0 := s093_card hω 0
  simp only [s093_sz0, s093_sz1, s093_sz2] at c1 c2 c0
  have hUc : U.card ≤ 4 * q + 2 := by
    have h1 : U.card ≤ (ω 1 ∪ ω 2 ∪ R').card + Q'.card := card_union_le _ _
    have h2 := card_union_le (ω 1 ∪ ω 2) R'
    have h3 := card_union_le (ω 1) (ω 2)
    omega
  have hWc : Wd.card ≤ 4 * q + 3 := by
    have : Wd.card ≤ U.card + (ω 0).card := card_union_le _ _
    omega
  have hπ := s093pi_nonneg n q t
  have hpow : h₀ ^ (4 * q + 2) ≤ h₀ ^ U.card := pow_le_pow_of_le_one hh0.le hh1 hUc
  have hab' : ω a ∪ ω b = ω 1 ∪ ω 2 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact union_comm _ _
  -- the arrows of `𝒜`
  have h𝒜K : ∀ i ∈ 𝒜, i.1 ∈ U ∧ i.2 ∉ s093C ω i.1 := by
    intro i hi
    simp only [h𝒜, s093A, s093A0, s093Presc, mem_sdiff, mem_filter, mem_univ, true_and,
      mem_union, mem_product, mem_inter] at hi
    refine ⟨?_, hi.2⟩
    rw [hU]; simp only [mem_union]
    rcases hi.1 with (h | h) | (h | h)
    · exact Or.inl (Or.inr h.1.1)
    · exact Or.inr h.1.1
    · exact Or.inr h.1.1
    · exact Or.inl (Or.inr h.1.1)
  have h𝒜N : ∀ x, s093N R' Q' x → ∀ i ∈ 𝒜, x i = false := by
    intro x hN i hi
    simp only [h𝒜, s093A, s093A0, mem_sdiff, mem_union, mem_product, mem_inter] at hi
    rcases hi.1 with (h | h) | (h | h)
    · exact (hN i.1 h.1.1 i.2 h.2.1).1
    · exact (hN i.2 h.2.1 i.1 h.1.1).2
    · exact (hN i.2 h.2.1 i.1 h.1.1).2
    · exact (hN i.1 h.1.1 i.2 h.2.1).1
  have h𝒜tgt : ∀ i ∈ 𝒜, i.2 ∈ R' ∪ Q' := by
    intro i hi
    simp only [h𝒜, s093A, s093A0, mem_sdiff, mem_union, mem_product, mem_inter] at hi
    rcases hi.1 with (h | h) | (h | h)
    · exact mem_union_right _ h.2.1
    · exact mem_union_left _ h.2.1
    · exact mem_union_left _ h.2.1
    · exact mem_union_right _ h.2.1
  -- the bound for one `v'`
  have hone : ∀ v', v' ∉ R' ∪ Q' →
      pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) *
        h₀ ^ (4 * q + 2) ≤
      s093pi n q t * (1 / 2 : ℝ) ^ 𝒜.card * (if v' ∈ Wd then 1 else (1 / 2 : ℝ) ^ (2 * q + 1)) := by
    intro v' hv'
    by_cases hvW : v' ∈ Wd
    · rw [ite_eq_left_iff.2 (fun h => absurd hvW h), mul_one]
      have h1 : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) ≤
          pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ 𝒜, x i = (fun _ => false) i) :=
        pr_mono (by norm_num) (by norm_num) fun x ⟨hH, hN, _⟩ => ⟨hH, h𝒜N x hN⟩
      have h2 := s093_device β hω U 𝒜 (fun _ => false) h𝒜K hh0 hh
      calc pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) *
            h₀ ^ (4 * q + 2)
          ≤ pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ 𝒜, x i = (fun _ => false) i) *
            h₀ ^ U.card := mul_le_mul h1 hpow (by positivity) (pr_nonneg (by norm_num)
              (by norm_num) _)
        _ ≤ _ := h2
    · rw [ite_eq_right_iff.2 (fun h => absurd h hvW)]
      set AS := (R' ∪ Q') ×ˢ ({v'} : Finset (Fin n)) with hAS
      set c : Fin n × Fin n → Bool := fun i => if i.2 = v' then (if i.1 ∈ R' then β 1 else β 2)
        else false with hc
      have hdisj : Disjoint 𝒜 AS := by
        refine disjoint_left.2 fun i hi hi2 => ?_
        simp only [hAS, mem_product, mem_singleton] at hi2
        have := h𝒜tgt i hi
        rw [hi2.2] at this; exact hv' this
      have hK2 : ∀ i ∈ 𝒜 ∪ AS, i.1 ∈ U ∧ i.2 ∉ s093C ω i.1 := by
        intro i hi
        rcases mem_union.1 hi with hi | hi
        · exact h𝒜K i hi
        · simp only [hAS, mem_product, mem_singleton] at hi
          refine ⟨?_, ?_⟩
          · rw [hU]; rcases mem_union.1 hi.1 with h | h
            · exact mem_union_left _ (mem_union_right _ h)
            · exact mem_union_right _ h
          · intro hC
            have := s093_C_sub (ω := ω) i.1 hC
            rw [hi.2] at this
            apply hvW
            rw [hWd, hU]
            simp only [mem_union] at this ⊢
            tauto
      have h1 : pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) ≤
          pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ 𝒜 ∪ AS, x i = c i) := by
        refine pr_mono (by norm_num) (by norm_num) fun x ⟨hH, hN, hA1, hA2⟩ => ⟨hH, ?_⟩
        intro i hi
        rcases mem_union.1 hi with hi | hi
        · have ht := h𝒜tgt i hi
          have hne : i.2 ≠ v' := fun h => hv' (h ▸ ht)
          simp only [hc, hne, ite_false]
          exact h𝒜N x hN i hi
        · simp only [hAS, mem_product, mem_singleton] at hi
          obtain ⟨hi1, hi2⟩ := hi
          have : i = (i.1, v') := Prod.ext rfl hi2
          rw [this]
          simp only [hc, ite_true]
          by_cases hr : i.1 ∈ R'
          · rw [ite_eq_left_iff.2 (fun h => absurd hr h)]; exact hA1 i.1 hr
          · rw [ite_eq_right_iff.2 (fun h => absurd h hr)]
            exact hA2 i.1 ((mem_union.1 hi1).resolve_left hr)
      have h2 := s093_device β hω U (𝒜 ∪ AS) c hK2 hh0 hh
      have hcard : (𝒜 ∪ AS).card = 𝒜.card + (2 * q + 1) := by
        rw [card_union_of_disjoint hdisj, hAS, card_product, card_singleton, mul_one,
          card_union_of_disjoint hRQ, hR', hQ']; ring
      rw [hcard, pow_add] at h2
      calc pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) *
            h₀ ^ (4 * q + 2)
          ≤ pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ ∀ i ∈ 𝒜 ∪ AS, x i = c i) * h₀ ^ U.card :=
            mul_le_mul h1 hpow (by positivity) (pr_nonneg (by norm_num) (by norm_num) _)
        _ ≤ _ := by rw [← mul_assoc] at h2; exact h2
  -- the sum over `v'`
  calc ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x) *
          h₀ ^ (4 * q + 2)
      ≤ ∑ v', s093pi n q t * (1 / 2 : ℝ) ^ 𝒜.card *
          (if v' ∈ Wd then 1 else (1 / 2 : ℝ) ^ (2 * q + 1)) := by
        refine (Finset.sum_le_sum fun v' hv' => hone v' (mem_filter.1 hv').2).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by
          split_ifs <;> positivity
    _ = s093pi n q t * (1 / 2 : ℝ) ^ 𝒜.card *
          (Wd.card + (univ.filter fun v' => v' ∉ Wd).card * (1 / 2 : ℝ) ^ (2 * q + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    _ ≤ s093pi n q t * (1 / 2 : ℝ) ^ 𝒜.card *
          ((4 * q + 3 : ℕ) + n * (1 / 2 : ℝ) ^ (2 * q + 1)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (by exact_mod_cast hWc)
          (mul_le_mul_of_nonneg_right ?_ (by positivity))) (by positivity)
        have := card_filter_le (univ : Finset (Fin n)) (fun v' => v' ∉ Wd)
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this
    _ = _ := by push_cast; ring

end One

/-! ## The sum over the pairs of sets -/

section Sum

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- `∑_{z ∉ X} w_k(z) ≤ n 4^{-k} + (t + 1) 2^{-k}`. -/
lemma s093_sum_w_le (hω : ω ∈ s062Cfg n (s093sz q t)) (X : Finset (Fin n)) (k : ℕ) :
    ∑ z ∈ univ \ X, s093w (ω 3 ∪ ω 0) k z ≤
      n * (1 / 4 : ℝ) ^ k + (t + 1) * (1 / 2 : ℝ) ^ k := by
  classical
  have hSp : (ω 3 ∪ ω 0).card = t + 1 := by
    rw [card_union_of_disjoint (s093_disj hω (by decide)), s093_card hω, s093_card hω]
    simp [s093sz]
  calc ∑ z ∈ univ \ X, s093w (ω 3 ∪ ω 0) k z ≤ ∑ z, s093w (ω 3 ∪ ω 0) k z :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => s093w_nonneg _ _ _
    _ = ∑ z ∈ ω 3 ∪ ω 0, (1 / 2 : ℝ) ^ k + ∑ z ∈ univ.filter (fun z => z ∉ ω 3 ∪ ω 0),
          (1 / 4 : ℝ) ^ k := by
        unfold s093w
        rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (t + 1) * (1 / 2 : ℝ) ^ k + n * (1 / 4 : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.sum_const, hSp, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have := card_filter_le (univ : Finset (Fin n)) (fun z => z ∉ ω 3 ∪ ω 0)
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this
    _ = _ := by ring

/-- **The device sum.** -/
theorem s093_dev_sum (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {M m₁ : ℕ} (hM : q + 1 ≤ M) {h₀ : ℝ}
    (hh0 : 0 < h₀) (hh1 : h₀ ≤ 1) (hh : ∀ u, h₀ ≤ s093h ω u)
    (hWq : (M : ℝ) * (n * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q) ≤ 1 / 2)
    (hWr : (M : ℝ) * (16 ^ m₁ * (n * (1 / 4 : ℝ) ^ (q + 1) + (t + 1) * (1 / 2 : ℝ) ^ (q + 1)))
      ≤ 1 / 2) :
    (∑ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
        (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁),
      ∑ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter (fun Q' => Disjoint R' Q'),
        ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
          pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x)) *
        h₀ ^ (4 * q + 2) ≤
      s093pi n q t * (4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
        ((2 * M * (n * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q)) * (2 * M)) := by
  classical
  set Sp := ω 3 ∪ ω 0
  set C0 := s093pi n q t * (4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) with hC0
  have hC00 : 0 ≤ C0 := by have := s093pi_nonneg n q t; positivity
  set Wq := n * (1 / 4 : ℝ) ^ q + (t + 1) * (1 / 2 : ℝ) ^ q
  set Wr := n * (1 / 4 : ℝ) ^ (q + 1) + (t + 1) * (1 / 2 : ℝ) ^ (q + 1)
  set w' : Fin n → ℝ := fun y => 16 ^ m₁ * s093w Sp (q + 1) y with hw'
  have hw'0 : ∀ y, 0 ≤ w' y := fun y => mul_nonneg (by positivity) (s093w_nonneg _ _ _)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have ca := s093_card hω a; have cb := s093_card hω b
  have hca : (ω a).card ≤ q + 1 ∧ (ω b).card ≤ q + 1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [s093sz] at ca cb <;> omega
  -- one pair of sets
  have hpair : ∀ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
      (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁),
      ∀ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter (fun Q' => Disjoint R' Q'),
      (∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
        pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x)) *
          h₀ ^ (4 * q + 2) ≤
        C0 * ((∏ z ∈ R' \ ω a, s093w Sp q z) * ∏ y ∈ Q' \ ω b, w' y) := by
    intro R' hR' Q' hQ'
    simp only [mem_filter, mem_powersetCard] at hR' hQ'
    have h1 := s093_dev_one β hω hab hQ'.2 hR'.1.2 hQ'.1.2 hh0 hh1 hh
    rw [← Finset.sum_mul] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC00
    refine (s093_A_bound hω hab hQ'.2 hR'.1.2 hQ'.1.2).trans ?_
    have e : ∏ y ∈ Q' \ ω b, w' y = (16 ^ m₁) ^ (Q' \ ω b).card *
        ∏ y ∈ Q' \ ω b, s093w Sp (q + 1) y := by
      rw [hw', Finset.prod_mul_distrib, Finset.prod_const]
    rw [e]
    have h16 : (16 : ℝ) ^ ((Q' \ ω b).card * (R' \ ω a).card) ≤ (16 ^ m₁) ^ (Q' \ ω b).card := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hR'.2.2])
    have hp1 : 0 ≤ ∏ z ∈ R' \ ω a, s093w Sp q z :=
      Finset.prod_nonneg fun z _ => s093w_nonneg _ _ _
    have hp2 : 0 ≤ ∏ y ∈ Q' \ ω b, s093w Sp (q + 1) y :=
      Finset.prod_nonneg fun z _ => s093w_nonneg _ _ _
    calc (16 : ℝ) ^ ((Q' \ ω b).card * (R' \ ω a).card) *
          ((∏ z ∈ R' \ ω a, s093w Sp q z) * ∏ y ∈ Q' \ ω b, s093w Sp (q + 1) y)
        ≤ (16 ^ m₁) ^ (Q' \ ω b).card *
          ((∏ z ∈ R' \ ω a, s093w Sp q z) * ∏ y ∈ Q' \ ω b, s093w Sp (q + 1) y) :=
          mul_le_mul_of_nonneg_right h16 (mul_nonneg hp1 hp2)
      _ = _ := by ring
  -- the sums over `R'` and `Q'`
  have hR : ∑ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
      (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁), ∏ z ∈ R' \ ω a, s093w Sp q z ≤
      2 * M * Wq := by
    have h1 := s093_sum_sets_le (ω a) (q + 1) 0 1 m₁ M (s093w Sp q) (fun z => s093w_nonneg _ _ _)
      (by omega) (by omega) (by omega)
    have hW := s093_sum_w_le hω (ω a) q
    have hW0 : 0 ≤ ∑ z ∈ univ \ ω a, s093w Sp q z :=
      Finset.sum_nonneg fun z _ => s093w_nonneg _ _ _
    have hMW : (M : ℝ) * ∑ z ∈ univ \ ω a, s093w Sp q z ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hW (by positivity)).trans hWq
    have h2 := s093_geom_le (by positivity) hW0 hMW 1 m₁ 0
    simp only [add_zero, pow_zero, mul_one, pow_one] at h1 h2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ 2 * (M * Wq) := by nlinarith
      _ = 2 * M * Wq := by ring
  have hQ : ∀ R' : Finset (Fin n), ∑ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter
      (fun Q' => Disjoint R' Q'), ∏ y ∈ Q' \ ω b, w' y ≤ 2 * M := by
    intro R'
    have hsub : (powersetCard q (univ : Finset (Fin n))).filter (fun Q' => Disjoint R' Q') ⊆
        (powersetCard q (univ : Finset (Fin n))).filter
          (fun Q' => 0 ≤ (Q' \ ω b).card ∧ (Q' \ ω b).card ≤ q) := by
      intro Q' hQ'
      simp only [mem_filter, mem_powersetCard] at hQ' ⊢
      refine ⟨hQ'.1, Nat.zero_le _, ?_⟩
      rw [← hQ'.1.2]; exact card_le_card sdiff_subset
    have h1 := s093_sum_sets_le (ω b) q 1 0 q M w' hw'0 (by omega) (by omega) (by omega)
    have hW := s093_sum_w_le hω (ω b) (q + 1)
    have hW0 : 0 ≤ ∑ y ∈ univ \ ω b, w' y := Finset.sum_nonneg fun y _ => hw'0 y
    have hWe : ∑ y ∈ univ \ ω b, w' y = 16 ^ m₁ * ∑ y ∈ univ \ ω b, s093w Sp (q + 1) y := by
      rw [hw', Finset.mul_sum]
    have hMW : (M : ℝ) * ∑ y ∈ univ \ ω b, w' y ≤ 1 / 2 := by
      rw [hWe]
      refine le_trans ?_ hWr
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity))
        (by positivity)
    have h2 := s093_geom_le (by positivity) hW0 hMW 0 q 1
    simp only [pow_zero, mul_one, pow_one] at h2
    calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q' _ _ =>
          Finset.prod_nonneg fun y _ => hw'0 y
      _ ≤ _ := h1
      _ ≤ _ := h2
  -- assemble
  rw [Finset.sum_mul]
  calc ∑ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
        (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁),
        (∑ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter (fun Q' => Disjoint R' Q'),
          ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
            pr (1 / 2 : ℝ) (fun x => s093H β ω x ∧ s093N R' Q' x ∧ s093Anc β v' R' Q' x)) *
          h₀ ^ (4 * q + 2)
      ≤ ∑ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
          (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁),
          C0 * ((∏ z ∈ R' \ ω a, s093w Sp q z) * (2 * M)) := by
        refine Finset.sum_le_sum fun R' hR' => ?_
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun Q' hQ' => hpair R' hR' Q' hQ').trans ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ R') ?_) hC00
        exact Finset.prod_nonneg fun z _ => s093w_nonneg _ _ _
    _ = C0 * ((∑ R' ∈ (powersetCard (q + 1) (univ : Finset (Fin n))).filter
          (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁),
          ∏ z ∈ R' \ ω a, s093w Sp q z) * (2 * M)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ C0 * ((2 * M * Wq) * (2 * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (by positivity)) hC00

end Sum

end Modal.Random
