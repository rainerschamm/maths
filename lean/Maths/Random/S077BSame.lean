import Maths.Random.S077BPair

/-!
# S077B, part 2: two configurations with the same seed, and the close pairs

Frame 30191 at `p = 1/2` (Theorem 77, Theorem 186 for this frame), notation of
`Maths/Random/GenSM30191.lean` and `S077BPair.lean`.

* `s077b_same_zero`: two good configurations with the same seed `S` have the same `C` and the
  same `B = P ∪ Q` (`s186_determined`); otherwise the probability that both are good is `0`.
* `s077b_same_AA`, `s077b_same_delta`, `s077b_same_PB`: for two configurations with the same
  `S`, `C`, `B`, the pair bound is at most
  `q^{2α} 2^{k² + ck + cb + |P ∩ P'| |D ∩ D'|} e₀^{2(n-t-d)} (1 + δ/e₀²)^n` with
  `δ = q^k + 2 q^c + 2 q^{|P ∪ P'|} + q^d + 36 ε²` (the book's Lemma E: the shared requirements
  give `e^{U + 2μ}`, the choices `P ≠ P'` the factor `e^{2λ 2^{-m'}}`).
* `s077b_sum_D`: the sum over the sets `D'` (`≤ ∑_j C(d,j) C(n-d,d-j) 2^{aj}`).
* `s077b_close_CB`: the close bound of one configuration and a `k`-set `S'` meeting `S` in `i`
  points, summed over `S'` (`≤ q^α q^{k²} e₀^{n-t-k} 2^{i²} C(k,i) (n + c 2^i + (b+d) 2^{k-i})^{k-i}
  / (k-i)!`): the book's Lemma D.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {k c m b d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}

/-! ## Same seed -/

/-- **Two good configurations with the same seed have the same `C` and `B`.** -/
theorem s077b_same_zero (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) (h0 : ω 0 = ω' 0)
    (hne : ¬ (ω 1 = ω' 1 ∧ ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3)) :
    pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) = 0 := by
  refine le_antisymm ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  refine (pr_mono (by norm_num) (by norm_num) (B := fun _ => False) fun x ⟨g, g'⟩ => ?_).trans
    (le_of_eq (by unfold pr; simp))
  obtain ⟨c1, b1, -⟩ := s186_determined hω g
  obtain ⟨c1', b1', -⟩ := s186_determined hω' g'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  exact hne ⟨e1, by rw [b1, b1', h0, e1]⟩

/-- The forbidden arrows shared by two configurations with the same `S`, `C`, `B`. -/
lemma s077b_same_AA (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1)
    (hB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) :
    (s186A ω ∩ s186A ω').card ≤ k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s077b_dj hω h hu
  set X0 := ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3)
  have hsub : s186A ω ∩ s186A ω' ⊆ X0 ∪ (ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4) := by
    rintro ⟨u, w⟩ h
    rw [mem_inter, s077b_mem_A, s077b_mem_A, ← h0, ← h1] at h
    simp only [X0, mem_union, mem_product, mem_inter]
    obtain ⟨hA, hA'⟩ := h
    rcases hA with h | h | h | ⟨hu, hw⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · rcases hA' with ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨hu', hw'⟩
      · exact absurd hu' (dj (by decide) hu)
      · exact absurd hu' (dj (by decide) hu)
      · exact absurd hu' (dj (by decide) hu)
      · exact Or.inr ⟨⟨hu, hu'⟩, hw, hw'⟩
  have hX0 : X0.card ≤ k * k + c * k + c * b := by
    have e1 := card_union_le (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) (ω 1 ×ˢ (ω 2 ∪ ω 3))
    have e2 := card_union_le (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0)
    have hb : (ω 2 ∪ ω 3).card = b := by
      rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), s077b_card2 hω,
        s077b_card3 hω]; omega
    simp only [card_product, s077b_card0 hω, s077b_card1 hω, hb] at e1 e2
    exact e1.trans (by omega)
  calc (s186A ω ∩ s186A ω').card ≤ (X0 ∪ (ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4)).card := card_le_card hsub
    _ ≤ X0.card + ((ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4)).card := card_union_le _ _
    _ ≤ _ := by rw [card_product]; omega

/-- Two requirements in the same direction: `|H ∪ H'| = |X ∪ X'|`. -/
lemma s077b_card_HH_same (ρ ρ' : Req n) (v : Fin n) (ho : ρ.out = ρ'.out) :
    (ρ.H v ∪ ρ'.H v).card = (ρ.X ∪ ρ'.X).card := by
  unfold Req.H
  rw [← ho]
  split_ifs
  · rw [← product_union, card_product, card_singleton, one_mul]
  · rw [← union_product, card_product, card_singleton, mul_one]

lemma s077b_out (ω₁ ω₂ : Fin 5 → Finset (Fin n)) (r : Fin 6) :
    (s186req ω₁ r).out = (s186req ω₂ r).out := by
  fin_cases r <;> rfl

/-- The directions of the requirements. -/
def s077bOut : Fin 6 → Bool := ![true, true, false, true, false, true]

lemma s077b_outE (ω₁ : Fin 5 → Finset (Fin n)) (r : Fin 6) :
    (s186req ω₁ r).out = s077bOut r := by
  fin_cases r <;> rfl

lemma s077b_cls_key : ∀ r r' : Fin 6, r ≠ r' → s077bOut r = s077bOut r' →
    s077bCls r ≠ s077bCls r' ∧ s077bCls r ≠ 3 ∧ s077bCls r' ≠ 3 := by decide

/-- **The excess of an outside point for two configurations with the same `S`, `C`, `B`.** -/
theorem s077b_same_delta (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1)
    (hB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) {v : Fin n} (hv : v ∉ s062U ω) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε) :
    ∑ r : Fin 6, ∑ r' : Fin 6, (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card ≤
      (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) (hε 0)
  -- disjointness of the classes of different kinds
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have hcross : ∀ a a' : Fin 5, a ≠ a' → a ≠ 3 → a' ≠ 3 → Disjoint (ω a) (ω' a') := by
    intro a a' haa ha ha'
    by_cases ha0 : a = 0
    · subst ha0; rw [h0]; exact hd' 0 a' haa
    by_cases ha0' : a' = 0
    · subst ha0'; rw [← h0]; exact hd a 0 haa
    by_cases ha1 : a = 1
    · subst ha1; rw [h1]; exact hd' 1 a' haa
    by_cases ha1' : a' = 1
    · subst ha1'; rw [← h1]; exact hd a 1 haa
    have key : ∀ a a' : Fin 5, a ≠ a' → a ≠ 3 → a' ≠ 3 → a ≠ 0 → a' ≠ 0 → a ≠ 1 → a' ≠ 1 →
        (a = 2 ∧ a' = 4) ∨ (a = 4 ∧ a' = 2) := by decide
    rcases key a a' haa ha ha' ha0 ha0' ha1 ha1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Finset.disjoint_of_subset_left (subset_union_left.trans hB.le) ?_
      exact disjoint_union_left.2 ⟨hd' 2 4 (by decide), hd' 3 4 (by decide)⟩
    · refine Finset.disjoint_of_subset_right (subset_union_left.trans hB.ge) ?_
      exact (disjoint_union_left.2 ⟨hd 2 4 (by decide), hd 3 4 (by decide)⟩).symm
  have hvX : ∀ r, v ∉ (s186req ω r).X := fun r h => by
    rw [s077b_X] at h; exact hv (s062_sub_U ω _ h)
  -- a term with `r ≠ r'`
  have hoff : ∀ r r', r ≠ r' →
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card ≤ ε ^ 2 := by
    intro r r' hrr
    have hdisj : Disjoint ((s186req ω r).H v) ((s186req ω' r').H v) := by
      refine gsm_H_disj _ _ (hvX r) fun ho => ?_
      rw [s077b_X, s077b_X]
      rw [s077b_outE, s077b_outE] at ho
      obtain ⟨c1, c2, c3⟩ := s077b_cls_key r r' hrr ho
      exact hcross _ _ c1 c2 c3
    rw [card_union_of_disjoint hdisj, Req.card_H, Req.card_H, s077b_X, s077b_X,
      s077b_card hω, s077b_card hω', pow_add, sq]
    exact mul_le_mul (hε r) (hε r') (by positivity) hε0
  -- the diagonal
  have hdiag : ∑ r : Fin 6, (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r).H v).card ≤
      (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        (1 - 1 / 2) ^ d := by
    have hq : ∀ r, (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r).H v).card =
        (1 - 1 / 2 : ℝ) ^ (ω (s077bCls r) ∪ ω' (s077bCls r)).card := fun r => by
      rw [s077b_card_HH_same _ _ v (s077b_out ω ω' r), s077b_X, s077b_X]
    simp only [hq, Fin.sum_univ_six]
    have e0 : (ω (s077bCls 0) ∪ ω' (s077bCls 0)).card = k := by
      show (ω 0 ∪ ω' 0).card = k; rw [← h0, union_self, s077b_card0 hω]
    have e1 : (ω (s077bCls 1) ∪ ω' (s077bCls 1)).card = c := by
      show (ω 1 ∪ ω' 1).card = c; rw [← h1, union_self, s077b_card1 hω]
    have e2 : (ω (s077bCls 2) ∪ ω' (s077bCls 2)).card = c := e1
    have e3 : (ω (s077bCls 3) ∪ ω' (s077bCls 3)).card = (ω 2 ∪ ω' 2).card := rfl
    have e4 : (ω (s077bCls 4) ∪ ω' (s077bCls 4)).card = (ω 2 ∪ ω' 2).card := rfl
    have e5 : (1 - 1 / 2 : ℝ) ^ (ω (s077bCls 5) ∪ ω' (s077bCls 5)).card ≤ (1 - 1 / 2) ^ d := by
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      show d ≤ (ω 4 ∪ ω' 4).card
      rw [← s077b_card4 hω]; exact card_le_card subset_union_left
    rw [e0, e1, e2, e3, e4]
    linarith
  calc ∑ r : Fin 6, ∑ r' : Fin 6,
        (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card
      ≤ ∑ r : Fin 6, ∑ r' : Fin 6, ((if r = r' then
          (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r).H v).card else 0) + ε ^ 2) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
        by_cases h : r = r'
        · subst h; simp only [if_true]; nlinarith [sq_nonneg ε]
        · simp only [h, if_false, zero_add]; exact hoff r r' h
    _ = ∑ r : Fin 6, (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r).H v).card +
          36 * ε ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := by linarith

/-- `|U ∪ U'| ≤ t + d` for two configurations with the same `S`, `C`, `B`. -/
lemma s077b_same_card_out (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d))
    (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1) (hB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) :
    n - (k + c + b + d) - d ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have hsub : s062U ω ∪ s062U ω' ⊆ s062U ω ∪ ω' 4 := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · exact mem_union_left _ hu
    obtain ⟨a, ha⟩ := s062_mem_U.1 hu
    fin_cases a
    · exact mem_union_left _ (s062_sub_U ω 0 (h0 ▸ ha))
    · exact mem_union_left _ (s062_sub_U ω 1 (h1 ▸ ha))
    · have : u ∈ ω 2 ∪ ω 3 := hB ▸ mem_union_left _ ha
      rcases mem_union.1 this with h | h
      · exact mem_union_left _ (s062_sub_U ω 2 h)
      · exact mem_union_left _ (s062_sub_U ω 3 h)
    · have : u ∈ ω 2 ∪ ω 3 := hB ▸ mem_union_right _ ha
      rcases mem_union.1 this with h | h
      · exact mem_union_left _ (s062_sub_U ω 2 h)
      · exact mem_union_left _ (s062_sub_U ω 3 h)
    · exact mem_union_right _ ha
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  rw [s077b_card_U hmb hω, s077b_card4 hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **The pair bound for two configurations with the same `S`, `C`, `B`** (Lemma E). -/
theorem s077b_same_PB (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    (hω' : ω' ∈ s062Cfg n (s186sz k c m b d)) (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1)
    (hB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) {ε δ : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 ≤ δ) (he0 : 0 < s077bE k c m d) :
    s186PB (1 / 2) k c m d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
        2 ^ (k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) *
        (s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) *
          (1 + δ / s077bE k c m d ^ 2) ^ n) := by
  set e0 := s077bE k c m d
  set Vc := univ \ (s062U ω ∪ s062U ω')
  have he1 : e0 ≤ 1 := s077b_e0_le_one
  have hAA := s077b_AA hmb hω hω'
  have hA2 : (2 : ℝ) ^ (s186A ω ∩ s186A ω').card ≤
      2 ^ (k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) :=
    pow_le_pow_right₀ (by norm_num) (s077b_same_AA hmb hω hω' h0 h1 hB)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hpt : ∀ v ∈ Vc, e0 ^ 2 + ∑ r : Fin 6, ∑ r' : Fin 6,
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card ≤ e0 ^ 2 + δ := by
    intro v hv
    have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
    linarith [s077b_same_delta hω hω' h0 h1 hB hvU hε]
  have hP : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 6, ∑ r' : Fin 6,
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card) ≤
      e0 ^ (2 * (n - (k + c + b + d) - d)) * (1 + δ / e0 ^ 2) ^ n := by
    have hV := s077b_same_card_out hmb hω hω' h0 h1 hB
    have hVn : Vc.card ≤ n := by simpa using Finset.card_le_univ Vc
    have he2 : 0 < e0 ^ 2 := by positivity
    calc _ ≤ ∏ v ∈ Vc, (e0 ^ 2 + δ) := Finset.prod_le_prod₀ (fun v _ => by
            have := Finset.sum_nonneg fun r (_ : r ∈ (univ : Finset (Fin 6))) =>
              Finset.sum_nonneg fun r' (_ : r' ∈ (univ : Finset (Fin 6))) =>
              (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
                ((s186req ω r).H v ∪ (s186req ω' r').H v).card)
            positivity) hpt
      _ = (e0 ^ 2) ^ Vc.card * (1 + δ / e0 ^ 2) ^ Vc.card := by
          rw [Finset.prod_const, ← mul_pow]; congr 1; field_simp
      _ ≤ (e0 ^ 2) ^ (n - (k + c + b + d) - d) * (1 + δ / e0 ^ 2) ^ n := by
          have he21 : e0 ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul (pow_le_pow_of_le_one he2.le he21 hV)
            (pow_le_pow_right₀ (by have : 0 ≤ δ / e0 ^ 2 := by positivity
                                   linarith) hVn) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul]
  have hPB : s186PB (1 / 2) k c m d ω ω' = (1 - 1 / 2 : ℝ) ^ (s186A ω ∪ s186A ω').card *
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 6, ∑ r' : Fin 6,
        (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card) := rfl
  rw [hPB]
  have hp0 : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 6, ∑ r' : Fin 6,
      (1 - 1 / 2 : ℝ) ^ ((s186req ω r).H v ∪ (s186req ω' r').H v).card) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun r (_ : r ∈ (univ : Finset (Fin 6))) =>
        Finset.sum_nonneg fun r' (_ : r' ∈ (univ : Finset (Fin 6))) =>
        (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
          ((s186req ω r).H v ∪ (s186req ω' r').H v).card)
      positivity
  calc _ ≤ ((1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
        2 ^ (k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card)) *
        (e0 ^ (2 * (n - (k + c + b + d) - d)) * (1 + δ / e0 ^ 2) ^ n) :=
        mul_le_mul (hAA.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))) hP hp0
          (by positivity)
    _ = _ := rfl

/-- The sum over the sets `D'`, grouped by `|D ∩ D'|`. -/
lemma s077b_sum_D (D : Finset (Fin n)) {d : ℕ} (hD : D.card = d) (a : ℕ) :
    ∑ D' ∈ powersetCard d (univ : Finset (Fin n)), (2 : ℝ) ^ (a * (D ∩ D').card) ≤
      ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (((n - d : ℕ) : ℝ) ^ (d - j) / (d - j).factorial) *
        2 ^ (a * j) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D' => (D ∩ D').card) (t := range (d + 1))
    (fun D' _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      hD.le)))]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := s062_sum_meet_le (i := j) D hD (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  have hc : ((univ \ D).card : ℝ) = ((n - d : ℕ) : ℝ) := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hD]
  rw [hc] at h
  calc ∑ D' ∈ powersetCard d univ with (D ∩ D').card = j, (2 : ℝ) ^ (a * (D ∩ D').card)
      = ∑ D' ∈ powersetCard d univ with (D ∩ D').card = j, (2 : ℝ) ^ (a * j) :=
        Finset.sum_congr rfl fun D' hD' => by rw [(mem_filter.1 hD').2]
    _ = ((powersetCard d univ).filter fun D' => (D ∩ D').card = j).card * (2 : ℝ) ^ (a * j) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- **The pairs with the same `S`, `C`, `B` whose choices differ in more than `m₀` points.** -/
theorem s077b_same_far_sum (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {m₀ : ℕ}
    (hm0 : m₀ + 1 ≤ m) {ε δ : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (m + m₀ + 1) +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 ≤ δ) (he0 : 0 < s077bE k c m d) :
    ∑ ω' ∈ (s062Cfg n (s186sz k c m b d)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
        ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ m₀ < (ω 2 \ ω' 2).card), s186PB (1 / 2) k c m d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) * 2 ^ (k * k + c * k + c * b) *
        (s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) *
          (1 + δ / s077bE k c m d ^ 2) ^ n) * (b.choose m : ℝ) *
        ∑ j ∈ range (d + 1), (d.choose j : ℝ) *
          (((n - d : ℕ) : ℝ) ^ (d - j) / (d - j).factorial) * 2 ^ ((m - (m₀ + 1)) * j) := by
  classical
  set T := (s062Cfg n (s186sz k c m b d)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
    ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ m₀ < (ω 2 \ ω' 2).card)
  set K := (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) * 2 ^ (k * k + c * k + c * b) *
    (s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) * (1 + δ / s077bE k c m d ^ 2) ^ n)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hK : 0 ≤ K := by
    have := he0.le
    have h1 : 0 ≤ s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) := pow_nonneg this _
    have h2 : 0 ≤ (1 + δ / s077bE k c m d ^ 2) ^ n := pow_nonneg (by positivity) _
    positivity
  set a := m - (m₀ + 1)
  -- each term
  have hterm : ∀ ω' ∈ T, s186PB (1 / 2) k c m d ω ω' ≤ K * 2 ^ (a * (ω 4 ∩ ω' 4).card) := by
    intro ω' hω'
    obtain ⟨hc, e0, e1, eB, hm⟩ := mem_filter.1 hω'
    have hP1 := card_sdiff_add_card_inter (ω 2) (ω' 2)
    have hP2 : (ω 2 ∪ ω' 2).card = (ω 2 \ ω' 2).card + m := by
      rw [← card_sdiff_add_card, s077b_card2 hc]
    rw [s077b_card2 hω] at hP1
    have hδ' : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 ≤ δ := by
      have : (1 - 1 / 2 : ℝ) ^ (ω 2 ∪ ω' 2).card ≤ (1 - 1 / 2) ^ (m + m₀ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    refine (s077b_same_PB hmb hω hc e0.symm e1.symm eB.symm hε hδ' he0).trans ?_
    have hi : (ω 2 ∩ ω' 2).card ≤ a := by omega
    have h2 : (2 : ℝ) ^ (k * k + c * k + c * b + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) ≤
        2 ^ (k * k + c * k + c * b) * 2 ^ (a * (ω 4 ∩ ω' 4).card) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
    have : 0 ≤ s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) *
        (1 + δ / s077bE k c m d ^ 2) ^ n :=
      mul_nonneg (pow_nonneg he0.le _) (pow_nonneg (by have := he0.le; positivity) _)
    calc _ ≤ (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
          (2 ^ (k * k + c * k + c * b) * 2 ^ (a * (ω 4 ∩ ω' 4).card)) *
          (s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) *
            (1 + δ / s077bE k c m d ^ 2) ^ n) := by gcongr
      _ = _ := by simp only [K]; ring
  -- the injection `ω' ↦ (P', D')`
  have hBc : (ω 2 ∪ ω 3).card = b := by
    rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), s077b_card2 hω,
      s077b_card3 hω]; omega
  have hinj : Set.InjOn (fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) T := by
    intro ω₁ h₁ ω₂ h₂ he
    obtain ⟨hc₁, a0, a1, aB, -⟩ := mem_filter.1 h₁
    obtain ⟨hc₂, b0, b1, bB, -⟩ := mem_filter.1 h₂
    have e2 : ω₁ 2 = ω₂ 2 := congrArg Prod.fst he
    have e4 : ω₁ 4 = ω₂ 4 := congrArg Prod.snd he
    have e3 : ω₁ 3 = ω₂ 3 := by
      have hd₁ := (s062_mem_cfg.1 hc₁).2 2 3 (by decide)
      have hd₂ := (s062_mem_cfg.1 hc₂).2 2 3 (by decide)
      rw [← union_sdiff_cancel_left hd₁, ← union_sdiff_cancel_left hd₂, aB, bB, e2]
    funext x
    fin_cases x
    · exact a0.trans b0.symm
    · exact a1.trans b1.symm
    · exact e2
    · exact e3
    · exact e4
  have hmaps : T.image (fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) ⊆
      powersetCard m (ω 2 ∪ ω 3) ×ˢ powersetCard d univ := by
    intro y hy
    obtain ⟨ω', hω', rfl⟩ := mem_image.1 hy
    obtain ⟨hc, -, -, eB, -⟩ := mem_filter.1 hω'
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, s077b_card2 hc⟩,
      mem_powersetCard.2 ⟨subset_univ _, s077b_card4 hc⟩⟩
    intro u hu
    have : u ∈ ω' 2 ∪ ω' 3 := mem_union_left _ hu
    rwa [eB] at this
  set F : Finset (Fin n) × Finset (Fin n) → ℝ := fun y => K * (2 : ℝ) ^ (a * (ω 4 ∩ y.2).card)
    with hF
  have h1 : ∑ ω' ∈ T, s186PB (1 / 2) k c m d ω ω' ≤
      ∑ ω' ∈ T, F ((fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) ω') :=
    Finset.sum_le_sum hterm
  rw [← Finset.sum_image hinj] at h1
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hmaps (f := F) fun _ _ _ => by
    simp only [hF]; positivity
  have h3 : ∑ y ∈ powersetCard m (ω 2 ∪ ω 3) ×ˢ powersetCard d univ, F y =
      (b.choose m : ℝ) * (K * ∑ D' ∈ powersetCard d (univ : Finset (Fin n)),
        (2 : ℝ) ^ (a * (ω 4 ∩ D').card)) := by
    rw [Finset.sum_product]
    simp only [hF]
    rw [Finset.sum_const, card_powersetCard, hBc, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  have h4 := s077b_sum_D (ω 4) (s077b_card4 hω) a (n := n)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK)
    (Nat.cast_nonneg (b.choose m) : (0 : ℝ) ≤ b.choose m)
  calc _ ≤ _ := h1.trans (h2.trans (h3.le.trans h5))
    _ = _ := by ring

/-! ## Close pairs (the book's Lemma D) -/

/-- `∏_{v ∈ T} (if v ∈ X then a else 1) = a^{|T ∩ X|}`. -/
lemma s077b_prod_ite (T X : Finset (Fin n)) (a : ℝ) :
    ∏ v ∈ T, (if v ∈ X then a else 1) = a ^ (T ∩ X).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter]

/-- The shared arrows of `A` and `S' × S'`. -/
lemma s077b_card_AS (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {S' : Finset (Fin n)}
    (hS' : S'.card = k) :
    (s186A ω ∩ S' ×ˢ S').card ≤ (ω 0 ∩ S').card * (ω 0 ∩ S').card +
      (ω 0 ∩ S').card * (S' \ ω 0 ∩ ω 1).card +
      (k - (ω 0 ∩ S').card) * (S' \ ω 0 ∩ (ω 2 ∪ ω 3 ∪ ω 4)).card := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s077b_dj hω h hu
  set T := S' \ ω 0
  set I := ω 0 ∩ S'
  set Y := T ∩ (ω 2 ∪ ω 3 ∪ ω 4)
  have hT : T.card = k - I.card := by
    have := card_sdiff_add_card_inter S' (ω 0)
    rw [inter_comm] at this
    simp only [T, I]; omega
  have hsub : s186A ω ∩ S' ×ˢ S' ⊆ I ×ˢ I ∪ (T ∩ ω 1) ×ˢ I ∪ T ×ˢ Y := by
    rintro ⟨u, w⟩ h
    rw [mem_inter, s077b_mem_A, mem_product] at h
    obtain ⟨hA, hu, hw⟩ := h
    simp only [I, T, Y, mem_union, mem_product, mem_inter, mem_sdiff]
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2 | a2⟩ | ⟨a1, a2⟩
    · exact Or.inl (Or.inl ⟨⟨a1, hu⟩, a2, hw⟩)
    · exact Or.inl (Or.inr ⟨⟨⟨hu, dj (by decide) a1⟩, a1⟩, a2, hw⟩)
    · exact Or.inr ⟨⟨hu, dj (by decide) a1⟩, ⟨hw, dj (by decide) a2⟩, Or.inl (Or.inl a2)⟩
    · exact Or.inr ⟨⟨hu, dj (by decide) a1⟩, ⟨hw, dj (by decide) a2⟩, Or.inl (Or.inr a2)⟩
    · exact Or.inr ⟨⟨hu, dj (by decide) a1⟩, ⟨hw, dj (by decide) a2⟩, Or.inr a2⟩
  calc (s186A ω ∩ S' ×ˢ S').card ≤ (I ×ˢ I ∪ (T ∩ ω 1) ×ˢ I ∪ T ×ˢ Y).card := card_le_card hsub
    _ ≤ (I ×ˢ I).card + ((T ∩ ω 1) ×ˢ I).card + (T ×ˢ Y).card := by
        refine (card_union_le _ _).trans ?_
        have := card_union_le (I ×ˢ I) ((T ∩ ω 1) ×ˢ I)
        omega
    _ = I.card * I.card + (T ∩ ω 1).card * I.card + T.card * Y.card := by
        simp only [card_product]
    _ = _ := by rw [hT]; ring

/-- **One configuration and a close `k`-set** (the close bound `s186CB`). -/
theorem s077b_CB_le (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d))
    {S' : Finset (Fin n)} (hS' : S'.card = k) :
    s186CB (1 / 2) k c m d ω S' ≤
      (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * (1 - 1 / 2) ^ (k * k) *
        s077bE k c m d ^ (n - (k + c + b + d) - k) * 2 ^ ((ω 0 ∩ S').card * (ω 0 ∩ S').card) *
        ∏ v ∈ S' \ ω 0, ((if v ∈ ω 1 then (2 : ℝ) ^ (ω 0 ∩ S').card else 1) *
          (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - (ω 0 ∩ S').card) else 1)) := by
  set i := (ω 0 ∩ S').card
  set T := S' \ ω 0
  have he0 : 0 ≤ s077bE k c m d := by
    unfold s077bE s186e0
    have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j := fun j => by
      have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have := h0 k; have := h0 c; have := h0 m; have := h0 d
    positivity
  have he1 : s077bE k c m d ≤ 1 := s077b_e0_le_one
  -- the arrows
  have hAS := s077b_card_AS hω hS'
  have e := card_union_add_card_inter (s186A ω) (S' ×ˢ S')
  rw [s077b_card_A hmb hω, card_product, hS'] at e
  have hq := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s186A ω ∪ S' ×ˢ S').card) (b := k * k + c * k + c * b + m * d + k * k)
    (d := (s186A ω ∩ S' ×ˢ S').card) (by omega)
  rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, pow_add] at hq
  have h2 : (2 : ℝ) ^ (s186A ω ∩ S' ×ˢ S').card ≤ 2 ^ (i * i) *
      ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
        (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 1)) := by
    rw [Finset.prod_mul_distrib, s077b_prod_ite, s077b_prod_ite, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) (hAS.trans (le_of_eq ?_))
    ring
  -- the outside points
  have hout : n - (k + c + b + d) - k ≤ (univ \ (s062U ω ∪ S')).card := by
    have h := card_union_le (s062U ω) S'
    rw [s077b_card_U hmb hω, hS'] at h
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hpe : s077bE k c m d ^ (univ \ (s062U ω ∪ S')).card ≤
      s077bE k c m d ^ (n - (k + c + b + d) - k) := pow_le_pow_of_le_one he0 he1 hout
  unfold s186CB
  have hP : 0 ≤ ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
      (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 1)) :=
    Finset.prod_nonneg fun v _ => by split_ifs <;> positivity
  calc (1 - 1 / 2 : ℝ) ^ (s186A ω ∪ S' ×ˢ S').card *
        s186e0 (1 - 1 / 2) k c m d ^ (univ \ (s062U ω ∪ S')).card
      ≤ ((1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * (1 - 1 / 2) ^ (k * k) *
          (2 ^ (i * i) * ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
            (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 1)))) *
          s077bE k c m d ^ (n - (k + c + b + d) - k) := by
        refine mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hpe
          (pow_nonneg he0 _) (by positivity)
    _ = _ := by ring

/-- **The close pairs, summed over the `k`-sets** (Lemma D). -/
theorem s077b_close_sum (hmb : m ≤ b) (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (i₁ : ℕ) :
    ∑ S' ∈ powersetCard k univ with i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S', s186CB (1 / 2) k c m d ω S' ≤
      (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * (1 - 1 / 2) ^ (k * k) *
        s077bE k c m d ^ (n - (k + c + b + d) - k) *
        ∑ i ∈ Ioo i₁ k, 2 ^ (i * i) * ((k.choose i : ℝ) *
          (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i)) ^ (k - i) / (k - i).factorial)) := by
  classical
  set K0 := (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * (1 - 1 / 2) ^ (k * k) *
    s077bE k c m d ^ (n - (k + c + b + d) - k)
  have hK0 : 0 ≤ K0 := by
    have : 0 ≤ s077bE k c m d := by
      unfold s077bE s186e0
      have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j := fun j => by
        have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have := h0 k; have := h0 c; have := h0 m; have := h0 d
      positivity
    have := pow_nonneg this (n - (k + c + b + d) - k)
    positivity
  have hS0 := s077b_card0 hω
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (ω 0 ∩ S').card) (t := Ioo i₁ k)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set w : Fin n → ℝ := fun v => (if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
      (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 1) with hw
    have hw0 : ∀ v, 0 ≤ w v := fun v => by simp only [hw]; split_ifs <;> positivity
    have hterm : ∀ S' ∈ (powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
        ω 0 ≠ S') |>.filter (fun S' => (ω 0 ∩ S').card = i),
        s186CB (1 / 2) k c m d ω S' ≤ K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, w v) := by
      intro S' hS'
      obtain ⟨hS'1, hS'i⟩ := mem_filter.1 hS'
      have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS'1).1).2
      have := s077b_CB_le hmb hω hS'k
      rw [hS'i] at this
      refine this.trans (le_of_eq ?_)
      simp only [K0, hw]; ring
    -- the sum over the sets meeting `S` in `i` points
    have hmeet := s062_sum_meet_le (i := i) (ω 0) hS0 w hw0
    have hsub : ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
        ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i) ⊆
        (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (ω 0 ∩ S').card = i) := by
      intro S' h
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
    have hsumw : ∑ v ∈ univ \ ω 0, w v ≤ (n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i) := by
      have hle : ∀ v, w v ≤ 1 + (if v ∈ ω 1 then (2 : ℝ) ^ i else 0) +
          (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 0) := by
        intro v
        simp only [hw]
        by_cases h1 : v ∈ ω 1
        · have : v ∉ ω 2 ∪ ω 3 ∪ ω 4 := by
            simp only [mem_union, not_or]
            exact ⟨⟨s077b_dj hω (by decide) h1, s077b_dj hω (by decide) h1⟩,
              s077b_dj hω (by decide) h1⟩
          simp only [h1, this, if_true, if_false, mul_one]; linarith
        · simp only [h1, if_false, one_mul]
          split_ifs <;> linarith [(by positivity : (0 : ℝ) ≤ 2 ^ (k - i))]
      have hBD : (ω 2 ∪ ω 3 ∪ ω 4).card = b + d := by
        have hd := (s062_mem_cfg.1 hω).2
        rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hd 2 4 (by decide), hd 3 4 (by decide)⟩),
          card_union_of_disjoint (hd 2 3 (by decide)), s077b_card2 hω, s077b_card3 hω,
          s077b_card4 hω]
        omega
      calc ∑ v ∈ univ \ ω 0, w v ≤ ∑ v, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw0 v
        _ ≤ ∑ v, (1 + (if v ∈ ω 1 then (2 : ℝ) ^ i else 0) +
            (if v ∈ ω 2 ∪ ω 3 ∪ ω 4 then (2 : ℝ) ^ (k - i) else 0)) :=
            Finset.sum_le_sum fun v _ => hle v
        _ = (n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
              Finset.sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, sum_const,
              card_univ, Fintype.card_fin, s077b_card1 hω, hBD]
            simp only [nsmul_eq_mul, mul_one]; push_cast; ring
    calc ∑ S' ∈ ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
          ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i), s186CB (1 / 2) k c m d ω S'
        ≤ ∑ S' ∈ ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
          ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, w v) := Finset.sum_le_sum hterm
      _ ≤ ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (ω 0 ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, w v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ =>
            mul_nonneg hK0 (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => hw0 v))
      _ = K0 * (2 ^ (i * i) * ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun S' => (ω 0 ∩ S').card = i), ∏ v ∈ S' \ ω 0, w v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ K0 * (2 ^ (i * i) * ((k.choose i : ℝ) *
            (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i)) ^ (k - i) / (k - i).factorial))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmeet.trans ?_)
            (by positivity)) hK0
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => hw0 v) hsumw _) (by positivity))
            (by positivity)
  · intro S' hS'
    obtain ⟨hS'1, hlt, hne⟩ := mem_filter.1 hS'
    have hS'k : S'.card = k := (mem_powersetCard.1 hS'1).2
    refine mem_Ioo.2 ⟨hlt, lt_of_le_of_ne ((card_le_card inter_subset_left).trans hS0.le) ?_⟩
    intro heq
    apply hne
    have h1 : ω 0 ∩ S' = ω 0 := eq_of_subset_of_card_le inter_subset_left (by rw [heq, hS0])
    exact eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by rw [hS'k, hS0])

end Modal.GenSM
