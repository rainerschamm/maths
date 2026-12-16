import Maths.Random.S179BPair

/-!
# S179B, part 3: two configurations with the same seed, and the close pairs

Theorem 179 at `p = 1/2`, notation of `S179BSpec.lean` (`Z = B ∪ P_w = ω 2 ∪ ω 3`).

* `s179b_same_zero`: two good configurations with the same seed `S` have the same `C` and the
  same `Z` (`s179b_determined`); otherwise the probability that both are good is `0`.
* `s179b_same_AA`, `s179b_same_delta`, `s179b_same_PB`: for two configurations with the same
  `S`, `C`, `Z`, the pair bound is at most
  `q^{2α} 2^{k² + ck + (b+w)c + |B ∩ B'| |D ∩ D'|} e₀^{2(n-t-2d)} (1 + δ/e₀²)^n` with
  `δ = q^k + q^c + 2 q^j + 3 q^w + 4 q^d + 49 ε²` for any `j ≤ |B ∪ B'|` (the shared
  requirements into `S` and `C` give `e^{U + μ}`, the requirements into and from `B ≠ B'` the
  factor `e^{2λ 2^{-m'}}`; the requirements into `P_w` and `L₁, L₂` only constants, since
  `n q^w ≤ 1/2`, `n q^d ≤ 1`).
* `s179b_same_far_sum`: the pairs with the same `S, C, Z` and `|B \ B'| > m₀`, summed (the sets
  `D'` by `s077b_sum_D`).
* `s179b_CB_le`, `s179b_close_sum`: the close bound of one configuration and a `k`-set `S'`
  meeting `S` in `i` points, summed over `S'` (`s077bSigC n k c (b + w) 0 i₁`).
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045 Modal.S179

variable {n : ℕ} {k c b w d : ℕ} {ω ω' : Fin 5 → Finset (Fin n)}

/-! ## Same seed -/

/-- **Two good configurations with the same seed have the same `C` and `Z`.** -/
theorem s179b_same_zero (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) (h0 : ω 0 = ω' 0)
    (hne : ¬ (ω 1 = ω' 1 ∧ ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3)) :
    pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) = 0 := by
  refine le_antisymm ?_ (pr_nonneg (by norm_num) (by norm_num) _)
  refine (pr_mono (by norm_num) (by norm_num) (B := fun _ => False) fun x ⟨g, g'⟩ => ?_).trans
    (le_of_eq (by unfold pr; simp))
  obtain ⟨c1, z1, -⟩ := s179b_determined hω g
  obtain ⟨c1', z1', -⟩ := s179b_determined hω' g'
  have e1 : ω 1 = ω' 1 := by rw [c1, c1', h0]
  exact hne ⟨e1, by rw [z1, z1', e1]⟩

/-- The forbidden arrows shared by two configurations with the same `S`, `C`, `Z`. -/
lemma s179b_same_AA (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (h0 : ω 0 = ω' 0)
    (h1 : ω 1 = ω' 1) :
    (s179bA ω ∩ s179bA ω').card ≤
      k * k + c * k + (b + w) * c + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s179b_dj hω h hu
  set X0 := ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ (ω 2 ∪ ω 3) ×ˢ ω 1
  have hsub : s179bA ω ∩ s179bA ω' ⊆ X0 ∪ (ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4) := by
    rintro ⟨u, v⟩ h
    rw [mem_inter, s179b_mem_A, s179b_mem_A, ← h0, ← h1] at h
    simp only [X0, mem_union, mem_product, mem_inter]
    obtain ⟨hA, hA'⟩ := h
    rcases hA with h | h | h | ⟨hu, hv⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · rcases hA' with ⟨hu', -⟩ | ⟨hu', -⟩ | ⟨-, hv'⟩ | ⟨hu', hv'⟩
      · exact absurd hu' (dj (by decide) hu)
      · exact absurd hu' (dj (by decide) hu)
      · exact absurd hv' (dj (by decide) hv)
      · exact Or.inr ⟨⟨hu, hu'⟩, hv, hv'⟩
  have hX0 : X0.card ≤ k * k + c * k + (b + w) * c := by
    have e1 := card_union_le (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) ((ω 2 ∪ ω 3) ×ˢ ω 1)
    have e2 := card_union_le (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0)
    simp only [card_product, s179b_card0 hω, s179b_card1 hω, s179b_cardZ hω] at e1 e2
    exact e1.trans (by omega)
  calc (s179bA ω ∩ s179bA ω').card ≤ (X0 ∪ (ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4)).card :=
        card_le_card hsub
    _ ≤ X0.card + ((ω 2 ∩ ω' 2) ×ˢ (ω 4 ∩ ω' 4)).card := card_union_le _ _
    _ ≤ _ := by rw [card_product]; omega

/-- The directions of the requirements. -/
def s179bOut : Fin 7 → Bool := ![true, true, true, true, false, true, true]

lemma s179b_outE (d : ℕ) (ω₁ : Fin 5 → Finset (Fin n)) (r : Fin 7) :
    (s179breq d ω₁ r).out = s179bOut r := by
  fin_cases r <;> rfl

/-- The pairs of requirements whose sets may meet for two configurations with the same
`S, C, Z`: the diagonal, `(B, P_w')`, `(P_w, B')`, `(L₁, L₂')`, `(L₂, L₁')`. -/
def s179bKey (r r' : Fin 7) : Bool :=
  decide (r = r') || decide (r = 2 ∧ r' = 3) || decide (r = 3 ∧ r' = 2) ||
    decide (r = 5 ∧ r' = 6) || decide (r = 6 ∧ r' = 5)

lemma s179b_key_cls : ∀ r r' : Fin 7, s179bKey r r' = false → s179bOut r = s179bOut r' →
    s179bCls r ≠ s179bCls r' ∧ ¬ ((s179bCls r = 2 ∨ s179bCls r = 3) ∧
      (s179bCls r' = 2 ∨ s179bCls r' = 3)) := by decide

lemma s179b_key_out : ∀ r r' : Fin 7, s179bKey r r' = true → s179bOut r = s179bOut r' := by
  decide

/-- The exponent used for a key pair (`j` for the requirements into and from `B`). -/
def s179bJ (k c b w d j : ℕ) (r r' : Fin 7) : ℕ :=
  if (r = 2 ∧ r' = 2) ∨ (r = 4 ∧ r' = 4) then j else
    if r = 2 then s179bXs k c b w d r' else s179bXs k c b w d r

/-- **The excess of an outside point for two configurations with the same `S`, `C`, `Z`.** -/
theorem s179b_same_delta (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1)
    (hZ : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) {v : Fin n} (hv : v ∉ s062U ω) {ε : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) {j : ℕ}
    (hj : j ≤ (ω 2 ∪ ω' 2).card) :
    ∑ r : Fin 7, ∑ r' : Fin 7,
        (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card ≤
      (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ j + 3 * (1 - 1 / 2) ^ w +
        4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) (hε 0)
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  -- classes of different kinds are disjoint
  have hcross : ∀ a a' : Fin 5, a ≠ a' → ¬ ((a = 2 ∨ a = 3) ∧ (a' = 2 ∨ a' = 3)) →
      Disjoint (ω a) (ω' a') := by
    intro a a' haa hn
    by_cases ha0 : a = 0
    · subst ha0; rw [h0]; exact hd' 0 a' haa
    by_cases ha0' : a' = 0
    · subst ha0'; rw [← h0]; exact hd a 0 haa
    by_cases ha1 : a = 1
    · subst ha1; rw [h1]; exact hd' 1 a' haa
    by_cases ha1' : a' = 1
    · subst ha1'; rw [← h1]; exact hd a 1 haa
    have key : ∀ a a' : Fin 5, a ≠ a' → ¬ ((a = 2 ∨ a = 3) ∧ (a' = 2 ∨ a' = 3)) → a ≠ 0 →
        a' ≠ 0 → a ≠ 1 → a' ≠ 1 → ((a = 2 ∨ a = 3) ∧ a' = 4) ∨ (a = 4 ∧ (a' = 2 ∨ a' = 3)) := by
      intro a a'; fin_cases a <;> fin_cases a' <;> simp
    have hZ4' : Disjoint (ω' 2 ∪ ω' 3) (ω' 4) :=
      disjoint_union_left.2 ⟨hd' 2 4 (by decide), hd' 3 4 (by decide)⟩
    have hZ4 : Disjoint (ω 2 ∪ ω 3) (ω 4) :=
      disjoint_union_left.2 ⟨hd 2 4 (by decide), hd 3 4 (by decide)⟩
    rcases key a a' haa hn ha0 ha0' ha1 ha1' with ⟨h23 | h23, rfl⟩ | ⟨rfl, h23 | h23⟩ <;>
      subst h23
    · exact Finset.disjoint_of_subset_left (subset_union_left.trans hZ.le) hZ4'
    · exact Finset.disjoint_of_subset_left (subset_union_right.trans hZ.le) hZ4'
    · exact Finset.disjoint_of_subset_right (subset_union_left.trans hZ.ge) hZ4.symm
    · exact Finset.disjoint_of_subset_right (subset_union_right.trans hZ.ge) hZ4.symm
  have hvX : ∀ r, v ∉ (s179breq d ω r).X := fun r h =>
    hv (s062_sub_U ω _ (s179b_X_sub d ω r h))
  set T : Fin 7 → Fin 7 → ℝ := fun r r' =>
    if s179bKey r r' = true then (1 - 1 / 2 : ℝ) ^ s179bJ k c b w d j r r' else 0 with hT
  -- each term
  have hterm : ∀ r r', (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card ≤
      T r r' + ε ^ 2 := by
    intro r r'
    by_cases hk : s179bKey r r' = true
    · have ho : (s179breq d ω r).out = (s179breq d ω' r').out := by
        rw [s179b_outE, s179b_outE]; exact s179b_key_out r r' hk
      rw [s077b_card_HH_same _ _ v ho]
      have hJ : s179bJ k c b w d j r r' ≤ ((s179breq d ω r).X ∪ (s179breq d ω' r').X).card := by
        unfold s179bJ
        split_ifs with h2 h3
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hj
        · rw [← s179b_card_X hω' r']; exact card_le_card subset_union_right
        · rw [← s179b_card_X hω r]; exact card_le_card subset_union_left
      have : (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).X ∪ (s179breq d ω' r').X).card ≤ T r r' := by
        simp only [hT, hk, ite_true]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
      nlinarith [sq_nonneg ε]
    · have hk' : s179bKey r r' = false := by simpa using hk
      have hdisj : Disjoint ((s179breq d ω r).H v) ((s179breq d ω' r').H v) := by
        refine gsm_H_disj _ _ (hvX r) fun ho => ?_
        rw [s179b_outE, s179b_outE] at ho
        obtain ⟨c1, c2⟩ := s179b_key_cls r r' hk' ho
        exact (hcross _ _ c1 c2).mono (s179b_X_sub d ω r) (s179b_X_sub d ω' r')
      have hT0 : T r r' = 0 := by simp only [hT, hk', Bool.false_eq_true, ite_false]
      rw [hT0, zero_add, card_union_of_disjoint hdisj, Req.card_H, Req.card_H,
        s179b_card_X hω, s179b_card_X hω', pow_add, sq]
      exact mul_le_mul (hε r) (hε r') (by positivity) hε0
  calc ∑ r : Fin 7, ∑ r' : Fin 7,
        (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card
      ≤ ∑ r : Fin 7, ∑ r' : Fin 7, (T r r' + ε ^ 2) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => hterm r r'
    _ = (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ j + 3 * (1 - 1 / 2) ^ w +
        4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 := by
        simp only [hT, Fin.sum_univ_seven, s179bKey, s179bJ, s179bXs]
        simp
        ring

/-- `|U ∪ U'| ≤ t + 2d` for two configurations with the same `S`, `C`, `Z`. -/
lemma s179b_same_card_out (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d))
    (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1) (hZ : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) :
    n - s179bt k c b w d - 2 * d ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have hsub : s062U ω ∪ s062U ω' ⊆ s062U ω ∪ ω' 4 := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · exact mem_union_left _ hu
    obtain ⟨a, ha⟩ := s062_mem_U.1 hu
    fin_cases a
    · exact mem_union_left _ (s062_sub_U ω 0 (h0 ▸ ha))
    · exact mem_union_left _ (s062_sub_U ω 1 (h1 ▸ ha))
    · have : u ∈ ω 2 ∪ ω 3 := hZ ▸ mem_union_left _ ha
      rcases mem_union.1 this with h | h
      · exact mem_union_left _ (s062_sub_U ω 2 h)
      · exact mem_union_left _ (s062_sub_U ω 3 h)
    · have : u ∈ ω 2 ∪ ω 3 := hZ ▸ mem_union_right _ ha
      rcases mem_union.1 this with h | h
      · exact mem_union_left _ (s062_sub_U ω 2 h)
      · exact mem_union_left _ (s062_sub_U ω 3 h)
    · exact mem_union_right _ ha
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  rw [s179b_card_U hω, s179b_card4 hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  simp only [s179bt]
  omega

/-- **The pair bound for two configurations with the same `S`, `C`, `Z`.** -/
theorem s179b_same_PB (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1)
    (hZ : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3) {ε δ : ℝ} {j : ℕ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) (hj : j ≤ (ω 2 ∪ ω' 2).card)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ j + 3 * (1 - 1 / 2) ^ w +
        4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 ≤ δ) (he0 : 0 < s179bE k c b w d) :
    s179bPB k c b w d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) *
        2 ^ (k * k + c * k + (b + w) * c + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) *
        (s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
          (1 + δ / s179bE k c b w d ^ 2) ^ n) := by
  set e0 := s179bE k c b w d
  set Vc := univ \ (s062U ω ∪ s062U ω')
  have he1 : e0 ≤ 1 := s179b_e0_le_one
  have hAA := s179b_AA hω hω'
  have hA2 : (2 : ℝ) ^ (s179bA ω ∩ s179bA ω').card ≤
      2 ^ (k * k + c * k + (b + w) * c + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) :=
    pow_le_pow_right₀ (by norm_num) (s179b_same_AA hω h0 h1)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hsum0 : ∀ v, 0 ≤ ∑ r : Fin 7, ∑ r' : Fin 7,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card := fun v =>
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r' _ => by positivity
  have hpt : ∀ v ∈ Vc, e0 ^ 2 + ∑ r : Fin 7, ∑ r' : Fin 7,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card ≤ e0 ^ 2 + δ := by
    intro v hv
    have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
    linarith [s179b_same_delta hω hω' h0 h1 hZ hvU hε hj]
  have hP : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 7, ∑ r' : Fin 7,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card) ≤
      e0 ^ (2 * (n - s179bt k c b w d - 2 * d)) * (1 + δ / e0 ^ 2) ^ n := by
    have hV := s179b_same_card_out hω hω' h0 h1 hZ
    have hVn : Vc.card ≤ n := by simpa using Finset.card_le_univ Vc
    have he2 : 0 < e0 ^ 2 := by positivity
    calc _ ≤ ∏ v ∈ Vc, (e0 ^ 2 + δ) := Finset.prod_le_prod₀ (fun v _ => by
            have := hsum0 v; positivity) hpt
      _ = (e0 ^ 2) ^ Vc.card * (1 + δ / e0 ^ 2) ^ Vc.card := by
          rw [Finset.prod_const, ← mul_pow]; congr 1; field_simp
      _ ≤ (e0 ^ 2) ^ (n - s179bt k c b w d - 2 * d) * (1 + δ / e0 ^ 2) ^ n := by
          have he21 : e0 ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul (pow_le_pow_of_le_one he2.le he21 hV)
            (pow_le_pow_right₀ (by have : 0 ≤ δ / e0 ^ 2 := by positivity
                                   linarith) hVn) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul]
  have hPB : s179bPB k c b w d ω ω' = (1 - 1 / 2 : ℝ) ^ (s179bA ω ∪ s179bA ω').card *
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 7, ∑ r' : Fin 7,
        (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card) := rfl
  rw [hPB]
  have hp0 : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ r : Fin 7, ∑ r' : Fin 7,
      (1 - 1 / 2 : ℝ) ^ ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card) :=
    Finset.prod_nonneg fun v _ => by have := hsum0 v; positivity
  exact mul_le_mul (hAA.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))) hP hp0
    (by positivity)

/-- **The pairs with the same `S`, `C`, `Z` whose choices differ in more than `m₀` points.** -/
theorem s179b_same_far_sum (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {m₀ : ℕ}
    (hm0 : m₀ + 1 ≤ b) {ε δ : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (b + m₀ + 1) +
        3 * (1 - 1 / 2) ^ w + 4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 ≤ δ)
    (he0 : 0 < s179bE k c b w d) :
    ∑ ω' ∈ (s062Cfg n (s179bsz k c b w d)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
        ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ m₀ < (ω 2 \ ω' 2).card), s179bPB k c b w d ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) * 2 ^ (k * k + c * k + (b + w) * c) *
        (s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
          (1 + δ / s179bE k c b w d ^ 2) ^ n) * ((b + w).choose b : ℝ) *
        ∑ j ∈ range (2 * d + 1), ((2 * d).choose j : ℝ) *
          (((n - 2 * d : ℕ) : ℝ) ^ (2 * d - j) / (2 * d - j).factorial) *
            2 ^ ((b - (m₀ + 1)) * j) := by
  classical
  set T := (s062Cfg n (s179bsz k c b w d)).filter (fun ω' => ω' 0 = ω 0 ∧ ω' 1 = ω 1 ∧
    ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3 ∧ m₀ < (ω 2 \ ω' 2).card)
  set K := (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) * 2 ^ (k * k + c * k + (b + w) * c) *
    (s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
      (1 + δ / s179bE k c b w d ^ 2) ^ n)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hK : 0 ≤ K := by
    have := he0.le
    have h1 : 0 ≤ s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) := pow_nonneg this _
    have h2 : 0 ≤ (1 + δ / s179bE k c b w d ^ 2) ^ n := pow_nonneg (by positivity) _
    positivity
  set a := b - (m₀ + 1)
  -- each term
  have hterm : ∀ ω' ∈ T, s179bPB k c b w d ω ω' ≤ K * 2 ^ (a * (ω 4 ∩ ω' 4).card) := by
    intro ω' hω'
    obtain ⟨hc, e0, e1, eZ, hm⟩ := mem_filter.1 hω'
    have hP1 := card_sdiff_add_card_inter (ω 2) (ω' 2)
    have hP2 : (ω 2 ∪ ω' 2).card = (ω 2 \ ω' 2).card + b := by
      rw [← card_sdiff_add_card, s179b_card2 hc]
    rw [s179b_card2 hω] at hP1
    refine (s179b_same_PB hω hc e0.symm e1.symm eZ.symm hε (j := b + m₀ + 1) (by omega) hδ
      he0).trans ?_
    have hi : (ω 2 ∩ ω' 2).card ≤ a := by omega
    have h2 : (2 : ℝ) ^ (k * k + c * k + (b + w) * c + (ω 2 ∩ ω' 2).card * (ω 4 ∩ ω' 4).card) ≤
        2 ^ (k * k + c * k + (b + w) * c) * 2 ^ (a * (ω 4 ∩ ω' 4).card) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
    have : 0 ≤ s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
        (1 + δ / s179bE k c b w d ^ 2) ^ n :=
      mul_nonneg (pow_nonneg he0.le _) (pow_nonneg (by have := he0.le; positivity) _)
    calc _ ≤ (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) *
          (2 ^ (k * k + c * k + (b + w) * c) * 2 ^ (a * (ω 4 ∩ ω' 4).card)) *
          (s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
            (1 + δ / s179bE k c b w d ^ 2) ^ n) := by gcongr
      _ = _ := by simp only [K]; ring
  -- the injection `ω' ↦ (B', D')`
  have hinj : Set.InjOn (fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) T := by
    intro ω₁ h₁ ω₂ h₂ he
    obtain ⟨hc₁, a0, a1, aZ, -⟩ := mem_filter.1 h₁
    obtain ⟨hc₂, b0, b1, bZ, -⟩ := mem_filter.1 h₂
    have e2 : ω₁ 2 = ω₂ 2 := congrArg Prod.fst he
    have e4 : ω₁ 4 = ω₂ 4 := congrArg Prod.snd he
    have e3 : ω₁ 3 = ω₂ 3 := by
      have hd₁ := (s062_mem_cfg.1 hc₁).2 2 3 (by decide)
      have hd₂ := (s062_mem_cfg.1 hc₂).2 2 3 (by decide)
      rw [← union_sdiff_cancel_left hd₁, ← union_sdiff_cancel_left hd₂, aZ, bZ, e2]
    funext x
    fin_cases x
    · exact a0.trans b0.symm
    · exact a1.trans b1.symm
    · exact e2
    · exact e3
    · exact e4
  have hmaps : T.image (fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) ⊆
      powersetCard b (ω 2 ∪ ω 3) ×ˢ powersetCard (2 * d) univ := by
    intro y hy
    obtain ⟨ω', hω', rfl⟩ := mem_image.1 hy
    obtain ⟨hc, -, -, eZ, -⟩ := mem_filter.1 hω'
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, s179b_card2 hc⟩,
      mem_powersetCard.2 ⟨subset_univ _, s179b_card4 hc⟩⟩
    intro u hu
    have : u ∈ ω' 2 ∪ ω' 3 := mem_union_left _ hu
    rwa [eZ] at this
  set F : Finset (Fin n) × Finset (Fin n) → ℝ := fun y => K * (2 : ℝ) ^ (a * (ω 4 ∩ y.2).card)
    with hF
  have h1 : ∑ ω' ∈ T, s179bPB k c b w d ω ω' ≤
      ∑ ω' ∈ T, F ((fun ω' : Fin 5 → Finset (Fin n) => (ω' 2, ω' 4)) ω') :=
    Finset.sum_le_sum hterm
  rw [← Finset.sum_image hinj] at h1
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hmaps (f := F) fun _ _ _ => by
    simp only [hF]; positivity
  have h3 : ∑ y ∈ powersetCard b (ω 2 ∪ ω 3) ×ˢ powersetCard (2 * d) univ, F y =
      ((b + w).choose b : ℝ) * (K * ∑ D' ∈ powersetCard (2 * d) (univ : Finset (Fin n)),
        (2 : ℝ) ^ (a * (ω 4 ∩ D').card)) := by
    rw [Finset.sum_product]
    simp only [hF]
    rw [Finset.sum_const, card_powersetCard, s179b_cardZ hω, nsmul_eq_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
  have h4 := s077b_sum_D (ω 4) (s179b_card4 hω) a (n := n)
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hK)
    (Nat.cast_nonneg ((b + w).choose b) : (0 : ℝ) ≤ (b + w).choose b)
  calc _ ≤ _ := h1.trans (h2.trans (h3.le.trans h5))
    _ = _ := by ring

/-! ## Close pairs -/

/-- The shared arrows of `A` and `S' × S'`. -/
lemma s179b_card_AS (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {S' : Finset (Fin n)}
    (hS' : S'.card = k) :
    (s179bA ω ∩ S' ×ˢ S').card ≤ (ω 0 ∩ S').card * (ω 0 ∩ S').card +
      (S' \ ω 0 ∩ ω 1).card * (ω 0 ∩ S').card +
      (S' \ ω 0 ∩ (ω 2 ∪ ω 3)).card * (k - (ω 0 ∩ S').card) := by
  have dj := fun {a a'} (h : a ≠ a') {u} (hu : u ∈ ω a) => s179b_dj hω h hu
  set T := S' \ ω 0
  set I := ω 0 ∩ S'
  set Y := T ∩ (ω 2 ∪ ω 3)
  have hT : T.card = k - I.card := by
    have := card_sdiff_add_card_inter S' (ω 0)
    rw [inter_comm] at this
    simp only [T, I]; omega
  have hsub : s179bA ω ∩ S' ×ˢ S' ⊆ I ×ˢ I ∪ (T ∩ ω 1) ×ˢ I ∪ Y ×ˢ T := by
    rintro ⟨u, v⟩ h
    rw [mem_inter, s179b_mem_A, mem_product] at h
    obtain ⟨hA, hu, hv⟩ := h
    simp only [I, T, Y, mem_union, mem_product, mem_inter, mem_sdiff]
    rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1 | a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl (Or.inl ⟨⟨a1, hu⟩, a2, hv⟩)
    · exact Or.inl (Or.inr ⟨⟨⟨hu, dj (by decide) a1⟩, a1⟩, a2, hv⟩)
    · exact Or.inr ⟨⟨⟨hu, dj (by decide) a1⟩, Or.inl a1⟩, hv, dj (by decide) a2⟩
    · exact Or.inr ⟨⟨⟨hu, dj (by decide) a1⟩, Or.inr a1⟩, hv, dj (by decide) a2⟩
    · exact Or.inr ⟨⟨⟨hu, dj (by decide) a1⟩, Or.inl a1⟩, hv, dj (by decide) a2⟩
  calc (s179bA ω ∩ S' ×ˢ S').card ≤ (I ×ˢ I ∪ (T ∩ ω 1) ×ˢ I ∪ Y ×ˢ T).card := card_le_card hsub
    _ ≤ (I ×ˢ I).card + ((T ∩ ω 1) ×ˢ I).card + (Y ×ˢ T).card := by
        refine (card_union_le _ _).trans ?_
        have := card_union_le (I ×ˢ I) ((T ∩ ω 1) ×ˢ I)
        omega
    _ = I.card * I.card + (T ∩ ω 1).card * I.card + Y.card * T.card := by
        simp only [card_product]
    _ = _ := by rw [hT]

/-- **One configuration and a close `k`-set** (the close bound `s179bCB`). -/
theorem s179b_CB_le (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    {S' : Finset (Fin n)} (hS' : S'.card = k) :
    s179bCB k c b w d ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s179bα k c b w d * (1 - 1 / 2) ^ (k * k) *
        s179bE k c b w d ^ (n - s179bt k c b w d - k) *
        2 ^ ((ω 0 ∩ S').card * (ω 0 ∩ S').card) *
        ∏ v ∈ S' \ ω 0, ((if v ∈ ω 1 then (2 : ℝ) ^ (ω 0 ∩ S').card else 1) *
          (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - (ω 0 ∩ S').card) else 1)) := by
  set i := (ω 0 ∩ S').card
  set T := S' \ ω 0
  have he0 : 0 ≤ s179bE k c b w d := s179b_e0_nonneg
  have he1 : s179bE k c b w d ≤ 1 := s179b_e0_le_one
  have hAS := s179b_card_AS hω hS'
  have e := card_union_add_card_inter (s179bA ω) (S' ×ˢ S')
  rw [s179b_card_A hω, card_product, hS'] at e
  have hq := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s179bA ω ∪ S' ×ˢ S').card) (b := s179bα k c b w d + k * k)
    (d := (s179bA ω ∩ S' ×ˢ S').card) (by simp only [s179bα]; omega)
  rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, pow_add] at hq
  have h2 : (2 : ℝ) ^ (s179bA ω ∩ S' ×ˢ S').card ≤ 2 ^ (i * i) *
      ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
        (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 1)) := by
    rw [Finset.prod_mul_distrib, s077b_prod_ite, s077b_prod_ite, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) (hAS.trans (le_of_eq ?_))
    simp only [T, i, inter_comm (S' \ ω 0)]
    ring
  have hout : n - s179bt k c b w d - k ≤ (univ \ (s062U ω ∪ S')).card := by
    have h := card_union_le (s062U ω) S'
    rw [s179b_card_U hω, hS'] at h
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    simp only [s179bt]
    omega
  have hpe : s179bE k c b w d ^ (univ \ (s062U ω ∪ S')).card ≤
      s179bE k c b w d ^ (n - s179bt k c b w d - k) := pow_le_pow_of_le_one he0 he1 hout
  unfold s179bCB
  have hP : 0 ≤ ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
      (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 1)) :=
    Finset.prod_nonneg fun v _ => by split_ifs <;> positivity
  calc (1 - 1 / 2 : ℝ) ^ (s179bA ω ∪ S' ×ˢ S').card *
        s179bE k c b w d ^ (univ \ (s062U ω ∪ S')).card
      ≤ ((1 - 1 / 2 : ℝ) ^ s179bα k c b w d * (1 - 1 / 2) ^ (k * k) *
          (2 ^ (i * i) * ∏ v ∈ T, ((if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
            (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 1)))) *
          s179bE k c b w d ^ (n - s179bt k c b w d - k) := by
        refine mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hpe
          (pow_nonneg he0 _) (by positivity)
    _ = _ := by ring

/-- **The close pairs, summed over the `k`-sets.** -/
theorem s179b_close_sum (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (i₁ : ℕ) :
    ∑ S' ∈ powersetCard k univ with i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S', s179bCB k c b w d ω S' ≤
      (1 - 1 / 2 : ℝ) ^ s179bα k c b w d * (1 - 1 / 2) ^ (k * k) *
        s179bE k c b w d ^ (n - s179bt k c b w d - k) * s077bSigC n k c (b + w) 0 i₁ := by
  classical
  set K0 := (1 - 1 / 2 : ℝ) ^ s179bα k c b w d * (1 - 1 / 2) ^ (k * k) *
    s179bE k c b w d ^ (n - s179bt k c b w d - k)
  have hK0 : 0 ≤ K0 := by
    have := pow_nonneg (s179b_e0_nonneg (k := k) (c := c) (b := b) (w := w) (d := d))
      (n - s179bt k c b w d - k)
    positivity
  have hS0 := s179b_card0 hω
  unfold s077bSigC
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => (ω 0 ∩ S').card) (t := Ioo i₁ k)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set wt : Fin n → ℝ := fun v => (if v ∈ ω 1 then (2 : ℝ) ^ i else 1) *
      (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 1) with hw
    have hw0 : ∀ v, 0 ≤ wt v := fun v => by simp only [hw]; split_ifs <;> positivity
    have hterm : ∀ S' ∈ (powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
        ω 0 ≠ S') |>.filter (fun S' => (ω 0 ∩ S').card = i),
        s179bCB k c b w d ω S' ≤ K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, wt v) := by
      intro S' hS'
      obtain ⟨hS'1, hS'i⟩ := mem_filter.1 hS'
      have hS'k : S'.card = k := (mem_powersetCard.1 (mem_filter.1 hS'1).1).2
      have := s179b_CB_le hω hS'k
      rw [hS'i] at this
      refine this.trans (le_of_eq ?_)
      simp only [K0, hw]; ring
    have hmeet := s062_sum_meet_le (i := i) (ω 0) hS0 wt hw0
    have hsub : ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
        ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i) ⊆
        (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (ω 0 ∩ S').card = i) := by
      intro S' h
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
    have hsumw : ∑ v ∈ univ \ ω 0, wt v ≤
        (n : ℝ) + c * 2 ^ i + (((b + w : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * 2 ^ (k - i) := by
      have hle : ∀ v, wt v ≤ 1 + (if v ∈ ω 1 then (2 : ℝ) ^ i else 0) +
          (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 0) := by
        intro v
        simp only [hw]
        by_cases h1 : v ∈ ω 1
        · have : v ∉ ω 2 ∪ ω 3 := by
            simp only [mem_union, not_or]
            exact ⟨s179b_dj hω (by decide) h1, s179b_dj hω (by decide) h1⟩
          simp only [h1, this, ite_true, ite_false, mul_one]; linarith
        · simp only [h1, ite_false, one_mul]
          split_ifs <;> linarith [(by positivity : (0 : ℝ) ≤ 2 ^ (k - i))]
      calc ∑ v ∈ univ \ ω 0, wt v ≤ ∑ v, wt v :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw0 v
        _ ≤ ∑ v, (1 + (if v ∈ ω 1 then (2 : ℝ) ^ i else 0) +
            (if v ∈ ω 2 ∪ ω 3 then (2 : ℝ) ^ (k - i) else 0)) :=
            Finset.sum_le_sum fun v _ => hle v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
              Finset.sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, sum_const,
              card_univ, Fintype.card_fin, s179b_card1 hω, s179b_cardZ hω]
            simp only [nsmul_eq_mul, mul_one]; push_cast; ring
    calc ∑ S' ∈ ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
          ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i), s179bCB k c b w d ω S'
        ≤ ∑ S' ∈ ((powersetCard k univ).filter (fun S' => i₁ < (ω 0 ∩ S').card ∧
          ω 0 ≠ S')).filter (fun S' => (ω 0 ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, wt v) := Finset.sum_le_sum hterm
      _ ≤ ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (ω 0 ∩ S').card = i),
            K0 * (2 ^ (i * i) * ∏ v ∈ S' \ ω 0, wt v) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ =>
            mul_nonneg hK0 (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => hw0 v))
      _ = K0 * (2 ^ (i * i) * ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun S' => (ω 0 ∩ S').card = i), ∏ v ∈ S' \ ω 0, wt v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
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
