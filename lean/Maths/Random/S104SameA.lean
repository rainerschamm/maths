import Maths.Random.S104Elow

/-!
# S104, part 12: the pair bound for two configurations with the same seed

For two configurations `ω, ω'` with `S' = S`, `C' = C`, `B' = B` (which two good configurations
with the same seed have, `s104_same_CB`):
* `s104_same_AA`: `|A ∩ A'| ≤ k² + ck + cb + |P ∩ P'| |R ∩ R'| + |D ∩ D'| |E ∩ E'|`;
* `s104_same_delta`: at a point outside `U ∪ U'`, the sum over the `64` pairs of requirements of
  `q^{|H ∪ H'|}` is at most `q^k + 2q^c + 2q^{|P ∪ P'|} + 2q^{|D ∪ D'|} + 3q^e + 64ε²`. The two
  cross pairs `(D,out)/(E',out)` and `(E,out)/(D',out)` (the sets `D` and `E'` may meet) are
  bounded by `q^e` only; since `n q^e ≤ 1` this costs a factor `e²` and is harmless;
* `s104_same_card_out`: `|U ∪ U'| ≤ t + r + e`;
* `s104_same_PB`: `Pr(G_ω ∧ G_ω') ≤ q^{2α} 2^{|A ∩ A'|} e₀^{2(n - t - r - e)} (1 + δ/e₀²)^n`.
-/

namespace Modal.S104

open Finset Modal Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ} {k c m b d r e : ℕ} {ω ω' : Fin 7 → Finset (Fin n)}

/-- The two cross pairs of requirements, `(D,out)/(E',out)` and `(E,out)/(D',out)`. -/
abbrev s104Cross (r r' : Fin 8) : Prop := (r = 5 ∧ r' = 7) ∨ (r = 7 ∧ r' = 5)

lemma s104_cross_card : ((univ : Finset (Fin 8 × Fin 8)).filter
    fun rs => s104Cross rs.1 rs.2).card = 2 := by decide

/-- Two different requirements in the same direction, other than the cross pairs. -/
lemma s104_key : ∀ r r' : Fin 8, r ≠ r' → (s104rq r).2 = (s104rq r').2 → ¬ s104Cross r r' →
    (s104rq r).1 ≠ (s104rq r').1 ∧ ((s104rq r).1 = 0 ∨ (s104rq r).1 = 1 ∨ (s104rq r').1 = 0 ∨
      (s104rq r').1 = 1 ∨ ((s104rq r).1 = 2 ∧ ((s104rq r').1 = 4 ∨ (s104rq r').1 = 6)) ∨
      (((s104rq r).1 = 4 ∨ (s104rq r).1 = 6) ∧ (s104rq r').1 = 2)) := by decide

lemma s104_card_H1 (ω : Fin 7 → Finset (Fin n)) (v : Fin n) (r : Fin 8) :
    (s062H s104rq ω v r).card = (ω (s104rq r).1).card := by
  unfold s062H; split_ifs <;> simp

lemma s104_card_HH (ω ω' : Fin 7 → Finset (Fin n)) (v : Fin n) (r : Fin 8) :
    (s062H s104rq ω v r ∪ s062H s104rq ω' v r).card =
      (ω (s104rq r).1 ∪ ω' (s104rq r).1).card := by
  unfold s062H
  split_ifs
  · rw [← product_union, card_product, card_singleton, one_mul]
  · rw [← union_product, card_product, card_singleton, mul_one]

section same

variable (hω : ω ∈ s062Cfg n (s104sz k c m b d r e))
  (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e))
  (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1) (hB : ω 2 ∪ ω 3 = ω' 2 ∪ ω' 3)
include hω hω' h0 h1 hB

/-- **The coinciding forbidden arrows of two configurations with the same `S`, `C`, `B`.** -/
theorem s104_same_AA :
    (hmb : m ≤ b) → (s104A ω ∩ s104A ω').card ≤ k * k + c * k + c * b +
      (ω 2 ∩ ω' 2).card * ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card +
      (ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card := by
  intro hmb
  classical
  have hc := s104_card hω
  set L0 := ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ ω 1 ×ˢ (ω 2 ∪ ω 3)
  set M := (ω 2 ∩ ω' 2) ×ˢ ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5))
  set T := (ω 4 ∩ ω' 4) ×ˢ (ω 6 ∩ ω' 6)
  have hsub : s104A ω ∩ s104A ω' ⊆ L0 ∪ M ∪ T := by
    rintro ⟨u, v⟩ hi
    obtain ⟨hA, hA'⟩ := mem_inter.1 hi
    rw [s104_mem_A] at hA hA'
    simp only [L0, M, T, mem_union, mem_product, mem_inter]
    rcases hA with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hu, hv⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hu, hv⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hu, hv⟩))
    · rcases hA' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · exact absurd (h0 ▸ hu') (s104_dj hω (show (2 : Fin 7) ≠ 0 by decide) hu)
      · exact absurd (h1 ▸ hu') (s104_dj hω (show (2 : Fin 7) ≠ 1 by decide) hu)
      · exact absurd (h1 ▸ hu') (s104_dj hω (show (2 : Fin 7) ≠ 1 by decide) hu)
      · exact Or.inl (Or.inr ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩)
      · have : u ∈ ω' 2 ∪ ω' 3 := hB ▸ mem_union_left _ hu
        rcases mem_union.1 this with h | h
        · exact absurd hu' (s104_dj hω' (show (2 : Fin 7) ≠ 4 by decide) h)
        · exact absurd hu' (s104_dj hω' (show (3 : Fin 7) ≠ 4 by decide) h)
    · rcases hA' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · exact absurd (h0 ▸ hu') (s104_dj hω (show (4 : Fin 7) ≠ 0 by decide) hu)
      · exact absurd (h1 ▸ hu') (s104_dj hω (show (4 : Fin 7) ≠ 1 by decide) hu)
      · exact absurd (h1 ▸ hu') (s104_dj hω (show (4 : Fin 7) ≠ 1 by decide) hu)
      · have : u ∈ ω 2 ∪ ω 3 := hB.symm ▸ mem_union_left _ hu'
        rcases mem_union.1 this with h | h
        · exact absurd hu (s104_dj hω (show (2 : Fin 7) ≠ 4 by decide) h)
        · exact absurd hu (s104_dj hω (show (3 : Fin 7) ≠ 4 by decide) h)
      · exact Or.inr ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩
  have hL0 : L0.card ≤ k * k + c * k + c * b := by
    have hB' : (ω 2 ∪ ω 3).card ≤ b := by
      refine (card_union_le _ _).trans ?_
      rw [hc, hc]
      simp only [s104sz, Matrix.cons_val]
      omega
    refine (card_union_le _ _).trans ?_
    refine Nat.add_le_add ((card_union_le _ _).trans ?_) ?_
    · rw [card_product, card_product, hc, hc]
      simp [s104sz]
    · rw [card_product, hc]
      simpa [s104sz] using Nat.mul_le_mul_left c hB'
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  rw [card_product (ω 2 ∩ ω' 2), card_product (ω 4 ∩ ω' 4)]
  omega

/-- Classes of different kinds are disjoint across the two configurations. -/
lemma s104_same_cross {a a' : Fin 7} (haa : a ≠ a')
    (h : a = 0 ∨ a = 1 ∨ a' = 0 ∨ a' = 1 ∨ (a = 2 ∧ (a' = 4 ∨ a' = 6)) ∨
      ((a = 4 ∨ a = 6) ∧ a' = 2)) : Disjoint (ω a) (ω' a') := by
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  rcases h with rfl | rfl | rfl | rfl | ⟨rfl, h⟩ | ⟨h, rfl⟩
  · rw [h0]; exact hd' 0 a' haa
  · rw [h1]; exact hd' 1 a' haa
  · rw [← h0]; exact hd a 0 haa
  · rw [← h1]; exact hd a 1 haa
  · refine Finset.disjoint_of_subset_left (subset_union_left.trans hB.le) ?_
    rcases h with rfl | rfl
    · exact disjoint_union_left.2 ⟨hd' 2 4 (by decide), hd' 3 4 (by decide)⟩
    · exact disjoint_union_left.2 ⟨hd' 2 6 (by decide), hd' 3 6 (by decide)⟩
  · refine Finset.disjoint_of_subset_right (subset_union_left.trans hB.ge) ?_
    rcases h with rfl | rfl
    · exact (disjoint_union_left.2 ⟨hd 2 4 (by decide), hd 3 4 (by decide)⟩).symm
    · exact (disjoint_union_left.2 ⟨hd 2 6 (by decide), hd 3 6 (by decide)⟩).symm

/-- **The excess of an outside point** for two configurations with the same `S`, `C`, `B`.
The cross pairs `(D,out)/(E',out)` and `(E,out)/(D',out)` are bounded by `q^e`. -/
theorem s104_same_delta {v : Fin n} (hv : v ∉ s062U ω) {ε : ℝ}
    (hε : ∀ j, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq j).1 ≤ ε) :
    ∑ rs : Fin 8 × Fin 8,
        (1 - 1 / 2 : ℝ) ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card ≤
      (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        2 * (1 - 1 / 2) ^ (ω 4 ∪ ω' 4).card + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 ≤ q := by norm_num [hq]
  have hq1 : q ≤ 1 := by norm_num [hq]
  have hε0 : 0 ≤ ε := le_trans (by positivity) (hε 0)
  have hc := s104_card hω
  have hc' := s104_card hω'
  set D : Fin 8 → ℝ := fun r => q ^ (ω (s104rq r).1 ∪ ω' (s104rq r).1).card
  have hterm : ∀ rs : Fin 8 × Fin 8,
      q ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card ≤
        (if rs.1 = rs.2 then D rs.1 else 0) + (if s104Cross rs.1 rs.2 then q ^ e else 0) +
          ε ^ 2 := by
    rintro ⟨r, r'⟩
    dsimp only
    have hpos : ∀ j : ℕ, 0 ≤ q ^ j := fun j => pow_nonneg hq0 j
    by_cases hrr : r = r'
    · subst hrr
      have : q ^ (s062H s104rq ω v r ∪ s062H s104rq ω' v r).card = D r := by
        simp only [D, s104_card_HH]
      rw [show (if r = r then D r else 0) = D r from by simp, this]
      have : 0 ≤ (if s104Cross r r then q ^ e else 0) := by split_ifs <;> simp [hpos]
      nlinarith [sq_nonneg ε]
    rw [show (if r = r' then D r else 0) = 0 from by simp [hrr], zero_add]
    by_cases hx : s104Cross r r'
    · rw [show (if s104Cross r r' then q ^ e else 0) = q ^ e from by simp [hx]]
      have : q ^ (s062H s104rq ω v r ∪ s062H s104rq ω' v r').card ≤ q ^ e := by
        refine pow_le_pow_of_le_one hq0 hq1 ?_
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine le_trans ?_ (card_le_card subset_union_right)
          rw [s104_card_H1, hc']; simp [s104rq, s104sz]
        · refine le_trans ?_ (card_le_card subset_union_left)
          rw [s104_card_H1, hc]; simp [s104rq, s104sz]
      nlinarith [sq_nonneg ε]
    rw [show (if s104Cross r r' then q ^ e else 0) = 0 from by simp [hx], zero_add]
    have hdisj : Disjoint (s062H s104rq ω v r) (s062H s104rq ω' v r') := by
      have hvX : v ∉ (s104req ω r).X := by
        rw [(s104_req_X ω r).1]; exact fun h => hv (s062_sub_U ω _ h)
      have := gsm_H_disj (s104req ω r) (s104req ω' r') hvX fun ho => by
        rw [(s104_req_X ω r).1, (s104_req_X ω' r').1]
        rw [(s104_req_X ω r).2, (s104_req_X ω' r').2] at ho
        obtain ⟨hne, hcase⟩ := s104_key r r' hrr ho hx
        exact s104_same_cross hω hω' h0 h1 hB hne hcase
      rwa [s104_H_eq, s104_H_eq] at this
    rw [card_union_of_disjoint hdisj, s104_card_H1, s104_card_H1, hc, hc', pow_add, sq]
    exact mul_le_mul (hε r) (hε r') (by positivity) hε0
  have hdiag : ∑ r : Fin 8, D r ≤ q ^ k + 2 * q ^ c + 2 * q ^ (ω 2 ∪ ω' 2).card +
      2 * q ^ (ω 4 ∪ ω' 4).card + q ^ e := by
    simp only [D, Fin.sum_univ_eight]
    have e0 : (ω (s104rq 0).1 ∪ ω' (s104rq 0).1).card = k := by
      show (ω 0 ∪ ω' 0).card = k
      rw [← h0, union_self, hc]; rfl
    have e1 : (ω (s104rq 1).1 ∪ ω' (s104rq 1).1).card = c := by
      show (ω 1 ∪ ω' 1).card = c
      rw [← h1, union_self, hc]; rfl
    have e2 : (ω (s104rq 2).1 ∪ ω' (s104rq 2).1).card = c := e1
    have e3 : (ω (s104rq 3).1 ∪ ω' (s104rq 3).1).card = (ω 2 ∪ ω' 2).card := rfl
    have e4 : (ω (s104rq 4).1 ∪ ω' (s104rq 4).1).card = (ω 2 ∪ ω' 2).card := rfl
    have e5 : (ω (s104rq 5).1 ∪ ω' (s104rq 5).1).card = (ω 4 ∪ ω' 4).card := rfl
    have e6 : (ω (s104rq 6).1 ∪ ω' (s104rq 6).1).card = (ω 4 ∪ ω' 4).card := rfl
    have e7 : q ^ (ω (s104rq 7).1 ∪ ω' (s104rq 7).1).card ≤ q ^ e := by
      refine pow_le_pow_of_le_one hq0 hq1 ?_
      show e ≤ (ω 6 ∪ ω' 6).card
      refine le_trans ?_ (card_le_card subset_union_left)
      rw [hc]; rfl
    rw [e0, e1, e2, e3, e4, e5, e6]
    linarith
  have hcross : ∑ rs : Fin 8 × Fin 8, (if s104Cross rs.1 rs.2 then q ^ e else 0) = 2 * q ^ e := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, s104_cross_card, nsmul_eq_mul]
    norm_num
  calc ∑ rs : Fin 8 × Fin 8, q ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card
      ≤ ∑ rs : Fin 8 × Fin 8, ((if rs.1 = rs.2 then D rs.1 else 0) +
          (if s104Cross rs.1 rs.2 then q ^ e else 0) + ε ^ 2) := sum_le_sum fun rs _ => hterm rs
    _ = ∑ r : Fin 8, D r + 2 * q ^ e + 64 * ε ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, hcross, sum_const, card_univ]
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
    _ ≤ _ := by linarith

/-- `|U ∪ U'| ≤ t + r + e`. -/
lemma s104_same_card_out (hmb : m ≤ b) (hdr : d ≤ r) :
    n - (k + c + b + r + e) - (r + e) ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have hsub : s062U ω ∪ s062U ω' ⊆ s062U ω ∪ ((ω' 4 ∪ ω' 5) ∪ ω' 6) := by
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
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ ha))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ ha))
    · exact mem_union_right _ (mem_union_right _ ha)
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := (card_union_le (ω' 4 ∪ ω' 5) (ω' 6)).trans
    (Nat.add_le_add_right (card_union_le (ω' 4) (ω' 5)) _)
  have hc' := s104_card hω'
  rw [s104_card_U hmb hdr hω] at h2
  rw [hc', hc', hc'] at h3
  simp only [s104sz, Matrix.cons_val] at h3
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **The pair bound for two configurations with the same `S`, `C`, `B`.** -/
theorem s104_same_PB (hmb : m ≤ b) (hdr : d ≤ r) {ε δ : ℝ}
    (hε : ∀ j, (1 - 1 / 2 : ℝ) ^ s104sz k c m b d r e (s104rq j).1 ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (ω 2 ∪ ω' 2).card +
        2 * (1 - 1 / 2) ^ (ω 4 ∪ ω' 4).card + 3 * (1 - 1 / 2) ^ e + 64 * ε ^ 2 ≤ δ)
    (he0 : 0 < s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq) :
    pr (1 / 2) (fun x => s104G ω x ∧ s104G ω' x) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
        2 ^ (k * k + c * k + c * b +
          (ω 2 ∩ ω' 2).card * ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card +
          (ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) *
        (s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^
            (2 * (n - (k + c + b + r + e) - (r + e))) *
          (1 + δ / s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq ^ 2) ^ n) := by
  classical
  set e0 := s062e0 (1 - 1 / 2) (s104sz k c m b d r e) s104rq
  set Vc := univ \ (s062U ω ∪ s062U ω')
  have he1 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hpr := s062_pr_pair_le (p := 1 / 2) (by norm_num) (by norm_num) hω hω' s104_rq_inj
    (A := s104A) (s104_valid ω).neg_sub (s104_valid ω').neg_sub
    (G := s104G ω) (G' := s104G ω')
    (fun x h i hi => by obtain ⟨u, v⟩ := i; exact s104_neg h hi)
    (fun x h v hv => s104_good_E h hv)
    (fun x h i hi => by obtain ⟨u, v⟩ := i; exact s104_neg h hi)
    (fun x h v hv => s104_good_E h hv)
  refine hpr.trans ?_
  -- the forbidden arrows
  have hAA := s104_same_AA hω hω' h0 h1 hB hmb
  have hα := s104_card_A hmb hdr hω
  have hα' := s104_card_A hmb hdr hω'
  have hUI := card_union_add_card_inter (s104A ω) (s104A ω')
  have hA : (1 - 1 / 2 : ℝ) ^ (s104A ω ∪ s104A ω').card ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
        2 ^ (k * k + c * k + c * b +
          (ω 2 ∩ ω' 2).card * ((ω 4 ∪ ω 5) ∩ (ω' 4 ∪ ω' 5)).card +
          (ω 4 ∩ ω' 4).card * (ω 6 ∩ ω' 6).card) := by
    have e1 : (1 - 1 / 2 : ℝ) ^ (s104A ω ∪ s104A ω').card =
        (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * r + d * e)) *
          2 ^ (s104A ω ∩ s104A ω').card := by
      have : 2 * (k * k + c * k + c * b + m * r + d * e) =
          (s104A ω ∪ s104A ω').card + (s104A ω ∩ s104A ω').card := by omega
      rw [this, pow_add, mul_assoc, ← mul_pow]; norm_num
    rw [e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hAA) (by positivity)
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hnn : ∀ v, 0 ≤ ∑ rs : Fin 8 × Fin 8,
      (1 - 1 / 2 : ℝ) ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card :=
    fun v => sum_nonneg fun _ _ => by positivity
  have hpt : ∀ v ∈ Vc, e0 ^ 2 + ∑ rs : Fin 8 × Fin 8,
      (1 - 1 / 2 : ℝ) ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card ≤ e0 ^ 2 + δ := by
    intro v hv
    have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
    linarith [s104_same_delta hω hω' h0 h1 hB hvU hε]
  have hP : ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 8 × Fin 8,
      (1 - 1 / 2 : ℝ) ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card) ≤
      e0 ^ (2 * (n - (k + c + b + r + e) - (r + e))) * (1 + δ / e0 ^ 2) ^ n := by
    have hV := s104_same_card_out hω hω' h0 h1 hB hmb hdr
    have hVn : Vc.card ≤ n := by simpa using Finset.card_le_univ Vc
    have he2 : 0 < e0 ^ 2 := by positivity
    calc _ ≤ ∏ v ∈ Vc, (e0 ^ 2 + δ) := Finset.prod_le_prod₀ (fun v _ => by
            have := hnn v; positivity) hpt
      _ = (e0 ^ 2) ^ Vc.card * (1 + δ / e0 ^ 2) ^ Vc.card := by
          rw [Finset.prod_const, ← mul_pow]; congr 1; field_simp
      _ ≤ (e0 ^ 2) ^ (n - (k + c + b + r + e) - (r + e)) * (1 + δ / e0 ^ 2) ^ n := by
          have he21 : e0 ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul (pow_le_pow_of_le_one he2.le he21 hV)
            (pow_le_pow_right₀ (by have : 0 ≤ δ / e0 ^ 2 := by positivity
                                   linarith) hVn) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul]
  have hp0 : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin 8 × Fin 8,
      (1 - 1 / 2 : ℝ) ^ (s062H s104rq ω v rs.1 ∪ s062H s104rq ω' v rs.2).card) :=
    prod_nonneg fun v _ => by have := hnn v; positivity
  exact mul_le_mul hA hP hp0 (by positivity)

end same

end Modal.S104
