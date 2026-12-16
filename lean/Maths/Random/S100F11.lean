import Maths.Statements.S100
import Maths.Statements.S005

/-!
# Lemma 101(b): frame 11 satisfies (Y) — the bound for one `n`

Statement file `101-three-joins-present.md`, "(Y) for frame 11"; monograph chapter 7.

Frame 11 (`pattern2 11`): `y₁ = some 0`, `y₂ = some 1`, all arrows but `y₂ → y₁`. A partition
is a set `S = P_{y₁}` whose points all send an arrow into `S`, `C = Z(S) = P_{y₂}`, and every
point sends an arrow into `C`.

`s100f11_pr_not_H_le`: for a set `U`, a `k`-set `S ⊆ V \ U` (`k ≥ 1`), `m ≥ 1` and `β ≥ k`,
`Pr(¬H^β_U) ≤ k q^k + |U| q^k + 2^m (1 - q^k/2)^{n-k} + n q^k/(β - k + 1) + n q^m`: the five
failure events of the book (a point of `S` sends no arrow into `S`; a point of `U` lies in
`Z(S)`; `|Z(S) \ S| < m`; `|Z(S)| > β - k` (Markov); some point sends no arrow into `Z(S)`, by
conditioning on the arrows that end in `S`).
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

variable {n : ℕ} {p : ℝ}

/-- `Z(S)`: the points that send no arrow into `S`. -/
def s100Zs (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun w => ∀ v ∈ S, x (w, v) = false

lemma s100_frame11_nR (c t : Fin 2) : ¬ pattern2 11 (some c) (some t) ↔ c = 1 ∧ t = 0 := by
  fin_cases c <;> fin_cases t <;> simp [pattern2] <;> decide

lemma s100_pr_row_false (S : Finset (Fin n)) (w : Fin n) :
    pr p (fun x : Fin n × Fin n → Bool => ∀ v ∈ S, x (w, v) = false) = (1 - p) ^ S.card := by
  have hinj : Function.Injective (fun v : Fin n => (w, v)) := fun v v' h => by
    simpa using congrArg Prod.snd h
  rw [← Finset.card_image_of_injective S hinj, ← pr_allFalse]
  exact pr_congr fun x => by simp

/-- The witness of `H^β_U` for frame 11 from `S` and `C = Z(S)`. -/
lemma s100f11_H {U S : Finset (Fin n)} {β : ℕ} {x : Fin n × Fin n → Bool}
    (hSU : Disjoint S U) (hS : S.Nonempty)
    (h1 : ∀ u ∈ S, ∃ v ∈ S, x (u, v) = true) (h2 : ∀ u ∈ U, u ∉ s100Zs S x)
    (h3 : (s100Zs S x).Nonempty) (h4 : S.card + (s100Zs S x).card ≤ β)
    (h5 : ∀ w, ∃ v ∈ s100Zs S x, x (w, v) = true) :
    s100H (pattern2 11) β U x := by
  classical
  set C := s100Zs S x with hC
  have hSC : Disjoint S C := Finset.disjoint_left.2 fun u hu huC => by
    obtain ⟨v, hv, hx⟩ := h1 u hu
    simp only [hC, s100Zs, mem_filter, mem_univ, true_and] at huC
    rw [huC v hv] at hx; exact Bool.false_ne_true hx
  let Q : Fin 2 → Finset (Fin n) := fun t => if t = 0 then S else C
  have hQ0 : Q 0 = S := rfl
  have hQ1 : Q 1 = C := rfl
  refine ⟨Q, ⟨fun t => ?_, fun t t' htt => ?_⟩, fun t => ?_, ?_, fun t w => ?_⟩
  · fin_cases t
    · exact hS
    · exact h3
  · fin_cases t <;> fin_cases t'
    · exact absurd rfl htt
    · exact hSC
    · exact hSC.symm
    · exact absurd rfl htt
  · fin_cases t
    · exact hSU
    · exact Finset.disjoint_left.2 fun u hu huU => h2 u huU hu
  · have : univ.biUnion Q ⊆ S ∪ C := fun v hv => by
      obtain ⟨t, -, ht⟩ := mem_biUnion.1 hv
      fin_cases t
      · exact mem_union_left _ ht
      · exact mem_union_right _ ht
    exact (card_le_card this).trans ((card_union_le _ _).trans h4)
  · simp only [s100_frame11_nR]
    fin_cases t
    · -- `Z(S) = C`
      simp only [s100InZ, Fin.zero_eta, Fin.isValue, and_true, exists_eq_left]
      change (∀ v ∈ S, x (w, v) = false) ↔ w ∈ C
      simp [hC, s100Zs]
    · -- `Z(C) = ∅`
      simp only [s100InZ, Fin.mk_one, Fin.isValue, one_ne_zero, and_false]
      constructor
      · intro hz
        obtain ⟨v, hv, hx⟩ := h5 w
        have := hz v hv
        rw [hx] at this; exact absurd this (by simp)
      · rintro ⟨c, h, -⟩; exact h.elim

/-- **(Y) for frame 11, one `n`.** -/
theorem s100f11_pr_not_H_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (U S : Finset (Fin n))
    (hSU : Disjoint S U) (hS : 1 ≤ S.card) {m β : ℕ} (hm : 1 ≤ m) (hβ : S.card ≤ β) :
    pr p (fun x => ¬ s100H (pattern2 11) β U x) ≤
      S.card * (1 - p) ^ S.card + U.card * (1 - p) ^ S.card +
        2 ^ m * (1 - (1 - p) ^ S.card / 2) ^ (n - S.card) +
        n * (1 - p) ^ S.card / (β - S.card + 1) + n * (1 - p) ^ m := by
  classical
  set k := S.card with hk
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0 (by linarith)
  -- the five bad events
  let B1 : (Fin n × Fin n → Bool) → Prop := fun x => ∃ u ∈ S, ∀ v ∈ S, x (u, v) = false
  let B2 : (Fin n × Fin n → Bool) → Prop := fun x => ∃ u ∈ U, ∀ v ∈ S, x (u, v) = false
  let B3 : (Fin n × Fin n → Bool) → Prop := fun x => (s100Zs S x \ S).card < m
  let B4 : (Fin n × Fin n → Bool) → Prop := fun x =>
    ((β - k + 1 : ℕ) : ℝ) ≤ (s100Zs S x).card
  let B5 : (Fin n × Fin n → Bool) → Prop := fun x =>
    m ≤ (s100Zs S x \ S).card ∧ ∃ w, ∀ v ∈ s100Zs S x \ S, x (w, v) = false
  have hcover : ∀ x, ¬ s100H (pattern2 11) β U x →
      (((B1 x ∨ B2 x) ∨ B3 x) ∨ B4 x) ∨ B5 x := by
    intro x hx
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hcon
    simp only [B1, B2, B3, B4, B5, not_exists, not_and, not_forall, not_lt, not_le,
      Bool.not_eq_false] at n1 n2 n3 n4 n5
    -- `Z(S)` is disjoint from `S`
    have hZS : s100Zs S x \ S = s100Zs S x := by
      refine sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun u hu huS => ?_)
      obtain ⟨v, hv, hxv⟩ := n1 u huS
      simp only [s100Zs, mem_filter, mem_univ, true_and] at hu
      rw [hu v hv] at hxv; exact Bool.false_ne_true hxv
    rw [hZS] at n3 n5
    refine hx (s100f11_H hSU (card_pos.1 (by omega))
      (fun u hu => by obtain ⟨v, hv, h⟩ := n1 u hu; exact ⟨v, hv, h⟩) (fun u hu huZ => ?_)
      (card_pos.1 (by omega)) ?_ fun w => ?_)
    · obtain ⟨v, hv, hxv⟩ := n2 u hu
      simp only [s100Zs, mem_filter, mem_univ, true_and] at huZ
      rw [huZ v hv] at hxv; exact Bool.false_ne_true hxv
    · have : ((s100Zs S x).card : ℝ) < ((β - k + 1 : ℕ) : ℝ) := n4
      have : (s100Zs S x).card < β - k + 1 := by exact_mod_cast this
      omega
    · obtain ⟨v, hv, hxv⟩ := n5 n3 w
      exact ⟨v, hv, hxv⟩
  refine (pr_mono hp hp1 hcover).trans ?_
  refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
  refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
  refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
  refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
  · -- B1
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun u _ => s100_pr_row_false S u, sum_const, nsmul_eq_mul]
  · -- B2
    refine (pr_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun u _ => s100_pr_row_false S u, sum_const, nsmul_eq_mul]
  · -- B3: the lower tail of the pool over `V \ S`
    have hdep : ∀ w ∈ (univ \ S : Finset (Fin n)), Random.DependsOn
        (fun x : Fin n × Fin n → Bool => ∀ v ∈ S, x (w, v) = false)
        ↑(({w} : Finset (Fin n)) ×ˢ S) := fun w _ x y hxy => by
      refine forall₂_congr fun v hv => ?_
      rw [hxy (w, v) (by simp [hv])]
    have hdisj : ∀ w ∈ (univ \ S : Finset (Fin n)), ∀ w' ∈ (univ \ S : Finset (Fin n)),
        w ≠ w' → Disjoint (↑(({w} : Finset (Fin n)) ×ˢ S) : Set (Fin n × Fin n))
          ↑(({w'} : Finset (Fin n)) ×ˢ S) := fun w _ w' _ hww => by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro e he he'
      simp only [mem_product, mem_singleton] at he he'
      exact hww (he.1.symm.trans he'.1)
    have ht := s081_tail hp hp1 hdep hdisj hqk0 hqk1 (fun w _ => s100_pr_row_false S w)
      (z := 1 / 2) (by norm_num) (by norm_num) m
    refine (pr_mono hp hp1 fun x hx => ?_).trans (ht.trans (le_of_eq ?_))
    · have : s147pool (univ \ S) (fun w x => ∀ v ∈ S, x (w, v) = false) x = s100Zs S x \ S := by
        ext w; simp [s147pool, s100Zs, and_comm]
      rw [this]; exact hx
    · rw [Finset.card_univ_sdiff, Fintype.card_fin, ← hk, one_div, inv_pow, inv_inv]; ring_nf
  · -- B4: Markov
    have hpos : (0 : ℝ) < ((β - k + 1 : ℕ) : ℝ) := by positivity
    have hcard : ∀ x, ((s100Zs S x).card : ℝ) =
        ∑ w ∈ (univ : Finset (Fin n)), if (∀ v ∈ S, x (w, v) = false) then (1 : ℝ) else 0 := by
      intro x
      rw [s100Zs, card_filter]; push_cast; rfl
    refine (s100_markov hp hp1 (fun x => ((s100Zs S x).card : ℝ)) (fun x => by positivity)
      hpos).trans (le_of_eq ?_)
    rw [show ex p (fun x => ((s100Zs S x).card : ℝ)) = ex p (fun x =>
        ∑ w ∈ (univ : Finset (Fin n)), if (∀ v ∈ S, x (w, v) = false) then (1 : ℝ) else 0)
        from congrArg _ (funext hcard), s100_ex_count]
    rw [sum_congr rfl fun w _ => s100_pr_row_false S w, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    push_cast [hβ]
    ring
  · -- B5: condition on the arrows that end in `S`
    refine pr_condition hp hp1 (K := {e | e.2 ∈ S}) (fun x => s100Zs S x \ S)
      (fun x y h => by
        ext w
        simp only [s100Zs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun _ => forall₂_congr fun v hv => ?_
        rw [h (w, v) hv])
      (fun d => m ≤ (d \ S).card) (fun d x => ∃ w, ∀ v ∈ d \ S, x (w, v) = false)
      (fun d x y h => exists_congr fun w => forall₂_congr fun v hv => by
        rw [h (w, v) (by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; exact (Finset.mem_sdiff.1 hv).2)])
      (by positivity) (fun d hd => ?_) |>.trans' ?_
    · refine (pr_mono hp hp1 fun x (h : ∃ w, ∀ v ∈ d \ S, x (w, v) = false) =>
        (show ∃ w ∈ (univ : Finset (Fin n)), ∀ v ∈ d \ S, x (w, v) = false from
          let ⟨w, hw⟩ := h; ⟨w, mem_univ _, hw⟩)).trans ?_
      refine (pr_exists_le hp hp1 _ _).trans ?_
      rw [sum_congr rfl fun w _ => s100_pr_row_false (d \ S) w, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 (by linarith) hd)
        (Nat.cast_nonneg n)
    · refine pr_mono hp hp1 fun x ⟨h1, w, hw⟩ => ⟨by rwa [Finset.sdiff_idem], w, fun v hv => ?_⟩
      exact hw v (Finset.mem_sdiff.1 hv).1

end Modal
