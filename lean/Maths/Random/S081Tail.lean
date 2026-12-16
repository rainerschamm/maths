import Maths.Random.S147Pool
import Maths.Statements.S171.Paths

/-!
# S81 and S163: the event `E_{r,a}` (every point has many successors in every block)

Statement files `081-adding-complete-points.md` (the event `D_r`) and
`163-complete-points-beside-an-anchor.md` (the event `E_{r,a}`); monograph chapter 7.

* `s081_pr_eqset`, `s081_tail`: the lower tail of a pool of independent units, for every `p`
  (the `p = 1/2` version is `s147_tail`): `Pr(|B| < m) ≤ z^{-m} (1 - π + π z)^{|O|}`.
* `s081Pre x V` is the book's `Pre^*(V)`: the points outside `V` with an arrow to every point
  of `V`; `s081Succ x V r i w` the successors of `w` in `Pre^*(V) ∩ W_i`, with the blocks
  `W_i = part r n i` (residues mod `r + 1`).
* `s081Ev r a κ x` is the book's `E_{r,a}`: for every set `V` of at most `a` points, every block
  `i ≤ r` and every point `w`, `w` has more than `κ n` successors in `Pre^*(V) ∩ W_i`.
* `s081_pr_not_Ev_le`: with `ρ = p^{a+1}` and `κ = ρ/(2(r+1))`,
  `Pr(¬ E_{r,a}) ≤ (a+1)(r+1) n^{a+1} · 2^{κ n + 1} exp(-ρ (n/(r+1) - a - 2)/2)`;
  `s081_tendsto_Ev`: `Pr(E_{r,a}) → 1`, for every `0 < p ≤ 1`, every `r` and `a`.

The book uses Chernoff's bound with the tail `e^{-κ n/12}`; here the exponential-moment bound
with `z = 1/2` gives `exp(-(1 - ln 2) ρ n /(2(r+1)) + O(1))`, also exponentially small.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.Paths

section Tail

variable {n : ℕ} {p : ℝ}

open Classical in
/-- The probability that the pool is exactly `B'`, for every `p`. -/
lemma s081_pr_eqset {O : Finset (Fin n)} {E : Fin n → (Fin n × Fin n → Bool) → Prop}
    {K : Fin n → Set (Fin n × Fin n)} (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ}
    (hq : ∀ a ∈ O, pr p (E a) = q) (B' : Finset (Fin n)) :
    pr p (fun x => ∀ a ∈ O, (E a x ↔ a ∈ B')) =
      ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
  rw [pr_forall_finset O (fun a x => E a x ↔ a ∈ B') K (fun a ha x y h => by
    beta_reduce; rw [hE a ha x y h]) hK]
  refine prod_congr rfl fun a ha => ?_
  by_cases h : a ∈ B'
  · simp only [h, iff_true, ↓reduceIte]; exact hq a ha
  · simp only [h, iff_false, ↓reduceIte]
    have := pr_add_not (p := p) (E a)
    rw [hq a ha] at this
    linarith

open Classical in
/-- **The lower tail of a pool**, for every `p`:
`Pr(|B| < m) ≤ z^{-m} (1 - q + q z)^{|O|}` (a copy of `s147_tail` for general `p`). -/
theorem s081_tail (hp : 0 ≤ p) (hp1 : p ≤ 1) {O : Finset (Fin n)}
    {E : Fin n → (Fin n × Fin n → Bool) → Prop} {K : Fin n → Set (Fin n × Fin n)}
    (hE : ∀ a ∈ O, DependsOn (E a) (K a))
    (hK : ∀ a ∈ O, ∀ a' ∈ O, a ≠ a' → Disjoint (K a) (K a')) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq : ∀ a ∈ O, pr p (E a) = q) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (m : ℕ) :
    pr p (fun x => (s147pool O E x).card < m) ≤
      (z ^ m)⁻¹ * (1 - q + q * z) ^ O.card := by
  have hsub : ∀ x, (s147pool O E x).card < m → ∃ B' ∈ O.powerset,
      (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ B'.card < m := fun x h =>
    ⟨s147pool O E x, mem_powerset.2 (filter_subset _ _), fun a ha => by
      simp [s147pool, ha], h⟩
  refine (pr_mono hp hp1 hsub).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hterm : ∀ B' ∈ O.powerset, pr p (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧
      B'.card < m) ≤ (z ^ m)⁻¹ * ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) := by
    intro B' hB'
    have hB'O := mem_powerset.1 hB'
    have hzm : 0 < z ^ m := pow_pos hz0 m
    have hprod : ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) =
        z ^ B'.card * ∏ a ∈ O, (if a ∈ B' then q else 1 - q) := by
      rw [s147_prod_split O B' hB'O, s147_prod_split O B' hB'O, prod_mul_distrib]
      simp only [prod_const]
      ring
    by_cases hc : B'.card < m
    · simp only [hc, and_true]
      rw [s081_pr_eqset hE hK (fun a ha => hq a ha), hprod]
      have hnn : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> linarith
      have hzz : z ^ m ≤ z ^ B'.card := pow_le_pow_of_le_one hz0.le hz1 hc.le
      rw [← mul_assoc]
      refine le_mul_of_one_le_left hnn ?_
      rw [inv_mul_eq_div, le_div_iff₀ hzm, one_mul]
      exact hzz
    · have : pr p (fun x => (∀ a ∈ O, (E a x ↔ a ∈ B')) ∧ B'.card < m) = 0 :=
        (pr_congr fun x => iff_false_intro fun h => hc h.2).trans pr_false
      rw [this]
      have : 0 ≤ ∏ a ∈ O, (if a ∈ B' then q * z else 1 - q) :=
        prod_nonneg fun a _ => by split_ifs <;> nlinarith
      positivity
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← mul_sum, s147_sum_prod]
  congr 1
  rw [prod_const]
  ring_nf

end Tail

section Event

variable {n : ℕ} {p : ℝ}

/-- The book's `Pre^*(V)`: the points outside `V` that send an arrow to every point of `V`. -/
def s081Pre (x : Fin n × Fin n → Bool) (V : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun z => z ∉ V ∧ ∀ v ∈ V, x (z, v) = true

/-- The successors of `w` in `Pre^*(V) ∩ W_i`, `W_i = part r n i`. -/
def s081Succ (x : Fin n × Fin n → Bool) (V : Finset (Fin n)) (r i : ℕ) (w : Fin n) :
    Finset (Fin n) :=
  (s081Pre x V ∩ part r n i).filter fun z => x (w, z) = true

/-- **The event `E_{r,a}`** of Lemma 163 (with `a = 0` the event `D_r` of Lemma 81). -/
def s081Ev (r a : ℕ) (κ : ℝ) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ V : Finset (Fin n), V.card ≤ a → ∀ i ≤ r, ∀ w : Fin n, κ * n < (s081Succ x V r i w).card

/-- The units of the pool for `(V, i, w)`: the points of `W_i` outside `V ∪ {w}`. -/
def s081O (V : Finset (Fin n)) (r i : ℕ) (w : Fin n) : Finset (Fin n) :=
  part r n i \ insert w V

/-- The event of a unit `z`: `w → z` and `z → v` for all `v ∈ V`. -/
def s081Ez (V : Finset (Fin n)) (w z : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  x (w, z) = true ∧ ∀ v ∈ V, x (z, v) = true

/-- The arrows of the unit `z`. -/
def s081Kz (V : Finset (Fin n)) (w z : Fin n) : Finset (Fin n × Fin n) :=
  insert (w, z) ({z} ×ˢ V)

lemma s081_Ez_iff (V : Finset (Fin n)) (w z : Fin n) (x : Fin n × Fin n → Bool) :
    s081Ez V w z x ↔ ∀ j ∈ s081Kz V w z, x j = true := by
  simp only [s081Ez, s081Kz, mem_insert, mem_product, mem_singleton, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨a, b⟩ ⟨ha, hb⟩ => by simp only at ha hb; subst ha; exact h2 b hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv => h2 (z, v) ⟨rfl, hv⟩⟩

lemma s081_card_Kz {V : Finset (Fin n)} {w z : Fin n} (hwz : w ≠ z) :
    (s081Kz V w z).card = V.card + 1 := by
  unfold s081Kz
  rw [card_insert_of_notMem, card_product, card_singleton, one_mul]
  simp only [mem_product, mem_singleton, not_and]
  intro h; exact absurd h hwz

lemma s081_dep_Ez (V : Finset (Fin n)) (w z : Fin n) :
    DependsOn (s081Ez V w z) (↑(s081Kz V w z)) := fun x y hxy => by
  rw [s081_Ez_iff, s081_Ez_iff]
  exact ⟨fun h j hj => (hxy j hj) ▸ h j hj, fun h j hj => (hxy j hj).symm ▸ h j hj⟩

lemma s081_disj_Kz {V : Finset (Fin n)} {w z z' : Fin n} (hz : z ≠ w) (hz' : z' ≠ w)
    (hzz : z ≠ z') : Disjoint (↑(s081Kz V w z) : Set (Fin n × Fin n)) ↑(s081Kz V w z') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  intro j hj hj'
  simp only [s081Kz, mem_insert, mem_product, mem_singleton] at hj hj'
  rcases hj with rfl | ⟨h1, -⟩ <;> rcases hj' with h | ⟨h1', -⟩
  · simp only [Prod.mk.injEq, true_and] at h; exact hzz h
  · exact hz' h1'.symm
  · exact hz (h ▸ h1).symm
  · exact hzz (h1.symm.trans h1')

lemma s081_pr_Ez (V : Finset (Fin n)) {w z : Fin n} (hwz : w ≠ z) :
    pr p (s081Ez V w z) = p ^ (V.card + 1) := by
  rw [pr_congr (s081_Ez_iff V w z), pr_allTrue, s081_card_Kz hwz]

lemma s081_pool_sub (V : Finset (Fin n)) (r i : ℕ) (w : Fin n) (x : Fin n × Fin n → Bool) :
    s147pool (s081O V r i w) (fun z => s081Ez V w z) x ⊆ s081Succ x V r i w := by
  classical
  intro z hz
  have hz' : z ∈ s081O V r i w ∧ s081Ez V w z x := by simpa [s147pool] using hz
  obtain ⟨hzO, hzE⟩ := hz'
  rw [s081O, Finset.mem_sdiff, Finset.mem_insert, not_or] at hzO
  replace hz' := And.intro hzO hzE
  simp only [s081Succ, s081Pre, mem_filter, mem_inter, mem_univ, true_and]
  exact ⟨⟨⟨hz'.1.2.2, hz'.2.2⟩, hz'.1.1⟩, hz'.2.1⟩

lemma s081_card_O (V : Finset (Fin n)) (r i : ℕ) (hi : i ≤ r) (w : Fin n) :
    n / (r + 1) ≤ (s081O V r i w).card + (V.card + 1) := by
  have h1 := card_part_ge (n := n) hi
  have h2 : (part r n i).card ≤ (s081O V r i w).card + (insert w V).card := by
    unfold s081O
    exact (card_le_card_sdiff_add_card)
  have h3 := card_insert_le w V
  omega

/-- **One triple `(V, i, w)`**: the probability that `w` has at most `m - 1` successors in
`Pre^*(V) ∩ W_i` is at most `2^m (1 - p^{|V|+1}/2)^{|O|}`. -/
lemma s081_pr_triple (hp : 0 ≤ p) (hp1 : p ≤ 1) (V : Finset (Fin n)) (r i : ℕ) (w : Fin n)
    (m : ℕ) :
    pr p (fun x => (s081Succ x V r i w).card < m) ≤
      2 ^ m * (1 - p ^ (V.card + 1) / 2) ^ (s081O V r i w).card := by
  classical
  have hq0 : 0 ≤ p ^ (V.card + 1) := pow_nonneg hp _
  have hq1 : p ^ (V.card + 1) ≤ 1 := pow_le_one₀ hp hp1
  have hO : ∀ z ∈ s081O V r i w, z ≠ w := fun z hz => by
    rw [s081O, Finset.mem_sdiff, Finset.mem_insert, not_or] at hz; exact hz.2.1
  have h := s081_tail hp hp1 (O := s081O V r i w) (E := fun z => s081Ez V w z)
    (K := fun z => ↑(s081Kz V w z)) (fun z _ => s081_dep_Ez V w z)
    (fun z hz z' hz' hzz => s081_disj_Kz (hO z hz) (hO z' hz') hzz) hq0 hq1
    (fun z hz => s081_pr_Ez V (hO z hz).symm) (z := 1 / 2) (by norm_num) (by norm_num) m
  refine (pr_mono hp hp1 fun x hx => ?_).trans (h.trans (le_of_eq ?_))
  · exact lt_of_le_of_lt (card_le_card (s081_pool_sub V r i w x)) hx
  · rw [one_div, inv_pow, inv_inv]; ring_nf

/-- `(1 - π/2)^N ≤ exp(-ρ N/2)` for `ρ ≤ π ≤ 1`. -/
lemma s081_pow_le_exp {π₀ ρ : ℝ} (hρπ : ρ ≤ π₀) (hπ1 : π₀ ≤ 1) (N : ℕ) :
    (1 - π₀ / 2) ^ N ≤ exp (-(ρ / 2) * N) := by
  have h0 : 0 ≤ 1 - π₀ / 2 := by linarith
  have h1 : 1 - π₀ / 2 ≤ exp (-(ρ / 2)) := by
    have := Real.add_one_le_exp (-(π₀ / 2))
    have h2 : exp (-(π₀ / 2)) ≤ exp (-(ρ / 2)) := Real.exp_le_exp.2 (by linarith)
    linarith
  calc (1 - π₀ / 2) ^ N ≤ exp (-(ρ / 2)) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = exp (-(ρ / 2) * N) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **The probability of `¬ E_{r,a}`**, for `0 ≤ p ≤ 1`: with `ρ = p^{a+1}` and any `κ ≥ 0`,
`Pr(¬ E_{r,a}) ≤ (a+1)(r+1) n^{a+1} · 2 exp(κ n log 2 - ρ (n/(r+1) - a - 2)/2)`. -/
theorem s081_pr_not_Ev_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (r a : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hn : 1 ≤ n) :
    pr p (fun x => ¬ s081Ev (n := n) r a κ x) ≤
      (a + 1) * (r + 1) * (n : ℝ) ^ (a + 1) *
        (2 * exp (κ * n * log 2 - p ^ (a + 1) / 2 * ((n : ℝ) / (r + 1) - a - 2))) := by
  classical
  set m : ℕ := ⌊κ * n⌋₊ + 1 with hm
  set B : ℝ := 2 * exp (κ * n * log 2 - p ^ (a + 1) / 2 * ((n : ℝ) / (r + 1) - a - 2))
    with hB
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s081Ev r a κ x →
      ∃ j ∈ range (a + 1), ∃ V ∈ powersetCard j (univ : Finset (Fin n)),
        ∃ i ∈ range (r + 1), ∃ w ∈ (univ : Finset (Fin n)), (s081Succ x V r i w).card < m := by
    intro x hx
    simp only [s081Ev, not_forall, not_lt] at hx
    obtain ⟨V, hV, i, hi, w, hw⟩ := hx
    refine ⟨V.card, mem_range.2 (by omega), V, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, i,
      mem_range.2 (by omega), w, mem_univ _, ?_⟩
    have : (s081Succ x V r i w).card ≤ ⌊κ * n⌋₊ := Nat.le_floor hw
    omega
  have hterm : ∀ j ∈ range (a + 1), ∀ V ∈ powersetCard j (univ : Finset (Fin n)),
      ∀ i ∈ range (r + 1), ∀ w : Fin n,
        pr p (fun x => (s081Succ x V r i w).card < m) ≤ B := by
    intro j hj V hV i hi w
    have hVc : V.card ≤ a := by
      rw [(mem_powersetCard.1 hV).2]; exact Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hir : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
    refine (s081_pr_triple hp hp1 V r i w m).trans ?_
    have hρ : p ^ (a + 1) ≤ p ^ (V.card + 1) := pow_le_pow_of_le_one hp hp1 (by omega)
    have hE := s081_pow_le_exp hρ (pow_le_one₀ hp hp1)
      (s081O V r i w).card
    have hO := s081_card_O V r i hir w
    have hO' : (n : ℝ) / (r + 1) - a - 2 ≤ (s081O V r i w).card := by
      have h1 : ((n / (r + 1) : ℕ) : ℝ) ≤ (s081O V r i w).card + (V.card + 1) := by
        exact_mod_cast hO
      have h2 : (n : ℝ) / (r + 1) - 1 ≤ ((n / (r + 1) : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := n) (b := r + 1) (by omega)
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have h3 : (n : ℝ) < ((n / (r + 1) : ℕ) : ℝ) * (r + 1) + (r + 1) := by exact_mod_cast this
        linarith
      have h4 : (V.card : ℝ) ≤ a := by exact_mod_cast hVc
      linarith
    have hm2 : (2 : ℝ) ^ m ≤ 2 * exp (κ * n * log 2) := by
      rw [hm, pow_succ, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have := Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg n))
      have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have hE2 : exp (-(p ^ (a + 1) / 2) * (s081O V r i w).card) ≤
        exp (-(p ^ (a + 1) / 2) * ((n : ℝ) / (r + 1) - a - 2)) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ p ^ (a + 1) / 2 := by positivity
      nlinarith
    have hpow0 : 0 ≤ (1 - p ^ (V.card + 1) / 2) ^ (s081O V r i w).card := by
      have : p ^ (V.card + 1) ≤ 1 := pow_le_one₀ hp hp1
      exact pow_nonneg (by linarith) _
    calc (2 : ℝ) ^ m * (1 - p ^ (V.card + 1) / 2) ^ (s081O V r i w).card
        ≤ (2 * exp (κ * n * log 2)) * exp (-(p ^ (a + 1) / 2) * ((n : ℝ) / (r + 1) - a - 2)) :=
          mul_le_mul hm2 (hE.trans hE2) hpow0 (by positivity)
      _ = B := by
          rw [hB, mul_assoc, ← Real.exp_add]; ring_nf
  have hB0 : 0 ≤ B := by positivity
  refine (pr_mono hp hp1 hsub).trans ?_
  refine (pr_exists_le hp hp1 _ _).trans ?_
  have hstep : ∀ j ∈ range (a + 1), pr p (fun x => ∃ V ∈ powersetCard j (univ : Finset (Fin n)),
      ∃ i ∈ range (r + 1), ∃ w ∈ (univ : Finset (Fin n)), (s081Succ x V r i w).card < m) ≤
      (n : ℝ) ^ a * ((r + 1) * (n * B)) := by
    intro j hj
    refine (pr_exists_le hp hp1 _ _).trans ?_
    have hV : ∀ V ∈ powersetCard j (univ : Finset (Fin n)), pr p (fun x =>
        ∃ i ∈ range (r + 1), ∃ w ∈ (univ : Finset (Fin n)), (s081Succ x V r i w).card < m) ≤
        (r + 1) * (n * B) := by
      intro V hV
      refine (pr_exists_le hp hp1 _ _).trans ?_
      have : ∀ i ∈ range (r + 1), pr p (fun x => ∃ w ∈ (univ : Finset (Fin n)),
          (s081Succ x V r i w).card < m) ≤ n * B := by
        intro i hi
        refine (pr_exists_le hp hp1 _ _).trans ?_
        refine (sum_le_sum fun w _ => hterm j hj V hV i hi w).trans ?_
        simp
      refine (sum_le_sum this).trans ?_
      simp
    refine (sum_le_sum hV).trans ?_
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
    have h2 : (n : ℝ) ^ j ≤ (n : ℝ) ^ a :=
      pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.lt_succ_iff.1 (mem_range.1 hj))
    linarith
  refine (sum_le_sum hstep).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **`Pr(E_{r,a}) → 1`** (Lemma 163; Lemma 81 for `a = 0`), with `κ = p^{a+1}/(2(r+1))`,
for every `0 < p ≤ 1`. -/
theorem s081_tendsto_Ev (hp : 0 < p) (hp1 : p ≤ 1) (r a : ℕ) :
    Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool =>
      ¬ s081Ev r a (p ^ (a + 1) / (2 * (r + 1))) x)) atTop (𝓝 0) := by
  set ρ : ℝ := p ^ (a + 1) with hρ
  have hρ0 : 0 < ρ := pow_pos hp _
  set c : ℝ := ρ * (1 - log 2) / (2 * (r + 1)) with hc
  have hl2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hc0 : 0 < c := by
    rw [hc]; apply div_pos (mul_pos hρ0 (by linarith)); positivity
  set K : ℝ := (a + 1) * (r + 1) * 2 * exp (ρ / 2 * (a + 2)) with hK
  -- the bound equals `K n^{a+1} e^{-c n}`
  have heq : ∀ n : ℕ, (a + 1) * (r + 1) * (n : ℝ) ^ (a + 1) *
      (2 * exp (ρ / (2 * (r + 1)) * n * log 2 - ρ / 2 * ((n : ℝ) / (r + 1) - a - 2))) =
      K * ((c⁻¹) ^ (a + 1) * ((c * n) ^ (a + 1) * exp (-(c * n)))) := by
    intro n
    have hce : c⁻¹ ^ (a + 1) * (c * n) ^ (a + 1) = (n : ℝ) ^ (a + 1) := by
      rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
    have hexp : ρ / (2 * (r + 1)) * n * log 2 - ρ / 2 * ((n : ℝ) / (r + 1) - a - 2) =
        ρ / 2 * (a + 2) + -(c * n) := by
      rw [hc]; field_simp; ring
    rw [hexp, Real.exp_add, hK]
    calc (a + 1) * (r + 1) * (n : ℝ) ^ (a + 1) * (2 * (exp (ρ / 2 * (a + 2)) * exp (-(c * n))))
        = (a + 1) * (r + 1) * 2 * exp (ρ / 2 * (a + 2)) *
            ((n : ℝ) ^ (a + 1) * exp (-(c * n))) := by ring
      _ = _ := by rw [← hce]; ring
  have hlim : Tendsto (fun n : ℕ => K * ((c⁻¹) ^ (a + 1) *
      ((c * n) ^ (a + 1) * exp (-(c * n))))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (a + 1)).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0)
    have h2 := (h1.const_mul ((c⁻¹) ^ (a + 1))).const_mul K
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg hp.le hp1 _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← heq n]
  exact s081_pr_not_Ev_le hp.le hp1 r a (by positivity) hn

end Event

end Modal.Random
