import Maths.Random.S056Bound

/-!
# S57(b), part 1: the first moment of the suitable sets, at one size

Theorem 57(b) of the monograph (Theorem 7.6(b)) bounds the probability of an `ℱ`-partition by
the expected number of sets `S` with the conditions that define `Y_n` for frame `221`
"without the one on the central cluster". `s056_first_moment` and `s056_bound_at`
(`Maths/Random/S056First.lean`, `S056Bound.lean`) are stated for the event "a `221`-partition
exists", but their proofs use only the following weaker event for a set `S` (`s057bWeak`):

* `S` is non-empty and independent, and
* some point outside `S ∪ C`, `C = Z(S) \ S`, sends no arrow into `C`.

Here the two proofs are repeated for this event:

* `s057b_first_moment`: `Pr(∃ S, s057bWeak S) ≤ ∑_{k=1}^{n} C(n,k) q^{k²} A_k (q^k r_k + 1 -
  q^k)^{n-k}` whenever `min(1, n q^c) ≤ A_k r_k^c`;
* `s057b_bound_at`: the bound `s056F a b L` of `s056_bound_at` for any event with such a
  first-moment bound (the proof of `s056_bound_at`, copied, with the first moment as a
  hypothesis);
* `s057b_weak_bound_at`: the two together.

The conditions of the book that every point of `S ∪ C` sends an arrow into `C`, and that every
point sends an arrow into `Z(C)`, are not used.
-/

namespace Modal.Random

open Finset Filter Topology

section First

variable {n : ℕ} {p : ℝ}

/-- The event for a set `S`: non-empty, independent, and some point outside `S ∪ C` sends no
arrow into the class `C = Z(S) \ S`. -/
def s057bWeak (x : Fin n × Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ s055Ind S x ∧ s056Q S (s055cls x S) x

/-- `Pr(S independent, some point outside S ∪ C misses C) ≤ ∑_C Pr(S independent, class C) ·
w(|C|)` for any `w(c) ≥ min(1, n q^c)` (the proof of `s056_pr_good_le_sum`). -/
theorem s057b_pr_weak_le_sum (hp : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (w : ℕ → ℝ)
    (hw : ∀ c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ w c) :
    pr p (fun x => s055Ind S x ∧ s056Q S (s055cls x S) x) ≤
      ∑ C ∈ Sᶜ.powerset, pr p (fun x => s055Ind S x ∧ s055cls x S = C) * w C.card := by
  classical
  have h1 : pr p (fun x => s055Ind S x ∧ s056Q S (s055cls x S) x) ≤
      pr p (fun x => s055cls x S ∈ Sᶜ.powerset ∧
        (s055Ind S x ∧ s056Q S (s055cls x S) x)) :=
    pr_mono hp hp1 fun x hx => ⟨mem_powerset.2 (s200_cls_sub x S), hx⟩
  refine h1.trans ?_
  rw [s200_pr_mem_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hCS : Disjoint C S :=
    Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (mem_powerset.1 hC hu) hS
  have e : pr p (fun x => s055cls x S = C ∧ (s055Ind S x ∧ s056Q S (s055cls x S) x)) =
      pr p (fun x => (s055Ind S x ∧ s055cls x S = C) ∧ s056Q S C x) :=
    pr_congr fun x => by
      constructor
      · rintro ⟨h, h1, h2⟩
        rw [h] at h2
        exact ⟨⟨h1, h⟩, h2⟩
      · rintro ⟨⟨h1, h⟩, h2⟩
        rw [← h] at h2
        exact ⟨h, h1, h2⟩
  have hdep : DependsOn (fun x => s055Ind S x ∧ s055cls x S = C)
      {i : Fin n × Fin n | i.2 ∈ S} := fun x y h => by
    change (s055Ind S x ∧ s055cls x S = C) ↔ (s055Ind S y ∧ s055cls y S = C)
    rw [s055_dep_cls S h, s055_dep_ind S x y h]
  have hdisj : Disjoint {i : Fin n × Fin n | i.2 ∈ S} {i : Fin n × Fin n | i.2 ∈ C} :=
    Set.disjoint_left.2 fun i h1 h2 => Finset.disjoint_left.1 hCS h2 h1
  rw [e, pr_and hdep (s056_dep_Q S C) hdisj]
  exact mul_le_mul_of_nonneg_left ((s056_pr_Q_le hp hp1 S C).trans (hw _)) (pr_nonneg hp hp1 _)

/-- One set (the proof of `s056_pr_good_le`). -/
theorem s057b_pr_weak_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Fin n)} {k : ℕ}
    (hS : S.card = k) (A r : ℝ) (hA : ∀ c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ A * r ^ c) :
    pr p (fun x => s055Ind S x ∧ s056Q S (s055cls x S) x) ≤
      (1 - p) ^ (k ^ 2) * A * ((1 - p) ^ k * r + (1 - (1 - p) ^ k)) ^ (n - k) := by
  classical
  refine (s057b_pr_weak_le_sum hp hp1 S (fun c => A * r ^ c) hA).trans (le_of_eq ?_)
  have hcard : Sᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hterm : ∀ C ∈ Sᶜ.powerset,
      pr p (fun x => s055Ind S x ∧ s055cls x S = C) * (A * r ^ C.card) =
        (1 - p) ^ (k ^ 2) * A *
          (((1 - p) ^ k * r) ^ C.card * (1 - (1 - p) ^ k) ^ (Sᶜ.card - C.card)) := by
    intro C hC
    have hCS : Disjoint C S :=
      Finset.disjoint_left.2 fun u hu hS => mem_compl.1 (mem_powerset.1 hC hu) hS
    rw [s200_pr_one hS hCS, hcard, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, hcard]

/-- **The first moment of the suitable sets at one size**: for any `A_k`, `r_k` with
`min(1, n q^c) ≤ A_k r_k^c` for all `c`,
`Pr(∃ S, s057bWeak S) ≤ ∑_{k=1}^{n} C(n,k) q^{k²} A_k (q^k r_k + 1 - q^k)^{n-k}`. -/
theorem s057b_first_moment (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (A r : ℕ → ℝ)
    (hA : ∀ k c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ A k * r k ^ c) :
    pr p (fun x : Fin n × Fin n → Bool => ∃ S, s057bWeak x S) ≤
      ∑ k ∈ Ico 1 (n + 1), s056T p n A r k := by
  classical
  have h1 : pr p (fun x : Fin n × Fin n → Bool => ∃ S, s057bWeak x S) ≤
      pr p (fun x => ∃ S ∈ (univ : Finset (Fin n)).powerset,
        (S.Nonempty ∧ s055Ind S x ∧ s056Q S (s055cls x S) x)) :=
    pr_mono hp hp1 fun x ⟨S, h⟩ => ⟨S, mem_powerset.2 (subset_univ _), h⟩
  refine h1.trans ?_
  refine (pr_exists_le hp hp1 _ _).trans ?_
  rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have h0 : ∑ S ∈ powersetCard 0 (univ : Finset (Fin n)),
      pr p (fun x => S.Nonempty ∧ s055Ind S x ∧ s056Q S (s055cls x S) x) = 0 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    exact (pr_congr fun x => by simp).trans pr_false
  rw [h0, zero_add]
  refine Finset.sum_le_sum fun k _ => ?_
  have hterm : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      pr p (fun x => S.Nonempty ∧ s055Ind S x ∧ s056Q S (s055cls x S) x) ≤
        (1 - p) ^ (k ^ 2) * A k * ((1 - p) ^ k * r k + (1 - (1 - p) ^ k)) ^ (n - k) :=
    fun S hS => (pr_mono hp hp1 fun x hx => hx.2).trans
      (s057b_pr_weak_le hp hp1 (mem_powersetCard.1 hS).2 _ _ (hA k))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end First

set_option maxHeartbeats 1000000 in
-- many abbreviations and real-arithmetic steps in one proof
/-- **The bound of Theorem 55(b) at one size, for any event** `P` whose probability is at most
the first-moment sum `∑_k C(n,k) q^{k²} A_k (q^k r_k + 1 - q^k)^{n-k}` for every choice of
`A_k`, `r_k` with `min(1, n q^c) ≤ A_k r_k^c` (the proof of `s056_bound_at`, where `P` is "a
`221`-partition exists"). -/
theorem s057b_bound_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b : ℝ} (ha0 : 0 < a)
    (ha : a * Real.exp 1 < 1) (hb : 5 ≤ b) {n m : ℕ} (hn : 1 ≤ n)
    (hg1 : b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m)
    (hg2 : (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n)
    (hL : 2 / s056ρ a ≤ coverL p n)
    (hlog : Real.log (coverL p n) ≤ (1 - s056ρ a) * coverL p n)
    (P : (Fin n × Fin n → Bool) → Prop)
    (hP : ∀ A r : ℕ → ℝ, (∀ k c, min 1 ((n : ℝ) * (1 - p) ^ c) ≤ A k * r k ^ c) →
      pr p P ≤ ∑ k ∈ Ico 1 (n + 1), s056T p n A r k) :
    pr p P ≤ s056F a b (coverL p n) := by
  obtain ⟨hρ0, hρ1, hθ0, hθ1, hθρ⟩ := s056_ρθ ha0 ha
  have he := Real.exp_pos 1
  have he2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hβ := s055β_pos hp0 hp1
  have hnexp : (n : ℝ) = Real.exp (s055β p * coverL p n) := s055_n_eq hp0 hp1 hn
  have hqpow : ∀ j : ℕ, (1 - p) ^ j = Real.exp (-s055β p * j) := fun j => s055_qpow_nat hp1 j
  have hβdef : s055β p = Real.log (1 / (1 - p)) := rfl
  set L := coverL p n with hLdef
  set q := 1 - p with hqdef
  set ρ := s056ρ a with hρdef
  set θ := s056θ a with hθdef
  set β := s055β p with hβd
  clear_value L q ρ θ β
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hq1 : q ≤ 1 := by rw [hqdef]; linarith
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  have hL0 : 0 < L := by linarith
  have hUexp : ∀ j : ℕ, (n : ℝ) * q ^ j = Real.exp (β * (L - j)) := fun j => by
    rw [hnexp, hqpow, ← Real.exp_add]; ring_nf
  -- `q` is small
  have hbq : b * q ≤ a := by
    have h1 : b * L * q ≤ a * L :=
      calc b * L * q ≤ (n : ℝ) * q ^ m * q := mul_le_mul_of_nonneg_right hg1 hq0.le
        _ = (n : ℝ) * q ^ (m + 1) := by ring
        _ ≤ a * L := hg2
    have h2 : (b * q) * L ≤ a * L := by linarith
    exact le_of_mul_le_mul_right h2 hL0
  have hq5 : 5 * q ≤ a := by nlinarith
  have hqe : q * (5 * Real.exp 1) < 1 := by nlinarith
  have hqhalf : q ≤ 1 / 2 := by nlinarith
  have hw : 5 * Real.exp 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
  have hw0 : 0 < 1 / q := by positivity
  have hqw : q * (1 / q) = 1 := by field_simp
  have hβ1 : 1 ≤ β := by
    have h1 : Real.exp 1 ≤ 1 / q := by linarith
    have := Real.log_le_log he h1
    rwa [Real.log_exp, ← hβdef] at this
  have hβw : β ≤ 1 / q - 1 := by rw [hβdef]; exact Real.log_le_sub_one_of_pos hw0
  have ha1 : a ≤ 1 := by nlinarith
  -- `m ≤ L`
  have hmL : (m : ℝ) ≤ L := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * q ^ m := by nlinarith
    rw [hUexp] at h1
    have h2 : Real.exp 0 ≤ Real.exp (β * (L - m)) := by rwa [Real.exp_zero]
    have h3 := Real.exp_le_exp.1 h2
    have h4 : β * 0 ≤ β * (L - m) := by linarith
    have := le_of_mul_le_mul_left h4 hβ
    linarith
  -- `ρ L ≤ m + 1`
  have hm1 : ρ * L ≤ m + 1 := by
    have h1 := hg2
    rw [hUexp] at h1
    have h2 : β * (L - ((m + 1 : ℕ) : ℝ)) ≤ Real.log (a * L) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; exact h1
    have h3 : Real.log (a * L) ≤ Real.log L := Real.log_le_log (by positivity) (by nlinarith)
    push_cast at h2
    have h0 : 0 ≤ (1 - ρ) * L := mul_nonneg (by linarith) hL0.le
    have h4 : (1 - ρ) * L ≤ β * ((1 - ρ) * L) := by nlinarith
    have h5 : β * (L - (m + 1)) ≤ β * ((1 - ρ) * L) := by linarith
    have := le_of_mul_le_mul_left h5 hβ
    linarith
  have hm_ge1 : 1 ≤ m := by
    have h1 := mul_le_mul_of_nonneg_left hL hρ0.le
    rw [mul_div_cancel₀ _ hρ0.ne'] at h1
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hLn : L < n := by
    rw [hnexp]
    have := Real.add_one_le_exp (β * L)
    nlinarith
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- `γ = U_m / L`
  have hLU : L ≤ (n : ℝ) * q ^ m := by nlinarith
  have hγb : b ≤ (n : ℝ) * q ^ m / L := by rw [le_div_iff₀ hL0]; exact hg1
  have hγ0 : 0 < (n : ℝ) * q ^ m / L := by linarith
  have hlg0 : 0 ≤ Real.log ((n : ℝ) * q ^ m / L) := Real.log_nonneg (by linarith)
  have hlgβ : Real.log ((n : ℝ) * q ^ m / L) ≤ β := by
    rw [hβdef]
    refine Real.log_le_log hγ0 ?_
    rw [div_le_div_iff₀ hL0 hq0]
    calc (n : ℝ) * q ^ m * q = (n : ℝ) * q ^ (m + 1) := by ring
      _ ≤ a * L := hg2
      _ ≤ 1 * L := by nlinarith
  have key := hP
    (fun k => if k < m then (n : ℝ) else if k = m then
      Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
    (fun k => if k < m then q else if k = m then
      Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) (by
    intro k c
    by_cases h1 : k < m
    · simp only [h1, ↓reduceIte]; exact min_le_right _ _
    · by_cases h2 : k = m
      · simp only [h2, lt_self_iff_false, ↓reduceIte]
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        by_cases hc : (c : ℝ) ≤ L
        · refine (min_le_left _ _).trans (Real.one_le_exp ?_)
          nlinarith
        · push Not at hc
          refine (min_le_right _ _).trans ?_
          rw [hUexp]
          refine Real.exp_le_exp.2 ?_
          nlinarith
      · simp only [h1, h2, ↓reduceIte, one_pow, mul_one]; exact min_le_left _ _)
  refine key.trans ?_
  rw [← Finset.sum_Ico_consecutive _ hm_ge1 (show m ≤ n + 1 by omega),
    ← Finset.sum_Ico_consecutive _ (Nat.le_succ m) (show m + 1 ≤ n + 1 by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton]
  -- the sizes below `m`
  have hhead : ∑ k ∈ Ico 1 m, s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
      Real.exp 1 * L * Real.exp (-L) := by
    have hterm : ∀ k ∈ Ico 1 m, s056T p n
        (fun k => if k < m then (n : ℝ) else if k = m then
          Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
        (fun k => if k < m then q else if k = m then
          Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
        Real.exp 1 * Real.exp (-L) := by
      intro k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Ico.1 hk
      unfold s056T
      rw [← hqdef]
      simp only [hkm, ↓reduceIte]
      refine (s056_head_term hq0 hqhalf hn (by omega)).trans ?_
      have hkL : (k : ℝ) ≤ L := by
        have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
        linarith
      have h2k : (2 : ℝ) ^ k ≤ Real.exp L := by
        calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) he2.le k
          _ = Real.exp k := (s056_exp_nat k).symm
          _ ≤ Real.exp L := Real.exp_le_exp.2 hkL
      have hV : b * L ≤ (n : ℝ) * q ^ k * q := by
        have h1 : q ^ m ≤ q ^ (k + 1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
        calc b * L ≤ (n : ℝ) * q ^ m := hg1
          _ ≤ (n : ℝ) * q ^ (k + 1) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
          _ = (n : ℝ) * q ^ k * q := by ring
      generalize (n : ℝ) * q ^ k = V at hV ⊢
      have hV' : 5 * L * (1 / q) ≤ V := by
        have h1 := mul_le_mul_of_nonneg_right hV hw0.le
        have h2 : V * q * (1 / q) = V := by rw [mul_assoc, hqw, mul_one]
        rw [h2] at h1
        have h3 : 5 * L * (1 / q) ≤ b * L * (1 / q) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hw0.le
        linarith
      have hhalf : 0 ≤ 1 / 2 - q := by linarith
      have h4 : (1 / 2 - q) * (5 * L * (1 / q)) ≤ (1 / 2 - q) * V :=
        mul_le_mul_of_nonneg_left hV' hhalf
      have h5 : (1 / 2 - q) * (5 * L * (1 / q)) = 5 * L * ((1 / q) / 2 - 1) := by
        have : (1 / 2 - q) * (5 * L * (1 / q)) =
          5 * L * ((1 / q) / 2) - 5 * L * (q * (1 / q)) := by ring
        rw [this, hqw]; ring
      have h6 : 2 * L + β * L ≤ 5 * L * ((1 / q) / 2 - 1) := by
        have hw4 : (4 : ℝ) ≤ 1 / q := by nlinarith
        nlinarith
      calc (2 : ℝ) ^ k * n * Real.exp (1 - (1 / 2 - q) * V)
          ≤ Real.exp L * Real.exp (β * L) * Real.exp (1 - (1 / 2 - q) * V) := by
            rw [← hnexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2k (Nat.cast_nonneg n)) (Real.exp_pos _).le
        _ = Real.exp (L + β * L + (1 - (1 / 2 - q) * V)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (1 + -L) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 * Real.exp (-L) := Real.exp_add _ _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : (((m - 1 : ℕ)) : ℝ) ≤ L := by
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    calc ((m - 1 : ℕ) : ℝ) * (Real.exp 1 * Real.exp (-L))
        ≤ L * (Real.exp 1 * Real.exp (-L)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Real.exp 1 * L * Real.exp (-L) := by ring
  -- the size `m`
  have hmid : s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) m ≤
      Real.exp 1 * Real.exp (L * s200Φ b) := by
    unfold s056T
    rw [← hqdef]
    simp only [lt_self_iff_false, ↓reduceIte]
    refine (s056_mid_term hq0 hqhalf hm_ge1 hmn hmL hLU).trans ?_
    have hΦ : s200Φ ((n : ℝ) * q ^ m / L) ≤ s200Φ b :=
      s056_Φ_strictAnti.antitoneOn (show (2 : ℝ) ≤ b by linarith)
        (show (2 : ℝ) ≤ (n : ℝ) * q ^ m / L by linarith) hγb
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΦ hL0.le)) he.le
  -- the sizes above `m`
  have htail : ∑ k ∈ Ico (m + 1) (n + 1), s056T p n
      (fun k => if k < m then (n : ℝ) else if k = m then
        Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
      (fun k => if k < m then q else if k = m then
        Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤
      Real.exp (ρ * L * Real.log θ) / (1 - θ) := by
    have hterm : ∀ k ∈ Ico (m + 1) (n + 1), s056T p n
        (fun k => if k < m then (n : ℝ) else if k = m then
          Real.exp (L * Real.log ((n : ℝ) * q ^ m / L)) else 1)
        (fun k => if k < m then q else if k = m then
          Real.exp (-Real.log ((n : ℝ) * q ^ m / L)) else 1) k ≤ θ ^ k := by
      intro k hk
      obtain ⟨hk1, -⟩ := Finset.mem_Ico.1 hk
      have h1 : ¬ k < m := by omega
      have h2 : ¬ k = m := by omega
      unfold s056T
      rw [← hqdef]
      simp only [h1, h2, ↓reduceIte, mul_one]
      rw [show q ^ k + (1 - q ^ k) = 1 by ring, one_pow, mul_one]
      refine s056_tail_term hq0.le (by omega) ?_
      have h3 : q ^ k ≤ q ^ (m + 1) := pow_le_pow_of_le_one hq0.le hq1 hk1
      have h4 : (n : ℝ) * q ^ k ≤ a * L :=
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans hg2
      have h5 : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hk1
      have h6 : θ * (ρ * L) ≤ θ * k := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
      have h7 : Real.exp 1 * ((n : ℝ) * q ^ k) ≤ Real.exp 1 * (a * L) :=
        mul_le_mul_of_nonneg_left h4 he.le
      have h8 : θ * (ρ * L) = Real.exp 1 * (a * L) := by rw [← mul_assoc, hθρ]; ring
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    refine (geom_sum_Ico_le_of_lt_one hθ0.le hθ1).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have e : θ ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log θ) := by
      rw [Real.exp_natCast_mul, Real.exp_log hθ0]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1.le
    push_cast
    nlinarith
  unfold s056F
  rw [← hρdef, ← hθdef]
  linarith

/-- **The suitable sets at one size**: at a size `n` where the lattice has the gap
`U_{m+1} ≤ a L < b L ≤ U_m`, the probability that some set is suitable (`s057bWeak`) is at most
`s056F a b L`. -/
theorem s057b_weak_bound_at {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b : ℝ} (ha0 : 0 < a)
    (ha : a * Real.exp 1 < 1) (hb : 5 ≤ b) {n m : ℕ} (hn : 1 ≤ n)
    (hg1 : b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m)
    (hg2 : (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n)
    (hL : 2 / s056ρ a ≤ coverL p n)
    (hlog : Real.log (coverL p n) ≤ (1 - s056ρ a) * coverL p n) :
    pr p (fun x : Fin n × Fin n → Bool => ∃ S, s057bWeak x S) ≤ s056F a b (coverL p n) :=
  s057b_bound_at hp0 hp1 ha0 ha hb hn hg1 hg2 hL hlog _
    (fun A r hA => s057b_first_moment hp0.le hp1.le n A r hA)

end Modal.Random
