import Maths.Random.PathStages

/-!
# S113, part 1: counting lemmas for Lemma 113 (confined covering)

* `s113_descFac_le`, `s113_choose_sub_le`: `C(N-k, τ-k) ≤ C(N, τ) (τ/N)^k` for `k ≤ τ ≤ N`.
* `s113_sum_pow_inter_le`: for a fixed `τ`-set `T` of a set of `N` elements and `z ≥ 1`,
  `∑_{|T'| = τ} z^{|T ∩ T'|} ≤ C(N, τ) e^{(z-1) τ²/N}` (the book bounds the same sum, written by
  `j = |T ∩ T'|`, by `C(N,τ)² ∑_j (τ² z/(N-τ))^j/j!`; here by expanding `z^{|A|}` as
  `∑_{U ⊆ A} (z-1)^{|U|}` and counting the `T' ⊇ U`).
* `s113_card_near_le`: the `ρ`-sets `R'` with fewer than `H` points outside a `ρ`-set `R` number
  at most `H² (ρ+1)^H (d+1)^H` (the book: `C(ρ,μ) C(d,μ) ≤ (ρd)^μ` for `μ = |R' \ R|`).
-/

namespace Modal.Random

open Finset

/-- `τ (τ-1)⋯(τ-k+1) N^k ≤ N (N-1)⋯(N-k+1) τ^k` for `τ ≤ N`. -/
lemma s113_descFac_le {τ N : ℕ} (h : τ ≤ N) (k : ℕ) :
    τ.descFactorial k * N ^ k ≤ N.descFactorial k * τ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (τ - k) * N ≤ (N - k) * τ := by
      rcases le_or_gt k τ with hk | hk
      · have e1 : (τ - k) * N + k * N = τ * N := by rw [← add_mul, Nat.sub_add_cancel hk]
        have e2 : (N - k) * τ + k * τ = N * τ := by
          rw [← add_mul, Nat.sub_add_cancel (hk.trans h)]
        have : k * τ ≤ k * N := Nat.mul_le_mul_left _ h
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hk.le]; simp
    calc (τ - k) * τ.descFactorial k * (N ^ k * N)
        = (τ.descFactorial k * N ^ k) * ((τ - k) * N) := by ring
      _ ≤ (N.descFactorial k * τ ^ k) * ((N - k) * τ) := Nat.mul_le_mul ih h2
      _ = (N - k) * N.descFactorial k * (τ ^ k * τ) := by ring

/-- `C(N-k, τ-k) N^k ≤ C(N, τ) τ^k` for `k ≤ τ ≤ N`. -/
lemma s113_choose_sub_le {k τ N : ℕ} (hk : k ≤ τ) (h : τ ≤ N) :
    (N - k).choose (τ - k) * N ^ k ≤ N.choose τ * τ ^ k := by
  have hc := Nat.choose_mul (n := N) (k := τ) (s := k) hk
  have hd := s113_descFac_le h k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    at hd
  have hd' : τ.choose k * N ^ k ≤ N.choose k * τ ^ k := by
    have : k.factorial * (τ.choose k * N ^ k) ≤ k.factorial * (N.choose k * τ ^ k) := by
      calc k.factorial * (τ.choose k * N ^ k) = k.factorial * τ.choose k * N ^ k := by ring
        _ ≤ k.factorial * N.choose k * τ ^ k := hd
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos k)
  have hpos : 0 < N.choose k := Nat.choose_pos (hk.trans h)
  have : N.choose k * ((N - k).choose (τ - k) * N ^ k) ≤ N.choose k * (N.choose τ * τ ^ k) := by
    calc N.choose k * ((N - k).choose (τ - k) * N ^ k)
        = N.choose k * (N - k).choose (τ - k) * N ^ k := by ring
      _ = N.choose τ * τ.choose k * N ^ k := by rw [hc]
      _ = N.choose τ * (τ.choose k * N ^ k) := by ring
      _ ≤ N.choose τ * (N.choose k * τ ^ k) := Nat.mul_le_mul_left _ hd'
      _ = N.choose k * (N.choose τ * τ ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

/-- The real form: `C(N-k, τ-k) ≤ C(N, τ) (τ/N)^k`. -/
lemma s113_choose_sub_le_real {k τ N : ℕ} (hk : k ≤ τ) (h : τ ≤ N) (hN : 0 < N) :
    ((N - k).choose (τ - k) : ℝ) ≤ (N.choose τ : ℝ) * ((τ : ℝ) / N) ^ k := by
  have := s113_choose_sub_le hk h
  have h' : ((N - k).choose (τ - k) : ℝ) * (N : ℝ) ^ k ≤ (N.choose τ : ℝ) * (τ : ℝ) ^ k := by
    exact_mod_cast this
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hNk]
  exact h'

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The `τ`-sets containing a fixed set `U` number at most `C(N - |U|, τ - |U|)`. -/
lemma s113_card_supset_le (U : Finset B) (τ : ℕ) :
    (((univ : Finset B).powersetCard τ).filter (fun T' => U ⊆ T')).card ≤
      (Fintype.card B - U.card).choose (τ - U.card) := by
  have hinj : Set.InjOn (fun T' : Finset B => T' \ U)
      ((((univ : Finset B).powersetCard τ).filter (fun T' => U ⊆ T')) : Set (Finset B)) := by
    intro A hA A' hA' hAA
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hA hA'
    have e1 : A = (A \ U) ∪ U := (sdiff_union_of_subset hA.2).symm
    have e2 : A' = (A' \ U) ∪ U := (sdiff_union_of_subset hA'.2).symm
    simp only at hAA
    rw [e1, e2, hAA]
  have hmaps : Set.MapsTo (fun T' : Finset B => T' \ U)
      ((((univ : Finset B).powersetCard τ).filter (fun T' => U ⊆ T')) : Set (Finset B))
      (((univ \ U).powersetCard (τ - U.card)) : Set (Finset B)) := by
    intro A hA
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hA ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hA.2, hA.1.2]
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ] at this
  exact this

/-- **The sum over `T'`**: `∑_{|T'| = τ} z^{|T ∩ T'|} ≤ C(N, τ) e^{(z-1)τ²/N}` for `z ≥ 1`. -/
theorem s113_sum_pow_inter_le {τ : ℕ} (T : Finset B) (hT : T.card = τ)
    (hτN : τ ≤ Fintype.card B) {z : ℝ} (hz : 1 ≤ z) :
    ∑ T' ∈ (univ : Finset B).powersetCard τ, z ^ (T ∩ T').card ≤
      ((Fintype.card B).choose τ : ℝ) * Real.exp ((z - 1) * τ ^ 2 / Fintype.card B) := by
  set N := Fintype.card B
  set w := z - 1 with hw
  have hw0 : 0 ≤ w := by linarith
  set P := (univ : Finset B).powersetCard τ
  have hN : 0 < N ∨ τ = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · right; omega
    · left; exact h
  -- `z^{|A|} = ∑_{U ⊆ A} w^{|U|}`
  have hexp : ∀ A : Finset B, z ^ A.card = ∑ U ∈ A.powerset, w ^ U.card := by
    intro A
    have := sum_pow_mul_eq_add_pow w (1 : ℝ) A
    simp only [one_pow, mul_one] at this
    rw [this, hw]; ring_nf
  calc ∑ T' ∈ P, z ^ (T ∩ T').card
      = ∑ T' ∈ P, ∑ U ∈ T.powerset, (if U ⊆ T' then w ^ U.card else 0) := by
        refine sum_congr rfl fun T' _ => ?_
        rw [hexp, ← sum_filter]
        congr 1
        ext U
        simp only [mem_powerset, mem_filter, subset_inter_iff]
    _ = ∑ U ∈ T.powerset, w ^ U.card * ((P.filter fun T' => U ⊆ T').card : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ U ∈ T.powerset, w ^ U.card * ((N.choose τ : ℝ) * ((τ : ℝ) / N) ^ U.card) := by
        refine sum_le_sum fun U hU => ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw0 _)
        have hUτ : U.card ≤ τ := hT ▸ card_le_card (mem_powerset.1 hU)
        refine le_trans (Nat.cast_le.2 (s113_card_supset_le U τ)) ?_
        rcases hN with hN | hN
        · exact s113_choose_sub_le_real hUτ hτN hN
        · subst hN
          have : U.card = 0 := by omega
          simp [this]
    _ = (N.choose τ : ℝ) * (w * τ / N + 1) ^ τ := by
        have e := sum_pow_mul_eq_add_pow (w * τ / N) (1 : ℝ) T
        rw [hT] at e
        rw [← e, mul_sum]
        refine sum_congr rfl fun U _ => ?_
        rw [one_pow, mul_one, mul_div_assoc, mul_pow]
        ring
    _ ≤ (N.choose τ : ℝ) * Real.exp (w * τ ^ 2 / N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : w * τ / N + 1 ≤ Real.exp (w * τ / N) := by
          have := Real.add_one_le_exp (w * τ / N); linarith
        calc (w * τ / N + 1) ^ τ ≤ Real.exp (w * τ / N) ^ τ :=
              pow_le_pow_left₀ (by positivity) h1 τ
          _ = Real.exp (w * τ ^ 2 / N) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **The near pairs**: at most `H² (ρ+1)^H (d+1)^H` sets `R'` of size `ρ` have fewer than `H`
points outside a fixed `ρ`-set `R`. -/
lemma s113_card_near_le {ρ : ℕ} (R : Finset D) (hR : R.card = ρ) (H : ℕ) :
    (((univ : Finset D).powersetCard ρ).filter (fun R' => (R' \ R).card < H)).card ≤
      H * (Fintype.card D + 1) ^ H * (H * (ρ + 1) ^ H) := by
  let small := fun U : Finset D => U.powerset.filter (fun A => A.card < H)
  calc _ ≤ ((small univ ×ˢ small R).image fun AB => (R \ AB.2) ∪ AB.1).card := card_le_card ?_
    _ ≤ (small univ ×ˢ small R).card := card_image_le
    _ = (small univ).card * (small R).card := card_product _ _
    _ ≤ (H * (Fintype.card D + 1) ^ H) * (H * (ρ + 1) ^ H) :=
        Nat.mul_le_mul (by have := card_small_le (univ : Finset D) H; rwa [card_univ] at this)
          (by have := card_small_le R H; rwa [hR] at this)
  intro R' hR'
  simp only [mem_filter, mem_powersetCard] at hR'
  rw [mem_image]
  refine ⟨(R' \ R, R \ R'), ?_, ?_⟩
  · have hc : (R \ R').card = (R' \ R).card := card_sdiff_comm (by rw [hR, hR'.1.2])
    simp only [small, mem_product, mem_filter, mem_powerset, subset_univ, true_and,
      sdiff_subset, hc]
    exact ⟨hR'.2, hR'.2⟩
  · ext d
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

end Modal.Random
