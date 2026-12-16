import Maths.Random.S159Moment

/-!
# S159, part 6: the sums over the box of sizes

* `s159_Dsum` (Theorem 159, sections 3 and 4): the first moment of case (D) over the box
  `[K, B]³` is at most `e^Δ (1/(2π) + (B+1)² τ e^{-K/200})`: the pairs `(q, r)` far from the
  mean are bounded by the Chernoff bound `s159_p_far`; the near pairs have `r = q + 1`, there is
  at most one, and its term is at most `1/(2π)` by `s159_two_pi`.
* `s159_Dsum_gen`: the same with any bound `T` for the near term `μ p_μ(q) p_μ(q+1) Ψ_q`, where
  `Ψ_q = ∑_t p_μ(t) e^{-u_t}` (for part 2).
* `s159_Csum`: the first moment of case (C) over `k ∈ [2, B]`, `(r, q, t) ∈ [K, B]³` is at most
  `(B+1)⁴ e² τ⁴ ((3/4)^K + τ²/n)`.
-/

namespace Modal.Random

open Real Finset
open scoped Nat

variable {n : ℕ}

/-- `u_r = n 2^{-r}` in the two forms. -/
lemma s159_u_eq (n : ℝ) (r : ℕ) : n * (1 / 2 : ℝ) ^ r = n / 2 ^ r := by
  rw [one_div_pow, mul_one_div]

/-- The near predicate. -/
def s159Near (n : ℝ) (r q : ℕ) : Prop :=
  |(q : ℝ) - n * (1 / 2 : ℝ) ^ r| < n * (1 / 2 : ℝ) ^ r / 4 ∧
    |(r : ℝ) - n * (1 / 2 : ℝ) ^ (q + 1)| < n * (1 / 2 : ℝ) ^ (q + 1) / 4

/-- The near pairs: `r = q + 1`. -/
lemma s159_near_eq {n : ℝ} (hn : 0 < n) {r q : ℕ} (hq : 10 ≤ q) (hr : 1 ≤ r)
    (h : s159Near n r q) : r = q + 1 := by
  obtain ⟨h1, h2⟩ := h
  rw [s159_u_eq] at h1 h2
  exact s159_near_r hn hq hr h1 h2

/-- The term of the pair `(q, r)`: `μ_q p_{u_r}(q) p_{μ_q}(r) Ψ`. -/
noncomputable def s159F (n : ℝ) (Ψ : ℕ → ℝ) (r q : ℕ) : ℝ :=
  (n * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ r) q *
    s159p (n * (1 / 2 : ℝ) ^ (q + 1)) r * Ψ q

/-- **The pair sum with a general bound for the near term.** -/
theorem s159_pair_sum {n : ℝ} (hn : 0 < n) {K B : ℕ} (hK : 10 ≤ K) {τ : ℝ}
    (hτ : n * (1 / 2 : ℝ) ^ K ≤ τ) {Ψ : ℕ → ℝ} (hΨ0 : ∀ q, 0 ≤ Ψ q) (hΨ1 : ∀ q, Ψ q ≤ 1)
    {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ q ∈ Icc K B, s159Near n (q + 1) q →
      (n * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
        s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) * Ψ q ≤ T) :
    ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, s159F n Ψ r q ≤
      T + ((B : ℝ) + 1) ^ 2 * τ * exp (-((K : ℝ) / 200)) := by
  classical
  rw [← Finset.sum_product']
  set S := Icc K B ×ˢ Icc K B with hS
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => s159Near n x.1 x.2)]
  have hF0 : ∀ r q, 0 ≤ s159F n Ψ r q := fun r q => by
    unfold s159F
    have := s159p_nonneg (μ := n * (1 / 2 : ℝ) ^ r) (by positivity) q
    have := s159p_nonneg (μ := n * (1 / 2 : ℝ) ^ (q + 1)) (by positivity) r
    have := hΨ0 q
    positivity
  have hμle : ∀ q, K ≤ q → n * (1 / 2 : ℝ) ^ (q + 1) ≤ τ := fun q hq =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) hn.le) hτ
  refine add_le_add ?_ ?_
  · -- the near pairs: at most one, each at most `T`
    have hcard : (S.filter (fun x => s159Near n x.1 x.2)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨haS, han⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbS, hbn⟩ := Finset.mem_filter.1 hb
      obtain ⟨har, haq⟩ := Finset.mem_product.1 haS
      obtain ⟨hbr, hbq⟩ := Finset.mem_product.1 hbS
      simp only [Finset.mem_Icc] at har haq hbr hbq
      have ea := s159_near_eq hn (by omega) (by omega) han
      have eb := s159_near_eq hn (by omega) (by omega) hbn
      have h1 := han.1; have h2 := hbn.1
      rw [ea, s159_u_eq] at h1
      rw [eb, s159_u_eq] at h2
      have := s159_near_unique hn (q := a.2) (q' := b.2) (by omega) h1 h2
      ext <;> omega
    calc ∑ x ∈ S.filter (fun x => s159Near n x.1 x.2), s159F n Ψ x.1 x.2
        ≤ ∑ _x ∈ S.filter (fun x => s159Near n x.1 x.2), T := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hxS, hxn⟩ := Finset.mem_filter.1 hx
          obtain ⟨hxr, hxq⟩ := Finset.mem_product.1 hxS
          simp only [Finset.mem_Icc] at hxr hxq
          have e := s159_near_eq hn (by omega) (by omega) hxn
          obtain ⟨r, q⟩ := x
          simp only at e hxn ⊢
          subst e
          exact hT q (Finset.mem_Icc.2 hxq) hxn
      _ = (S.filter (fun x => s159Near n x.1 x.2)).card * T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hT0
      _ = T := one_mul T
  · -- the far pairs
    have hcard : ((S.filter (fun x => ¬ s159Near n x.1 x.2)).card : ℝ) ≤ ((B : ℝ) + 1) ^ 2 := by
      have h1 : (S.filter (fun x => ¬ s159Near n x.1 x.2)).card ≤ S.card :=
        Finset.card_filter_le _ _
      have h2 : S.card ≤ (B + 1) ^ 2 := by
        rw [hS, Finset.card_product, Nat.card_Icc, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h1.trans h2
    calc ∑ x ∈ S.filter (fun x => ¬ s159Near n x.1 x.2), s159F n Ψ x.1 x.2
        ≤ ∑ _x ∈ S.filter (fun x => ¬ s159Near n x.1 x.2), τ * exp (-((K : ℝ) / 200)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hxS, hxn⟩ := Finset.mem_filter.1 hx
          obtain ⟨hxr, hxq⟩ := Finset.mem_product.1 hxS
          simp only [Finset.mem_Icc] at hxr hxq
          obtain ⟨r, q⟩ := x
          simp only at hxn hxr hxq ⊢
          unfold s159F
          set u := n * (1 / 2 : ℝ) ^ r
          set μ := n * (1 / 2 : ℝ) ^ (q + 1)
          have hu : 0 < u := by positivity
          have hμ : 0 < μ := by positivity
          have p1 := s159_p_le_one hu.le q
          have p2 := s159_p_le_one hμ.le r
          have p10 := s159p_nonneg hu.le q
          have p20 := s159p_nonneg hμ.le r
          have hΨ := hΨ1 q
          have hΨ' := hΨ0 q
          have hμτ := hμle q hxq.1
          have hKr' : (K : ℝ) ≤ r := by exact_mod_cast hxr.1
          have hKq' : (K : ℝ) ≤ q := by exact_mod_cast hxq.1
          have hKr : exp (-((r : ℝ) / 200)) ≤ exp (-((K : ℝ) / 200)) :=
            exp_le_exp.2 (by linarith)
          have hKq : exp (-((q : ℝ) / 200)) ≤ exp (-((K : ℝ) / 200)) :=
            exp_le_exp.2 (by linarith)
          -- one of the two factors is small
          have hsmall : s159p u q * s159p μ r ≤ exp (-((K : ℝ) / 200)) := by
            unfold s159Near at hxn
            rw [not_and_or] at hxn
            rcases hxn with h | h
            · have h' : 4 * (q : ℝ) ≤ 3 * u ∨ 5 * u ≤ 4 * q := by
                rw [not_lt, le_abs] at h
                rcases h with h | h
                · right; linarith
                · left; linarith
              have := s159_p_far hu (by omega) h'
              calc s159p u q * s159p μ r ≤ exp (-((q : ℝ) / 200)) * 1 :=
                    mul_le_mul this p2 p20 (exp_pos _).le
                _ ≤ _ := by rw [mul_one]; exact hKq
            · have h' : 4 * (r : ℝ) ≤ 3 * μ ∨ 5 * μ ≤ 4 * r := by
                rw [not_lt, le_abs] at h
                rcases h with h | h
                · right; linarith
                · left; linarith
              have := s159_p_far hμ (by omega) h'
              calc s159p u q * s159p μ r ≤ 1 * exp (-((r : ℝ) / 200)) :=
                    mul_le_mul p1 this p20 zero_le_one
                _ ≤ _ := by rw [one_mul]; exact hKr
          calc μ * s159p u q * s159p μ r * Ψ q = μ * (s159p u q * s159p μ r) * Ψ q := by ring
            _ ≤ τ * exp (-((K : ℝ) / 200)) * 1 :=
                mul_le_mul (mul_le_mul hμτ hsmall (mul_nonneg p10 p20) (by linarith)) hΨ hΨ'
                  (mul_nonneg (by linarith) (exp_pos _).le)
            _ = _ := mul_one _
      _ = (S.filter (fun x => ¬ s159Near n x.1 x.2)).card * (τ * exp (-((K : ℝ) / 200))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B : ℝ) + 1) ^ 2 * (τ * exp (-((K : ℝ) / 200))) :=
          mul_le_mul_of_nonneg_right hcard (by
            have : (0 : ℝ) ≤ n * (1 / 2 : ℝ) ^ K := by positivity
            have := exp_pos (-((K : ℝ) / 200))
            exact mul_nonneg (by linarith) this.le)
      _ = _ := by ring

/-- `Ψ_q = ∑_{t ∈ [K, B]} p_{μ_q}(t) e^{-u_t}`. -/
noncomputable def s159Psi (n : ℝ) (K B : ℕ) (q : ℕ) : ℝ :=
  ∑ t ∈ Icc K B, s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t * exp (-(n * (1 / 2 : ℝ) ^ t))

lemma s159Psi_nonneg {n : ℝ} (hn : 0 ≤ n) (K B q : ℕ) : 0 ≤ s159Psi n K B q :=
  Finset.sum_nonneg fun t _ => mul_nonneg (s159p_nonneg (by positivity) t) (exp_pos _).le

lemma s159Psi_le_one {n : ℝ} (hn : 0 ≤ n) (K B q : ℕ) : s159Psi n K B q ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (s159_p_sum_le (μ := n * (1 / 2 : ℝ) ^ (q + 1))
    (by positivity) (Icc K B))
  have h0 := s159p_nonneg (μ := n * (1 / 2 : ℝ) ^ (q + 1)) (by positivity) t
  have h1 : exp (-(n * (1 / 2 : ℝ) ^ t)) ≤ 1 := exp_le_one_iff.2 (by
    have : 0 ≤ n * (1 / 2 : ℝ) ^ t := by positivity
    linarith)
  calc s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t * exp (-(n * (1 / 2 : ℝ) ^ t))
      ≤ s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

/-- **The first moment of case (D) over the box**, with a general bound `T` for the near
term. -/
theorem s159_Dsum_gen {n K B : ℕ} (hn : 1 ≤ n) (hK : 10 ≤ K) {τ : ℝ}
    (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ τ) {Δ : ℝ}
    (hΔ : ∀ r ∈ Icc K B, ∀ q ∈ Icc K B, ∀ t ∈ Icc K B,
      (q : ℝ) * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q ≤ Δ)
    {T : ℝ} (hT0 : 0 ≤ T)
    (hT : ∀ q ∈ Icc K B, s159Near n (q + 1) q →
      ((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
        s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) * s159Psi n K B q ≤ T) :
    ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t ≤
      exp Δ * (T + ((B : ℝ) + 1) ^ 2 * τ * exp (-((K : ℝ) / 200))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpair := s159_pair_sum hn0 hK hτ (Ψ := s159Psi n K B) (s159Psi_nonneg hn0.le K B)
    (s159Psi_le_one hn0.le K B) hT0 hT
  calc ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t
      ≤ ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, exp Δ * s159F n (s159Psi n K B) r q := by
        refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q hq => ?_
        unfold s159F s159Psi
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => (s159_D_term r q t).trans ?_
        have hμ := s159p_nonneg (μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) (by positivity)
        have hu := s159p_nonneg (μ := (n : ℝ) * (1 / 2 : ℝ) ^ r) (by positivity)
        have : exp ((q : ℝ) * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q) ≤ exp Δ :=
          exp_le_exp.2 (hΔ r hr q hq t ht)
        have h0 : 0 ≤ ((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ r) q *
            s159p (n * (1 / 2 : ℝ) ^ (q + 1)) r * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t *
            exp (-(n * (1 / 2 : ℝ) ^ t)) := by
          have := hμ r; have := hμ t; have := hu q; have := exp_pos (-(n * (1 / 2 : ℝ) ^ t))
          positivity
        calc _ ≤ exp Δ * (((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ r) q *
            s159p (n * (1 / 2 : ℝ) ^ (q + 1)) r * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) t *
            exp (-(n * (1 / 2 : ℝ) ^ t))) := mul_le_mul_of_nonneg_right this h0
          _ = _ := by ring
    _ = exp Δ * ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, s159F n (s159Psi n K B) r q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpair (exp_pos _).le

/-- **The first moment of case (D) over the box** (part 1: the near term is at most
`1/(2π)`). -/
theorem s159_Dsum {n K B : ℕ} (hn : 1 ≤ n) (hK : 10 ≤ K) {τ : ℝ}
    (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ τ) {Δ : ℝ}
    (hΔ : ∀ r ∈ Icc K B, ∀ q ∈ Icc K B, ∀ t ∈ Icc K B,
      (q : ℝ) * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q ≤ Δ) :
    ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t ≤
      exp Δ * (1 / (2 * π) + ((B : ℝ) + 1) ^ 2 * τ * exp (-((K : ℝ) / 200))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine s159_Dsum_gen hn hK hτ hΔ (by positivity) fun q _ _ => ?_
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)
  have hμ : 0 ≤ μ := by positivity
  have h2 := s159_two_pi hμ q
  have hΨ := s159Psi_le_one hn0.le K B q
  have hΨ0 := s159Psi_nonneg hn0.le K B q
  have h0 : 0 ≤ μ * s159p μ q * s159p μ (q + 1) := by
    have := s159p_nonneg hμ q; have := s159p_nonneg hμ (q + 1); positivity
  calc μ * s159p μ q * s159p μ (q + 1) * s159Psi n K B q ≤ 1 / (2 * π) * 1 :=
        mul_le_mul h2 hΨ hΨ0 (by positivity)
    _ = _ := mul_one _

/-- **The first moment of case (C)**, summed over `k ∈ [2, B]` and the box. -/
theorem s159_Csum (β : Fin 4 → Bool) (hβ : (β 2 = false ∧ β 3 = false) ∨
      (β 1 = false ∧ β 3 = false)) {n K B : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) {τ : ℝ}
    (hτ1 : 1 ≤ τ) (hτ : (n : ℝ) * (1 / 2 : ℝ) ^ K ≤ τ) (hτn : τ ^ 2 ≤ n)
    (hB : 4 * (B : ℝ) * τ ≤ n) :
    ∑ k ∈ Icc 2 B, ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤
      ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set W := exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n) with hW
  have hW0 : 0 ≤ W := by positivity
  have hu : ∀ x, K ≤ x → (n : ℝ) * (1 / 2 : ℝ) ^ x ≤ τ := fun x hx =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hx)
      hn0.le) hτ
  -- one term
  have hone : ∀ k ∈ Icc 2 B, ∀ r ∈ Icc K B, ∀ q ∈ Icc K B, ∀ t ∈ Icc K B,
      ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤ W := by
    intro k hk r hr q hq t ht
    simp only [Finset.mem_Icc] at hk hr hq ht
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hm : ∀ x, K ≤ x → ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ x ≤ 1 := by
      intro x hx
      have h1 : ((j + 2 + r + q + t : ℕ) : ℝ) ≤ 4 * B := by
        have : j + 2 + r + q + t ≤ 4 * B := by omega
        exact_mod_cast this
      have h2 := hu x hx
      have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ x := by positivity
      calc ((j + 2 + r + q + t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ x ≤ 4 * B * (τ / n) :=
            mul_le_mul h1 (by rw [le_div_iff₀ hn0]; linarith) h3 (by positivity)
        _ = 4 * B * τ / n := by ring
        _ ≤ 1 := by rw [div_le_one hn0]; exact hB
    have hbound : ∑ ω ∈ s062Cfg n (s159sz (j + 2) r q t), pr (1 / 2 : ℝ) (s159C β ω) ≤
        exp 2 * τ ^ (2 * (j + 2)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K / (n : ℝ) ^ j := by
      rcases hβ with ⟨h2, h3⟩ | ⟨h1, h3⟩
      · exact s159_C_termA β h2 h3 (by omega) hr.1 hτ1 hn (hu q hq.1) (hu t ht.1)
          (hm r hr.1) (hm q hq.1)
      · exact s159_C_termB β h1 h3 (by omega) hq.1 hτ1 hn (hu r hr.1) (hu t ht.1)
          (hm r hr.1) (hm q hq.1)
    refine hbound.trans ?_
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · subst h0
      have e1 : exp 2 * τ ^ (2 * (0 + 2)) * (1 - (1 / 2 : ℝ) ^ (0 + 2)) ^ K / (n : ℝ) ^ 0 =
          exp 2 * τ ^ 4 * (3 / 4) ^ K := by norm_num
      rw [e1, hW]
      have : 0 ≤ τ ^ 2 / n := by positivity
      gcongr
      linarith
    · -- `τ^{2k}/n^j ≤ τ⁴ τ²/n`
      have hx : τ ^ 2 / n ≤ 1 := by rw [div_le_one hn0]; exact hτn
      have hx0 : 0 ≤ τ ^ 2 / n := by positivity
      have hg : (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K ≤ 1 := pow_le_one₀ (by
        have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith)
        (by have : (0 : ℝ) ≤ (1 / 2) ^ (j + 2) := (by positivity)
            linarith)
      have hg0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K := pow_nonneg (by
        have : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith) _
      have e : τ ^ (2 * (j + 2)) / (n : ℝ) ^ j = τ ^ 4 * (τ ^ 2 / n) ^ j := by
        rw [div_pow, ← pow_mul]; field_simp; ring
      have hxj : (τ ^ 2 / n) ^ j ≤ τ ^ 2 / n := pow_le_of_le_one hx0 hx (by omega)
      calc exp 2 * τ ^ (2 * (j + 2)) * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K / (n : ℝ) ^ j
          = exp 2 * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K * (τ ^ (2 * (j + 2)) / (n : ℝ) ^ j) := by
            ring
        _ = exp 2 * (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ K * (τ ^ 4 * (τ ^ 2 / n) ^ j) := by rw [e]
        _ ≤ exp 2 * 1 * (τ ^ 4 * (τ ^ 2 / n)) := by gcongr
        _ ≤ W := by
            rw [hW]
            have h34 : (0 : ℝ) ≤ (3 / 4) ^ K := by positivity
            have e2 : exp 2 * 1 * (τ ^ 4 * (τ ^ 2 / n)) = exp 2 * τ ^ 4 * (τ ^ 2 / n) := by ring
            rw [e2]
            gcongr
            linarith
  -- the count
  have hcI : ∀ a b : ℕ, ((Icc a B).card : ℝ) ≤ B + 1 := fun a b => by
    rw [Nat.card_Icc]; have : B + 1 - a ≤ B + 1 := Nat.sub_le _ _; exact_mod_cast this
  calc ∑ k ∈ Icc 2 B, ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
        ∑ ω ∈ s062Cfg n (s159sz k r q t), pr (1 / 2 : ℝ) (s159C β ω)
      ≤ ∑ _k ∈ Icc 2 B, ∑ _r ∈ Icc K B, ∑ _q ∈ Icc K B, ∑ _t ∈ Icc K B, W := by
        gcongr with k hk r hr q hq t ht
        exact hone k hk r hr q hq t ht
    _ = ((Icc 2 B).card : ℝ) * (((Icc K B).card : ℝ) * (((Icc K B).card : ℝ) *
          (((Icc K B).card : ℝ) * W))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B : ℝ) + 1) * (((B : ℝ) + 1) * (((B : ℝ) + 1) * (((B : ℝ) + 1) * W))) := by
        gcongr <;> exact hcI _ 0
    _ = _ := by ring

end Modal.Random
