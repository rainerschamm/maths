import Maths.Random.S154Defs
import Maths.Random.S062Ratio

/-!
# S154, part 2: two configurations, and the sum over the leaf sets

For `V, V'` of size `v` in `D` with `|V ∩ V'| = i`, `q = 2^{-v}` and `X, X'` of size `xs` in
`O` with `|X ∩ X'| = a`:

* `s154_prod_f`: `∏_{o ∈ O} f(o) = u^a q^{2(xs-a)} Q^{|O| - xs - (xs - a)}`, `u = 2^{-|V ∪ V'|}`,
  `Q = 1 - 2q + u`.
* `s154_pair_le`: `Pr(G ∧ G') ≤ e^{2nδ} π₀² (2^i)^a / (1-q)^{2 xs}` with
  `δ = q²(2^i - 1)/(1-q)²` and `π₀ = (1-q)^{|Tᶜ|} q^{xs} (1-q)^{|O|-xs}` (the leaf part of `π`
  without (C)).
* `s154_sum_XX`: `∑_{X, X'} (2^i)^{|X ∩ X'|} ≤ C(|O|, xs)² exp(xs² 2^i/(|O| + 1 - xs))`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The product of the per-point factors. -/
lemma s154_prod_f {O V V' X X' : Finset (Fin n)} {xs : ℕ} (hX : X ⊆ O) (hX' : X' ⊆ O)
    (hXc : X.card = xs) (hX'c : X'.card = xs) :
    ∏ o ∈ O, s154f V V' X X' o = ((1 / 2 : ℝ) ^ (V ∪ V').card) ^ (X ∩ X').card *
      ((1 / 2 : ℝ) ^ V.card) ^ (xs - (X ∩ X').card) * ((1 / 2 : ℝ) ^ V'.card) ^
        (xs - (X ∩ X').card) *
      (1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card) ^
        (O.card - xs - (xs - (X ∩ X').card)) := by
  classical
  set a := (X ∩ X').card
  rw [← Finset.prod_filter_mul_prod_filter_not O (fun o => o ∈ X)]
  have e1 : O.filter (fun o => o ∈ X) = X := by
    ext o; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  rw [e1, ← Finset.prod_filter_mul_prod_filter_not X (fun o => o ∈ X'),
    ← Finset.prod_filter_mul_prod_filter_not (O.filter fun o => o ∉ X) (fun o => o ∈ X')]
  have c1 : (X.filter fun o => o ∈ X').card = a := by
    rw [filter_mem_eq_inter]
  have c2 : (X.filter fun o => o ∉ X').card = xs - a := by
    have := card_filter_add_card_filter_not (s := X) (fun o => o ∈ X')
    omega
  have e3 : ((O.filter fun o => o ∉ X).filter fun o => o ∈ X') =
      X'.filter fun o => o ∉ X := by
    ext o; simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hX' h.1, h.2⟩, h.1⟩⟩
  have c3 : (X'.filter fun o => o ∉ X).card = xs - a := by
    have := card_filter_add_card_filter_not (s := X') (fun o => o ∈ X)
    have h2 : (X'.filter fun o => o ∈ X).card = a := by
      rw [filter_mem_eq_inter, inter_comm]
    omega
  have c4 : ((O.filter fun o => o ∉ X).filter fun o => o ∉ X').card =
      O.card - xs - (xs - a) := by
    have h1 := card_filter_add_card_filter_not (s := O) (fun o => o ∈ X)
    have h2 := card_filter_add_card_filter_not (s := O.filter fun o => o ∉ X)
      (fun o => o ∈ X')
    rw [e1, hXc] at h1
    rw [e3, c3] at h2
    omega
  rw [e3]
  have p1 : ∏ o ∈ X.filter (fun o => o ∈ X'), s154f V V' X X' o =
      ((1 / 2 : ℝ) ^ (V ∪ V').card) ^ a := by
    rw [Finset.prod_congr rfl fun o ho => ?_, prod_const, c1]
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    simp [s154f, h1, h2]
  have p2 : ∏ o ∈ X.filter (fun o => o ∉ X'), s154f V V' X X' o =
      ((1 / 2 : ℝ) ^ V.card) ^ (xs - a) := by
    rw [Finset.prod_congr rfl fun o ho => ?_, prod_const, c2]
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    simp [s154f, h1, h2]
  have p3 : ∏ o ∈ X'.filter (fun o => o ∉ X), s154f V V' X X' o =
      ((1 / 2 : ℝ) ^ V'.card) ^ (xs - a) := by
    rw [Finset.prod_congr rfl fun o ho => ?_, prod_const, c3]
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    simp [s154f, h1, h2]
  have p4 : ∏ o ∈ (O.filter fun o => o ∉ X).filter (fun o => o ∉ X'), s154f V V' X X' o =
      (1 - (1 / 2 : ℝ) ^ V.card - (1 / 2 : ℝ) ^ V'.card + (1 / 2 : ℝ) ^ (V ∪ V').card) ^
        (O.card - xs - (xs - a)) := by
    rw [Finset.prod_congr rfl fun o ho => ?_, prod_const, c4]
    obtain ⟨⟨-, h1⟩, h2⟩ := (mem_filter.1 ho).imp_left mem_filter.1
    simp [s154f, h1, h2]
  rw [p1, p2, p3, p4]; ring

/-- `|V ∪ V'| = 2v - i`. -/
lemma s154_card_union {V V' : Finset (Fin n)} {v : ℕ} (hV : V.card = v) (hV' : V'.card = v) :
    (V ∪ V').card + (V ∩ V').card = 2 * v := by
  rw [card_union_add_card_inter, hV, hV']; ring

/-- `(1/2)^{|V ∪ V'|} = q² 2^i`. -/
lemma s154_half_union {V V' : Finset (Fin n)} {v : ℕ} (hV : V.card = v) (hV' : V'.card = v) :
    (1 / 2 : ℝ) ^ (V ∪ V').card = ((1 / 2 : ℝ) ^ v) ^ 2 * (2 : ℝ) ^ (V ∩ V').card := by
  have h := s154_card_union hV hV'
  calc (1 / 2 : ℝ) ^ (V ∪ V').card
      = (1 / 2 : ℝ) ^ (V ∪ V').card * ((1 / 2 : ℝ) * 2) ^ (V ∩ V').card := by norm_num
    _ = (1 / 2 : ℝ) ^ ((V ∪ V').card + (V ∩ V').card) * (2 : ℝ) ^ (V ∩ V').card := by
        rw [mul_pow, pow_add]; ring
    _ = _ := by rw [h, mul_comm 2 v, pow_mul]

/-- **The pair bound** in the form used for the far pairs. -/
theorem s154_pair_le {D T O V V' X X' : Finset (Fin n)} {v xs : ℕ} (hDO : Disjoint D O)
    (hV : V ⊆ D) (hV' : V' ⊆ D) (hVc : V.card = v) (hV'c : V'.card = v)
    (hX : X ⊆ O) (hX' : X' ⊆ O) (hXc : X.card = xs) (hX'c : X'.card = xs)
    (hq : (1 / 2 : ℝ) ^ v ≤ 1 / 2) :
    pr (1 / 2) (fun x => s154G T O (V, X) x ∧ s154G T O (V', X') x) ≤
      Real.exp (2 * n * (((1 / 2 : ℝ) ^ v) ^ 2 * ((2 : ℝ) ^ (V ∩ V').card - 1) /
        (1 - (1 / 2 : ℝ) ^ v) ^ 2)) *
      ((1 - (1 / 2 : ℝ) ^ v) ^ (univ \ T).card * (((1 / 2 : ℝ) ^ v) ^ xs *
        (1 - (1 / 2 : ℝ) ^ v) ^ (O.card - xs))) ^ 2 *
      ((2 : ℝ) ^ (V ∩ V').card) ^ (X ∩ X').card / ((1 - (1 / 2 : ℝ) ^ v) ^ (2 * xs)) := by
  classical
  have hVO : Disjoint (V ∪ V') O := by
    rw [disjoint_union_left]
    exact ⟨hDO.mono_left hV, hDO.mono_left hV'⟩
  have h0 := s154_pr_GG_le (T := T) (X := X) (X' := X') hVO
  rw [s154_prod_f hX hX' hXc hX'c, s154_half_union hVc hV'c, hVc, hV'c] at h0
  refine h0.trans ?_
  set q := (1 / 2 : ℝ) ^ v with hqdef
  set i := (V ∩ V').card
  set a := (X ∩ X').card
  set N := (univ \ T).card
  set o := O.card
  have hq0 : 0 < q := by positivity
  have h1q : 0 < 1 - q := by linarith
  have hai : a ≤ xs := by rw [← hXc]; exact card_le_card inter_subset_left
  have hUo : 2 * xs - a ≤ o := by
    have := card_le_card (union_subset hX hX')
    have h2 := card_union_add_card_inter X X'
    omega
  have hNn : N ≤ n := by
    calc N ≤ (univ : Finset (Fin n)).card := card_le_card sdiff_subset
      _ = n := by simp
  have hon : o ≤ n := by
    calc o ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  set R := o - xs - (xs - a) with hR
  have hRe : R + (xs - a) = o - xs := by omega
  have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  set δ := q ^ 2 * ((2 : ℝ) ^ i - 1) / (1 - q) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  have hQ : 1 - q - q + q ^ 2 * (2 : ℝ) ^ i = (1 - q) ^ 2 * (1 + δ) := by
    rw [hδ]; field_simp; ring
  rw [hQ]
  have hpow : ∀ e : ℕ, ((1 - q) ^ 2 * (1 + δ)) ^ e = (1 - q) ^ (2 * e) * (1 + δ) ^ e :=
    fun e => by rw [mul_pow, pow_mul]
  rw [hpow, hpow]
  have hexp : (1 + δ) ^ N * (1 + δ) ^ R ≤ Real.exp (2 * n * δ) := by
    rw [← pow_add]
    calc (1 + δ) ^ (N + R) ≤ Real.exp δ ^ (N + R) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
      _ = Real.exp ((N + R : ℕ) * δ) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (2 * n * δ) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hδ0)
          have : N + R ≤ 2 * n := by omega
          exact_mod_cast this
  -- `(1-q)^{2R} (1-q)^{2(xs - a)} = (1-q)^{2(o - xs)}` and `(1-q)^{2 xs} ≤ (1-q)^{2(xs-a)}`
  have hsplit : (1 - q) ^ (2 * R) * (1 - q) ^ (2 * (xs - a)) = (1 - q) ^ (2 * (o - xs)) := by
    rw [← pow_add, ← mul_add, hRe]
  have hle : (1 - q) ^ (2 * xs) ≤ (1 - q) ^ (2 * (xs - a)) :=
    pow_le_pow_of_le_one h1q.le (by linarith) (by omega)
  have hpos : 0 < (1 - q) ^ (2 * xs) := by positivity
  rw [le_div_iff₀ hpos]
  have hqpow : (q ^ 2 * (2 : ℝ) ^ i) ^ a * q ^ (xs - a) * q ^ (xs - a) =
      ((2 : ℝ) ^ i) ^ a * (q ^ xs) ^ 2 := by
    rw [show (q ^ xs) ^ 2 = q ^ (2 * a) * q ^ (xs - a) * q ^ (xs - a) by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega, mul_pow, ← pow_mul]
    ring
  -- assemble
  have hA : 0 ≤ (1 + δ) ^ N * (1 + δ) ^ R := by positivity
  have hB : 0 ≤ (1 - q) ^ (2 * N) * (q ^ 2 * (2 : ℝ) ^ i) ^ a * q ^ (xs - a) * q ^ (xs - a) *
      (1 - q) ^ (2 * R) := by positivity
  calc (1 - q) ^ (2 * N) * (1 + δ) ^ N * ((q ^ 2 * (2 : ℝ) ^ i) ^ a * q ^ (xs - a) *
        q ^ (xs - a) * ((1 - q) ^ (2 * R) * (1 + δ) ^ R)) * (1 - q) ^ (2 * xs)
      = ((1 + δ) ^ N * (1 + δ) ^ R) * ((1 - q) ^ (2 * N) * (q ^ 2 * (2 : ℝ) ^ i) ^ a *
          q ^ (xs - a) * q ^ (xs - a) * (1 - q) ^ (2 * R)) * (1 - q) ^ (2 * xs) := by ring
    _ ≤ Real.exp (2 * n * δ) * ((1 - q) ^ (2 * N) * (q ^ 2 * (2 : ℝ) ^ i) ^ a *
          q ^ (xs - a) * q ^ (xs - a) * (1 - q) ^ (2 * R)) * (1 - q) ^ (2 * (xs - a)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp hB) hle hpos.le ?_
        positivity
    _ = Real.exp (2 * n * δ) * ((1 - q) ^ N * (q ^ xs * (1 - q) ^ (o - xs))) ^ 2 *
          ((2 : ℝ) ^ i) ^ a := by
        have e2 : ((1 - q) ^ N * (q ^ xs * (1 - q) ^ (o - xs))) ^ 2 =
            (1 - q) ^ (2 * N) * (q ^ xs) ^ 2 * (1 - q) ^ (2 * (o - xs)) := by
          simp only [mul_pow, ← pow_mul]
          ring
        rw [e2]
        linear_combination (Real.exp (2 * n * δ) * (1 - q) ^ (2 * N) *
          ((q ^ 2 * (2 : ℝ) ^ i) ^ a * q ^ (xs - a) * q ^ (xs - a))) * hsplit +
          (Real.exp (2 * n * δ) * (1 - q) ^ (2 * N) * (1 - q) ^ (2 * (o - xs))) * hqpow

/-- **The sum over the second leaf set**:
`∑_{X'} (2^i)^{|X ∩ X'|} ≤ C(|O|, xs) exp(xs² 2^i/(|O| + 1 - xs))`. -/
theorem s154_sum_X' {O X : Finset (Fin n)} {xs i : ℕ} (hX : X ⊆ O) (hXc : X.card = xs)
    (hxo : xs ≤ O.card) :
    ∑ X' ∈ powersetCard xs O, ((2 : ℝ) ^ i) ^ (X ∩ X').card ≤
      (O.card.choose xs : ℝ) * Real.exp ((xs : ℝ) ^ 2 * 2 ^ i / ((O.card + 1 - xs : ℕ) : ℝ)) := by
  classical
  set z : Fin n → ℝ := fun o => if o ∈ X then (2 : ℝ) ^ i else 1 with hz
  have hz0 : ∀ o, 0 ≤ z o := fun o => by simp only [hz]; split_ifs <;> positivity
  have hprod : ∀ X' : Finset (Fin n), ∏ o ∈ X', z o = ((2 : ℝ) ^ i) ^ (X ∩ X').card := by
    intro X'
    simp only [hz]
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, inter_comm]
  have hsum : ∑ o ∈ O, z o = xs * (2 : ℝ) ^ i + ((O.card - xs : ℕ) : ℝ) := by
    simp only [hz]
    rw [Finset.sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have e1 : O.filter (fun o => o ∈ X) = X := by
      ext o; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    have e2 := card_filter_add_card_filter_not (s := O) (fun o => o ∈ X)
    rw [e1, hXc] at e2
    rw [e1, hXc, show (O.filter fun o => o ∉ X).card = O.card - xs by omega]
  have hes := esymm_le z hz0 O xs
  simp_rw [hprod, hsum] at hes
  refine hes.trans ?_
  set o := O.card
  set w : ℝ := ((o + 1 - xs : ℕ) : ℝ) with hw
  have hw0 : 0 < w := by rw [hw]; exact_mod_cast (by omega : 0 < o + 1 - xs)
  have hch := s062_choose_ge o xs
  have hfac : (0 : ℝ) < xs.factorial := by exact_mod_cast Nat.factorial_pos xs
  have hbase : xs * (2 : ℝ) ^ i + ((o - xs : ℕ) : ℝ) ≤ w * Real.exp (xs * 2 ^ i / w) := by
    have h1 : ((o - xs : ℕ) : ℝ) ≤ w := by
      rw [hw]; exact_mod_cast (by omega : o - xs ≤ o + 1 - xs)
    have h2 := Real.add_one_le_exp (xs * 2 ^ i / w)
    have h3 : w * (xs * 2 ^ i / w + 1) = xs * 2 ^ i + w := by field_simp
    nlinarith
  have hb0 : 0 ≤ xs * (2 : ℝ) ^ i + ((o - xs : ℕ) : ℝ) := by positivity
  calc (xs * (2 : ℝ) ^ i + ((o - xs : ℕ) : ℝ)) ^ xs / xs.factorial
      ≤ (w * Real.exp (xs * 2 ^ i / w)) ^ xs / xs.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 hbase _) hfac.le
    _ = w ^ xs / xs.factorial * Real.exp ((xs : ℝ) ^ 2 * 2 ^ i / w) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le

end Modal.Random
