import Maths.Statements.S196AsmK

/-!
# S196, stage 6f: Theorem 196(a) at one size `k` (monograph Theorem 10.25,
`thm:axiom-share-upper`, "Parameters", (P1), (P2), "The sets", Claims 1 and 2, Step 3 and
the conclusion of the proof of (a))

Notation of `S196Plan.lean`. Fix `0 < δ ≤ 1`, `ε = δ/4`, `r = ⌈8/δ⌉ + 1`, and for `k` put
`u = k^{δ/20}`, `L = log₂ k`, `K = ⌈k^{1-δ/4}⌉`, `k' = k - K`, `h = log₂ k'`,
`b = ⌈k^{1-0.7δ}⌉`, `m = ⌊b/6⌋`, `t` any natural number (in the application `s196t ε k'`),
`g = 2⌈6h⌉`, `j = ⌊εh/600⌋`.

* `s196_at_k` (**Theorem 196(a) at one size, from explicit conditions**): if `k ≥ 2`,
  `10⁴ L⁴ ≤ u`, `384 · 2^{r²} ≤ u`, `h ≥ 10⁸ (r+1)/ε²`, `4h² ≤ k'^{ε/1200}`,
  `ε h² ≤ k'^{1-ε/600}`, `ε h²/2 < k' 2^{-t} ≤ ε h²`, and `d` has the properties given by
  Lemma S (`4t < d`, `d ≤ k'^{1.51ε}`, `μ(d) ≤ 2h`, `R(k',d,t) ≤ 1 + 1/128`), then for every
  loop vector `ℓ` the number of labelled frames with loops `ℓ` and without a proper congruence
  whose quotient has no sink is at most `exp(-k^{1-δ}) 2^{k(k-1)}`.
* Helpers: `s196_u_facts`, `s196_u_arith` (powers of `u`), `s196_ku` (`k ≤ u^{4(r-1)}`),
  `s196_step3_conds` (the conditions of Step 3), `s196_h_facts` (consequences of the lower
  bound for `h`), `s196_j_le_t`.

**Proof.** All conditions of `s196_cond_bound` are checked with `y = k'^{-2}`: with
`u^{20} = k^δ ≤ k`, `K ≈ k/u⁵`, `b ≈ k/u^{14}`, `d ≤ u⁸` and `2^{-t} ≤ 2L²/k`, the pools fit
(`(b-1)d ≤ k/u⁶ ≤ K`, `(m-1)t ≤ K`); `j ≤ t` because `2^j ≤ k'^{ε/600} ≤ k'/(εh²) ≤ 2^t`;
`η ≤ 1/1024` by `s196_eta_le`; `|R| 2^{-t} ≤ 6L²/u⁵ ≤ u^{-4} = k^{-δ/5}` and
`|R|^r 2^{-(r-1)(t-r)} ≤ 3 · 2^{r²}/u⁵` (on paper both are at most `k^{-δ/5}`, the book's
`ϱ ≤ 2k^{-δ/5}`; the Lean proof stops at `ϱ ≤ 1/64`); Step 3's conditions reduce to
`32L², 104L³, 64L⁴ ≤ u^{14}`; the bases of `c₃, c₄, c₅` are at most `k'^{-2}` because
`2^{-g/2} ≤ k'^{-6}`; and `(768h)^8 ≤ u⁸ ≤ k'^2/2`. Then `Pr(¬ Hit) ≤ 130 · 2^{-m₀}` with
`b ≤ 48 m₀ + 5`, which is at most `exp(-k/u^{20}) = exp(-k^{1-δ})`. Finally `Hit` implies
`s172SC` and does not look at the loops, so the count with loops `ℓ` is at most
`2^{k(k-1)} Pr(¬ Hit)`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

/-- Facts about `u = k^{δ/20}`. -/
lemma s196_u_facts {δ kr : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 1 ≤ kr) :
    (kr ^ (δ / 20)) ^ 20 ≤ kr ∧ kr ^ (1 - δ / 4) = kr / (kr ^ (δ / 20)) ^ 5 ∧
      kr ^ (1 - 7 * δ / 10) = kr / (kr ^ (δ / 20)) ^ 14 ∧
      kr ^ (1 - δ) = kr / (kr ^ (δ / 20)) ^ 20 ∧
      kr ^ (1.51 * (δ / 4)) ≤ (kr ^ (δ / 20)) ^ 8 := by
  have hk0 : 0 < kr := by linarith
  have hp : ∀ c : ℕ, (kr ^ (δ / 20)) ^ c = kr ^ (δ / 20 * c) := fun c => (s196_upow hk0 c).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    calc kr ^ (δ / 20 * ((20 : ℕ) : ℝ)) ≤ kr ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hk (by push_cast; linarith)
      _ = kr := rpow_one kr
  · rw [s196_one_sub hk0, hp]; push_cast; ring_nf
  · rw [s196_one_sub hk0, hp]; push_cast; ring_nf
  · rw [s196_one_sub hk0, hp]; push_cast; ring_nf
  · rw [hp]
    exact rpow_le_rpow_of_exponent_le hk (by push_cast; nlinarith)

/-- Arithmetic of `u = k^{δ/20}` and `L = log₂ k`. -/
lemma s196_u_arith {kr u L : ℝ} (hu0 : 0 < u) (hL1 : 1 ≤ L) (F1 : 10 ^ 4 * L ^ 4 ≤ u)
    (hu20 : u ^ 20 ≤ kr) :
    10 ^ 4 ≤ u ∧ 768 * L ≤ u ∧ 64 * L ^ 2 ≤ u ∧ 104 * L ^ 3 ≤ u ∧ 64 * L ^ 4 ≤ u ∧
      4 * u ^ 8 ≤ kr ∧ u ^ 15 ≤ kr / u ^ 5 ∧ u ^ 6 ≤ kr / u ^ 14 ∧
      kr / u ^ 14 * u ^ 9 = kr / u ^ 5 ∧ kr / u ^ 5 ≤ kr / 4 ∧ 1 + u ^ 8 ≤ 2 * (kr / u ^ 5) ∧
      1 ≤ u ∧ 4 ≤ kr := by
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hu4 : 10 ^ 4 ≤ u := by nlinarith
  have hu1 : 1 ≤ u := by linarith
  have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL14 : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have hu8 : u ≤ u ^ 8 := le_self_pow₀ hu1 (by norm_num)
  have h12 : (4 : ℝ) ≤ u ^ 12 := by linarith [le_self_pow₀ hu1 (by norm_num : 12 ≠ 0)]
  have hu8_20 : 4 * u ^ 8 ≤ u ^ 20 := by
    have : u ^ 20 = u ^ 8 * u ^ 12 := by rw [← pow_add]
    rw [this]; nlinarith [pow_pos hu0 8]
  have hkr0 : 0 < kr := by have := pow_pos hu0 20; linarith
  have hA5 : u ^ 15 ≤ kr / u ^ 5 := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact (pow_le_pow_right₀ hu1 (by norm_num)).trans hu20
  have hu15 : u ^ 8 ≤ u ^ 15 := pow_le_pow_right₀ hu1 (by norm_num)
  have h5 : (4 : ℝ) ≤ u ^ 5 := by linarith [le_self_pow₀ hu1 (by norm_num : 5 ≠ 0)]
  refine ⟨hu4, by linarith, by linarith, by linarith, by linarith, hu8_20.trans hu20, hA5, ?_, ?_,
    div_le_div_of_nonneg_left hkr0.le (by norm_num) h5, by linarith, hu1, by linarith⟩
  · rw [le_div_iff₀ (by positivity), ← pow_add]; exact hu20
  · have : (u ^ 14 : ℝ) = u ^ 5 * u ^ 9 := by rw [← pow_add]
    rw [this]; field_simp

/-- `k ≤ u^{4(r-1)}` for `r = ⌈8/δ⌉ + 1`, `u = k^{δ/20}`. -/
lemma s196_ku {δ kr : ℝ} {r : ℕ} (hδ0 : 0 < δ) (hk : 1 ≤ kr) (hr : r = ⌈8 / δ⌉₊ + 1) :
    kr ≤ (kr ^ (δ / 20)) ^ (4 * (r - 1)) := by
  rw [← s196_upow (by linarith)]
  have hr8 : 8 / δ ≤ ((r - 1 : ℕ) : ℝ) := by
    rw [hr, Nat.add_sub_cancel]; exact Nat.le_ceil _
  have h8 : 8 ≤ δ * ((r - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hδ0] at hr8; linarith only [hr8]
  have : (1 : ℝ) ≤ δ / 20 * ((4 * (r - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; push_cast at h8 ⊢; linarith only [h8]
  calc kr = kr ^ (1 : ℝ) := (rpow_one kr).symm
    _ ≤ kr ^ (δ / 20 * ((4 * (r - 1) : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le hk this

/-- The conditions of Step 3 from `m 2^{-t} ≤ 2L²/u^{14}`, `g ≤ 13L`, `2^{-t} q ≤ L²`. -/
lemma s196_step3_conds {L u x2 m g q : ℝ} (hu1 : 1 ≤ u) (hL1 : 1 ≤ L) (hx20 : 0 ≤ x2)
    (hm0 : 0 ≤ m) (hg0 : 0 ≤ g) (hq0 : 0 ≤ q) (hmx : m * x2 ≤ 2 * L ^ 2 / u ^ 14)
    (hgL : g ≤ 13 * L) (hxq : x2 * q ≤ L ^ 2) (hL2u : 64 * L ^ 2 ≤ u)
    (hL3u : 104 * L ^ 3 ≤ u) (hL4u : 64 * L ^ 4 ≤ u) :
    8 * (m * 2 * x2) ≤ 1 ∧ 4 * x2 * m * g ≤ 1 ∧ 8 * (m * 2 * x2) ^ 2 * q ≤ m := by
  have hu14 : (0 : ℝ) < u ^ 14 := pow_pos (by linarith) 14
  have hu14' := le_self_pow₀ hu1 (by norm_num : 14 ≠ 0)
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL1]
  refine ⟨?_, ?_, ?_⟩
  · have e2 : 32 * L ^ 2 / u ^ 14 ≤ 1 := by
      rw [div_le_one hu14]; linarith only [hu14', hL2u, sq_nonneg L]
    have e3 : 16 * (2 * L ^ 2 / u ^ 14) = 32 * L ^ 2 / u ^ 14 := by ring
    linarith only [hmx, e2, e3]
  · have e : 4 * x2 * m * g = 4 * (m * x2) * g := by ring
    rw [e]
    calc 4 * (m * x2) * g ≤ 4 * (2 * L ^ 2 / u ^ 14) * (13 * L) :=
          mul_le_mul (by linarith only [hmx]) hgL hg0 (by positivity)
      _ = 104 * L ^ 3 / u ^ 14 := by ring
      _ ≤ 1 := by rw [div_le_one hu14]; linarith only [hu14', hL3u]
  · have e : 8 * (m * 2 * x2) ^ 2 * q = 32 * (m * x2) * (x2 * q) * m := by ring
    rw [e]
    have e2 : 32 * (m * x2) * (x2 * q) ≤ 1 := by
      calc 32 * (m * x2) * (x2 * q) ≤ 32 * (2 * L ^ 2 / u ^ 14) * L ^ 2 :=
            mul_le_mul (by linarith only [hmx]) hxq (by positivity) (by positivity)
        _ = 64 * L ^ 4 / u ^ 14 := by ring
        _ ≤ 1 := by rw [div_le_one hu14]; linarith only [hu14', hL4u]
    have := mul_le_mul_of_nonneg_right e2 hm0
    linarith only [this]

/-- Consequences of `h ≥ 10⁸ (r+1)/ε²` for `0 < ε ≤ 1/4`. -/
lemma s196_h_facts {ε h : ℝ} {r : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (Hh : 10 ^ 8 * ((r : ℝ) + 1) / ε ^ 2 ≤ h) :
    10 ^ 8 * ((r : ℝ) + 1) ≤ ε ^ 2 * h ∧ 0 ≤ h ∧ 4 * (10 ^ 8 * ((r : ℝ) + 1)) ≤ ε * h ∧
      4 * (ε * h) ≤ h ∧ 4 ≤ h ∧ 2 ≤ ε * h ^ 2 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hε2h : 10 ^ 8 * ((r : ℝ) + 1) ≤ ε ^ 2 * h := by
    rw [div_le_iff₀ (by positivity)] at Hh; linarith only [Hh]
  have hh0 : 0 ≤ h := by
    have : 0 < ε ^ 2 * h := by linarith only [hε2h, hr0]
    exact (pos_of_mul_pos_right this (sq_nonneg ε)).le
  have hεh : 4 * (10 ^ 8 * ((r : ℝ) + 1)) ≤ ε * h := by
    have e : ε ^ 2 * h ≤ (1 / 4) * (ε * h) := by
      have := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hε0.le hh0)
      nlinarith only [this]
    linarith only [e, hε2h]
  have hhε : 4 * (ε * h) ≤ h := by
    have := mul_le_mul_of_nonneg_right hε1 hh0
    linarith only [this]
  have hh4 : 4 ≤ h := by linarith only [hhε, hεh, hr0]
  have hεh2 : 2 ≤ ε * h ^ 2 := by
    have : ε * h ^ 2 = (ε * h) * h := by ring
    rw [this]; nlinarith only [hεh, hh4, hr0]
  exact ⟨hε2h, hh0, hεh, hhε, hh4, hεh2⟩

/-- `j ≤ t`: `2^j ≤ k'^{ε/600} ≤ k'/(εh²) ≤ 2^t`. -/
lemma s196_j_le_t {N j t : ℕ} {ε h x2 : ℝ} (hN : (N : ℝ) = 2 ^ h) (hN0 : (0 : ℝ) < N)
    (hj2 : (j : ℝ) ≤ ε * h / 600) (Hj : ε * h ^ 2 ≤ (N : ℝ) ^ (1 - ε / 600))
    (hwu : (N : ℝ) * x2 ≤ ε * h ^ 2) (hx2t : x2 * 2 ^ t = 1) (hεh2 : 2 ≤ ε * h ^ 2) :
    j ≤ t := by
  have e1 : (2 : ℝ) ^ j ≤ (N : ℝ) ^ (ε / 600) := by
    rw [hN, ← rpow_mul (by norm_num), ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hj2])
  have e2 : (N : ℝ) ^ (ε / 600) * (ε * h ^ 2) ≤ N := by
    calc (N : ℝ) ^ (ε / 600) * (ε * h ^ 2) ≤ (N : ℝ) ^ (ε / 600) * (N : ℝ) ^ (1 - ε / 600) :=
          mul_le_mul_of_nonneg_left Hj (by positivity)
      _ = N := by rw [← rpow_add hN0]; ring_nf; exact rpow_one _
  have e3 : (N : ℝ) ≤ ε * h ^ 2 * 2 ^ t := by
    have := mul_le_mul_of_nonneg_right hwu (by positivity : (0 : ℝ) ≤ 2 ^ t)
    rw [mul_assoc, hx2t, mul_one] at this
    exact this
  have e4 : (N : ℝ) ^ (ε / 600) ≤ 2 ^ t := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc (by linarith only [hεh2] : (0 : ℝ) < ε * h ^ 2)
    linarith only [this, e2, e3]
  exact (pow_le_pow_iff_right₀ (by norm_num)).1 (e1.trans e4)

open Classical in
/-- **Theorem 196(a) at one size.** -/
theorem s196_at_k {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε = δ / 4)
    {k K k' b t g j r d : ℕ} {h : ℝ}
    (hK : K = ⌈(k : ℝ) ^ (1 - δ / 4)⌉₊) (hk' : k' = k - K)
    (hb : b = ⌈(k : ℝ) ^ (1 - 7 * δ / 10)⌉₊) (hh : h = logb 2 (k' : ℝ))
    (hg : g = 2 * ⌈6 * h⌉₊) (hj : j = ⌊ε * h / 600⌋₊) (hr : r = ⌈8 / δ⌉₊ + 1)
    (hk2 : 2 ≤ k)
    (F1 : 10 ^ 4 * logb 2 (k : ℝ) ^ 4 ≤ (k : ℝ) ^ (δ / 20))
    (F2 : 384 * (2 : ℝ) ^ (r * r) ≤ (k : ℝ) ^ (δ / 20))
    (Hh : 10 ^ 8 * ((r : ℝ) + 1) / ε ^ 2 ≤ h)
    (Hz : 4 * h ^ 2 ≤ (k' : ℝ) ^ (ε / 1200)) (Hj : ε * h ^ 2 ≤ (k' : ℝ) ^ (1 - ε / 600))
    (hwl : ε * h ^ 2 / 2 < k' * (1 / 2 : ℝ) ^ t) (hwu : (k' : ℝ) * (1 / 2 : ℝ) ^ t ≤ ε * h ^ 2)
    (hdt : 4 * t < d) (hd : (d : ℝ) ≤ (k' : ℝ) ^ (1.51 * ε)) (hμ : s196μ k' d t ≤ 2 * h)
    (hR : s196R k' d t ≤ 1 + 1 / 128) (ℓ : Fin k → Bool) :
    ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) ≤
      exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * (k - 1)) := by
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 4 := by rw [hε]; linarith
  -- `k`, `u`, `L`
  have hkr2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkr0 : (0 : ℝ) < k := by linarith
  obtain ⟨hu20, hK5, hb14, hd20, hd8⟩ := s196_u_facts hδ0 hδ1 (by linarith : (1 : ℝ) ≤ k)
  set kr : ℝ := (k : ℝ) with hkr
  set u := kr ^ (δ / 20) with hu
  set L := logb 2 kr with hL
  have hL1 : 1 ≤ L := by
    rw [hL, le_logb_iff_rpow_le (by norm_num) hkr0, rpow_one]; exact hkr2
  have hu0 : 0 < u := rpow_pos_of_pos hkr0 _
  obtain ⟨hu4, hLu, hL2u, hL3u, hL4u, hkr_ge, hA5, hA14, h14_5, hK4, h1u8, hu1, hkr4⟩ :=
    s196_u_arith hu0 hL1 F1 hu20
  clear_value u L
  -- `K`, `k'`, `b`
  have hK1 : kr / u ^ 5 ≤ K := by rw [hK, hK5]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) < kr / u ^ 5 + 1 := by
    rw [hK, hK5]; exact Nat.ceil_lt_add_one (div_nonneg hkr0.le (pow_nonneg hu0.le 5))
  have hb1 : kr / u ^ 14 ≤ b := by rw [hb, hb14]; exact Nat.le_ceil _
  have hb2 : (b : ℝ) < kr / u ^ 14 + 1 := by
    rw [hb, hb14]; exact Nat.ceil_lt_add_one (div_nonneg hkr0.le (pow_nonneg hu0.le 14))
  have hKk' : (2 * K : ℝ) ≤ kr := by linarith only [hK2, hK4, hkr4]
  have hKk : 2 * K ≤ k := by
    have : ((2 * K : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by push_cast; exact hKk'
    exact_mod_cast this
  have hk'r : (k' : ℝ) = kr - K := by rw [hk', Nat.cast_sub (by omega)]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hk'2 : kr / 2 ≤ k' := by linarith only [hk'r, hKk']
  have hk'k : (k' : ℝ) ≤ kr := by linarith only [hk'r, hK0]
  have hk'0 : (0 : ℝ) < k' := by linarith only [hk'2, hkr0]
  -- `h`
  have hN : (k' : ℝ) = 2 ^ h := by rw [hh, rpow_logb (by norm_num) (by norm_num) hk'0]
  have hhL : h ≤ L := by rw [hh, hL]; exact logb_le_logb_of_le (by norm_num) hk'0 hk'k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨hε2h, hh0, hεh, hhε, hh4, hεh2⟩ := s196_h_facts hε0 hε1 Hh
  -- the window
  obtain ⟨h2t, hth, htk'⟩ := s196_window hN hεh2 hwl
  set x2 := (1 / 2 : ℝ) ^ t with hx2
  have hx20 : 0 ≤ x2 := by positivity
  have hx2t : x2 * 2 ^ t = 1 := by rw [hx2, ← mul_pow]; norm_num
  have hhL2 : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh0 hhL 2
  have hεhh : ε * h ^ 2 ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hε1.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) (sq_nonneg h)
    linarith only [this]
  have hxk : x2 * k' ≤ L ^ 2 := by linarith only [hwu, hεhh, hhL2]
  have hxL : x2 ≤ 2 * L ^ 2 / kr := by
    rw [le_div_iff₀ hkr0]
    have := mul_le_mul_of_nonneg_left hk'2 hx20
    linarith only [this, hxk]
  -- `d`
  have hdu : (d : ℝ) ≤ u ^ 8 := by
    refine hd.trans ((rpow_le_rpow (by positivity) hk'k (by rw [hε]; positivity)).trans ?_)
    rw [hε]; exact hd8
  have h2d : 2 * d ≤ k' := by
    have : (2 * d : ℝ) ≤ k' := by linarith only [hdu, hkr_ge, hk'2]
    exact_mod_cast this
  -- `j`, `r`
  have hεh600 : 0 ≤ ε * h / 600 := div_nonneg (mul_nonneg hε0.le hh0) (by norm_num)
  have hj1 : ε * h / 600 - 1 < j := by rw [hj]; linarith only [Nat.lt_floor_add_one (ε * h / 600)]
  have hj2 : (j : ℝ) ≤ ε * h / 600 := by rw [hj]; exact Nat.floor_le hεh600
  have hrh : (r : ℝ) ≤ ε * h / 1200 := by linarith only [hεh, hr0]
  have hrj : r ≤ j := by
    have : (r : ℝ) < j + 1 := by linarith only [hj1, hεh, hr0]
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hr1 : 1 ≤ r := by rw [hr]; omega
  have hjt : j ≤ t := s196_j_le_t hN hk'0 hj2 Hj hwu hx2t hεh2
  have hj0 : 1 ≤ j := hr1.trans hrj
  -- `g`
  set c := ⌈6 * h⌉₊ with hc
  have hc1 : 6 * h ≤ c := Nat.le_ceil _
  have hc2 : (c : ℝ) < 6 * h + 1 := Nat.ceil_lt_add_one (by linarith only [hh0])
  have hcg : g / 2 = c := by rw [hg]; omega
  have hgr : (g : ℝ) ≤ 12 * h + 2 := by rw [hg]; push_cast; linarith only [hc2]
  have hgL : (g : ℝ) ≤ 13 * L := by linarith only [hgr, hh4, hhL]
  have hgEven : Even g := by rw [hg]; exact even_two_mul _
  have hc1' : 1 ≤ c := by
    have : (0 : ℝ) < c := by linarith only [hc1, hh4]
    exact_mod_cast this
  have hg2 : 2 ≤ g := by rw [hg]; omega
  have htg : t ≤ g := by
    have : (t : ℝ) ≤ g := by rw [hg]; push_cast; linarith only [hth, hc1, hh0]
    exact_mod_cast this
  have hcN : (1 / 2 : ℝ) ^ (g / 2) ≤ 1 / (k' : ℝ) ^ 6 := by
    rw [hcg]; exact s196_half_pow_le hN hc1
  -- `m`
  set m := b / 6 with hm
  have hm6 : (m : ℝ) * 6 ≤ b := by exact_mod_cast Nat.div_mul_le_self b 6
  have hu6 : (1 : ℝ) ≤ u ^ 6 := one_le_pow₀ hu1
  have hmA : (m : ℝ) ≤ kr / u ^ 14 := by linarith only [hm6, hb2, hA14, hu6]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb6 : 6 ≤ b := by
    have h6 : (6 : ℝ) ≤ u ^ 6 := by
      have := le_self_pow₀ hu1 (by norm_num : 6 ≠ 0); linarith only [this, hu4]
    have : (6 : ℝ) ≤ b := by linarith only [hb1, hA14, h6]
    exact_mod_cast this
  have hu14 : (0 : ℝ) < u ^ 14 := pow_pos hu0 14
  have hmx : (m : ℝ) * x2 ≤ 2 * L ^ 2 / u ^ 14 := by
    calc (m : ℝ) * x2 ≤ kr / u ^ 14 * (2 * L ^ 2 / kr) :=
          mul_le_mul hmA hxL hx20 (div_nonneg hkr0.le hu14.le)
      _ = 2 * L ^ 2 / u ^ 14 := by field_simp
  -- the pools fit
  have hu89 : u ^ 8 ≤ u ^ 9 := pow_le_pow_right₀ hu1 (by norm_num)
  have hbd : (b - 1) * d ≤ K := by
    have hb1' : ((b - 1 : ℕ) : ℝ) ≤ kr / u ^ 14 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hb2]
    have : ((b - 1 : ℕ) : ℝ) * d ≤ K := by
      calc ((b - 1 : ℕ) : ℝ) * d ≤ kr / u ^ 14 * u ^ 8 :=
            mul_le_mul hb1' hdu (Nat.cast_nonneg d) (div_nonneg hkr0.le hu14.le)
        _ ≤ kr / u ^ 14 * u ^ 9 := mul_le_mul_of_nonneg_left hu89 (div_nonneg hkr0.le hu14.le)
        _ = kr / u ^ 5 := h14_5
        _ ≤ K := hK1
    exact_mod_cast this
  have hmt : (m - 1) * t ≤ K := by
    have h1 : ((m - 1 : ℕ) : ℝ) ≤ kr / u ^ 14 := (Nat.cast_le.2 (Nat.sub_le m 1)).trans hmA
    have htu : (t : ℝ) ≤ u := by linarith only [hth, hhL, hLu, hL1]
    have : ((m - 1 : ℕ) : ℝ) * t ≤ K := by
      calc ((m - 1 : ℕ) : ℝ) * t ≤ kr / u ^ 14 * u :=
            mul_le_mul h1 htu (Nat.cast_nonneg t) (div_nonneg hkr0.le hu14.le)
        _ ≤ kr / u ^ 14 * u ^ 9 :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hu1 (by norm_num))
              (div_nonneg hkr0.le hu14.le)
        _ = kr / u ^ 5 := h14_5
        _ ≤ K := hK1
    exact_mod_cast this
  -- `η`
  have hη := s196_eta_le (d := d) (g := g) hε0 (by linarith only [hε1]) hN h2d hwl hwu h2t hj1
    hj2 hrj hrh hgr hh4 (by linarith only [hεh, hr0]) (by linarith only [hε2h, hr0]) Hz
  -- `ϱ`
  have hϱ : ((K + d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ t +
      ((K + d : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) ≤ 1 / 64 := by
    have hA : ((K + d : ℕ) : ℝ) ≤ 3 * kr / u ^ 5 := by
      push_cast
      have e : 3 * kr / u ^ 5 = 3 * (kr / u ^ 5) := by ring
      rw [e]; linarith only [hK2, hdu, h1u8]
    have hAx : ((K + d : ℕ) : ℝ) * x2 ≤ 1 / u ^ 4 := by
      have hu5 : (0 : ℝ) < u ^ 5 := pow_pos hu0 5
      calc ((K + d : ℕ) : ℝ) * x2 ≤ 3 * kr / u ^ 5 * (2 * L ^ 2 / kr) :=
            mul_le_mul hA hxL hx20 (by positivity)
        _ = 6 * L ^ 2 / u ^ 5 := by field_simp; ring
        _ ≤ u / u ^ 5 := div_le_div_of_nonneg_right (by linarith only [hL2u, sq_nonneg L]) hu5.le
        _ = 1 / u ^ 4 := by field_simp
    have hku : kr ≤ u ^ (4 * (r - 1)) := by
      rw [hu]; exact s196_ku hδ0 (by linarith only [hkr2]) hr
    exact s196_rho (Nat.cast_nonneg _) hx20 hx2 hr1 (hrj.trans hjt) hAx hA hku hkr0 F2
  -- Step 3
  have hkd : ((k' - d : ℕ) : ℝ) ≤ k' := Nat.cast_le.2 (Nat.sub_le _ _)
  obtain ⟨hϑ, h4, hc3⟩ := s196_step3_conds (m := (m : ℝ)) (g := (g : ℝ))
    (q := ((k' - d : ℕ) : ℝ)) hu1 hL1 hx20 hm0 (Nat.cast_nonneg g) (Nat.cast_nonneg _) hmx hgL
    ((mul_le_mul_of_nonneg_left hkd hx20).trans hxk) hL2u hL3u hL4u
  -- the bases
  have hk'4 : (4 : ℝ) ≤ k' := by
    have := le_self_pow₀ hu1 (by norm_num : 8 ≠ 0)
    linarith only [hk'2, hkr_ge, this, hu4]
  have hmk' : (m : ℝ) ≤ k' := by
    have : kr / u ^ 14 ≤ kr / 2 := div_le_div_of_nonneg_left hkr0.le (by norm_num)
      (by have := le_self_pow₀ hu1 (by norm_num : 14 ≠ 0); linarith only [this, hu4])
    linarith only [hmA, this, hk'2]
  obtain ⟨hb3, hb4, hb5⟩ := s196_bases (kr := kr) (m := m) hk'4 h2t htk'
    (by linarith only [hk'2]) hm0 hmk' hkr0.le (by omega) hcN
  have hfin : (768 * h) ^ 8 * (1 / (k' : ℝ) ^ 2) ≤ 1 / 2 := by
    have e1 : (768 * h) ^ 8 ≤ u ^ 8 :=
      pow_le_pow_left₀ (by linarith only [hh0]) (by linarith only [hLu, hhL]) 8
    have e2 : 2 * u ^ 8 ≤ (k' : ℝ) ^ 2 := by
      have : (k' : ℝ) ≤ (k' : ℝ) ^ 2 := le_self_pow₀ (by linarith only [hk'4]) (by norm_num)
      linarith only [this, hk'2, hkr_ge]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith only [e1, e2]
  have hy1 : 1 / (k' : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (k' : ℝ) ≤ (k' : ℝ) ^ 2 := le_self_pow₀ (by linarith only [hk'4]) (by norm_num)
    linarith only [this, hk'4]
  -- the bound
  obtain ⟨pl, hpl⟩ := s196_cond_bound (k := k) (K := K) (k' := k') (d := d) (b := b) (t := t)
    (j := j) (g := g) (r := r) (h := h) (y := 1 / (k' : ℝ) ^ 2) (by omega) (by omega) hbd hb6
    hr1 hrj hjt (by omega) htg hgEven hmt hη hR hϱ hϑ h4 hc3 hμ (by linarith only [hh4])
    (by positivity) hy1 hb3 hb4 hb5 hfin
  have hfinal := s196_final_exp (b := b) (m₀ := (b / 6 / 2 + 4) / 4) (by omega) hb1 hu20 hu4
  rw [← hd20] at hfinal
  -- counting
  have hsub : ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card :
      ℝ) ≤ (univ.filter fun e : Fin k × Fin k → Bool =>
        s172Loops ℓ e ∧ ¬ s196Hit pl t j g e).card :=
    s172_card_mono fun e he => ⟨he.1, fun hH => he.2 (s196_SC_of_hit pl hj0 hjt hg2 hH)⟩
  refine hsub.trans ?_
  rw [s172_card_eq_pr, s172_pr_loops_and (fun e e' h => not_congr (s196_hit_congr pl h)),
    ← mul_assoc, s172_two_pow_split]
  have h0 : (0 : ℝ) ≤ 2 ^ (k * (k - 1)) := by positivity
  have hP := hpl.trans hfinal
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hP h0

end Modal
