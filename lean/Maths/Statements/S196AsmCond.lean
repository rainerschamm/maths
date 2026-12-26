import Maths.Statements.S196AsmFixed

/-!
# S196, stage 6c: the pools and the bound from explicit conditions (monograph Theorem 10.25,
`thm:axiom-share-upper`, "The sets", Claim 1 with Lemma S, "The sum" and the conclusion of
the proof of (a))

Notation of `S196Plan.lean` and `S196AsmFixed.lean`.

* `s196MkPools k b d q`: for `q + b d ≤ k`, the set `Q = {0, …, q-1}` and the pools
  `P_i = {q + i d, …, q + i d + d - 1}` (`i < b`).
* `s196_cond_bound` (**the bound from explicit conditions**): let `k = k' + K`, `d ≤ k'`,
  `(b-1) d ≤ K`, `b ≥ 6`, `m = ⌊b/6⌋`, `m₀ = ⌈(⌊m/2⌋+1)/4⌉`, `1 ≤ r ≤ j ≤ t ≤ d`, `t ≤ g`,
  `g` even, `(m-1) t ≤ K`, and
  - `η(k', k'-d, t, j, g, r) ≤ 1/1024` and `R(k', d, t) ≤ 1 + 1/128` (Claim 1 then gives
    `Pr(¬ S_i) ≤ 1/64`),
  - `ϱ = (K+d) 2^{-t} + (K+d)^r 2^{-(r-1)(t-r)} ≤ 1/64` (Claim 2),
  - `16 m 2^{-t} ≤ 1`, `4 · 2^{-t} m g ≤ 1` (Step 3), `32 m² 2^{-2t} (k'-d) ≤ m` (so that
    `(1+8ϑ²)^{|Q|} ≤ e^m`),
  - `μ(d) = C(d,t) α^{k'-t} ≤ 2h` with `2h ≥ 1`,
  - the three bases `2^t 2^{-g}`, `k 2^t t 2^{-(g/2-1)}`, `m t² 2^t 2^{-g/2}` at most `y ≤ 1`,
    and `(768 h)^8 y ≤ 1/2`.
  Then for the pools `s196MkPools k b d (k'-d)`, `Pr(¬ Hit) ≤ 130 · 2^{-m₀}`.

**Proof.** `s196_fixed` with `n = b⁺ = ⌊b/3⌋ + 1` and `ε₁ = 1/64`; the first two terms are at
most `2^b 64^{-n} ≤ 2^{-b}` each; in the third `C(b,m) ≤ 2^b ≤ 32 · 64^m`,
`C(d,t)^m α^{m(k-mt)} ≤ μ(d)^m ≤ (2h)^m` (as `k - mt ≥ k' - t`), `c₃ + c₄ + c₅ ≤ 4 · 6^m y^{m₀}`,
and `m ≤ 8 m₀`.

**Deviations from the book.** `m = ⌊b/6⌋` as in the book, but `n = b⁺ = ⌊b/3⌋ + 1` and
`ε₁ = 1/64` (the book: `Pr(S_i) ≥ 1/2` with Hoeffding, `b⁺ = ⌈b/6⌉`); `C(d,t)^m α^{m(k-mt)} ≤
μ^m` directly (the book: a factor `e^{m'}` from `(1-β)^{-m'^2 t}`, not needed because
`k - mt ≥ k' - t`). The book's `ϖ ≤ (1-β)^{m'(k-m't)} 2^{-m'h/3}` is replaced by the bound
`c₃ + c₄ + c₅ ≤ 4 · 6^m y^{m₀}`, with `y = k'^{-2}` in `S196AsmAtK.lean`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

/-- The pools `P_i = [q + i d, q + i d + d)` and `Q = [0, q)`. -/
def s196MkPools (k b d q : ℕ) (h : q + b * d ≤ k) : s196Pools k b d where
  P i := (Ico (q + i.val * d) (q + i.val * d + d)).attachFin fun x hx => by
    have h1 := (mem_Ico.1 hx).2
    have h2 : (i.val + 1) * d ≤ b * d := Nat.mul_le_mul_right _ i.isLt
    rw [add_mul, one_mul] at h2
    omega
  Q := (range q).attachFin fun x hx => by have := mem_range.1 hx; omega
  card_P i := by rw [card_attachFin, Nat.card_Ico]; omega
  disj_P i i' hne := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    rw [mem_attachFin, mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : (i.val + 1) * d ≤ i'.val * d := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      omega
    · have : (i'.val + 1) * d ≤ i.val * d := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      omega
  disj_Q i := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    rw [mem_attachFin, mem_Ico] at h1
    rw [mem_attachFin, mem_range] at h2
    omega

lemma s196_mkPools_Q (k b d q : ℕ) (h : q + b * d ≤ k) : (s196MkPools k b d q h).Q.card = q := by
  simp [s196MkPools, card_attachFin]

lemma s196_mkPools_R (k b d q : ℕ) (h : q + b * d ≤ k) :
    (s196Rset (s196MkPools k b d q h)).card = k - q := by
  unfold s196Rset
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, s196_mkPools_Q]

/-- `C(b,n) x^n ≤ 2^{-b}` for `0 ≤ x ≤ 1/64` and `2b ≤ 6n`. -/
lemma s196_term_small {b n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 64) (hn : b ≤ 3 * n) :
    (b.choose n : ℝ) * x ^ n ≤ (1 / 2 : ℝ) ^ b := by
  have h1 : (b.choose n : ℝ) ≤ 2 ^ b := by exact_mod_cast Nat.choose_le_two_pow b n
  have h2 : x ^ n ≤ (1 / 64 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx n
  have h3 : (2 : ℝ) ^ b * (1 / 64 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ b := by
    have h4 : (1 / 64 : ℝ) ^ n = (1 / 2) ^ (6 * n) := by rw [pow_mul]; norm_num
    have h5 : (1 / 2 : ℝ) ^ (6 * n) ≤ (1 / 2) ^ (2 * b) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [h4]
    calc (2 : ℝ) ^ b * (1 / 2) ^ (6 * n) ≤ 2 ^ b * (1 / 2) ^ (2 * b) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (2 ^ b * (1 / 2) ^ b) * (1 / 2) ^ b := by rw [two_mul, pow_add]; ring
      _ = (1 / 2) ^ b := by rw [← mul_pow]; norm_num
  calc (b.choose n : ℝ) * x ^ n ≤ 2 ^ b * (1 / 64 : ℝ) ^ n :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ _ := h3

/-- `(1 + x)^q ≤ 3^m` when `x q ≤ m`. -/
lemma s196_onePlus_pow {x : ℝ} (hx : 0 ≤ x) {q m : ℕ} (h : x * q ≤ m) :
    (1 + x) ^ q ≤ (3 : ℝ) ^ m := by
  calc (1 + x) ^ q ≤ exp x ^ q := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) q
    _ = exp (x * q) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp m := exp_le_exp.2 h
    _ = exp 1 ^ m := by rw [← exp_natCast_mul, mul_one]
    _ ≤ 3 ^ m := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) m

/-- `c₃ + c₄ + c₅ ≤ 4 · 6^m y^{m₀}`. -/
lemma s196_c_sum_le {k q m t g m₀ mB mA : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hmB : m₀ ≤ mB) (hmA : m₀ ≤ mA)
    (hc3 : 8 * ((m : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ^ 2 * q ≤ m)
    (hb3 : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g ≤ y)
    (hb4 : (k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1) ≤ y)
    (hb5 : (m : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2) ≤ y) :
    s196c3 q m t g m₀ + s196c4 k m t g mB + s196c5 m t g mA ≤ 4 * 6 ^ m * y ^ m₀ := by
  unfold s196c3 s196c4 s196c5
  have e1 : (1 + 8 * ((m : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ^ 2) ^ q ≤ 3 ^ m :=
    s196_onePlus_pow (by positivity) hc3
  have e2 : ((2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g) ^ m₀ ≤ y ^ m₀ := pow_le_pow_left₀ (by positivity) hb3 _
  have e3 : ((k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1)) ^ mB ≤ y ^ m₀ :=
    (pow_le_pow_left₀ (by positivity) hb4 _).trans (pow_le_pow_of_le_one hy0 hy1 hmB)
  have e4 : ((m : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2)) ^ mA ≤ y ^ m₀ :=
    (pow_le_pow_left₀ (by positivity) hb5 _).trans (pow_le_pow_of_le_one hy0 hy1 hmA)
  have h2 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hym : 0 ≤ y ^ m₀ := pow_nonneg hy0 _
  have h1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have h6 : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
  rw [show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 from pow_succ 2 m, h6]
  have a1 := mul_le_mul e1 e2 (by positivity) (by positivity)
  have a2 := mul_le_mul_of_nonneg_left a1 h2
  have a3 := mul_le_mul_of_nonneg_left e3 h2
  have a4 := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ 2 ^ m * 2)
  have a5 : 2 ^ m * y ^ m₀ ≤ 2 ^ m * 3 ^ m * y ^ m₀ := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 hym); nlinarith
  nlinarith [mul_nonneg h2 hym]

open Classical in
/-- **The bound from explicit conditions.** -/
theorem s196_cond_bound {k K k' d b t j g r : ℕ} {h y : ℝ}
    (hk : k = k' + K) (hdk : d ≤ k') (hbd : (b - 1) * d ≤ K) (hb6 : 6 ≤ b)
    (hr1 : 1 ≤ r) (hrj : r ≤ j) (hjt : j ≤ t) (htd : t ≤ d) (htg : t ≤ g) (hg : Even g)
    (hmt : (b / 6 - 1) * t ≤ K)
    (hη : s196ηloc k' (k' - d) t j g r ≤ 1 / 1024) (hR : s196R k' d t ≤ 1 + 1 / 128)
    (hϱ : ((K + d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ t +
      ((K + d : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) ≤ 1 / 64)
    (hϑ : 8 * (((b / 6 : ℕ) : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ≤ 1)
    (h4 : 4 * (1 / 2 : ℝ) ^ t * (b / 6 : ℕ) * g ≤ 1)
    (hc3 : 8 * (((b / 6 : ℕ) : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ^ 2 * (k' - d : ℕ) ≤ (b / 6 : ℕ))
    (hμ : s196μ k' d t ≤ 2 * h) (hh : 1 ≤ 2 * h)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hb3 : (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ g ≤ y)
    (hb4 : (k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1) ≤ y)
    (hb5 : ((b / 6 : ℕ) : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2) ≤ y)
    (hfin : (768 * h) ^ 8 * y ≤ 1 / 2) :
    ∃ pl : s196Pools k b d, pr (1 / 2 : ℝ) (fun e => ¬ s196Hit pl t j g e) ≤
      130 * (1 / 2 : ℝ) ^ ((b / 6 / 2 + 4) / 4) := by
  set m := b / 6 with hm
  set m₀ := (m / 2 + 4) / 4 with hm₀
  set q := k' - d with hq
  have hqk : q + b * d ≤ k := by
    have : b * d = (b - 1) * d + d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  set pl := s196MkPools k b d q hqk
  refine ⟨pl, ?_⟩
  have hQc : pl.Q.card = q := s196_mkPools_Q k b d q hqk
  have hRc : (s196Rset pl).card = K + d := by rw [s196_mkPools_R]; omega
  -- Claim 1: every pool fails with probability at most `1/64`
  have hε : ∀ i, pr (1 / 2 : ℝ) (fun e => ¬ s196S pl.Q (s196V pl i) (pl.P i) t j g r e) ≤
      1 / 64 := by
    intro i
    have hN : pl.Q.card + (pl.P i).card = k' := by rw [hQc, pl.card_P]; omega
    have hη' : s196ηloc (pl.Q.card + (pl.P i).card) pl.Q.card t j g r ≤ 1 / 1024 := by
      rw [hN, hQc]; exact hη
    have h1 := s196_claim1 k pl.Q (pl.P i) t j g r (pl.disj_Q i) (by omega)
      (by rw [pl.card_P]; exact htd) hrj hjt (by linarith)
    rw [hN, pl.card_P] at h1
    rw [hN, hQc] at hη'
    rw [hQc] at h1
    refine h1.trans ?_
    set η := s196ηloc k' q t j g r
    have hden : (1023 / 1024 : ℝ) ^ 2 ≤ (1 - η) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hpos : (0 : ℝ) < (1 - η) ^ 2 := by nlinarith
    have hR0 : s196R k' d t ≤ 1 + 1 / 128 := hR
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith
  have hfix := s196_fixed pl (m := m) (n := b / 3 + 1) (bp := b / 3 + 1) (m₀ := m₀) hr1
    (hrj.trans hjt) (by omega) hε hg htg (by omega) le_rfl hϑ h4
  refine hfix.trans ?_
  rw [hRc, hQc]
  -- the three terms
  have hT1 : ((b.choose (b / 3 + 1) : ℕ) : ℝ) * (1 / 64 : ℝ) ^ (b / 3 + 1) ≤ (1 / 2 : ℝ) ^ b :=
    s196_term_small (by norm_num) le_rfl (by omega)
  have hϱ0 : (0 : ℝ) ≤ ((K + d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ t +
      ((K + d : ℕ) : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r)) := by positivity
  have hT2 := s196_term_small (b := b) (n := b / 3 + 1) hϱ0 hϱ (by omega)
  have hcs := s196_c_sum_le (k := k) (q := q) (m := m) (t := t) (g := g) (m₀ := m₀)
    (mB := (m + 1) / 2) (mA := (m / 2 + 4) / 4) hy0 hy1 (by omega) le_rfl hc3 hb3 hb4 hb5
  -- `C(d,t)^m α^{m(k-mt)} ≤ μ^m ≤ (2h)^m`
  have hα0 : 0 ≤ s172α t := (s196_α_pos t).le
  have hα1 : s172α t ≤ 1 := (s172α_bounds t).2
  have hexp : m * (k' - t) ≤ m * (k - m * t) := by
    apply Nat.mul_le_mul_left
    have : m * t ≤ (m - 1) * t + t := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
    omega
  have hμm : (d.choose t : ℝ) ^ m * s172α t ^ (m * (k - m * t)) ≤ (2 * h) ^ m := by
    calc (d.choose t : ℝ) ^ m * s172α t ^ (m * (k - m * t))
        ≤ (d.choose t : ℝ) ^ m * s172α t ^ (m * (k' - t)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0 hα1 hexp) (by positivity)
      _ = s196μ k' d t ^ m := by rw [s196μ, mul_pow, ← pow_mul, mul_comm (k' - t) m]
      _ ≤ (2 * h) ^ m := pow_le_pow_left₀ (by unfold s196μ; positivity) hμ m
  have hb2 : ((b.choose m : ℕ) : ℝ) ≤ 32 * 64 ^ m := by
    have h1 : ((b.choose m : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast Nat.choose_le_two_pow b m
    have h2 : (2 : ℝ) ^ b ≤ 2 ^ (6 * m + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add, pow_mul] at h2
    norm_num at h2
    linarith
  have hm8 : m ≤ 8 * m₀ := by omega
  have h768 : (1 : ℝ) ≤ 768 * h := by linarith
  have hy' : 0 ≤ y ^ m₀ := pow_nonneg hy0 _
  have hW : ((b.choose m : ℕ) : ℝ) * ((d.choose t : ℝ) ^ m * (s172α t ^ (m * (k - m * t)) *
      (s196c3 q m t g m₀ + s196c4 k m t g ((m + 1) / 2) + s196c5 m t g ((m / 2 + 4) / 4)))) ≤
      128 * (1 / 2 : ℝ) ^ m₀ := by
    have hc0 : 0 ≤ s196c3 q m t g m₀ + s196c4 k m t g ((m + 1) / 2) +
        s196c5 m t g ((m / 2 + 4) / 4) := by
      unfold s196c3 s196c4 s196c5; positivity
    rw [← mul_assoc ((d.choose t : ℝ) ^ m)]
    calc ((b.choose m : ℕ) : ℝ) * ((d.choose t : ℝ) ^ m * s172α t ^ (m * (k - m * t)) *
          (s196c3 q m t g m₀ + s196c4 k m t g ((m + 1) / 2) + s196c5 m t g ((m / 2 + 4) / 4)))
        ≤ (32 * 64 ^ m) * ((2 * h) ^ m * (4 * 6 ^ m * y ^ m₀)) :=
          mul_le_mul hb2 (mul_le_mul hμm hcs hc0 (by positivity)) (by positivity)
            (by positivity)
      _ = 128 * (768 * h) ^ m * y ^ m₀ := by
          rw [mul_pow, mul_pow, show (768 : ℝ) ^ m = 64 ^ m * 2 ^ m * 6 ^ m by
            rw [← mul_pow, ← mul_pow]; norm_num]
          ring
      _ ≤ 128 * (768 * h) ^ (8 * m₀) * y ^ m₀ := by
          gcongr
      _ = 128 * ((768 * h) ^ 8 * y) ^ m₀ := by rw [mul_pow, pow_mul]; ring
      _ ≤ 128 * (1 / 2 : ℝ) ^ m₀ := by
          gcongr
  have hbm : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ m₀ := pow_le_pow_of_le_one (by norm_num)
    (by norm_num) (by omega)
  push_cast at hT1 hT2 hW ⊢
  linarith

end Modal
