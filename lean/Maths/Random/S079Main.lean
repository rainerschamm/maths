import Maths.Random.S079Asym

/-!
# S79, part 7: Theorem 79 for both types, at `p = 1/2`

The sizes are those of frame 30639 (`S062A30639`): `|Q| = k`, `|R| = c`, `|T| = b`, `|V| = j` with
`n 2^{-k} ∈ [√2 L, 2√2 L]`, `n 2^{-c} ∈ [L/√2, √2 L]`, `n 2^{-b} ∈ [L/(2√2), L/√2]`, `j = ⌈L⌉`,
so `c = k + 1` (the book's `r = q + 1`), and `M = j`. The book takes `|T|` in the window
`(L/√2, √2 L]` for type A; here both types use the window `(L/(2√2), L/√2]` of type B, and both
ask (d5), so that the configurations, the counts and the requirements of the outside points are
literally those of frame 30639, and the first moment is at least that of frame 30639
(`s062_Elow30639_tendsto`, `E W ≥ e^{0.4L - 24 ln²L - 38}`).

`s079_present`: under `S079Hyp`, the frame is present at `p = 1/2`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The data at size `n` -/

/-- The configurations at size `n`. -/
noncomputable def s079Dn (a : Bool) (n : ℕ) : S062Data n 4 5 :=
  s079D a n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)

/-- The number of forbidden arrows `2ck + bk + bj`. -/
def s079α (k c b j : ℕ) : ℕ := 2 * c * k + b * k + b * j

/-- The far pairs: `4|R ∩ R'| ≤ 3M` and `4|Q ∩ R'| ≤ 3M`. -/
def s079far (M : ℕ) {n : ℕ} (ω ω' : Fin 4 → Finset (Fin n)) : Prop :=
  4 * (ω 1 ∩ ω' 1).card ≤ 3 * M ∧ 4 * (ω 0 ∩ ω' 1).card ≤ 3 * M

instance (M n : ℕ) : DecidableRel (@s079far M n) := fun _ _ => by
  unfold s079far; infer_instance

/-- `e₀`, the probability of the requirements of an outside point. -/
noncomputable def s079e0 (n : ℕ) : ℝ :=
  s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s062b30639 n, s062j30639 n] s079rq

/-- `ι`. -/
noncomputable def s079ι (n : ℕ) : ℝ :=
  s062ι30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)

/-- The close term `Cl = 8M ι⁻¹ e₀^{-(c+k)}`. -/
noncomputable def s079Cl (n : ℕ) : ℝ :=
  8 * s062j30639 n * (s079ι n)⁻¹ * (s079e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)

/-! ## Facts about the sizes -/

lemma s079_c_eq : ∀ᶠ n : ℕ in atTop, s062k30639 n + 1 = s062c30639 n := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 1] with n hs hL
  obtain ⟨-, ⟨c1, -⟩, -⟩ := hs
  have hL0 : 0 < s059L n := by linarith
  have e : Real.logb 2 (2 * √2 * s059L n) = 1 + Real.logb 2 (√2 * s059L n) := by
    rw [mul_assoc, Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one
      (by norm_num)]
  unfold s062k30639 s062c30639 s059cw at *
  rw [e, show s059L n - (1 + Real.logb 2 (√2 * s059L n)) =
    s059L n - Real.logb 2 (√2 * s059L n) - 1 by ring, Nat.ceil_sub_one]
  omega

lemma s079_k_le_b : ∀ᶠ n : ℕ in atTop, s062k30639 n ≤ s062b30639 n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 1] with n hL
  have hL0 : 0 < s059L n := by linarith
  unfold s062k30639 s062b30639 s059cw
  refine Nat.ceil_mono (sub_le_sub_left (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    ?_) _)
  have := Real.sqrt_nonneg 2
  nlinarith

/-- The first moment: at least that of frame 30639. -/
lemma s079_Elow_ge (a : Bool) : ∀ᶠ n : ℕ in atTop, s062Elow30639 n ≤
    s062Elow (1 / 2) (s079Dn a n)
      (s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)) (s079ι n) := by
  filter_upwards [s079_c_eq, s079_k_le_b, s062_ι30639_tendsto.eventually (lt_mem_nhds
    (by norm_num : (0 : ℝ) < 1))] with n hc hb hι
  unfold s062Elow30639 s062Elow
  have hι' : 0 ≤ s079ι n := hι.le
  have hα : s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n) ≤
      s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n) := by
    unfold s079α s062α30639
    rw [← hc]
    nlinarith
  have hp : (1 - 1 / 2 : ℝ) ^ s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n)
      (s062j30639 n) ≤ (1 - 1 / 2 : ℝ) ^ s079α (s062k30639 n) (s062c30639 n) (s062b30639 n)
      (s062j30639 n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hα
  have he : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) (s062D30639n n).s (s062D30639n n).rq ^
      (n - ∑ a, (s062D30639n n).s a) := pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num)
        _ _) _
  show ((s062Cfg n (s062D30639n n).s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ _ * s079ι n *
    s062e0 (1 - 1 / 2) (s062D30639n n).s (s062D30639n n).rq ^ (n - ∑ a, (s062D30639n n).s a)) ≤
    ((s062Cfg n (s062D30639n n).s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ _ * s079ι n *
    s062e0 (1 - 1 / 2) (s062D30639n n).s (s062D30639n n).rq ^ (n - ∑ a, (s062D30639n n).s a))
  gcongr

/-! ## The hypotheses of `s079_present_half` -/

lemma s079_valid (a : Bool) (n : ℕ) : S079Valid (s079Dn a n) where
  rq_inj := s079_rq_inj
  A_sub := s079_A_sub a
  good_A := fun _ _ _ hG i hi => hG.1 i hi
  good_E := fun _ _ _ hG _ hv => s079_good_E hG hv

/-- `2^{-s} ≤ 3L/n` for every requirement set. -/
lemma s079_eps : ∀ᶠ n : ℕ in atTop, ∀ (a : Bool) (r : Fin 5),
    (1 - 1 / 2 : ℝ) ^ (s079Dn a n).s ((s079Dn a n).rq r).1 ≤ 3 * s059L n / n := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1] with n hs hL hn
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, -, -, -, b5⟩, ⟨j1, -⟩⟩ := hs
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have hj : (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 1 := by
    have := s062_half_pow_le (i := s062j30639 n) (x := s059L n) j1
    rw [hq, ← hinv] at this
    calc (1 / 2 : ℝ) ^ s062j30639 n * n ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right this hn0.le
      _ = 1 := by field_simp
  intro a r
  rw [hq, le_div_iff₀ hn0]
  fin_cases r
  · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 3 * s059L n; linarith
  · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith

/-- **The probability of one configuration.** -/
lemma s079_pi (a : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s079Dn a n).s,
    (1 - 1 / 2 : ℝ) ^ s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n) *
      s079ι n * s062e0 (1 - 1 / 2) (s079Dn a n).s (s079Dn a n).rq ^
        (n - ∑ i, (s079Dn a n).s i) ≤ pr (1 / 2) ((s079Dn a n).Good ω) := by
  filter_upwards [s079_eps, s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hε h3 hL hn
  have hinv := s062_inv_n hn
  have hε1 : 3 * s059L n / n ≤ 1 := by
    rw [div_eq_mul_inv, hinv]
    have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
    simp only [one_mul] at this
    have h : s059L n ≤ s059L n ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
    linarith
  intro ω hω
  have h := s079_pr_ge a hω (hε a) (by have := hL; positivity) hε1
  have ht : ∑ i, (s079Dn a n).s i =
      s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n := by
    simp [s079Dn, s079D, Fin.sum_univ_four]
  rw [ht]
  exact h

/-- `t ≤ 5L`. -/
lemma s079_t_le (a : Bool) : ∀ᶠ n : ℕ in atTop,
    ((∑ i, (s079Dn a n).s i : ℕ) : ℝ) ≤ 5 * s059L n := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
  have ht : ∑ i, (s079Dn a n).s i =
      s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n := by
    simp [s079Dn, s079D, Fin.sum_univ_four]
  rw [ht]; push_cast; linarith

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`. -/
lemma s079_Lam (a : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s079Dn a n).s,
    ∀ ω' ∈ s062Cfg n (s079Dn a n).s, s079far (s062j30639 n) ω ω' →
      (2 : ℝ) ^ ((s079Dn a n).A ω ∩ (s079Dn a n).A ω').card ≤
        s079θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 1] with n hs hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
  intro ω hω ω' hω' hfar
  have hM : ∀ i, (s079Dn a n).s i ≤ s062j30639 n := by
    have hk : s062k30639 n ≤ s062j30639 n := by exact_mod_cast k2.trans j1
    have hc : s062c30639 n ≤ s062j30639 n := by exact_mod_cast c2.trans j1
    have hb : s062b30639 n ≤ s062j30639 n := by exact_mod_cast b2.trans j1
    intro i; fin_cases i
    exacts [hk, hc, hb, le_rfl]
  have h := s079_far_Lam a hω hω' hM hfar.1 hfar.2
  set Λ := ((s079Dn a n).A ω ∩ (s079Dn a n).A ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hΛ : (Λ : ℝ) ≤ 31 / 32 * (s059L n + 1) * σ := by
    have : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2.le
    have : (0 : ℝ) ≤ σ := by positivity
    change 32 * (Λ : ℝ) ≤ 31 * s062j30639 n * σ at h
    nlinarith
  unfold s079θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- The conditions `M W_f ≤ 1/2`, `M W_g ≤ 1/2` of `s079_sum_RQ`. -/
lemma s079_W : ∀ᶠ n : ℕ in atTop,
    (s062j30639 n : ℝ) * (s062b30639 n * (1 / 2 : ℝ) ^ s062k30639 n +
      n * (1 / 4 : ℝ) ^ s062k30639 n) ≤ 1 / 2 ∧
    (s062j30639 n : ℝ) * (4 * s062j30639 n * (8 ^ (s062j30639 n / 4) *
      (1 / 2 : ℝ) ^ s062c30639 n) + n * (4 ^ (s062j30639 n / 4) * (1 / 4 : ℝ) ^ s062c30639 n))
      ≤ 1 / 2 := by
  filter_upwards [s062_sizes30639, s059_eventually_L3,
    s062_ev_small 3 (b := 1 / 4) (by norm_num) 160 (c := 1) one_pos] with n hs hL3 hsm
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, hnL, -, -⟩ := hL3
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL' : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hL0 : 0 < L := by linarith
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s062b30639 n
  set j := s062j30639 n
  have hj : (j : ℝ) ≤ 2 * L := by linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  set x := (1 / 2 : ℝ) ^ k with hx
  set y := (1 / 2 : ℝ) ^ c with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hnx : (n : ℝ) * x ≤ 3 * L := by nlinarith
  have hny : (n : ℝ) * y ≤ 2 * L := by nlinarith
  have h4k : (1 / 4 : ℝ) ^ k = x ^ 2 := by rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h4c : (1 / 4 : ℝ) ^ c = y ^ 2 := by rw [hy, ← pow_mul, mul_comm, pow_mul]; norm_num
  constructor
  · rw [h4k]
    -- `j (b x + n x²) ≤ 2L (L · 3L/n + 9L²/n) = 24 L³/n`
    have e1 : (j : ℝ) * (b * x + n * x ^ 2) * n = j * b * (n * x) + j * (n * x) ^ 2 := by ring
    have h1 : (j : ℝ) * (b * x + n * x ^ 2) * n ≤ 24 * L ^ 3 := by
      rw [e1]
      have := mul_le_mul hj b2 hb0 (by linarith)
      have h2 : (j : ℝ) * b * (n * x) ≤ 2 * L * L * (3 * L) :=
        mul_le_mul this hnx (by positivity) (by positivity)
      have h3 : (j : ℝ) * (n * x) ^ 2 ≤ 2 * L * (3 * L) ^ 2 :=
        mul_le_mul hj (pow_le_pow_left₀ (by positivity) hnx 2) (by positivity) (by positivity)
      nlinarith
    rw [← le_div_iff₀ hn0] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hn0]; nlinarith
  · rw [h4c]
    have hA1 : (8 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (3 / 4 * L) := by
      have e : (8 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]; norm_num
      rw [e]
      have h1 : ((3 * (j / 4) : ℕ) : ℝ) ≤ 3 / 4 * L + 1 := by
        have : 4 * (3 * (j / 4)) ≤ 3 * j := by omega
        have : (4 * (3 * (j / 4) : ℕ) : ℝ) ≤ 3 * j := by exact_mod_cast this
        push_cast at this ⊢; linarith
      calc (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 / 4 * L + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 * (2 : ℝ) ^ (3 / 4 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hA2 : (4 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (1 / 2 * L) := by
      have e : (4 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]; norm_num
      rw [e]
      have h1 : ((2 * (j / 4) : ℕ) : ℝ) ≤ 1 / 2 * L + 1 := by
        have : 4 * (2 * (j / 4)) ≤ 2 * j := by omega
        have : (4 * (2 * (j / 4) : ℕ) : ℝ) ≤ 2 * j := by exact_mod_cast this
        push_cast at this ⊢; linarith
      calc (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1 / 2 * L + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 * (2 : ℝ) ^ (1 / 2 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hA10 : (0 : ℝ) ≤ (8 : ℝ) ^ (j / 4) := by positivity
    have hA20 : (0 : ℝ) ≤ (4 : ℝ) ^ (j / 4) := by positivity
    -- `y ≤ 2L 2^{-L}`
    have hinv : (n : ℝ)⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hy' : y ≤ 2 * L * (2 : ℝ) ^ (-L) := by
      rw [← hinv, ← div_eq_mul_inv, le_div_iff₀ hn0]; linarith
    have e2 : (2 : ℝ) ^ (3 / 4 * L) * (2 : ℝ) ^ (-L) = (2 : ℝ) ^ (-(1 / 4 * L)) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have e3 : (n : ℝ) * (2 : ℝ) ^ (1 / 2 * L) * ((2 : ℝ) ^ (-L)) ^ 2 =
        (2 : ℝ) ^ (-(1 / 2 * L)) := by
      rw [hnL', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]; ring_nf
    have e4 : (2 : ℝ) ^ (-(1 / 2 * L)) ≤ (2 : ℝ) ^ (-(1 / 4 * L)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-L) := by positivity
    have hT1 : (j : ℝ) * (4 * j * (8 ^ (j / 4) * y)) ≤ 64 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) := by
      calc (j : ℝ) * (4 * j * (8 ^ (j / 4) * y))
          ≤ (2 * L) * (4 * (2 * L) * ((2 * (2 : ℝ) ^ (3 / 4 * L)) * (2 * L * (2 : ℝ) ^ (-L)))) := by
            gcongr
        _ = 64 * (L ^ 3 * ((2 : ℝ) ^ (3 / 4 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = _ := by rw [e2]
    have hT2 : (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2)) ≤
        16 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) := by
      calc (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2))
          ≤ (2 * L) * (n * ((2 * (2 : ℝ) ^ (1 / 2 * L)) * (2 * L * (2 : ℝ) ^ (-L)) ^ 2)) := by
            gcongr
        _ = 16 * (L ^ 3 * ((n : ℝ) * (2 : ℝ) ^ (1 / 2 * L) * ((2 : ℝ) ^ (-L)) ^ 2)) := by ring
        _ = 16 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 2 * L))) := by rw [e3]
        _ ≤ _ := by gcongr
    have : 160 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 4 * L))) ≤ 1 := hsm
    nlinarith

/-- **The near and swapped pairs** of one configuration. -/
lemma s079_close (a : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s079Dn a n).s,
    ∑ ω' ∈ (s062Cfg n (s079Dn a n).s).filter (fun ω' => ¬ s079far (s062j30639 n) ω ω'),
      pr (1 / 2) (fun x => (s079Dn a n).Good ω x ∧ (s079Dn a n).Good ω' x) ≤
        pr (1 / 2) ((s079Dn a n).Good ω) * s079Cl n := by
  filter_upwards [s062_sizes30639, s059_eventually_L3, s079_c_eq, s079_W, s079_pi a,
    s062_ι30639_tendsto.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    s079_eps] with n hs hL3 hc hW hπ hι hε
  obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, ⟨b1, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, -, hnL, -⟩ := hL3
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s062b30639 n
  set j := s062j30639 n
  have hkj : k ≤ j := by exact_mod_cast k2.trans j1
  have hcj : c ≤ j := by exact_mod_cast c2.trans j1
  have hbj : b ≤ j := by exact_mod_cast b2.trans j1
  have hj1 : 1 ≤ j := by omega
  have hck : k + c + b + j + (c + k) ≤ n := by
    have : ((k + c + b + j + (c + k) : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  set e0 := s079e0 n with he0
  have he0pos : 0 < e0 := by
    have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) ![k, c, b, j] s079rq
      (hε a)
    have h2 : (5 : ℝ) * (3 * s059L n / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hn)]; linarith
    push_cast at h
    exact lt_of_lt_of_le (by linarith) h
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hιpos : 0 < s079ι n := hι
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![k, c, b, j] := hω
  have hA : (s079A a ω).card = s079α k c b j := s079_card_A a hω4
  -- one side
  have hside : ∀ xi yi : Fin 4, (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1) →
      ∑ ω' ∈ (s062Cfg n (s079Dn a n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s079Good a ω x ∧ s079Good a ω' x) ≤
      pr (1 / 2) ((s079Dn a n).Good ω) * ((s079ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
    intro xi yi hxy
    have h1 := s079_close_pr (a := a) (b := b) (j := j) hω (xi := xi) (M := j) hck
    have h2 := s079_sum_RQ (a := a) hω4 hxy hj1 hc hcj hbj le_rfl hW.1 hW.2
    refine h1.trans ?_
    rw [hA]
    have ht : ∑ i, (s079Dn a n).s i = k + c + b + j := by
      simp [s079Dn, s079D, Fin.sum_univ_four, k, c, b, j]
    have hπω : (1 - 1 / 2 : ℝ) ^ s079α k c b j * s079ι n * e0 ^ (n - (k + c + b + j)) ≤
        pr (1 / 2) ((s079Dn a n).Good ω) := by
      have := hπ ω hω; rw [ht] at this; exact this
    have h12 : (1 / 2 : ℝ) ^ s079α k c b j = (1 - 1 / 2 : ℝ) ^ s079α k c b j := by norm_num
    rw [h12]
    change (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) * _ ≤ _
    have hsplit : e0 ^ (n - (k + c + b + j)) =
        e0 ^ (n - (k + c + b + j) - (c + k)) * e0 ^ (c + k) := by
      rw [← pow_add]; congr 1; omega
    have hπω' : (1 - 1 / 2 : ℝ) ^ s079α k c b j * s079ι n *
        e0 ^ (n - (k + c + b + j) - (c + k)) * e0 ^ (c + k) ≤
        pr (1 / 2) ((s079Dn a n).Good ω) := by
      calc _ = (1 - 1 / 2 : ℝ) ^ s079α k c b j * s079ι n * e0 ^ (n - (k + c + b + j)) := by
            rw [hsplit]; ring
        _ ≤ _ := hπω
    have hpow : 0 < e0 ^ (c + k) := pow_pos he0pos _
    have hS0 : 0 ≤ ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) *
          ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A a ω).card
        ≤ (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) * (4 * j) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((1 - 1 / 2 : ℝ) ^ s079α k c b j * s079ι n * e0 ^ (n - (k + c + b + j) - (c + k)) *
            e0 ^ (c + k)) * ((s079ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
          have h1 : s079ι n * (s079ι n)⁻¹ = 1 := mul_inv_cancel₀ hιpos.ne'
          have h2 : e0 ^ (c + k) * e0⁻¹ ^ (c + k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ he0pos.ne', one_pow]
          calc _ = (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) *
                (4 * j) * ((s079ι n * (s079ι n)⁻¹) * (e0 ^ (c + k) * e0⁻¹ ^ (c + k))) := by
                rw [h1, h2]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπω' (by positivity)
  -- the two sides
  have hsub : (s062Cfg n (s079Dn a n).s).filter (fun ω' => ¬ s079far j ω ω') ⊆
      (s062Cfg n (s079Dn a n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card) ∪
        (s062Cfg n (s079Dn a n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card) := by
    intro ω' h
    simp only [mem_filter, mem_union, s079far, not_and_or, not_le] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s079Good a ω x ∧ s079Good a ω' x) with hfdef
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  set S1 := (s062Cfg n (s079Dn a n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card)
  set S0 := (s062Cfg n (s079Dn a n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card)
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S0) (f := f)
  have hi0 : 0 ≤ ∑ ω' ∈ S1 ∩ S0, f ω' := Finset.sum_nonneg fun ω' _ => hf0 ω'
  have hR : ∑ ω' ∈ S1, f ω' ≤ pr (1 / 2) ((s079Dn a n).Good ω) *
      ((s079ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∑ ω' ∈ S0, f ω' ≤ pr (1 / 2) ((s079Dn a n).Good ω) *
      ((s079ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 0 1 (Or.inr ⟨rfl, rfl⟩)
  have hmono : ∑ ω' ∈ (s062Cfg n (s079Dn a n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
      ∑ ω' ∈ S1 ∪ S0, f ω' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hf0 ω'
  unfold s079Cl
  change ∑ ω' ∈ (s062Cfg n (s079Dn a n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
    pr (1 / 2) ((s079Dn a n).Good ω) * (8 * j * (s079ι n)⁻¹ * e0⁻¹ ^ (c + k))
  have e8 : pr (1 / 2) ((s079Dn a n).Good ω) * (8 * j * (s079ι n)⁻¹ * e0⁻¹ ^ (c + k)) =
      2 * (pr (1 / 2) ((s079Dn a n).Good ω) * ((s079ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j))) := by
    ring
  rw [e8]
  linarith

/-- `e₀⁻¹^{c+k} ≤ 3` and `e₀ > 0`. -/
lemma s079_e0_facts : ∀ᶠ n : ℕ in atTop, 0 < s079e0 n ∧
    (s079e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) ≤ 3 := by
  filter_upwards [s079_eps, s062_sizes30639, s062_ev_small 2 (b := 1) one_pos 60 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hε hs h60 hL hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h60' : 60 * s059L n ^ 2 ≤ n := by
    have : 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h60
    rw [one_mul, ← hinv] at this
    have e : 60 * s059L n ^ 2 = 60 * (s059L n ^ 2 * (n : ℝ)⁻¹) * n := by field_simp
    rw [e]; nlinarith
  have hx : (15 : ℝ) * s059L n / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; nlinarith
  have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
    ![s062k30639 n, s062c30639 n, s062b30639 n, s062j30639 n] s079rq (hε true)
  push_cast at h
  have he : 1 - 15 * s059L n / n ≤ s079e0 n := by
    unfold s079e0; rw [show (15 : ℝ) * s059L n / n = 5 * (3 * s059L n / n) by ring]; exact h
  have hx0 : (0 : ℝ) ≤ 15 * s059L n / n := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : (s079e0 n)⁻¹ ≤ Real.exp (2 * (15 * s059L n / n)) :=
    (inv_anti₀ (by linarith) he).trans (s062_inv_le_exp hx0 hx)
  have hck : ((s062c30639 n + s062k30639 n : ℕ) : ℝ) ≤ 2 * s059L n := by push_cast; linarith
  calc (s079e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ Real.exp (2 * (15 * s059L n / n)) ^ (s062c30639 n + s062k30639 n) :=
        pow_le_pow_left₀ (by have : 0 < s079e0 n := by linarith
                             positivity) h1 _
    _ = Real.exp (((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (15 * s059L n / n))) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc ((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (15 * s059L n / n))
            ≤ 2 * s059L n * (2 * (15 * s059L n / n)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = 60 * s059L n ^ 2 / n := by ring
          _ ≤ 1 := by rw [div_le_one hn0]; exact h60'
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- **`Cl / E_low → 0`.** -/
lemma s079_ClE (a : Bool) : Tendsto (fun n => s079Cl n / s062Elow (1 / 2) (s079Dn a n)
    (s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)) (s079ι n)) atTop
    (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 3 / 10) (by norm_num) 24 38).comp s059_tendsto_L
  have hlim : Tendsto (fun n : ℕ => 48 * Real.exp (-(3 / 10 * s059L n -
      24 * Real.log (s059L n) ^ 2 - 38))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul 48)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s079_Elow_ge a, s062_Elow30639_tendsto.eventually_gt_atTop 0,
      s079_e0_facts, s062_ι30639_tendsto.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n h1 h2 he hι
    have : 0 < s079ι n := hι
    unfold s079Cl
    have := he.1
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [s079_Elow_ge a, s062_Elow30639_ev, s079_e0_facts,
      s062_ι30639_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 200] with n h1 h2 he hι hs hL
    obtain ⟨Y, -, hY1, hY2⟩ := h2
    obtain ⟨-, -, -, ⟨-, j2⟩⟩ := hs
    set L := s059L n
    have hι' : 1 / 2 < s079ι n := hι
    have hE : Real.exp (4 / 10 * L - 24 * Real.log L ^ 2 - 38) ≤
        s062Elow (1 / 2) (s079Dn a n)
          (s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)) (s079ι n) :=
      hY2.trans (hY1.trans h1)
    have hE0 : 0 < Real.exp (4 / 10 * L - 24 * Real.log L ^ 2 - 38) := Real.exp_pos _
    have hCl : s079Cl n ≤ 48 * Real.exp (L / 10) := by
      unfold s079Cl
      have hinvι : (s079ι n)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hq := Real.quadratic_le_exp_of_nonneg (x := L / 10) (by positivity)
      have hL1 : L + 1 ≤ Real.exp (L / 10) := by nlinarith
      have hj : (s062j30639 n : ℝ) ≤ L + 1 := j2.le
      have hpos : (0 : ℝ) ≤ (s079e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) := by
        have := he.1; positivity
      calc 8 * (s062j30639 n : ℝ) * (s079ι n)⁻¹ * (s079e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
          ≤ 8 * (L + 1) * 2 * 3 := by
            have : 0 ≤ (s079ι n)⁻¹ := by have : 0 < s079ι n := by linarith
                                         positivity
            gcongr
            exact he.2
        _ ≤ 48 * Real.exp (L / 10) := by nlinarith
    have hCl0 : 0 ≤ s079Cl n := by
      unfold s079Cl
      have : 0 < s079ι n := by linarith
      have := he.1
      positivity
    calc s079Cl n / s062Elow (1 / 2) (s079Dn a n)
          (s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)) (s079ι n)
        ≤ 48 * Real.exp (L / 10) / Real.exp (4 / 10 * L - 24 * Real.log L ^ 2 - 38) :=
          div_le_div₀ (by positivity) hCl hE0 hE
      _ = 48 * Real.exp (-(3 / 10 * L - 24 * Real.log L ^ 2 - 38)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; ring_nf

/-! ## Theorem 79 -/

/-- The total size `t = k + c + b + j`. -/
noncomputable def s079t (n : ℕ) : ℕ :=
  s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n

variable {X : Type*} {RF : X → X → Prop} {cx cr cq ct cw : X} {a : Bool}

/-- A good configuration and `Deg t` give a partition. -/
lemma s079_map (H : S079Hyp RF cx cr cq ct cw a) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s079Dn a n).s, (s079Dn a n).Good ω x → Deg (s079t n) x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  filter_upwards [s062_sizes30639, s059_eventually_L3] with n hs hL3
  obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, ⟨b1, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
  obtain ⟨-, hL, -, hnL, -⟩ := hL3
  have hj1 : 1 ≤ s062j30639 n := by
    have : (1 : ℝ) ≤ s062j30639 n := by linarith
    exact_mod_cast this
  have htn : s079t n ≤ n := by
    have : ((s079t n : ℕ) : ℝ) ≤ n := by unfold s079t; push_cast; linarith
    exact_mod_cast this
  intro x ω hω hG hD
  have hω4 : ω ∈ s062Cfg n ![s062k30639 n, s062c30639 n, s062b30639 n, s062j30639 n] := hω
  obtain ⟨c0', c1', c2', c3', -⟩ := s062_cfg4 hω4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0' c1' c2' c3'
  have h0 : (ω 0).Nonempty := Finset.card_pos.1 (by rw [c0']; omega)
  have h1 : (ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
  have h2 : (ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
  have h3 : (ω 3).Nonempty := Finset.card_pos.1 (by rw [c3']; omega)
  have hne : ∀ i, (ω i).Nonempty := fun i => by
    fin_cases i
    exacts [h0, h1, h2, h3]
  have hU : (s062U ω).card ≤ s079t n := by
    rw [s062_card_U hω4, Fin.sum_univ_four]; simp [s079t]
  exact s079_partition H hω hne hG (s059_out_of_deg htn hD _ hU)

/-- **Theorem 79**: under `S079Hyp` (type A or B), the frame is present at `p = 1/2`. -/
theorem s079_present (H : S079Hyp RF cx cr cq ct cw a) : Modal.Present (1 / 2) RF := by
  refine s079_present_half (m := 4) (R := 5) RF (s079Dn a) (fun n x => Deg (s079t n) x)
    (fun n => s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n)) s079ι
    s079Cl (fun n => s079far (s062j30639 n)) (K := 5) (by norm_num)
    (Eventually.of_forall (s079_valid a)) ?_
    (s062_ι30639_tendsto.eventually (lt_mem_nhds one_pos)) s062_ι30639_tendsto (s079_pi a)
    (s079_t_le a) ?_ (s079_Lam a) ?_ (s079_close a) ?_ (s079_ClE a) (s079_map H) ?_
  · -- the number of forbidden arrows
    exact Eventually.of_forall fun n ω hω => s079_card_A a hω
  · -- the outside requirements
    filter_upwards [s079_eps, eventually_ge_atTop 1] with n hε hn r
    refine (hε a r).trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · -- `Cl ≥ 0`
    filter_upwards [s079_e0_facts, s062_ι30639_tendsto.eventually (lt_mem_nhds one_pos)]
      with n he hι
    have : 0 < s079ι n := hι
    have := he.1
    unfold s079Cl; positivity
  · -- `E_low > 0`
    filter_upwards [s079_Elow_ge a, s062_Elow30639_tendsto.eventually_gt_atTop 0] with n h1 h2
    linarith
  · -- every point has a successor outside every `t`-set
    have hdeg := s059_deg_tendsto_half s079t (by
      filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
      obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
      unfold s079t; push_cast; linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => Modal.S045.pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.Random
