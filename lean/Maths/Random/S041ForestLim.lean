import Maths.Random.S041ForestBound

/-!
# S43 (Lemma 7.9) with sizes, and S42 (Theorem 7.8) when every point has a loop

Sizes (a variant of the book's): `γ = 32|ℱ|`, the seeds and the inner classes all have
`k = kS` points with `γL < n q^k ≤ γL/q`; `m = 2⌈L⌉`; `M = ⌈√n⌉`.

* `lemma43_eventually`: for every `δ > 0`, for all large `n` and all disjoint seeds of size `k`,
  `Pr(seeds without loops independent, no ℱ-partition) ≤ δ · Pr(seeds without loops
  independent)`. This is Lemma 43 with `ε_n → 0` depending only on `n`, `q` and `ℱ`.
* `forest_present_looped`: Theorem 42 when every point of `ℱ` has a loop (`b = 0` in the
  book's notation: no seed point without a loop), with fixed seeds.
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {RF : F → F → Prop} {p : ℝ}

/-! ## Asymptotics of `L` -/

lemma s041_ev_L_sqrt (hp0 : 0 < p) (hp1 : p < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * coverL p n ≤ Real.sqrt n := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb
  set β := Real.log (1 / (1 - p))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4 * |C| / β), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) :=
    Real.log_le_rpow_div hn0 (by norm_num)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hsq : Real.sqrt n = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add' hn0 (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have hL : coverL p n = Real.log n / β := by rw [coverL, Real.logb]
  have hr0 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn0 _
  have h1 : C * coverL p n ≤ |C| * (Real.log n / β) := by
    rw [hL]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (div_nonneg hlog0 hβ.le)
  have h2 : |C| * (Real.log n / β) ≤ |C| * (4 * (n : ℝ) ^ (1 / 4 : ℝ) / β) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hβ.le) (abs_nonneg C)
    linarith
  have h3 : |C| * (4 * (n : ℝ) ^ (1 / 4 : ℝ) / β) = (4 * |C| / β) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    ring
  rw [hsq]
  calc C * coverL p n ≤ (4 * |C| / β) * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hr0

lemma s041_ev_L_sq (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 ≤ c * n := by
  filter_upwards [s041_ev_L_sqrt hp0 hp1 (1 / Real.sqrt c), eventually_ge_atTop 1,
    (tendsto_coverL hp0 hp1).eventually_ge_atTop 0] with n hn hn1 hL0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : coverL p n ≤ Real.sqrt c * Real.sqrt n := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsc] at hn; linarith
  have h2 := pow_le_pow_left₀ hL0 h1 2
  rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  exact h2

lemma s041_ev_sqrt (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * Real.sqrt n + C ≤ n := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * |C| + 1)] with n hn
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1 : C ≤ |C| := le_abs_self C
  have h0 : 0 ≤ |C| := abs_nonneg C
  nlinarith

/-! ## Real arithmetic for the sizes -/

lemma s041_aux_Wr {n N k L W Wr SS : ℝ} (hN : 1 ≤ N) (hn : 0 < n) (h1 : n / (2 * N) ≤ W)
    (h2 : W ≤ Wr + SS) (h3 : SS ≤ N * k) (h4 : k ≤ L) (h5 : 8 * N ^ 2 * L ≤ n) :
    n / (4 * N) ≤ Wr := by
  have hN0 : 0 < N := by linarith
  have hNk : N * k ≤ n / (8 * N) := by
    rw [le_div_iff₀ (by positivity)]
    have : N * k * (8 * N) ≤ N * L * (8 * N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hN0.le) (by positivity)
    nlinarith
  have e : n / (2 * N) = n / (4 * N) + n / (8 * N) + n / (8 * N) := by field_simp; ring
  have : 0 ≤ n / (8 * N) := by positivity
  linarith

lemma s041_aux_sz {n N Wr t L γ c : ℝ} (hN : 1 ≤ N) (h1 : n / (4 * N) ≤ Wr)
    (h2 : γ * L < n * t) (hγ : γ = 32 * N) (hc : c < L + 1) (hL : 1 ≤ L) (ht : 0 ≤ t) :
    2 * (2 * c) ≤ Wr * t := by
  have hN0 : 0 < N := by linarith
  have h3 : n / (4 * N) * t ≤ Wr * t := mul_le_mul_of_nonneg_right h1 ht
  have e : n / (4 * N) * t = n * t / (4 * N) := by ring
  have h4 : γ * L / (4 * N) < n * t / (4 * N) := div_lt_div_of_pos_right h2 (by positivity)
  have e2 : γ * L / (4 * N) = 8 * L := by rw [hγ]; field_simp; ring
  linarith

lemma s041_aux_t1 {N m L ε c : ℝ} (hε : 0 < ε) (hm : m = 2 * c) (hc : L ≤ c) (hL : 1 ≤ L)
    (hLε : N ^ 2 / ε ≤ L) : N ^ 2 * (2 / m) ≤ ε := by
  have hm0 : 0 < m := by linarith
  have h1 : 2 / m ≤ 1 / L := by
    rw [div_le_div_iff₀ hm0 (by linarith)]; linarith
  rw [div_le_iff₀ hε] at hLε
  calc N ^ 2 * (2 / m) ≤ N ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ ε := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith

lemma s041_aux_t2 {N SS t k L γ q n ε : ℝ} (hN : 0 ≤ N) (hq : 0 < q) (hn : 0 < n) (hγ : 0 ≤ γ)
    (hε : 0 < ε) (hSS : SS ≤ N * k) (hkL : k ≤ L) (hS0 : 0 ≤ SS) (ht : t ≤ γ * L / (q * n))
    (ht0 : 0 ≤ t) (hL0 : 0 ≤ L) (hL2 : L ^ 2 ≤ ε * q / (N ^ 2 * γ + 1) * n) :
    N * (SS * t) ≤ ε := by
  have h1 : N * (SS * t) ≤ N * ((N * L) * (γ * L / (q * n))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hSS.trans (mul_le_mul_of_nonneg_left hkL hN)) ht ht0
      (by positivity)) hN
  have e : N * ((N * L) * (γ * L / (q * n))) = N ^ 2 * γ * L ^ 2 / (q * n) := by
    field_simp
  rw [e] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hL2
  have h3 : N ^ 2 * γ * L ^ 2 ≤ (N ^ 2 * γ + 1) * L ^ 2 := by nlinarith [sq_nonneg L]
  nlinarith

lemma s041_aux_t3 {N t L γ q n ε : ℝ} (hq : 0 < q) (hn : 0 < n) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (ht : t ≤ γ * L / (q * n)) (ht0 : 0 ≤ t) (hL0 : 0 ≤ L)
    (hL2 : L ^ 2 ≤ ε * q ^ 2 / (N ^ 2 * γ ^ 2 + 1) * n) :
    N ^ 2 * (n * (t * t)) ≤ ε := by
  have h1 : n * (t * t) ≤ n * ((γ * L / (q * n)) * (γ * L / (q * n))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul ht ht ht0 (by positivity)) hn.le
  have e : n * ((γ * L / (q * n)) * (γ * L / (q * n))) = γ ^ 2 * L ^ 2 / (q ^ 2 * n) := by
    field_simp
  rw [e] at h1
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg N)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hL2
  have h3 : N ^ 2 * (γ ^ 2 * L ^ 2) ≤ (N ^ 2 * γ ^ 2 + 1) * L ^ 2 := by nlinarith [sq_nonneg L]
  nlinarith

lemma s041_aux_t5 {N u M L γ q n ε : ℝ} (hq : 0 < q) (hn : 0 < n) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hu : u ≤ γ * L / q) (hu0 : 0 ≤ u) (hM : n ≤ M ^ 2) (hL : 1 ≤ L)
    (hL2 : L ^ 2 ≤ ε * q / (4 * N ^ 2 * γ + 1) * n) :
    N ^ 2 * (4 * u / M ^ 2) ≤ ε := by
  have hM0 : 0 < M ^ 2 := by linarith
  have h1 : 4 * u / M ^ 2 ≤ 4 * (γ * L / q) / n := by
    rw [div_le_div_iff₀ hM0 hn]
    have : 4 * u * n ≤ 4 * u * M ^ 2 := mul_le_mul_of_nonneg_left hM (by positivity)
    have : 4 * u * M ^ 2 ≤ 4 * (γ * L / q) * M ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hM0.le
    linarith
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg N)).trans ?_
  have e : N ^ 2 * (4 * (γ * L / q) / n) = 4 * N ^ 2 * γ * L / (q * n) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hL2
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h3 : 4 * N ^ 2 * γ * L ≤ (4 * N ^ 2 * γ + 1) * L ^ 2 := by
    have : 4 * N ^ 2 * γ * L ≤ 4 * N ^ 2 * γ * L ^ 2 :=
      mul_le_mul_of_nonneg_left hLL (by positivity)
    nlinarith [sq_nonneg L]
  nlinarith

lemma s041_aux_B {n N k M L : ℝ} {nb : ℝ} (hN : 1 ≤ N) (hn : 0 < n) (hk : N * k ≤ N * L)
    (hM : M < Real.sqrt n + 1) (h8 : 8 * N ^ 2 * L ≤ n)
    (hsq : (16 * N ^ 2 + 2 * N) * Real.sqrt n + (16 * N ^ 2 + 2 * N) ≤ n)
    (hnb : n / (2 * N) - 1 < nb) (hN0' : 0 ≤ N * M) :
    N * k + N * M < nb + 1 := by
  have hN0 : 0 < N := by linarith
  have hM' : N * M ≤ N * (Real.sqrt n + 1) := mul_le_mul_of_nonneg_left hM.le hN0.le
  have hr : N * k + N * M + 1 ≤ n / (2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hNL : N * L * (2 * N) ≤ n / 4 := by nlinarith
    have hNs : N * (Real.sqrt n + 1) * (2 * N) + 2 * N ≤ n / 2 + n / 4 := by nlinarith
    nlinarith
  linarith

/-! ## The sizes -/

/-- `γ = 32 |ℱ|`. -/
noncomputable def gS (F : Type*) [Fintype F] : ℝ := 32 * Fintype.card F

/-- The size of the seeds and of the inner classes. -/
noncomputable def kS (p : ℝ) (F : Type*) [Fintype F] (n : ℕ) : ℕ := rhoN p (gS F) n

/-- `m = 2⌈L⌉`. -/
noncomputable def mS (p : ℝ) (n : ℕ) : ℕ := 2 * ⌈coverL p n⌉₊

/-- `M = ⌈√n⌉`. -/
noncomputable def MS (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- The size `B` for the roots without children. -/
noncomputable def BS (p : ℝ) (F : Type*) [Fintype F] (n : ℕ) : ℕ :=
  n / (kF F + 1) - Fintype.card F * kS p F n - Fintype.card F * MS n

set_option maxHeartbeats 1600000 in
/-- **S43 with sizes**: for every `δ > 0`, eventually, for all disjoint seeds of size `kS`, the
construction fails, with the seeds without loops independent, with probability at most
`δ · Pr(the seeds without loops are independent)`. -/
theorem lemma43_eventually (hp0 : 0 < p) (hp1 : p < 1) (D : ForestData RF) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : F → Finset (Fin n), (∀ y, D.IsSeed y → (S y).card = kS p F n) →
      SeedsDisj D S →
      pr p (fun x => Indep D n S x ∧ ¬ MapsOnto (rel fun u v => x (u, v)) RF) ≤
        pr p (Indep D n S) * δ := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set N : ℕ := Fintype.card F with hNdef
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNk : kF F + 1 = N := kF_succ
  set γ : ℝ := gS F with hγ
  have hγN : γ = 32 * N := rfl
  have hγ1 : 32 ≤ γ := by rw [hγN]; linarith
  set ε := δ / 6 with hε
  have hε0 : 0 < ε := by positivity
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop ((N : ℝ) ^ 2 / ε),
    s041_ev_L_sq hp0 hp1 (c := 1 / (γ / (1 - p) + 1)) (by positivity),
    s041_ev_L_sq hp0 hp1 (c := ε * (1 - p) / (N ^ 2 * γ + 1)) (by positivity),
    s041_ev_L_sq hp0 hp1 (c := ε * (1 - p) ^ 2 / (N ^ 2 * γ ^ 2 + 1)) (by positivity),
    s041_ev_L_sq hp0 hp1 (c := ε * (1 - p) / (4 * N ^ 2 * γ + 1)) (by positivity),
    s041_ev_L_sqrt hp0 hp1 (2 * γ / (1 - p)),
    eventually_coverL_le hp0 hp1 (8 * N ^ 2) 0 1 one_pos,
    s041_ev_sqrt (16 * (N : ℝ) ^ 2 + 2 * N),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (N ^ 2 / ε),
    eventually_ge_atTop N,
    eventually_nq hp0 hp1 (2 * N - 1) (by positivity : 0 < ε / N)]
    with n hL1 hLε hLs1 hLs2 hLs3 hLs5 hLsq hNL hsq hnε hnN hnq
  -- basic facts at `n`
  set L := coverL p n with hLdef
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hqL := qpow_coverL hp0 hp1 hn0
  set k := kS p F n with hkdef
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hγL : γ * L / (1 - p) < n := by
    have ha : 0 < γ / (1 - p) := by positivity
    have h1 : (γ / (1 - p) + 1) * L ^ 2 ≤ n := by
      calc (γ / (1 - p) + 1) * L ^ 2 ≤ (γ / (1 - p) + 1) * (1 / (γ / (1 - p) + 1) * n) :=
            mul_le_mul_of_nonneg_left hLs1 (by positivity)
        _ = n := by field_simp
    have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e]
    nlinarith
  have hbr : γ * L < n * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ γ * L / (1 - p) :=
    rhoN_spec hp0 hp1 (by positivity) hγL
  have hk1 : 1 ≤ k := by
    by_contra h0
    have h0' : k = 0 := by omega
    have := hbr.2
    rw [h0', pow_zero, mul_one] at this
    linarith
  have hkL : (k : ℝ) ≤ L := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 - p) ^ (k : ℝ) ≤ (1 - p) ^ L :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1 hlt.le
    rw [Real.rpow_natCast, hqL] at h1
    have h2 : (n : ℝ) * (1 - p) ^ k ≤ 1 := by
      calc (n : ℝ) * (1 - p) ^ k ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hnR.le
        _ = 1 := by field_simp
    nlinarith [hbr.1]
  have hqk : (1 - p) ^ k ≤ γ * L / ((1 - p) * n) := by
    rw [le_div_iff₀ (by positivity)]
    have := hbr.2
    rw [le_div_iff₀ hq] at this
    linarith
  have hqk0 : 0 ≤ (1 - p) ^ k := pow_nonneg hq.le _
  set m := mS p n with hmdef
  have hceil1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil2 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmR : (m : ℝ) = 2 * ⌈L⌉₊ := by rw [hmdef, mS]; push_cast; ring
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by rw [hmR]; linarith
    exact_mod_cast this
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by rw [hmR]; linarith
    exact_mod_cast this
  set M := MS n with hMdef
  have hsqrt0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hM1 : Real.sqrt n ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one hsqrt0
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsq1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hMsq : (n : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  intro S hk hS
  -- the reservoirs are large
  have hSS : ((SS D n S).card : ℝ) ≤ N * k := by exact_mod_cast card_SS_le hk
  have hkL' : (N : ℝ) * k ≤ N * L := mul_le_mul_of_nonneg_left hkL (Nat.cast_nonneg _)
  have hWr : ∀ c, (n : ℝ) / (4 * N) ≤ (Wr D n S c).card := by
    intro c
    have h1 := sigma_le_card_W (n := n) c (by omega)
    have hNk' : ((kF F : ℕ) : ℝ) + 1 = N := by exact_mod_cast hNk
    rw [hNk'] at h1
    have h2 : (W n c).card ≤ (Wr D n S c).card + (SS D n S).card :=
      Finset.card_le_card_sdiff_add_card
    have h2' : ((W n c).card : ℝ) ≤ (Wr D n S c).card + (SS D n S).card := by exact_mod_cast h2
    exact s041_aux_Wr hNr hnR h1 h2' hSS hkL (by linarith [hNL])
  have hsz : ∀ c, 2 * (m : ℝ) ≤ (Wr D n S c).card * (1 - p) ^ k := fun c => by
    rw [hmR]; exact s041_aux_sz hNr (hWr c) hbr.1 hγN hceil2 hL1 hqk0
  have h2M : 2 * ((n : ℝ) * (1 - p) ^ k) ≤ M := by
    have : 2 * γ / (1 - p) * L ≤ Real.sqrt n := hLsq
    have e : 2 * (γ * L / (1 - p)) = 2 * γ / (1 - p) * L := by ring
    linarith [hbr.2]
  have hB : ∀ r, BS p F n ≤ (Wr D n S r).card - N * M := by
    intro r
    have h1 := card_W_ge (n := n) r
    have h2 : (W n r).card ≤ (Wr D n S r).card + (SS D n S).card :=
      Finset.card_le_card_sdiff_add_card
    have h3 : (SS D n S).card ≤ N * k := card_SS_le (D := D) hk
    have e : BS p F n = n / (kF F + 1) - N * k - N * M := rfl
    rw [e]
    generalize N * k = A at *
    generalize N * M = A' at *
    omega
  -- the main bounds
  have hmain := pr_indep_not_maps_le hp hp1' hS hk hk1 le_rfl hkm hB hn0 (m := m)
  have hbad := pr_bad_le hp hp1' hS hk le_rfl hm0 hsz hM0 h2M (B := BS p F n)
  -- each term is at most `ε`
  have t1 : (N : ℝ) ^ 2 * (2 / m) ≤ ε := s041_aux_t1 hε0 hmR hceil1 hL1 hLε
  have t2 : (N : ℝ) * ((SS D n S).card * (1 - p) ^ k) ≤ ε :=
    s041_aux_t2 (Nat.cast_nonneg _) hq hnR (by positivity) hε0 hSS hkL (Nat.cast_nonneg _) hqk
      hqk0 (by linarith) hLs2
  have t3 : (N : ℝ) ^ 2 * (n * ((1 - p) ^ k * (1 - p) ^ k)) ≤ ε :=
    s041_aux_t3 hq hnR (by positivity) hε0 hqk hqk0 (by linarith) hLs3
  have t4 : (N : ℝ) ^ 2 * (n * (1 - p) ^ m) ≤ ε := by
    have h1 : (1 - p) ^ m ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← hqL, ← Real.rpow_add hq]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by rw [hmR]; linarith)
    have h2 : (n : ℝ) * (1 - p) ^ m ≤ (n : ℝ)⁻¹ := by
      calc (n : ℝ) * (1 - p) ^ m ≤ n * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 hnR.le
        _ = (n : ℝ)⁻¹ := by field_simp
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hnR]
    rw [div_le_iff₀ hε0] at hnε
    linarith
  have t5 : (N : ℝ) ^ 2 * (4 * (n * (1 - p) ^ k) / (M : ℝ) ^ 2) ≤ ε :=
    s041_aux_t5 hq hnR (by positivity) hε0 hbr.2 (by positivity) hMsq hL1 hLs5
  have t6 : (N : ℝ) * (n * (1 - p) ^ BS p F n) ≤ ε := by
    have hBn : n / (2 * N - 1 + 1) ≤ BS p F n := by
      have e1 : 2 * N - 1 + 1 = 2 * N := by omega
      rw [e1]
      have h3 : N * k + N * M ≤ n / (2 * N) := by
        have h4 : (n : ℝ) / (2 * N) - 1 < ((n / (2 * N) : ℕ) : ℝ) := by
          have := Nat.lt_div_mul_add (a := n) (by omega : 0 < 2 * N)
          have h5 : (n : ℝ) < ((n / (2 * N) : ℕ) : ℝ) * (2 * N) + 2 * N := by
            exact_mod_cast this
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
          linarith
        have := s041_aux_B hNr hnR hkL' hM2 (by linarith [hNL]) hsq h4 (by positivity)
        have : N * k + N * M < n / (2 * N) + 1 := by exact_mod_cast this
        omega
      have e : BS p F n = n / N - N * k - N * M := by
        show n / (kF F + 1) - N * k - N * M = _
        rw [hNk]
      rw [e]
      have e2 : n / (2 * N) = n / N / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
      have h6 : 2 * (n / N / 2) ≤ n / N := Nat.mul_div_le _ _
      rw [e2] at h3 ⊢
      generalize N * k = A at *
      generalize N * M = A' at *
      generalize n / N = A'' at *
      omega
    have h1 : (1 - p) ^ BS p F n ≤ (1 - p) ^ (n / (2 * N - 1 + 1)) :=
      pow_le_pow_of_le_one hq.le hq1 hBn
    have h2 : (n : ℝ) * (1 - p) ^ BS p F n ≤ ε / N :=
      (mul_le_mul_of_nonneg_left h1 hnR.le).trans hnq
    calc (N : ℝ) * (n * (1 - p) ^ BS p F n) ≤ N * (ε / N) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ε := by field_simp
  have hI0 := pr_nonneg hp hp1' (Indep D n S)
  have hsum : pr p (Bad D n k S m M (BS p F n)) ≤ δ := by
    have : δ = 6 * ε := by rw [hε]; ring
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_left hsum hI0)

/-- Eventually the seeds fit into their parts: `kS ≤ |W_y|`. -/
lemma s041_ev_kS_le (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ y : F, kS p F n ≤ (W n y).card := by
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hγ0 : 0 < gS F := by unfold gS; have := (Fintype.card_pos (α := F)); positivity
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [hLt.eventually_ge_atTop 1,
    eventually_coverL_le hp0 hp1 (gS F / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (2 * Fintype.card F) 0 1 one_pos,
    eventually_ge_atTop (Fintype.card F)] with n hL1 hγL hNL hnN y
  have hn0 : 0 < n := lt_of_lt_of_le Fintype.card_pos hnN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hqL := qpow_coverL hp0 hp1 hn0
  have hbr : gS F * coverL p n < n * (1 - p) ^ kS p F n ∧
      (n : ℝ) * (1 - p) ^ kS p F n ≤ gS F * coverL p n / (1 - p) :=
    rhoN_spec hp0 hp1 (by positivity) (by
      have e : gS F * coverL p n / (1 - p) = gS F / (1 - p) * coverL p n := by ring
      rw [e]; linarith)
  have hγ1 : 1 ≤ gS F := by
    unfold gS; have : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
    linarith
  have hkL : (kS p F n : ℝ) ≤ coverL p n := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 - p) ^ (kS p F n : ℝ) ≤ (1 - p) ^ coverL p n :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1 hlt.le
    rw [Real.rpow_natCast, hqL] at h1
    have h2 : (n : ℝ) * (1 - p) ^ kS p F n ≤ 1 := by
      calc (n : ℝ) * (1 - p) ^ kS p F n ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hnR.le
        _ = 1 := by field_simp
    have h3 : (1 : ℝ) ≤ gS F * coverL p n := by nlinarith
    linarith [hbr.1]
  have hW := sigma_le_card_W (n := n) y (by rw [kF_succ]; exact hnN)
  have hNk' : ((kF F : ℕ) : ℝ) + 1 = Fintype.card F := by exact_mod_cast (kF_succ (F := F))
  rw [hNk'] at hW
  have h4 : coverL p n ≤ (n : ℝ) / (2 * Fintype.card F) := by
    rw [le_div_iff₀ (by have := (Fintype.card_pos (α := F)); positivity)]; linarith
  have : (kS p F n : ℝ) ≤ (W n y).card := by linarith
  exact_mod_cast this

/-- **S42 (Theorem 7.8) when every point has a loop** (no seed point without a loop, `b = 0`):
`ℱ` is present, for every `0 < p < 1`. The seeds are fixed `k`-subsets of their parts. -/
theorem forest_present_looped (hp0 : 0 < p) (hp1 : p < 1) (D : ForestData RF)
    (hloop : ∀ y, RF y y) : Present p RF := by
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  -- the seeds
  let Sd : (n : ℕ) → F → Finset (Fin n) := fun n y =>
    if D.IsSeed y then pick (fun Q => Q ⊆ W n y ∧ Q.card = kS p F n) else ∅
  have hev : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ δ := by
    intro δ hδ
    filter_upwards [lemma43_eventually hp0 hp1 D hδ, s041_ev_kS_le (F := F) hp0 hp1] with n hn hW
    have hspec : ∀ y, D.IsSeed y → Sd n y ⊆ W n y ∧ (Sd n y).card = kS p F n := by
      intro y hy
      simp only [Sd, s041_if_pos hy]
      exact pick_spec (Finset.exists_subset_card_eq (hW y))
    have hk : ∀ y, D.IsSeed y → (Sd n y).card = kS p F n := fun y hy => (hspec y hy).2
    have hS : SeedsDisj D (Sd n) := fun y y' hy hy' hne =>
      Finset.disjoint_of_subset_left (hspec y hy).1 (Finset.disjoint_of_subset_right
        (hspec y' hy').1 (Finset.disjoint_left.2 fun v h1 h2 => hne (W_disj h1 h2)))
    have h := hn (Sd n) hk hS
    have hI : ∀ x, Indep D n (Sd n) x := fun x y _ hl => absurd (hloop y) hl
    have e1 : pr p (Indep D n (Sd n)) = 1 := by
      rw [← pr_true (p := p) (ι := Fin n × Fin n)]; exact pr_congr fun x => iff_true_intro (hI x)
    rw [e1, one_mul] at h
    rw [prob_eq_pr]
    exact le_of_eq_of_le (pr_congr fun x => (and_iff_right (hI x)).symm) h
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [hev ((1 - a) / 2) (by linarith)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

end Modal.S041
