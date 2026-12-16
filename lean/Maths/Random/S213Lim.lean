import Maths.Random.S213Lam

/-!
# S213: the limit along the critical sizes

`s213_fixed2`: at one size, with `m = s + 2 log₂ s + 2` and `M = 4s + 2`,

  `P(no point has the type T₂) ≤ ratio/(1 - ε)² - 1`,

`ε` the bound of `pr_bad_le`. At `n = n*_s` and `s` large: `ratio ≤ R(s)` (`ratio_at`) and
`ε ≤ E(s)` (`eps_at`) with explicit `R(s) → 1` and `E(s) → 0`:

* `R(s) = e^{8s2^{-s}}/(1 - (s+1)2^{-s}) + 4e^{16} (1/s)/(1-1/s) + 16 e^{16}/(s 2^s)
  + 4 exp(3 - ln s/4)`; the last term is `4/Λ` with `Λ ≥ exp(ln s/4 - 3)` (`lam_lower`): the
  book's `(1+o(1))/E[Y]`;
* `E(s) = 24/ln s + 4/s + 4s 4^{-s} + (s+1)(2/3)^s`; the first term is Chebyshev for `|U'|`,
  whose mean exceeds `m` by `δs/2 - O(log s) ≥ δs/4` with `(δs/4)² = s ln s/8` — the book's
  window, with the rate `O(1/log s)` of Chebyshev instead of the book's `s^{-1/4}` of Chernoff.

`s213_tendsto`: the probability that no point of `𝒢_{n*_s}` has the type `T₂` tends to `0`.
-/

namespace Modal.S213

open Modal.Random Modal.S236 Modal.S209 Finset Real Filter Topology
open Modal.S207 (St Rx Gev Val beta beta_pos beta_ge34 beta_le_one Qq bq LL LL_ge LL_le)

variable {n : ℕ}

/-- Realising `T₂` on the frame of a state. -/
def RealisesT2x (x : St n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (Rx x) V w = typeT2

/-- `μ = (n - s - 1) π`. -/
noncomputable def mu (n s : ℕ) : ℝ := ((n - (s + 1) : ℕ) : ℝ) * piS s

/-- `ε` of `pr_bad_le`. -/
noncomputable def epsB (n s m M : ℕ) : ℝ :=
  mu n s / (mu n s - m) ^ 2 + n * (1 / 2) ^ m + n * (1 / 2) ^ ((n - (s + 1)) - M) +
    (s + 1 : ℕ) * (1 / (2 * beta s)) ^ (n - (s + 1))

/-- **The second-moment inequality for `T₂` at one size.** -/
theorem s213_fixed2 {s : ℕ} (hsn : s < n) (m M : ℕ) (hm : (m : ℝ) < mu n s)
    (hM : 2 * mu n s - m ≤ M) (hε : epsB n s m M < 1) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT2x x) ≤ ratio n s / (1 - epsB n s m M) ^ 2 - 1 := by
  refine s213_fixed s hsn (fun D r x => Gev (Sg D r) x) RealisesT2x
    (fun D r x _ hr hE hG => ⟨Val (Sg D r) x, r, lemma1 hr hE hG⟩) hε ?_
  intro D r hD hr
  have hc : (Sg D r)ᶜ.card = n - (s + 1) := by
    rw [card_compl, Fintype.card_fin, card_Sg hr, hD]
  have hS : (Sg D r).card = s + 1 := by rw [card_Sg hr, hD]
  have hm' : (m : ℝ) < (Sg D r)ᶜ.card * piS D.card := by rw [hc, hD]; exact hm
  have hM' : 2 * ((Sg D r)ᶜ.card * piS D.card) - m ≤ M := by rw [hc, hD]; exact hM
  have h := pr_bad_le hr m M hm' hM'
  rw [hc, hS, hD] at h
  rw [mul_comm]
  exact h

/-! ## Elementary limits and bounds -/

lemma half_pow_tendsto (k : ℕ) :
    Tendsto (fun s : ℕ => (s : ℝ) ^ k * (1 / 2) ^ s) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by norm_num)

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- For `s ≥ 576²`: `δ s/2 ≥ 6 ln s + 6`. -/
lemma dlt_big {s : ℕ} (hs : 331776 ≤ s) : 6 * log s + 6 ≤ dlt s * s / 2 := by
  have hs' : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hlog1 : 1 ≤ log (s : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsq : (576 : ℝ) ≤ √s := by
    rw [show (576 : ℝ) = √(576 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hl := log_le_two_sqrt hs0
  have hss : √(s : ℝ) * √s = s := Real.mul_self_sqrt hs0.le
  -- `288 ln s ≤ s`
  have h288 : 288 * log s ≤ s := by nlinarith
  have hsq2 : (dlt s * s / 2) ^ 2 = s * log s / 2 := by
    rw [div_pow, mul_pow, dlt_sq (by omega)]; field_simp
  have h2 : (6 * log s + 6) ^ 2 ≤ (dlt s * s / 2) ^ 2 := by
    rw [hsq2]; nlinarith
  have h0 : 0 ≤ dlt s * s / 2 := by have := dlt_nonneg s; positivity
  exact (pow_le_pow_iff_left₀ (by linarith) h0 (by norm_num)).1 h2

/-! ## The bounds at `n*_s` -/

section atsize

variable {s : ℕ}

lemma nstar_le (s : ℕ) : (nstar s : ℝ) ≤ 3 * s * 2 ^ s + 1 := by
  obtain ⟨-, h⟩ := nstar_bounds s
  have := dlt_le_one s
  have : (2 + dlt s) * s * 2 ^ s ≤ 3 * s * 2 ^ s := by gcongr; linarith
  linarith

lemma nstar_le4 {s : ℕ} (hs : 1 ≤ s) : (nstar s : ℝ) ≤ 4 * s * 2 ^ s := by
  have h := nstar_le s
  have : (1 : ℝ) ≤ s * 2 ^ s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

lemma nstar_ge (s : ℕ) : 2 * (s : ℝ) * 2 ^ s ≤ nstar s := by
  obtain ⟨h, -⟩ := nstar_bounds s
  have := dlt_nonneg s
  have : 2 * (s : ℝ) * 2 ^ s ≤ (2 + dlt s) * s * 2 ^ s := by gcongr; linarith
  linarith

lemma nstar_ge_nat (s : ℕ) : s * 2 ^ (s + 1) ≤ nstar s := by
  have h := nstar_ge s
  have : ((s * 2 ^ (s + 1) : ℕ) : ℝ) ≤ nstar s := by push_cast; rw [pow_succ]; linarith
  exact_mod_cast this

lemma nstar_lt_nat {s : ℕ} (hs : 1 ≤ s) : nstar s < (s + 1) * 2 ^ (s + 2) := by
  have h := nstar_le4 hs
  have : (nstar s : ℝ) < (((s + 1) * 2 ^ (s + 2) : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    have : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  exact_mod_cast this

/-- `s - s(...)`: `n - s ≥ s 2^s`. -/
lemma nstar_sub {s : ℕ} : (s : ℝ) * 2 ^ s ≤ ((nstar s - s : ℕ) : ℝ) := by
  have h := nstar_ge s
  have hsn : s ≤ nstar s := by
    have := nstar_ge_nat s
    have : s ≤ s * 2 ^ (s + 1) := Nat.le_mul_of_pos_right s (by positivity)
    omega
  rw [Nat.cast_sub hsn]
  have : (s : ℝ) ≤ s * 2 ^ s := by
    have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  linarith

/-- `r₀ ≤ e^{8s2^{-s}}/(1 - (s+1)2^{-s})`. -/
lemma r0_at (hs : 3 ≤ s) :
    r0 (nstar s) s ≤ exp (8 * (s * (1 / 2) ^ s)) / (1 - (s + 1) * (1 / 2) ^ s) := by
  have hs1 : 1 ≤ s := by omega
  have hb := beta_pos s
  have hn := nstar_le4 hs1
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have h1 : (1 + 2 * (1 / 4 : ℝ) ^ s) ^ nstar s ≤ exp (8 * (s * (1 / 2) ^ s)) := by
    refine (s209_one_add_pow_le (by positivity) _).trans (exp_le_exp.2 ?_)
    have e : (1 / 4 : ℝ) ^ s = (1 / 2) ^ s * (1 / 2) ^ s := by rw [← mul_pow]; norm_num
    rw [e]
    calc (nstar s : ℝ) * (2 * ((1 / 2) ^ s * (1 / 2) ^ s))
        ≤ 4 * s * 2 ^ s * (2 * ((1 / 2) ^ s * (1 / 2) ^ s)) := by gcongr
      _ = 8 * (s * (1 / 2) ^ s) * (2 ^ s * (1 / 2) ^ s) := by ring
      _ = 8 * (s * (1 / 2) ^ s) := by rw [hp, mul_one]
  -- Bernoulli
  have hq : (s + 1 : ℝ) * (1 / 2) ^ s < 1 := by
    have := s_half_pow (s := s) hs1
    have h2 : (1 / 2 : ℝ) ^ s ≤ 1 / 8 := by
      calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
        _ = 1 / 8 := by norm_num
    nlinarith
  have h2 : (1 / beta s) ^ (2 * (s + 1)) ≤ 1 / (1 - (s + 1) * (1 / 2) ^ s) := by
    have hbern := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ (s + 1)) (by
      have : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (2 * (s + 1))
    have e : 1 + ((2 * (s + 1) : ℕ) : ℝ) * -(1 / 2 : ℝ) ^ (s + 1) =
        1 - (s + 1) * (1 / 2) ^ s := by push_cast; rw [pow_succ]; ring
    rw [e] at hbern
    have hbeq : 1 + -(1 / 2 : ℝ) ^ (s + 1) = beta s := by unfold beta; ring
    rw [hbeq] at hbern
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by linarith) hbern
  unfold r0
  calc (1 + 2 * (1 / 4 : ℝ) ^ s) ^ nstar s * (1 / beta s) ^ (2 * (s + 1))
      ≤ exp (8 * (s * (1 / 2) ^ s)) * (1 / (1 - (s + 1) * (1 / 2) ^ s)) := by
        gcongr
    _ = _ := by ring

/-- `b ≤ 16 s⁴ 2^{-s}`. -/
lemma bq_at (hs : 1 ≤ s) : bq (nstar s) s (LL s) ≤ 16 * ((s : ℝ) ^ 4 * (1 / 2) ^ s) := by
  have hn := nstar_le4 hs
  have hL := LL_le hs
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  unfold bq
  have e : (1 / 4 : ℝ) ^ s = (1 / 2) ^ s * (1 / 2) ^ s := by rw [← mul_pow]; norm_num
  rw [e]
  calc (s : ℝ) * nstar s * ((1 / 2) ^ s * (1 / 2) ^ s) * 2 ^ LL s
      ≤ s * (4 * s * 2 ^ s) * ((1 / 2) ^ s * (1 / 2) ^ s) * (4 * s ^ 2) := by gcongr
    _ = 16 * (s ^ 4 * (1 / 2) ^ s) * (2 ^ s * (1 / 2) ^ s) := by ring
    _ = _ := by rw [hp, mul_one]

/-- `Q (1 + 2^{2s+1}/(n-s)) ≤ 2/Λ`. -/
lemma Qq_at (hs : 1 ≤ s) :
    Qq (nstar s) s * (1 + 2 ^ (2 * s + 1) / (nstar s - s : ℕ)) ≤ 2 / Lam (nstar s) s := by
  set n := nstar s
  have hb := beta_pos s
  have hns := nstar_sub (s := s)
  have hns0 : (0 : ℝ) < ((n - s : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hns
  have hsn : s < n := by
    have : 0 < n - s := by exact_mod_cast hns0
    omega
  have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
  have hlam : 0 < Lam n s := by unfold Lam; positivity
  -- `Q Λ = (n-s) 2^{-(2s+1)}`
  have hQL : Qq n s * Lam n s = ((n - s : ℕ) : ℝ) / 2 ^ (2 * s + 1) := by
    unfold Qq Lam
    have e1 : (2 : ℝ) ^ (s ^ 2) * (1 / 2) ^ ((s + 1) ^ 2) = 1 / 2 ^ (2 * s + 1) := by
      rw [one_div_pow, mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
        ← pow_add]
      congr 1; ring
    have e2 : (1 / beta s) ^ n * beta s ^ n = 1 := by
      rw [← mul_pow, one_div_mul_cancel hb.ne', one_pow]
    field_simp
    rw [show (s + 1) ^ 2 = s ^ 2 + (2 * s + 1) by ring, pow_add] at e1 ⊢
    field_simp at e1 ⊢
    nlinarith [e1, e2]
  -- `n - s ≤ 2^{2s+1}`
  have hle : ((n - s : ℕ) : ℝ) ≤ 2 ^ (2 * s + 1) := by
    have h1 : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
    have h2 := nstar_le4 hs
    have h3 := s_half_pow hs
    have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
    have h4 : (s : ℝ) ≤ 2 ^ s / 2 := by
      have : (s : ℝ) = s * (1 / 2) ^ s * 2 ^ s := by rw [mul_assoc, mul_comm ((1/2 : ℝ) ^ s), hp,
        mul_one]
      rw [this]
      have : (0 : ℝ) < 2 ^ s := by positivity
      nlinarith
    have e : (2 : ℝ) ^ (2 * s + 1) = 2 * 2 ^ s * 2 ^ s := by rw [pow_succ, two_mul, pow_add]; ring
    rw [e]
    have : (0 : ℝ) < 2 ^ s := by positivity
    nlinarith
  have hQ : Qq n s = ((n - s : ℕ) : ℝ) / 2 ^ (2 * s + 1) / Lam n s := by
    rw [← hQL]; field_simp
  rw [hQ]
  have h2p : (0 : ℝ) < 2 ^ (2 * s + 1) := by positivity
  have e : ((n - s : ℕ) : ℝ) / 2 ^ (2 * s + 1) / Lam n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) =
      (((n - s : ℕ) : ℝ) / 2 ^ (2 * s + 1) + 1) / Lam n s := by
    field_simp
  rw [e]
  have h1 : ((n - s : ℕ) : ℝ) / 2 ^ (2 * s + 1) ≤ 1 := (div_le_one h2p).2 hle
  exact div_le_div_of_nonneg_right (by linarith) hlam.le

/-- `R(s)`. -/
noncomputable def Rfun (s : ℕ) : ℝ :=
  exp (8 * (s * (1 / 2) ^ s)) / (1 - (s + 1) * (1 / 2) ^ s) +
    4 * exp 16 * ((1 / s : ℝ) / (1 - 1 / s)) + 16 * exp 16 * (1 / 2) ^ s +
    4 * exp (3 - log s / 4)

/-- **The ratio at `n*_s`.** -/
lemma ratio_at (hs : 8 ≤ s) (hLs : LL s ≤ s) (hbq : 16 * ((s : ℝ) ^ 4 * (1 / 2) ^ s) ≤ 1 / 2) :
    ratio (nstar s) s ≤ Rfun s := by
  have hs1 : 1 ≤ s := by omega
  set n := nstar s
  have hb := bq_at hs1
  have hbq' : bq n s (LL s) ≤ 1 / 2 := hb.trans hbq
  have hbq0 : 0 ≤ bq n s (LL s) := by unfold bq; positivity
  have hr := ratio_le (n := n) (by omega) (nstar_ge_nat s) (nstar_lt_nat hs1) (LL_ge s) hLs
    (by linarith)
  have hr0 := r0_at (s := s) (by omega)
  have hQ := Qq_at hs1
  have hlam := lam_lower (s := s) (by omega)
  have hns := nstar_sub (s := s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hs8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have hlam0 : 0 < Lam n s := lt_of_lt_of_le (exp_pos _) hlam
  -- the third term
  have h3 : 8 * exp 16 * (1 / (1 - 4 / s)) / (n - s : ℕ) ≤ 16 * exp 16 * (1 / 2) ^ s := by
    have h4 : 1 / (1 - 4 / (s : ℝ)) ≤ 2 := by
      have : (4 : ℝ) / s ≤ 1 / 2 := by rw [div_le_iff₀ hs0]; linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpos : (0 : ℝ) < s * 2 ^ s := by positivity
    have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
    calc 8 * exp 16 * (1 / (1 - 4 / s)) / (n - s : ℕ) ≤ 8 * exp 16 * 2 / (s * 2 ^ s) := by
          gcongr
      _ ≤ 16 * exp 16 * (1 / 2) ^ s := by
          rw [div_le_iff₀ hpos]
          have : (1 : ℝ) ≤ s := by linarith
          have he : 0 < exp 16 := exp_pos 16
          calc 8 * exp 16 * 2 = 16 * exp 16 * ((1 / 2) ^ s * 2 ^ s) := by
                rw [mul_comm ((1/2 : ℝ) ^ s), hp]; ring
            _ ≤ 16 * exp 16 * (1 / 2) ^ s * (s * 2 ^ s) := by
                have : (0 : ℝ) ≤ 16 * exp 16 * (1 / 2) ^ s * 2 ^ s := by positivity
                nlinarith
  -- the last term
  have h4 : Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * (1 / (1 - bq n s (LL s))) ≤
      4 * exp (3 - log s / 4) := by
    have hinv : 1 / (1 - bq n s (LL s)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2L : 2 / Lam n s ≤ 2 * exp (3 - log s / 4) := by
      rw [div_le_iff₀ hlam0]
      have : exp (3 - log s / 4) * exp (log s / 4 - 3) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (3 - log (s : ℝ) / 4)]
    have hQ0 : 0 ≤ Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) := by
      unfold Qq; have := beta_pos s; positivity
    calc Qq n s * (1 + 2 ^ (2 * s + 1) / (n - s : ℕ)) * (1 / (1 - bq n s (LL s)))
        ≤ (2 * exp (3 - log s / 4)) * 2 :=
          mul_le_mul (hQ.trans h2L) hinv (div_nonneg zero_le_one (by linarith)) (by positivity)
      _ = _ := by ring
  unfold Rfun
  linarith

/-- `E(s)`. -/
noncomputable def Efun (s : ℕ) : ℝ :=
  24 / log s + 4 / s + 4 * (s * (1 / 4) ^ s) + (s + 1) * (2 / 3) ^ s

/-- **`ε` at `n*_s`**, with `m = s + L`, `M = 4s + 2`. -/
lemma eps_at (hs : 331776 ≤ s) :
    (s + LL s : ℕ) < mu (nstar s) s ∧ 2 * mu (nstar s) s - (s + LL s : ℕ) ≤ (4 * s + 2 : ℕ) ∧
      0 ≤ epsB (nstar s) s (s + LL s) (4 * s + 2) ∧
      epsB (nstar s) s (s + LL s) (4 * s + 2) ≤ Efun s := by
  set n := nstar s
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsr : (331776 : ℝ) ≤ s := by exact_mod_cast hs
  have hb := beta_pos s
  have hb34 := beta_ge34 hs1
  have hb1 := beta_le_one s
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨hlo, hhi⟩ := nstar_bounds s
  have hd0 := dlt_nonneg s
  have hn3 := nstar_le s
  -- `N = n - s - 1`
  have hn8 : 8 * s + 3 ≤ n := by
    have h := nstar_ge_nat s
    have : 16 ≤ 2 ^ (s + 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : s * 16 ≤ s * 2 ^ (s + 1) := Nat.mul_le_mul_left s this
    omega
  have hN : ((n - (s + 1) : ℕ) : ℝ) = n - s - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpi : piS s = (1 / 2) ^ s / 2 / beta s := by unfold piS; rw [pow_succ]; ring
  -- `μ ≤ 2s + 1`
  have hmu_le : mu n s ≤ 2 * s + 1 := by
    unfold mu
    rw [hN, hpi]
    have h1 : (1 / 2 : ℝ) ^ s / 2 / beta s ≤ (1 / 2) ^ s * (2 / 3) := by
      rw [div_le_iff₀ hb]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s]
    have h0 : (0 : ℝ) ≤ n - s - 1 := by
      have : ((8 * s + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn8
      push_cast at this; linarith
    calc ((n : ℝ) - s - 1) * ((1 / 2) ^ s / 2 / beta s)
        ≤ (3 * s * 2 ^ s + 1) * ((1 / 2) ^ s * (2 / 3)) :=
          mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = 2 * s * (2 ^ s * (1 / 2) ^ s) + 2 / 3 * (1 / 2) ^ s := by ring
      _ ≤ 2 * s + 1 := by
          rw [hp]
          have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
  -- `μ ≥ s + δs/2 - 1`
  have hmu_ge : s + dlt s * s / 2 - 1 ≤ mu n s := by
    unfold mu
    rw [hN, hpi]
    have h1 : (1 / 2 : ℝ) ^ s / 2 ≤ (1 / 2) ^ s / 2 / beta s := by
      rw [le_div_iff₀ hb]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s]
    have h0 : (0 : ℝ) ≤ n - s - 1 := by
      have : ((8 * s + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn8
      push_cast at this; linarith
    have hsh := s_half_pow hs1
    calc (s : ℝ) + dlt s * s / 2 - 1
        ≤ ((2 + dlt s) * s * 2 ^ s - s - 1) * ((1 / 2) ^ s / 2) := by
          have e : ((2 + dlt s) * s * 2 ^ s - s - 1) * ((1 / 2) ^ s / 2) =
              (s + dlt s * s / 2) * (2 ^ s * (1 / 2) ^ s) - (s + 1) * (1 / 2) ^ s / 2 := by ring
          rw [e, hp]
          have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
      _ ≤ ((n : ℝ) - s - 1) * ((1 / 2) ^ s / 2) := by gcongr
      _ ≤ ((n : ℝ) - s - 1) * ((1 / 2) ^ s / 2 / beta s) := by gcongr
  -- `m ≤ s + 3 ln s + 2`
  have hm : ((s + LL s : ℕ) : ℝ) ≤ s + 3 * log s + 2 := by
    have h1 := Real.natLog_le_logb s 2
    simp only [Nat.cast_ofNat] at h1
    have h2 : Real.logb 2 s ≤ 3 / 2 * log s := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      have hl : 0 ≤ log (s : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    unfold LL; push_cast
    linarith
  have hbig := dlt_big hs
  have hlog1 : 1 ≤ log (s : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  -- `μ - m ≥ δs/4`
  have hgap : dlt s * s / 4 ≤ mu n s - (s + LL s : ℕ) := by linarith
  have hgap0 : 0 < dlt s * s / 4 := by
    have := dlt_ge (s := s) (by omega)
    have : (0 : ℝ) < dlt s := lt_of_lt_of_le (by positivity) this
    positivity
  have hsq : (dlt s * s / 4) ^ 2 = s * log s / 8 := by
    rw [div_pow, mul_pow, dlt_sq hs1]; field_simp; ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · push_cast
    have : (0 : ℝ) ≤ (s + LL s : ℕ) := Nat.cast_nonneg _
    push_cast at this
    linarith
  · unfold epsB
    have hmu0 : 0 ≤ mu n s := by linarith
    have := (beta_pos s).le
    positivity
  -- the four terms
  unfold epsB Efun
  have t1 : mu n s / (mu n s - (s + LL s : ℕ)) ^ 2 ≤ 24 / log s := by
    have hsq' : s * log s / 8 ≤ (mu n s - (s + LL s : ℕ)) ^ 2 := by
      rw [← hsq]; exact pow_le_pow_left₀ hgap0.le hgap 2
    have hpos : (0 : ℝ) < s * log s / 8 := by positivity
    calc mu n s / (mu n s - (s + LL s : ℕ)) ^ 2 ≤ (2 * s + 1) / (s * log s / 8) := by
          gcongr
      _ ≤ 24 / log s := by
          rw [div_le_div_iff₀ hpos (by linarith)]
          nlinarith
  have t2 : (n : ℝ) * (1 / 2) ^ (s + LL s) ≤ 4 / s := by
    have hL := LL_ge s
    have hL' : ((s : ℝ)) ^ 2 ≤ 2 ^ LL s := by exact_mod_cast hL
    have hn4 := nstar_le4 hs1
    rw [pow_add]
    have e : (1 / 2 : ℝ) ^ LL s = 1 / 2 ^ LL s := by rw [one_div_pow]
    rw [e]
    calc (n : ℝ) * ((1 / 2) ^ s * (1 / 2 ^ LL s))
        ≤ 4 * s * 2 ^ s * ((1 / 2) ^ s * (1 / s ^ 2)) := by
          gcongr
      _ = 4 / s * (2 ^ s * (1 / 2) ^ s) := by field_simp
      _ = 4 / s := by rw [hp, mul_one]
  have t3 : (n : ℝ) * (1 / 2) ^ (n - (s + 1) - (4 * s + 2)) ≤ 4 * (s * (1 / 4) ^ s) := by
    have hn4 := nstar_le4 hs1
    have hex : 3 * s ≤ n - (s + 1) - (4 * s + 2) := by omega
    have h1 : (1 / 2 : ℝ) ^ (n - (s + 1) - (4 * s + 2)) ≤ (1 / 2) ^ (3 * s) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hex
    have e : (1 / 2 : ℝ) ^ (3 * s) = (1 / 2) ^ s * (1 / 4) ^ s := by
      rw [show 3 * s = s + 2 * s by ring, pow_add, pow_mul]; norm_num
    calc (n : ℝ) * (1 / 2) ^ (n - (s + 1) - (4 * s + 2)) ≤ 4 * s * 2 ^ s * (1 / 2) ^ (3 * s) := by
          gcongr
      _ = 4 * (s * (1 / 4) ^ s) * (2 ^ s * (1 / 2) ^ s) := by rw [e]; ring
      _ = _ := by rw [hp, mul_one]
  have t4 : ((s + 1 : ℕ) : ℝ) * (1 / (2 * beta s)) ^ (n - (s + 1)) ≤ (s + 1) * (2 / 3) ^ s := by
    have h1 : 1 / (2 * beta s) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hex : s ≤ n - (s + 1) := by omega
    push_cast
    gcongr
    calc (1 / (2 * beta s)) ^ (n - (s + 1)) ≤ (2 / 3) ^ (n - (s + 1)) := by
          gcongr
      _ ≤ (2 / 3) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num) hex
  linarith

end atsize

/-! ## The limit -/

lemma Rfun_tendsto : Tendsto Rfun atTop (𝓝 1) := by
  have hs : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a1 : Tendsto (fun s : ℕ => (s : ℝ) * (1 / 2) ^ s) atTop (𝓝 0) := by
    have h := half_pow_tendsto 1
    exact h.congr fun s => by ring
  have a0 : Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have a8 : Tendsto (fun s : ℕ => 8 * ((s : ℝ) * (1 / 2) ^ s)) atTop (𝓝 0) := by
    have h := a1.const_mul 8; rwa [mul_zero] at h
  have e1 : Tendsto (fun s : ℕ => exp (8 * ((s : ℝ) * (1 / 2) ^ s))) atTop (𝓝 1) := by
    have h := (continuous_exp.tendsto 0).comp a8
    rwa [exp_zero] at h
  have e2 : Tendsto (fun s : ℕ => 1 - ((s : ℝ) + 1) * (1 / 2) ^ s) atTop (𝓝 1) := by
    have h : Tendsto (fun s : ℕ => ((s : ℝ) + 1) * (1 / 2) ^ s) atTop (𝓝 0) := by
      have h' := a1.add a0
      rw [add_zero] at h'
      exact h'.congr fun s => by ring
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rwa [sub_zero] at h'
  have hinv : Tendsto (fun s : ℕ => (1 / s : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have e3 : Tendsto (fun s : ℕ => (1 / s : ℝ) / (1 - 1 / s)) atTop (𝓝 0) := by
    have h := hinv.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num)
    rwa [sub_zero, zero_div] at h
  have e4 : Tendsto (fun s : ℕ => exp (3 - log s / 4)) atTop (𝓝 0) := by
    have hl : Tendsto (fun s : ℕ => log (s : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hs
    have h4 : Tendsto (fun s : ℕ => log (s : ℝ) / 4) atTop atTop :=
      hl.atTop_div_const (by norm_num)
    have : Tendsto (fun s : ℕ => 3 - log (s : ℝ) / 4) atTop atBot :=
      tendsto_atBot_add_const_left _ 3 (tendsto_neg_atTop_atBot.comp h4)
    exact Real.tendsto_exp_atBot.comp this
  have h := (((e1.div e2 (by norm_num)).add (e3.const_mul (4 * exp 16))).add
    (a0.const_mul (16 * exp 16))).add (e4.const_mul 4)
  rw [div_one, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at h
  exact h

lemma Efun_tendsto : Tendsto Efun atTop (𝓝 0) := by
  have hs : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun s : ℕ => log (s : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hs
  have b1 : Tendsto (fun s : ℕ => 24 / log (s : ℝ)) atTop (𝓝 0) :=
    hl.const_div_atTop 24
  have b2 : Tendsto (fun s : ℕ => 4 / (s : ℝ)) atTop (𝓝 0) := hs.const_div_atTop 4
  have b3 : Tendsto (fun s : ℕ => (s : ℝ) * (1 / 4) ^ s) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)
    exact h.congr fun s => by ring
  have b4 : Tendsto (fun s : ℕ => ((s : ℝ) + 1) * (2 / 3) ^ s) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num)
    have h0 : Tendsto (fun s : ℕ => (2 / 3 : ℝ) ^ s) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := h1.add h0
    rw [add_zero] at h
    exact h.congr fun s => by ring
  have h := ((b1.add b2).add (b3.const_mul 4)).add b4
  rw [mul_zero, add_zero, add_zero, add_zero] at h
  exact h

/-- **Theorem 213** (states): the probability that no point of `𝒢_{n*_s}` has the type `T₂`
under some valuation tends to `0`. -/
theorem s213_tendsto :
    Tendsto (fun s => pr (1 / 2) (fun x : St (nstar s) => ¬ RealisesT2x x)) atTop (𝓝 0) := by
  have hR := Rfun_tendsto
  have hE := Efun_tendsto
  have hlim : Tendsto (fun s => Rfun s / (1 - Efun s) ^ 2 - 1) atTop (𝓝 0) := by
    have := (hR.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hE).pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  -- the eventual conditions
  have ev1 : ∀ᶠ s : ℕ in atTop, 331776 ≤ s := eventually_ge_atTop _
  have ev2 : ∀ᶠ s : ℕ in atTop, Efun s < 1 / 2 := hE.eventually (gt_mem_nhds (by norm_num))
  have ev3 : ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ) ^ 4 * (1 / 2) ^ s) ≤ 1 / 2 :=
    ((half_pow_tendsto 4).const_mul 16).eventually (ge_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [ev1, ev2, ev3] with s hs hEs hbq
  obtain ⟨hm, hM, he0, heE⟩ := eps_at hs
  -- `L ≤ s`
  have hLs : LL s ≤ s := by
    have h := LL_le (k := s) (by omega)
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ s < 2 ^ LL s := pow_lt_pow_right₀ (by norm_num) hc
    have h2 : 16 * ((s : ℝ) ^ 4 * (1 / 2) ^ s) ≤ 1 / 2 := hbq
    have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
    have : (s : ℝ) ^ 4 * (1 / 2) ^ s * 2 ^ s = s ^ 4 := by
      rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ s), hp, mul_one]
    have h3 : 32 * (s : ℝ) ^ 4 ≤ 2 ^ s := by
      have h0 : (0 : ℝ) < 2 ^ s := by positivity
      nlinarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hs0 2]
  have hsn : s < nstar s := by
    have := nstar_ge_nat s
    have : s < s * 2 ^ (s + 1) := by
      have : 2 ≤ 2 ^ (s + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have hfix := s213_fixed2 hsn (s + LL s) (4 * s + 2) hm hM (by linarith)
  have hrat := ratio_at (s := s) (by omega) hLs hbq
  have hrat0 : 0 ≤ ratio (nstar s) s := by
    unfold ratio
    have := P1_pos (nstar s) s
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    have := fpair_nonneg (nstar s) s i
    positivity
  refine hfix.trans ?_
  have h1 : (1 - Efun s) ^ 2 ≤ (1 - epsB (nstar s) s (s + LL s) (4 * s + 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : 0 < (1 - Efun s) ^ 2 := by
    have : 0 < 1 - Efun s := by linarith
    positivity
  have : ratio (nstar s) s / (1 - epsB (nstar s) s (s + LL s) (4 * s + 2)) ^ 2 ≤
      Rfun s / (1 - Efun s) ^ 2 :=
    div_le_div₀ (hrat0.trans hrat) hrat h2 h1
  linarith

end Modal.S213
