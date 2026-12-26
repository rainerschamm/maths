import Maths.Statements.S196Pool

/-!
# S196, stage 2: the choice of `d` and an explicit bound for the ratio of a pool (monograph
Theorem 10.25, `thm:axiom-share-upper`, `lem:196-pools`, Step 0 and the two ends of Step 1)

Notation of `S196Pool.lean`: `q = 2^{-t}`, `β = q(1-q)`, `α = 1 - β`, `μ(d) = C(d,t) α^{N-t}`,
`R(N,d,t) = s196R N d t`; put `W = β (N - t)` (the book's `ω''`) and `c = N q²/α²`.

* `s196_mu_mono`, `s196_mu_succ_le`: `μ` is monotone in `d`, and `μ(d+1) ≤ 2 μ(d)` for `d ≥ 2t-1`
  (the book: `μ(d)/μ(d-1) = d/(d-t) ≤ 2` for `d ≥ 2t`).
* `s196_choose_d` (**Step 0, the choice of `d`**): if `2t ≤ d₀` and `μ(d₀) < L ≤ μ(d₁)`, there is
  `d` with `d₀ < d ≤ d₁` and `L ≤ μ(d) < 2L`.
* `s196_log_ratio` (the book's `(eq:172-d)`): if `C(d,t) ≥ e^{W}` and `1 ≤ t ≤ d`, then
  `log(t/d) ≤ 1 - W/t`.
* `s196_R_explicit` (**Lemma S, explicit**): for `2 ≤ t`, `2t ≤ N`, `2t ≤ d`, `1 ≤ L ≤ μ(d)`,
  `R(N,d,t) ≤ 1/L + α^{-2t} (e^{c} + (t-1)(2et e^{-W/t} e^{2c} +
  (2et)^{t-1} e^{-W(t-1)/t + c 2^{t-1}}))`.
  This is the book's `1/E[X] + ρ' e^{ω'2^{-t}} + ρ' ∑_{1 ≤ i < t} e^{f(i)}` with
  `max f = max(f(1), f(t-1))`, `e^{f(1)} ≤ 2et e^{-ω''/t} e^{2c}`, `e^{f(t-1)} ≤ (2et)^{t-1}
  e^{-ω''(t-1)/t + ω/(2α²)}` (`c 2^{t-1} = N q/(2α²)`, the book's `ω'/2`).

The asymptotic use of these (with `L = log₂ N`, `d₀ = 4t`, `d₁ = t ⌈N^{1.5ε}⌉`) is in
`S196PoolAsym.lean`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real

/-! ## The choice of `d` -/

lemma s196_mu_mono {N t d d' : ℕ} (h : d ≤ d') : s196μ N d t ≤ s196μ N d' t := by
  unfold s196μ
  have hα := s172α_bounds t
  have : (d.choose t : ℝ) ≤ d'.choose t := by exact_mod_cast Nat.choose_le_choose t h
  have : (0 : ℝ) ≤ s172α t ^ (N - t) := pow_nonneg (by linarith) _
  nlinarith

lemma s196_mu_succ_le {N t d : ℕ} (hd : 2 * t ≤ d + 1) :
    s196μ N (d + 1) t ≤ 2 * s196μ N d t := by
  unfold s196μ
  have hα := s172α_bounds t
  have hA : (0 : ℝ) ≤ s172α t ^ (N - t) := pow_nonneg (by linarith) _
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.choose_zero_right, Nat.cast_one]; nlinarith
  -- `C(d+1,t) (d+1-t) = (d+1) C(d,t)`
  have hid : ((d + 1).choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ) = (d + 1 : ℕ) * (d.choose t : ℝ) := by
    have h2 := Nat.choose_mul_succ_eq d t
    have : (d + 1).choose t * (d + 1 - t) = (d + 1) * d.choose t := by rw [← h2, mul_comm]
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((d + 1 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d + 1 - t)
  have h2 : ((d + 1 : ℕ) : ℝ) ≤ 2 * ((d + 1 - t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d + 1 ≤ 2 * (d + 1 - t))
  have hC : ((d + 1).choose t : ℝ) ≤ 2 * (d.choose t : ℝ) := by
    have h0 : (0 : ℝ) ≤ d.choose t := by positivity
    have : ((d + 1).choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ) ≤
        2 * (d.choose t : ℝ) * ((d + 1 - t : ℕ) : ℝ) := by
      rw [hid]; nlinarith
    exact le_of_mul_le_mul_right this hpos
  nlinarith

/-- **Step 0, the choice of `d`.** -/
theorem s196_choose_d {N t d₀ d₁ : ℕ} {L : ℝ} (h0 : 2 * t ≤ d₀)
    (hlo : s196μ N d₀ t < L) (hhi : L ≤ s196μ N d₁ t) :
    ∃ d, d₀ < d ∧ d ≤ d₁ ∧ L ≤ s196μ N d t ∧ s196μ N d t < 2 * L := by
  classical
  have hex : ∃ n, L ≤ s196μ N n t := ⟨d₁, hhi⟩
  set d := Nat.find hex
  have hd : L ≤ s196μ N d t := Nat.find_spec hex
  have hdd₁ : d ≤ d₁ := Nat.find_min' hex hhi
  have hd₀ : d₀ < d := by
    by_contra h
    push Not at h
    exact absurd (hd.trans (s196_mu_mono h)) (not_le.2 hlo)
  have hprev : s196μ N (d - 1) t < L := not_le.1 (Nat.find_min hex (by omega))
  refine ⟨d, hd₀, hdd₁, hd, ?_⟩
  have := s196_mu_succ_le (N := N) (t := t) (d := d - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at this
  linarith

/-! ## The size of `d` from `μ(d)` -/

/-- `C(d,t) ≤ (e d/t)^t`, in logarithms: if `C(d,t) ≥ e^W` then `log(t/d) ≤ 1 - W/t`. -/
theorem s196_log_ratio {d t : ℕ} {W : ℝ} (ht : 1 ≤ t) (htd : t ≤ d)
    (h : exp W ≤ (d.choose t : ℝ)) : log ((t : ℝ) / d) ≤ 1 - W / t := by
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have h1 : (d.choose t : ℝ) ≤ (d : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t d
  have h2 : (t : ℝ) ^ t / t.factorial ≤ exp t := Real.pow_div_factorial_le_exp _ htp.le t
  -- `C(d,t) ≤ (d/t)^t e^t`
  have h3 : (d.choose t : ℝ) ≤ ((d : ℝ) / t) ^ t * exp t := by
    calc (d.choose t : ℝ) ≤ (d : ℝ) ^ t / t.factorial := h1
      _ = ((d : ℝ) / t) ^ t * ((t : ℝ) ^ t / t.factorial) := by
          rw [div_pow]; field_simp
      _ ≤ ((d : ℝ) / t) ^ t * exp t := by gcongr
  have h4 : W ≤ t * log ((d : ℝ) / t) + t := by
    have hpos : (0 : ℝ) < ((d : ℝ) / t) ^ t * exp t := by positivity
    have := (exp_le_exp.1 ((h.trans h3).trans (le_of_eq (exp_log hpos).symm)))
    rwa [log_mul (by positivity) (exp_pos _).ne', log_exp, log_pow] at this
  have h5 : log ((t : ℝ) / d) = - log ((d : ℝ) / t) := by
    rw [← log_inv, inv_div]
  have h6 : W / t ≤ log ((d : ℝ) / t) + 1 := by rw [div_le_iff₀ htp]; nlinarith
  rw [h5]
  linarith

/-! ## The explicit bound -/

/-- **Lemma S, explicit.** -/
theorem s196_R_explicit {N d t : ℕ} {L : ℝ} (ht2 : 2 ≤ t) (h2t : 2 * t ≤ N) (hd : 2 * t ≤ d)
    (hL : 1 ≤ L) (hμ : L ≤ s196μ N d t) :
    s196R N d t ≤ 1 / L + 1 / s172α t ^ (2 * t) *
      (exp (N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2) +
        (t - 1 : ℕ) * (2 * exp 1 * t *
            exp (-(((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) * (N - t : ℕ) / t)) *
            exp (2 * (N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2)) +
          (2 * exp 1 * t) ^ (t - 1) *
            exp (-(((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) * (N - t : ℕ) * (t - 1 : ℕ) / t) +
              N * (1 / 2 : ℝ) ^ (2 * t) / s172α t ^ 2 * 2 ^ (t - 1)))) := by
  have htd : t < d := by omega
  refine (s196_ratio_le' ht2 h2t htd).trans ?_
  have hα := s172α_bounds t
  set α := s172α t with hαdef
  have hαp : 0 < α := by linarith
  set c := N * (1 / 2 : ℝ) ^ (2 * t) / α ^ 2
  set β := (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)
  set W := β * (N - t : ℕ)
  have htp : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hμpos : 0 < s196μ N d t := by linarith
  -- `1/μ ≤ 1/L`
  have hA : 1 / s196μ N d t ≤ 1 / L := one_div_le_one_div_of_le (by linarith) hμ
  -- `C(d,t) ≥ e^W`
  have hαe : α ≤ exp (-β) := by
    have : α = 1 - β := rfl
    rw [this]; linarith [Real.add_one_le_exp (-β)]
  have hαW : α ^ (N - t) ≤ exp (-W) := by
    calc α ^ (N - t) ≤ exp (-β) ^ (N - t) := pow_le_pow_left₀ hαp.le hαe _
      _ = exp (-W) := by rw [← exp_natCast_mul]; congr 1; simp only [W]; ring
  have hCW : exp W ≤ (d.choose t : ℝ) := by
    have h1 : 1 ≤ (d.choose t : ℝ) * α ^ (N - t) := hL.trans hμ
    have h2 : (d.choose t : ℝ) * α ^ (N - t) ≤ (d.choose t : ℝ) * exp (-W) :=
      mul_le_mul_of_nonneg_left hαW (by positivity)
    have h3 : exp W * exp (-W) = 1 := by rw [← exp_add]; simp
    have h4 : 0 < exp (-W) := exp_pos _
    nlinarith
  have hlog := s196_log_ratio (by omega) htd.le hCW
  -- `t/d ≤ e^{1 - W/t}`
  have htd' : (t : ℝ) / d ≤ exp (1 - W / t) := by
    calc (t : ℝ) / d = exp (log ((t : ℝ) / d)) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.2 hlog
  -- `ρ ≤ 2t (t/d)`
  set ρ := (t : ℝ) ^ 2 / (d - t : ℕ)
  have hdt : (d : ℝ) ≤ 2 * ((d - t : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * (d - t))
  have hdtp : (0 : ℝ) < (d - t : ℕ) := by exact_mod_cast (by omega : 0 < d - t)
  have hρ : ρ ≤ 2 * t * ((t : ℝ) / d) := by
    simp only [ρ]
    rw [div_le_iff₀ hdtp]
    have : 2 * t * ((t : ℝ) / d) * ((d - t : ℕ) : ℝ) = t ^ 2 * (2 * ((d - t : ℕ) : ℝ) / d) := by
      field_simp
    rw [this]
    have : (1 : ℝ) ≤ 2 * ((d - t : ℕ) : ℝ) / d := by rw [le_div_iff₀ hdp]; linarith
    nlinarith [sq_nonneg (t : ℝ)]
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 2 * exp 1 * t * exp (-(W / t)) := by
    calc ρ ≤ 2 * t * ((t : ℝ) / d) := hρ
      _ ≤ 2 * t * exp (1 - W / t) := by gcongr
      _ = _ := by rw [sub_eq_add_neg, exp_add]; ring
  have hρt : ρ ^ (t - 1) ≤ (2 * exp 1 * t) ^ (t - 1) * exp (-(W * (t - 1 : ℕ) / t)) := by
    calc ρ ^ (t - 1) ≤ (2 * exp 1 * t * exp (-(W / t))) ^ (t - 1) :=
          pow_le_pow_left₀ hρ0 hρ1 _
      _ = _ := by
          rw [mul_pow, ← exp_natCast_mul]
          congr 2
          ring
  have hW1 : -(W / t) = -(β * (N - t : ℕ) / t) := by simp only [W]
  rw [hW1] at hρ1
  refine add_le_add hA (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine add_le_add (mul_le_mul_of_nonneg_right hρ1 (exp_pos _).le) ?_
  rw [exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  convert hρt using 3

end Modal
