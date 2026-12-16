import Maths.Statements.S071

/-!
# S209(c): the first-moment sum of the critical type `T₂` (analysis)

The summand of S209(b) is

  `e_s(n) = C(n,s) (n-s) 2^{-s²-2s} (1 - 2^{-s-1}(1 - 2^{-s}))^{n-s-1}`   (`s209e`).

It differs from the term `T₁(n,s)` of Theorem 71 (`s071T1`, the sum behind the oscillating
four-point frames) only in the base of the last power, `1 - 2^{-s-1} + 2^{-2s-1}` instead of
`1 - 2^{-s-1}`. So:

* `s209_large`: if `n ≤ 4^s`, then `e_s(n) ≤ e · T₁(n,s)` (the ratio of the bases is at most
  `1 + 4^{-s}`, and `(1 + 4^{-s})^n ≤ e`);
* `s209_small`: if `1 ≤ s` and `4^s ≤ n`, then `e_s(n) ≤ K/n`, `K = e^{1/4} · 120 · 8⁵` (a Poisson
  bound with mean `n 2^{-s}/4`, which is at least `√n/4`);
* `s209_sum_le`: `∑_{s=1}^n e_s(n) ≤ K log₂ n / n + e ∑_{s=1}^n T₁(n,s)`;
* `s209_sum_tendsto`: the sum tends to `0` along the sizes outside the exceptional set
  `s071Exc` of Corollary 72 (which has density `0`, `s071_Exc_density`), by `s071_part1_le`.

`s071Exc` is the set of sizes `n` with `(n/(k 2^{k+1}) - 1)² < 27 ln k / k` for some `k ≥ 1`,
that is, `θ_k = n 2^{-k}/k` within `2√(27 ln k/k) ≈ 10.4 √(ln k/k)` of `2`. The book's set `W`
uses `8 √(ln k/k)`; both have density `0`, and only that is used for `ML^d`.
-/

namespace Modal.Random

open Finset Real Filter Topology

/-- The summand `e_s(n)` of S209(b). -/
noncomputable def s209e (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s) *
    (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - (1 / 2 : ℝ) ^ s)) ^ (n - s - 1)

lemma s209e_nonneg (n s : ℕ) : 0 ≤ s209e n s := by
  unfold s209e
  have h1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1) * (1 - (1 / 2 : ℝ) ^ s) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : (1 / 2 : ℝ) ^ (s + 1) * (1 - (1 / 2 : ℝ) ^ s) ≤ 1 := by
    have : (1 - (1 / 2 : ℝ) ^ s) ≤ 1 := by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) s]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (s + 1)]
  have : 0 ≤ 1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - (1 / 2 : ℝ) ^ s) := by linarith
  positivity

/-- `(1 + x)^N ≤ e^{N x}` for `x ≥ 0`. -/
lemma s209_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ exp (N * x) := by
  calc (1 + x) ^ N ≤ exp x ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) N
    _ = exp (N * x) := by rw [← exp_natCast_mul]

/-- **Large `s`**: if `n ≤ 4^s`, then `e_s(n) ≤ e · T₁(n,s)`. -/
lemma s209_large (n s : ℕ) (h : (n : ℝ) ≤ 4 ^ s) : s209e n s ≤ exp 1 * s071T1 n s := by
  set a : ℝ := (1 / 2 : ℝ) ^ s with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set q : ℝ := 1 - a / 2 with hqdef
  have hq : 1 / 2 ≤ q := by rw [hqdef]; linarith
  have hbase : 1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a) = q + a ^ 2 / 2 := by
    rw [hqdef, hadef, pow_succ]; ring
  have hbase' : q + a ^ 2 / 2 ≤ q * (1 + a ^ 2) := by nlinarith [sq_nonneg a]
  have ha2 : a ^ 2 * n ≤ 1 := by
    have h4 : (4 : ℝ) ^ s * a ^ 2 = 1 := by
      rw [hadef, ← pow_mul, mul_comm s 2, pow_mul]; norm_num
      rw [← mul_pow]; norm_num
    nlinarith [sq_nonneg a]
  have hN : ((n - s - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - s - 1 ≤ n)
  have hpow : (q + a ^ 2 / 2) ^ (n - s - 1) ≤ exp 1 * q ^ (n - s - 1) := by
    calc (q + a ^ 2 / 2) ^ (n - s - 1) ≤ (q * (1 + a ^ 2)) ^ (n - s - 1) :=
          pow_le_pow_left₀ (by positivity) hbase' _
      _ = q ^ (n - s - 1) * (1 + a ^ 2) ^ (n - s - 1) := by rw [mul_pow]
      _ ≤ q ^ (n - s - 1) * exp 1 := by
          gcongr
          refine (s209_one_add_pow_le (by positivity) _).trans (exp_le_exp.2 ?_)
          nlinarith [sq_nonneg a]
      _ = exp 1 * q ^ (n - s - 1) := by ring
  unfold s209e s071T1
  rw [← hadef, hbase]
  have hq' : (1 - (1 / 2 : ℝ) ^ s / 2) = q := by rw [hqdef, hadef]
  rw [hq']
  have hsplit : (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s) = (1 / 2 : ℝ) ^ (s ^ 2) * a * a := by
    rw [hadef, pow_add, two_mul, pow_add]; ring
  rw [hsplit]
  have hc : 0 ≤ (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (s ^ 2) * a * a) := by
    positivity
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (s ^ 2) * a * a) *
        (q + a ^ 2 / 2) ^ (n - s - 1)
      ≤ (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (s ^ 2) * a * a) *
        (exp 1 * q ^ (n - s - 1)) := mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by ring

/-- The constant of the small `s`. -/
noncomputable def s209K : ℝ := exp (1 / 4) * 120 * 8 ^ 5

lemma s209K_pos : 0 < s209K := by unfold s209K; positivity

/-- **Small `s`**: if `1 ≤ s` and `4^s ≤ n`, then `e_s(n) ≤ K/n`. -/
lemma s209_small (n s : ℕ) (hs : 1 ≤ s) (h : (4 : ℝ) ^ s ≤ n) : s209e n s ≤ s209K / n := by
  set a : ℝ := (1 / 2 : ℝ) ^ s with hadef
  have ha0 : 0 < a := by positivity
  have ha12 : a ≤ 1 / 2 := by
    rw [hadef]
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have h4a : (4 : ℝ) ^ s * a ^ 2 = 1 := by
    rw [hadef, ← pow_mul, mul_comm s 2, pow_mul, ← mul_pow]; norm_num
  have hn4 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
  have hnpos : (0 : ℝ) < n := by linarith
  clear_value a
  set U : ℝ := (n : ℝ) * a with hUdef
  have hU0 : 0 < U := by positivity
  clear_value U
  -- the base
  have hbase : 1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a) ≤ 1 - a / 4 := by
    rw [pow_succ, ← hadef]; nlinarith
  have hb0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a) := by
    rw [pow_succ, ← hadef]; nlinarith
  -- `(s+1) a ≤ 1`
  have hs1 : ((s : ℝ) + 1) * a ≤ 1 := by
    have h2 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    have h2' : ((s : ℝ) + 1) ≤ 2 ^ s := by exact_mod_cast h2
    rw [hadef, one_div, inv_pow, mul_inv_le_iff₀ (by positivity)]; linarith
  have hNge : (n : ℝ) - s - 1 ≤ ((n - s - 1 : ℕ) : ℝ) := by
    rcases le_or_gt (s + 1) n with h' | h'
    · rw [show n - s - 1 = n - (s + 1) by omega, Nat.cast_sub h']; push_cast; linarith
    · have : (n : ℝ) < s + 1 := by exact_mod_cast h'
      have : (0 : ℝ) ≤ ((n - s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hexp : (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a)) ^ (n - s - 1) ≤
      exp (1 / 4) * exp (-(U / 4)) := by
    calc (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a)) ^ (n - s - 1) ≤ (1 - a / 4) ^ (n - s - 1) :=
          pow_le_pow_left₀ hb0 hbase _
      _ ≤ exp (-(((n - s - 1 : ℕ) : ℝ) * (a / 4))) := s071_one_sub_pow_le (by linarith) _
      _ ≤ exp (1 / 4) * exp (-(U / 4)) := by
          rw [← exp_add]; refine exp_le_exp.2 ?_
          rw [hUdef]; nlinarith
  have hch : (n.choose s : ℝ) * (1 / 2 : ℝ) ^ (s ^ 2) ≤ U ^ s / s.factorial := by
    have := s071_choose_le n s; rwa [← hadef, ← hUdef] at this
  have hns : ((n - s : ℕ) : ℝ) * a * a ≤ U * a := by
    have : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
    rw [hUdef]; nlinarith
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  -- Poisson bounds
  have hp1 : U ^ s * exp (-(1 / 8 * U)) ≤ s.factorial * 8 ^ s := by
    have := s071_pow_exp hU0.le (by norm_num : (0 : ℝ) < 1 / 8) s
    calc _ ≤ (s.factorial : ℝ) / (1 / 8) ^ s := this
      _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul]
  have hp2 : U ^ 5 * exp (-(1 / 8 * U)) ≤ 120 * 8 ^ 5 := by
    have := s071_pow_exp hU0.le (by norm_num : (0 : ℝ) < 1 / 8) 5
    calc _ ≤ ((5 : ℕ).factorial : ℝ) / (1 / 8) ^ 5 := this
      _ = _ := by norm_num [Nat.factorial]
  have hsplitexp : exp (-(U / 4)) = exp (-(1 / 8 * U)) * exp (-(1 / 8 * U)) := by
    rw [← exp_add]; ring_nf
  have hsplit : (1 / 2 : ℝ) ^ (s ^ 2 + 2 * s) = (1 / 2 : ℝ) ^ (s ^ 2) * a * a := by
    rw [hadef, pow_add, two_mul, pow_add]; ring
  -- assemble: `e_s ≤ e^{1/4} a (U^s e^{-U/8}/s!) (U e^{-U/8})`
  have hstep : s209e n s ≤ exp (1 / 4) * a * (U ^ s * exp (-(1 / 8 * U)) / s.factorial) *
      (U * exp (-(1 / 8 * U))) := by
    unfold s209e
    rw [hsplit, ← hadef]
    calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (s ^ 2) * a * a) *
          (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a)) ^ (n - s - 1)
        = ((n.choose s : ℝ) * (1 / 2 : ℝ) ^ (s ^ 2)) * (((n - s : ℕ) : ℝ) * a * a) *
          (1 - (1 / 2 : ℝ) ^ (s + 1) * (1 - a)) ^ (n - s - 1) := by ring
      _ ≤ (U ^ s / s.factorial) * (U * a) * (exp (1 / 4) * exp (-(U / 4))) := by
          gcongr
      _ = _ := by rw [hsplitexp]; ring
  -- `U e^{-U/8} ≤ 120 · 8⁵ / U⁴`
  have hU4 : U * exp (-(1 / 8 * U)) ≤ 120 * 8 ^ 5 / U ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    calc U * exp (-(1 / 8 * U)) * U ^ 4 = U ^ 5 * exp (-(1 / 8 * U)) := by ring
      _ ≤ _ := hp2
  have hA : U ^ s * exp (-(1 / 8 * U)) / s.factorial ≤ 8 ^ s := by
    rw [div_le_iff₀ hf]; linarith
  have hB : 0 ≤ U * exp (-(1 / 8 * U)) := by positivity
  -- `a 8^s = 4^s`, `U⁴ = n⁴ a⁴`, `(4^s)³ ≤ n³`
  have h8 : a * 8 ^ s = 4 ^ s := by
    rw [hadef, ← mul_pow]; norm_num
  calc s209e n s ≤ exp (1 / 4) * a * (U ^ s * exp (-(1 / 8 * U)) / s.factorial) *
        (U * exp (-(1 / 8 * U))) := hstep
    _ ≤ exp (1 / 4) * a * 8 ^ s * (120 * 8 ^ 5 / U ^ 4) := by
        have : 0 ≤ exp (1 / 4) * a := by positivity
        calc _ ≤ exp (1 / 4) * a * 8 ^ s * (U * exp (-(1 / 8 * U))) := by
              have := mul_le_mul_of_nonneg_left hA this
              nlinarith
          _ ≤ _ := by gcongr
    _ = s209K * (4 ^ s / U ^ 4) := by
        unfold s209K; rw [mul_assoc (exp (1 / 4)) a, h8]; ring
    _ ≤ s209K * (1 / n) := by
        refine mul_le_mul_of_nonneg_left ?_ s209K_pos.le
        rw [div_le_div_iff₀ (by positivity) hnpos, hUdef, mul_pow]
        -- `4^s n ≤ n⁴ a⁴`, i.e. `(4^s)³ ≤ n³` after multiplying by `(4^s)²`
        have h43 : ((4 : ℝ) ^ s) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
        have ha4 : a ^ 4 * ((4 : ℝ) ^ s) ^ 2 = 1 := by nlinarith [h4a]
        have hm : (0 : ℝ) < ((4 : ℝ) ^ s) ^ 2 := by positivity
        have key : ((4 : ℝ) ^ s) ^ 3 * n ≤ (n : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_right h43 hnpos.le
          calc _ ≤ (n : ℝ) ^ 3 * n := this
            _ = _ := by ring
        have hfin : (4 : ℝ) ^ s * n ≤ (n : ℝ) ^ 4 * a ^ 4 := by
          refine le_of_mul_le_mul_right ?_ hm
          calc (4 : ℝ) ^ s * n * ((4 : ℝ) ^ s) ^ 2 = ((4 : ℝ) ^ s) ^ 3 * n := by ring
            _ ≤ (n : ℝ) ^ 4 := key
            _ = (n : ℝ) ^ 4 * (a ^ 4 * ((4 : ℝ) ^ s) ^ 2) := by rw [ha4, mul_one]
            _ = _ := by ring
        linarith [hfin]
    _ = s209K / n := by ring

/-- `∑_{s=1}^n e_s(n) ≤ K log₂ n / n + e ∑_{s=1}^n T₁(n,s)`. -/
lemma s209_sum_le (n : ℕ) :
    ∑ s ∈ Icc 1 n, s209e n s ≤ s209K * (Nat.log 2 n) / n +
      exp 1 * ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T1 n k else 0) := by
  classical
  have hIcc : (range (n + 1)).filter (fun k => 1 ≤ k) = Icc 1 n := by
    ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [← sum_filter, hIcc, mul_sum]
  set Sm := (Icc 1 n).filter (fun s => (4 : ℝ) ^ s ≤ n) with hSm
  have hterm : ∀ s ∈ Icc 1 n, s209e n s ≤
      (if (4 : ℝ) ^ s ≤ n then s209K / n else 0) + exp 1 * s071T1 n s := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.1 hs).1
    have hT := s071_T1_nonneg n s
    split_ifs with h
    · have := s209_small n s hs1 h; nlinarith [exp_pos 1]
    · simpa using s209_large n s (le_of_lt (not_le.1 h))
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  gcongr
  -- the small `s` lie in `[1, log₂ n]`
  have hcard : Sm.card ≤ Nat.log 2 n := by
    have hsub : Sm ⊆ Icc 1 (Nat.log 2 n) := by
      intro s hs
      simp only [hSm, mem_filter, mem_Icc] at hs
      refine mem_Icc.2 ⟨hs.1.1, Nat.le_log_of_pow_le (by norm_num) ?_⟩
      have h4 : ((4 ^ s : ℕ) : ℝ) ≤ n := by exact_mod_cast hs.2
      have h4' : 4 ^ s ≤ n := by exact_mod_cast h4
      exact le_trans (Nat.pow_le_pow_left (by norm_num) s) h4'
    simpa using card_le_card hsub
  have hK : 0 ≤ s209K / n := div_nonneg s209K_pos.le (Nat.cast_nonneg _)
  calc (Sm.card : ℝ) * (s209K / n) ≤ (Nat.log 2 n : ℝ) * (s209K / n) := by
        gcongr
    _ = s209K * (Nat.log 2 n) / n := by ring

/-- `log₂ n / n → 0`. -/
lemma s209_log_div_tendsto : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / n) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => log n / n / log 2) atTop (𝓝 0) := by
    simpa using (h.div_const (log 2)).congr fun n => by simp
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    have := log_le_log (by positivity) hpow
    rwa [log_pow] at this
  rw [div_div, div_le_div_iff₀ hn0 (by positivity)]
  nlinarith

/-- **The sum tends to `0` outside the exceptional sizes.** -/
theorem s209_sum_tendsto :
    Tendsto (fun n => ∑ s ∈ Icc 1 n, s209e n s) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ => s209K * ((Nat.log 2 n : ℝ) / n) + exp 1 *
      (512 * exp (1 / 2) / n + 48 * exp (1 / 2) / (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 512 * exp (1 / 2) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => 48 * exp (1 / 2) / (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ))
        atTop (𝓝 0) := s071_ks_tendsto.const_div_atTop _
    simpa using (s209_log_div_tendsto.const_mul s209K).add ((h1.add h2).const_mul (exp 1))
  refine squeeze_zero' (Eventually.of_forall fun n =>
    sum_nonneg fun s _ => s209e_nonneg n s) ?_ (hb.mono_left inf_le_left)
  have hev : ∀ᶠ n in atTop ⊓ 𝓟 s071Excᶜ, 2 ^ 5 ≤ n ∧ n ∈ s071Excᶜ :=
    ((eventually_ge_atTop (2 ^ 5)).filter_mono inf_le_left).and
      (Eventually.filter_mono inf_le_right (mem_principal_self _))
  filter_upwards [hev] with n hn
  have hgood : s071Good n := by
    have := hn.2; simp only [Set.mem_compl_iff, s071Exc, Set.mem_ofPred_eq, not_not] at this
    exact this
  have hℓ : 5 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn.1
  have h1 := s209_sum_le n
  have h2 := s071_part1_le n hgood hℓ
  have he : 0 < exp 1 := exp_pos 1
  calc ∑ s ∈ Icc 1 n, s209e n s ≤ _ := h1
    _ ≤ s209K * (Nat.log 2 n) / n + exp 1 * (512 * exp (1 / 2) / n +
        48 * exp (1 / 2) / (((Nat.log 2 n - 3) / 2 : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

end Modal.Random
