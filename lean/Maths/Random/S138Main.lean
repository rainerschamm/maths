import Maths.Random.S138Elow
import Maths.Random.S138Pairs

/-!
# S138, part 8: assembly

Theorem 138 (book: appendix A1), the eventual estimates and the generic second moment
`s123_present_half` with `m = 5` sets, `R = 6` requirements, `c = 79/80`:

* `s138_e0c`: `e₀^{|core|} ≥ 1/2`; `s138_WA`, `s138_WD`: the cost of the close pairs is small.
* `s138_ev_tendsto`: `Pr(¬Ev) → 0` for `Ev = s138Ev (5M)`.
* `s138_present_gen`: presence from the far and the close pairs.
* `s138_presentA_gen` (cases A to C, `Cl = 2`) and `s138_presentD` (case D, `Cl = 6`).
-/

namespace Modal.Random

open Finset Filter Topology

lemma s138_core_sum (s : Fin 5 → ℕ) : ∑ i : Fin 3, s (s138σA i) = s 0 + s 1 + s 2 := by
  rw [Fin.sum_univ_three]; rfl

lemma s138_core_le {n : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n) :
    ∑ i : Fin 3, s (s138σA i) ≤ 3 * s138r n := by
  rw [s138_core_sum]
  rcases hs with rfl | rfl | rfl <;> simp [s138sA, s138sB, s138sC] <;> omega

lemma s138_sM {n M : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n)
    (hrM : s138r n + 1 ≤ M) (hvM : s138v n ≤ M) : ∀ i, s i ≤ M := by
  intro i
  rcases hs with rfl | rfl | rfl <;> fin_cases i <;> simp [s138sA, s138sB, s138sC] <;> omega

lemma s138_s1 {n : ℕ} {s : Fin 5 → ℕ} (hs : s = s138sA n ∨ s = s138sB n ∨ s = s138sC n)
    (hr : 2 ≤ s138r n) (hv : 1 ≤ s138v n) : ∀ i, 1 ≤ s i := by
  intro i
  rcases hs with rfl | rfl | rfl <;> fin_cases i <;> simp [s138sA, s138sB, s138sC] <;> omega

/-- `e₀^{|core|} ≥ 1/2`. -/
lemma s138_e0c (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) : ∀ᶠ n : ℕ in atTop,
    1 / 2 ≤ s062e0 (1 - 1 / 2) (s n) s138rq ^ (∑ i : Fin 3, s n (s138σA i)) := by
  filter_upwards [s138_sizes, s138_eps] with n hz hε
  obtain ⟨hL, hn, hnL, hr2, hr1L, -⟩ := hz
  obtain ⟨e0, e1, e2, e3⟩ := hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have he0 : 1 - 6 * (3 * s059L n / n) ≤ s062e0 (1 - 1 / 2) (s n) s138rq := by
    have := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s n) s138rq
      (s138_eps_vec (hs n) e0 e1 e2 e3)
    push_cast at this; exact this
  have hx : 6 * (3 * s059L n / n) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hn0]; nlinarith
  set c := ∑ i : Fin 3, s n (s138σA i)
  have hcL : (c : ℝ) ≤ 3 * s059L n := by
    have : (c : ℝ) ≤ 3 * s138r n := by exact_mod_cast s138_core_le (hs n)
    linarith
  have h1 := Modal.S045.one_sub_pow_ge hx c
  have h2 : (c : ℝ) * (6 * (3 * s059L n / n)) ≤ 1 / 2 := by
    have h3 : (c : ℝ) * (6 * (3 * s059L n / n)) ≤ 3 * s059L n * (6 * (3 * s059L n / n)) :=
      mul_le_mul_of_nonneg_right hcL (by positivity)
    have e : 3 * s059L n * (6 * (3 * s059L n / n)) = 54 * s059L n ^ 2 / n := by ring
    have : 54 * s059L n ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]
      nlinarith [mul_nonneg (sq_nonneg (s059L n)) (by linarith : (0 : ℝ) ≤ s059L n - 2)]
    linarith
  exact le_trans (by linarith) (h1.trans (pow_le_pow_left₀ (by linarith) he0 c))

/-- The cost of the close pairs, cases A to C. -/
lemma s138_WA : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 5 * s121M n →
    24 * ((s121M n : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (s121M n : ℝ)) +
      (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (s121M n : ℝ)))) ≤ 1 / 4 := by
  filter_upwards [s138_sizes, s062_ev_small 2 (b := 3 / 4) (by norm_num) 528 (c := 1 / 4)
    (by norm_num)] with n hz hsm u hu
  obtain ⟨hL, hn, -, -, -, -, -, -, -, -, -, j1, j2, -⟩ := hz
  set L := s059L n
  set M := s121M n
  have hA : (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) :=
    s059_n_half_le' hn (by linarith)
  have hB : (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) := by
    rw [s059_half_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 4 * L)) := by positivity
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2 : (M : ℝ) ≤ 2 * L := by linarith
  have huR : (u : ℝ) ≤ 10 * L := by
    have : (u : ℝ) ≤ 5 * M := by exact_mod_cast hu
    linarith
  have hin : (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) + u * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤
      11 * L * (2 : ℝ) ^ (-(3 / 4 * L)) := by
    have : (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) ≤ (10 * L) * (2 : ℝ) ^ (-(3 / 4 * L)) :=
      mul_le_mul huR hB (by positivity) (by linarith)
    nlinarith
  have : 528 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) ≤ 1 / 4 := hsm
  have hin0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
      u * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ)) := by positivity
  calc 24 * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (7 / 4 * (M : ℝ)) +
        (u : ℝ) * (1 / 2 : ℝ) ^ (7 / 8 * (M : ℝ))))
      ≤ 24 * ((2 * L) * (11 * L * (2 : ℝ) ^ (-(3 / 4 * L)))) := by gcongr
    _ = 528 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) := by ring
    _ ≤ 1 / 4 := this

/-- The cost of the close pairs, case D. -/
lemma s138_WD : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 5 * s121M n →
    24 * (s121M n : ℝ) ^ (∑ i, s138eD i) * ((s121M n : ℝ) *
      (n * (1 / 2 : ℝ) ^ (2 * ((s138r n : ℝ) - 1) - 3 / 4 * s121M n) +
        (u : ℝ) * (1 / 2 : ℝ) ^ ((s138r n : ℝ) - 2 - 3 / 4 * s121M n))) ≤ 1 / 4 := by
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) ≤ s059L n / 32 := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / 32) (by norm_num)
    filter_upwards [s059_tendsto_L.eventually h, s059_tendsto_L.eventually_ge_atTop 2]
      with n h hL
    have h0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_nonneg h0,
      abs_of_nonneg (by linarith : 0 ≤ s059L n)] at h
    linarith
  filter_upwards [s138_sizes, hlog, s062_ev_small 3 (b := 1 / 8) (by norm_num) 43008
    (c := 1 / 4) (by norm_num)] with n hs hlog hsm u hu
  obtain ⟨hL, hn, -, -, -, hr3, -, -, -, -, -, j1, j2, -⟩ := hs
  set L := s059L n
  set M := s121M n
  set r := s138r n
  have hse : ∑ i, s138eD i = 1 := by decide
  rw [hse, pow_one]
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hA : n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) ≤
      2 ^ (7 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    rw [s059_half_rpow, hnL, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hU : (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M) ≤ 2 ^ (5 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    rw [s059_half_rpow, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 * L)) := by positivity
  have h7 : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
  have h5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
  rw [h7] at hA
  rw [h5] at hU
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2 : (M : ℝ) ≤ 2 * L := by linarith
  have huR : (u : ℝ) ≤ 10 * L := by
    have : (u : ℝ) ≤ 5 * M := by exact_mod_cast hu
    linarith
  have hin : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      u * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M) ≤ 448 * L * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    have : (u : ℝ) * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M) ≤
        (10 * L) * (32 * (2 : ℝ) ^ (-(1 / 8 * L))) :=
      mul_le_mul huR hU (by positivity) (by positivity)
    nlinarith
  have hin0 : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      u * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M) := by positivity
  have : 43008 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 8 * L))) ≤ 1 / 4 := hsm
  calc 24 * (M : ℝ) * ((M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
        u * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)))
      ≤ 24 * (2 * L) * ((2 * L) * (448 * L * (2 : ℝ) ^ (-(1 / 8 * L)))) := by gcongr
    _ = 43008 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 8 * L))) := by ring
    _ ≤ 1 / 4 := this

/-- **`Pr(¬Ev) → 0`.** -/
theorem s138_ev_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s138Ev (5 * s121M n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-s059L n)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp s059_tendsto_L)).const_mul
      (2 : ℝ)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hlim
  filter_upwards [s138_sizes] with n hs
  obtain ⟨hL, hn, hnL, -, -, -, -, -, -, -, -, -, j2, -⟩ := hs
  set L := s059L n
  set b := 5 * s121M n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (b : ℝ) ≤ 5 * L + 5 := by simp only [b]; push_cast; linarith
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hbn : (b : ℝ) + 1 ≤ n / 2 := by nlinarith
  have hbn' : b + 1 ≤ n := by
    have : ((b + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hm : (n : ℝ) / 2 ≤ ((n - b - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hbn']; push_cast; linarith
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have hcount : (n : ℝ) * n * n.choose b ≤ Real.exp (7 * L ^ 2 * Real.log 2) := by
    have h2 : (n.choose b : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast Nat.choose_le_pow n b
    calc (n : ℝ) * n * n.choose b ≤ (n : ℝ) ^ 1 * (n : ℝ) ^ 1 * (n : ℝ) ^ b := by
          rw [pow_one]; gcongr
      _ = (n : ℝ) ^ (1 + 1 + b) := by rw [pow_add, pow_add]
      _ = Real.exp (((1 + 1 + b : ℕ) : ℝ) * (L * Real.log 2)) := s121_pow_eq hn _
      _ ≤ Real.exp (7 * L ^ 2 * Real.log 2) := by
          refine Real.exp_le_exp.2 ?_
          have : ((1 + 1 + b : ℕ) : ℝ) ≤ 7 * L := by push_cast; linarith
          have hl0 : (0 : ℝ) ≤ L * Real.log 2 := by positivity
          nlinarith
  have hp : (3 / 4 : ℝ) ^ (n - b - 1) ≤ Real.exp (-(n / 8 : ℝ)) := by
    refine (le_of_eq (by norm_num : (3 / 4 : ℝ) ^ (n - b - 1) = (1 - 1 / 4) ^ (n - b - 1))).trans
      ((s121_one_sub_pow_le (by norm_num) _).trans (Real.exp_le_exp.2 ?_))
    linarith
  refine (s138_pr_not_ev (n := n) b hn).trans ?_
  calc (n : ℝ) * n * n.choose b * (2 * (3 / 4 : ℝ) ^ (n - b - 1))
      ≤ Real.exp (7 * L ^ 2 * Real.log 2) * (2 * Real.exp (-(n / 8 : ℝ))) := by
        gcongr
    _ = 2 * Real.exp (7 * L ^ 2 * Real.log 2 - n / 8) := by
        rw [Real.exp_sub, Real.exp_neg]; ring
    _ ≤ 2 * Real.exp (-L) := by
        gcongr
        have : 0 ≤ L ^ 2 := by positivity
        nlinarith

/-- **Presence from the far and the close pairs.** -/
theorem s138_present_gen (P : Fin 5 → Fin 5 × Fin 5) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) {c : ℕ} (g h : Fin 5 → Fin 5)
    (hgh : ∀ i, g (h i) = i) (hhg : ∀ i, h (g i) = i)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (h (P e).1) ∧ b = some (h (P e).2))
    (hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      (s120Forb P ω).card = s138α (s138r n) (s138v n))
    (far : (n : ℕ) → (Fin 5 → Finset (Fin n)) → (Fin 5 → Finset (Fin n)) → Prop)
    [∀ n, DecidableRel (far n)] (Cl : ℝ) (hCl : 0 ≤ Cl)
    (hΛ : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n), ∀ ω' ∈ s062Cfg n (s n), far n ω ω' →
      (2 : ℝ) ^ (s120Forb P ω ∩ s120Forb P ω').card ≤
        s123θ (79 / 80) n ^ (s062U ω ∩ s062U ω').card)
    (hclose : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      ∑ ω' ∈ (s062Cfg n (s n)).filter (fun ω' => ¬ far n ω ω'),
        pr (1 / 2) (fun x => s138Good P ω x ∧ s138Good P ω' x) ≤
          pr (1 / 2) (s138Good P ω) * Cl) :
    Modal.Present (1 / 2) (s017codeFrame 5 c) := by
  refine s123_present_half (m := 5) (R := 6) (s017codeFrame 5 c) (fun n => s138D P n (s n))
    (c := 79 / 80) (by norm_num) (by norm_num) (fun n x => s138Ev (5 * s121M n) x)
    (fun n => s138α (s138r n) (s138v n)) s138ι (fun _ => Cl) far (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s138_valid P n _) hα
    (s138_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))) s138_ι_tendsto
    (s138_pi P s hs hα) ?_ ?_ hΛ (Eventually.of_forall fun _ => hCl) hclose ?_ ?_ ?_
    s138_ev_tendsto
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, hr1L, -, -, -, -, -, hv2, -⟩ := hz
    change ((∑ a, s n a : ℕ) : ℝ) ≤ 5 * s059L n
    rw [s138_sum (hs n) (by omega)]
    push_cast
    linarith
  · filter_upwards [s138_eps, s138_sizes] with n hε hz r'
    obtain ⟨e0, e1, e2, e3⟩ := hε
    obtain ⟨hL, hn, -⟩ := hz
    refine (s138_eps_vec (hs n) e0 e1 e2 e3 r').trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s138_Elow P s hs] with n h
    exact (Real.exp_pos _).trans_le h
  · exact tendsto_const_nhds.div_atTop (s138_tendsto P s hs)
  · filter_upwards [s138_sizes] with n hz x ω hω hG hE
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, hv1, -, -, j1, j2, -, -, -, hsum⟩ := hz
    have hω' : ω ∈ s062Cfg n (s n) := hω
    have hU : (s062U ω).card ≤ 5 * s121M n := by
      rw [s062_card_U hω', s138_sum (hs n) (by omega)]; exact hsum
    have hbn : 5 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((5 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    exact s138_map g h hgh hhg hF hω' (s138_s1 (hs n) hr2 hv1) hU hbn hG hE

/-- `|U| + |core| ≤ n`. -/
lemma s138_nu (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) : ∀ᶠ n : ℕ in atTop,
    ∑ a, s n a + ∑ i : Fin 3, s n (s138σA i) ≤ n ∧ ∑ a, s n a ≤ 5 * s121M n := by
  filter_upwards [s138_sizes] with n hz
  obtain ⟨hL, hn, hnL, hr2, -, -, -, -, -, -, -, j1, j2, hrM, -, -, hsum⟩ := hz
  have h1 := s138_sum (hs n) (by omega)
  have h2 := s138_core_le (hs n)
  refine ⟨?_, by rw [h1]; exact hsum⟩
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have : ((8 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
  have : 8 * s121M n ≤ n := by exact_mod_cast this
  omega

/-! ## Cases A to C -/

/-- The point of the frame for each set, cases A to C: `C₀, C₁, C₂, T, V = y₃, y₄, y₅, y₂, y₁`. -/
def s138hA : Fin 5 → Fin 5 := ![2, 3, 4, 1, 0]
/-- Its inverse. -/
def s138gA : Fin 5 → Fin 5 := ![4, 3, 0, 1, 2]

/-- **Presence, cases A to C.** -/
theorem s138_presentA_gen (j : Fin 3) (s : ℕ → Fin 5 → ℕ)
    (hs : ∀ n, s n = s138sA n ∨ s n = s138sB n ∨ s n = s138sC n) (c : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (s138hA (s138PA j e).1) ∧ b = some (s138hA (s138PA j e).2))
    (hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s n),
      (s120Forb (s138PA j) ω).card = s138α (s138r n) (s138v n)) :
    Modal.Present (1 / 2) (s017codeFrame 5 c) := by
  refine s138_present_gen (s138PA j) s hs s138gA s138hA (by decide) (by decide) hF hα
    (fun n => s138farA (s121M n)) 2 (by norm_num) ?_ ?_
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω ω' hω' hfar
    exact s138_Lam_gen (s138PA j) (s138_sM (hs n) hrM hvM)
      (by rw [s138_sum (hs n) (by omega)]; exact hsum) j2.le hω hω'
      (fun hd hd' hM hM' => s137_lemma137a hd hd' (by fin_cases j <;> decide) hM hM' hfar)
  · filter_upwards [s138_sizes, s138_pi (s138PA j) s hs hα, hα, s138_e0c s hs, s138_WA,
      s138_nu s hs, s138_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hz hπ hαn he0c hW hnu hι
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω
    have hU : (s062U ω).card ≤ 5 * s121M n := by
      rw [s062_card_U hω]; exact hnu.2
    have h := s138_closeA j (M := s121M n) (by omega) (s138_sM (hs n) hrM hvM) hω (hαn ω hω)
      (hπ ω hω) hnu.1 (by nlinarith) (hW _ hU)
    exact le_of_le_of_eq h (mul_comm _ _)

/-! ## Case D -/

/-- The point of the frame for each set, case D: `R, Q, S, T, V = y₁, y₂, y₄, y₅, y₃`. -/
def s138hD : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]
/-- Its inverse. -/
def s138gD : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]

/-- **The close pairs, case D**: at most `6 Pr(G_ω)`. -/
lemma s138_closeD : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s138sA n),
    ∑ ω' ∈ (s062Cfg n (s138sA n)).filter (fun ω' => ¬ s138farD (s121M n) ω ω'),
      pr (1 / 2) (fun x => s138Good s137Pb ω x ∧ s138Good s137Pb ω' x) ≤
        pr (1 / 2) (s138Good s137Pb ω) * 6 := by
  have hs : ∀ n, s138sA n = s138sA n ∨ s138sA n = s138sB n ∨ s138sA n = s138sC n :=
    fun n => Or.inl rfl
  have hα : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s138sA n),
      (s120Forb s137Pb ω).card = s138α (s138r n) (s138v n) := by
    filter_upwards [s138_sizes] with n hz ω hω
    obtain ⟨-, -, -, hr2, -⟩ := hz
    exact s138_alpha_D (by omega) hω
  filter_upwards [s138_sizes, s138_pi s137Pb (fun n => s138sA n) hs hα, hα,
    s138_e0c (fun n => s138sA n) hs, s138_WD, s138_nu (fun n => s138sA n) hs,
    s138_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hz hπ hαn he0c hW hnu hι
  obtain ⟨hL, hn, hnL, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, h3M, hsum⟩ := hz
  set M := s121M n
  set r := s138r n
  intro ω hω
  have hU : (s062U ω).card ≤ 5 * M := by rw [s062_card_U hω]; exact hnu.2
  have hs0 : s138sA n 0 = r := rfl
  have hs1 : s138sA n 1 = r := rfl
  have hs2 : s138sA n 2 = r - 1 := rfl
  have hrM' : r ≤ M := by omega
  have h3M' : 3 * M ≤ 4 * r := by omega
  have hWω := hW _ hU
  have hse : ∑ i, s138eD i = 1 := by decide
  rw [hse, pow_one] at hWω
  have hM1 : (1 : ℝ) ≤ M := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hW0 : (0 : ℝ) ≤ (M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) := by positivity
  have hMW : (M : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * ((r : ℝ) - 1) - 3 / 4 * M) +
      (s062U ω).card * (1 / 2 : ℝ) ^ ((r : ℝ) - 2 - 3 / 4 * M)) ≤ 1 / 2 := by nlinarith
  have he00 : 0 ≤ s062e0 (1 - 1 / 2) (s138sA n) s138rq :=
    s062e0_nonneg (by norm_num) (by norm_num) _ _
  have hιe : 1 / 4 ≤ s138ι n *
      s062e0 (1 - 1 / 2) (s138sA n) s138rq ^ (∑ i : Fin 3, s138sA n (s138σA i)) := by
    nlinarith
  -- one rotation
  have hk : ∀ k : Fin 3, ∑ ω' ∈ (s062Cfg n (s138sA n)).filter
      (fun ω' => 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card),
      pr (1 / 2) (fun x => s138Good s137Pb ω x ∧ s138Good s137Pb ω' x) ≤
      2 * pr (1 / 2) (s138Good s137Pb ω) := by
    intro k
    refine (s138_closeD_k k hs0 hs1 hs2 (by omega) hrM' h3M' hω hMW).trans ?_
    rw [hse, pow_one]
    refine s138_finish (by positivity) he00 ?_ hιe hWω
    have e : n - (∑ a, s138sA n a + ∑ i : Fin 3, s138sA n (s138σA i)) +
        ∑ i : Fin 3, s138sA n (s138σA i) = n - ∑ a, s138sA n a := by omega
    rw [e, hαn ω hω]; exact hπ ω hω
  -- the three rotations
  set f : (Fin 5 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s138Good s137Pb ω x ∧ s138Good s137Pb ω' x)
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  have hpt : ∀ ω' ∈ (s062Cfg n (s138sA n)).filter (fun ω' => ¬ s138farD M ω ω'),
      f ω' ≤ ∑ k : Fin 3, if 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card then f ω' else 0 := by
    intro ω' hω'
    have hnf := (mem_filter.1 hω').2
    simp only [s138farD, not_and_or, not_le] at hnf
    have hsum0 : ∀ k : Fin 3,
        0 ≤ (if 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card then f ω' else 0) :=
      fun k => by split_ifs <;> simp [hf0]
    rw [Fin.sum_univ_three]
    have h0 := hsum0 0; have h1 := hsum0 1; have h2 := hsum0 2
    rcases hnf with h | h | h
    · have : (if 3 * M < 4 * (ω (s138σD 0 0) ∩ ω' 0).card then f ω' else 0) = f ω' :=
        ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
    · have : (if 3 * M < 4 * (ω (s138σD 1 0) ∩ ω' 0).card then f ω' else 0) = f ω' :=
        ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
    · have : (if 3 * M < 4 * (ω (s138σD 2 0) ∩ ω' 0).card then f ω' else 0) = f ω' :=
        ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
  calc ∑ ω' ∈ (s062Cfg n (s138sA n)).filter (fun ω' => ¬ s138farD M ω ω'), f ω'
      ≤ ∑ ω' ∈ (s062Cfg n (s138sA n)).filter (fun ω' => ¬ s138farD M ω ω'),
          ∑ k : Fin 3, if 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card then f ω' else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ k : Fin 3, ∑ ω' ∈ ((s062Cfg n (s138sA n)).filter
          (fun ω' => ¬ s138farD M ω ω')).filter
          (fun ω' => 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card), f ω' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ k : Fin 3, ∑ ω' ∈ (s062Cfg n (s138sA n)).filter
          (fun ω' => 3 * M < 4 * (ω (s138σD k 0) ∩ ω' 0).card), f ω' := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun ω' _ _ => hf0 ω'
        intro ω' h
        simp only [mem_filter] at h ⊢
        exact ⟨h.1.1, h.2⟩
    _ ≤ ∑ _k : Fin 3, 2 * pr (1 / 2) (s138Good s137Pb ω) := Finset.sum_le_sum fun k _ => hk k
    _ = pr (1 / 2) (s138Good s137Pb ω) * 6 := by
        rw [Fin.sum_univ_three]; ring

/-- **Presence, case D.** -/
theorem s138_presentD (c : ℕ)
    (hF : ∀ a b, ¬ s017codeFrame 5 c a b ↔
      ∃ e, a = some (s138hD (s137Pb e).1) ∧ b = some (s138hD (s137Pb e).2)) :
    Modal.Present (1 / 2) (s017codeFrame 5 c) := by
  refine s138_present_gen s137Pb (fun n => s138sA n) (fun n => Or.inl rfl) s138gD s138hD
    (by decide) (by decide) hF ?_ (fun n => s138farD (s121M n)) 6 (by norm_num) ?_ s138_closeD
  · filter_upwards [s138_sizes] with n hz ω hω
    obtain ⟨-, -, -, hr2, -⟩ := hz
    exact s138_alpha_D (by omega) hω
  · filter_upwards [s138_sizes] with n hz
    obtain ⟨hL, -, -, hr2, -, -, -, -, -, -, -, j1, j2, hrM, hvM, -, hsum⟩ := hz
    intro ω hω ω' hω' hfar
    have hs : s138sA n = s138sA n ∨ s138sA n = s138sB n ∨ s138sA n = s138sC n := Or.inl rfl
    exact s138_Lam_gen s137Pb (s138_sM hs hrM hvM)
      (by rw [s138_sum hs (by omega)]; exact hsum) j2.le hω hω'
      (fun hd hd' hM hM' => s137_lemma137b hd hd' hM hM' hfar.1 hfar.2.1 hfar.2.2)

end Modal.Random
