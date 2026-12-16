import Maths.Random.S062Moment

/-!
# S062, part 4: the second-moment ratio at a fixed `n`

`s062_ratio_le`: with `E_low = |Cfg| q^α ι e₀^{n-t}` (a lower bound for `E W`),
`E[W²]/E[W]² ≤ ι⁻² e₀^{-2t} (1 - t²/n)⁻¹ (D₁ ((n+tθ)/(n-t))^t + D₂ θ'^{-(x₀+1)}
((n+tθθ')/(n-t))^t) + Mid/E_low² + Close/(ι E_low)`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

lemma s062_choose_ge (N c : ℕ) :
    ((N + 1 - c : ℕ) : ℝ) ^ c / (c.factorial : ℝ) ≤ (N.choose c : ℝ) := by
  have h1 : (N + 1 - c) ^ c ≤ N.descFactorial c := Nat.pow_sub_le_descFactorial N c
  have h2 : N.descFactorial c = c.factorial * N.choose c :=
    Nat.descFactorial_eq_factorial_mul_choose N c
  rw [div_le_iff₀ (by positivity)]
  have : ((N + 1 - c : ℕ) : ℝ) ^ c ≤ (c.factorial : ℝ) * N.choose c := by
    exact_mod_cast h1.trans h2.le
  linarith

/-- `P(z) ≤ ∏ C(n, s_a) · ((n + t z)/(n - t))^t`. -/
lemma s062_P_le (s : Fin m → ℕ) {z : ℝ} (hz : 0 ≤ z) (ht : ∑ a, s a < n) :
    s062P n s z ≤ (∏ a, (n.choose (s a) : ℝ)) *
      (((n : ℝ) + (∑ a, (s a : ℝ)) * z) / ((n - ∑ a, s a : ℕ) : ℝ)) ^ (∑ a, s a) := by
  set t := ∑ a, s a with htdef
  have hnt : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  set Q := ((n : ℝ) + (∑ a, (s a : ℝ)) * z) / ((n - t : ℕ) : ℝ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) fun a _ => ?_
  have hsa : s a ≤ t := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hc := s062_choose_ge n (s a)
  have hle : ((n - t : ℕ) : ℝ) ≤ ((n + 1 - s a : ℕ) : ℝ) := by
    have : n - t ≤ n + 1 - s a := by omega
    exact_mod_cast this
  have hc' : ((n - t : ℕ) : ℝ) ^ s a / ((s a).factorial : ℝ) ≤ (n.choose (s a) : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnt.le hle _) (by positivity)) hc
  calc ((n : ℝ) + (∑ b, (s b : ℝ)) * z) ^ s a / ((s a).factorial : ℝ)
      = ((n - t : ℕ) : ℝ) ^ s a / ((s a).factorial : ℝ) * Q ^ s a := by
        rw [hQ, div_pow]; field_simp
    _ ≤ (n.choose (s a) : ℝ) * Q ^ s a := mul_le_mul_of_nonneg_right hc' (by positivity)

section ratio

variable (D : S062Data n m R)

/-- The middle sum. -/
noncomputable def s062Mid (p : ℝ) (n k i₁ i₂ : ℕ) : ℝ :=
  (n.choose k : ℝ) * ∑ i ∈ Ioc i₁ i₂, (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
    (1 - p) ^ (2 * k ^ 2 - i ^ 2)

/-- The close sum. -/
noncomputable def s062Close (p : ℝ) (n k t i₂ : ℕ) (e : ℝ) : ℝ :=
  ∑ i ∈ Ioc i₂ k, (k.choose i : ℝ) *
    ((((t : ℝ) * (1 - p) ^ i + n * (1 - p) ^ (2 * i)) / e) ^ (k - i) / (k - i).factorial)

/-- **The ratio at a fixed `n`.** -/
theorem s062_ratio_le (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      s062Mid p n (D.s D.a0) i₁ i₂ / ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a))) ^ 2 +
      s062Close p n (D.s D.a0) (∑ a, D.s a) i₂ (s062e0 (1 - p) D.s D.rq) /
        (ι * ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)))) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  have htR : ((t : ℕ) : ℝ) = ∑ a, (D.s a : ℝ) := by rw [ht]; push_cast; rfl
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) ht2
    exact_mod_cast this
  have htn' : t < n := by
    have : ((t : ℕ) : ℝ) < n := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; push_cast; exact_mod_cast hn1
      · have : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast h
          nlinarith
        linarith
    exact_mod_cast this
  set π := q ^ α * ι * e0 ^ (n - t) with hπdef
  have hπ0 : 0 < π := by positivity
  set N := ((s062Cfg n D.s).card : ℝ) with hN
  set Cp := ∏ a, (n.choose (D.s a) : ℝ) with hCp
  have hCp0 : 0 < Cp := Finset.prod_pos fun a _ => by
    have : D.s a ≤ n := (Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _)
      (mem_univ a)).trans htn'.le
    exact_mod_cast Nat.choose_pos this
  have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one (by exact_mod_cast hn1)]; exact ht2
  have hNge := s062_card_cfg_ge D.s hn1
  rw [← hCp, ← htR] at hNge
  have hN0 : 0 < N := lt_of_lt_of_le (mul_pos hCp0 hfrac) hNge
  have hEW : N * π ≤ ex p (s062W D) := by
    rw [s062_ex_W]
    calc N * π = ∑ ω ∈ s062Cfg n D.s, π := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω => hπ ω hω
  have hEW0 : 0 < ex p (s062W D) := lt_of_lt_of_le (mul_pos hN0 hπ0) hEW
  have hmain := s062_ex_W_sq_le D hD hp hp1 hα hι hπ he0 x₀ i₁ i₂ hε0 hε hθ hθ' hΛ htn
  rw [← hq, ← he0def, ← hN, ← ht] at hmain
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set Mid := s062Mid p n (D.s D.a0) i₁ i₂
  set Cl := s062Close p n (D.s D.a0) t i₂ e0
  have hMid0 : 0 ≤ Mid := by
    unfold Mid s062Mid
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hCl0 : 0 ≤ Cl := Finset.sum_nonneg fun i _ => by positivity
  have hmain' : ex p (fun x => s062W D x ^ 2) ≤
      N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + Mid + ex p (s062W D) / ι * Cl := by
    convert hmain using 3 <;> rfl
  -- the far part
  have hP1 := s062_P_le D.s hθ htn'
  have hP2 := s062_P_le D.s hθθ htn'
  rw [← hCp, ← ht, ← htR] at hP1 hP2
  set Q1 := (((n : ℝ) + (t : ℝ) * θ) / ((n - t : ℕ) : ℝ)) ^ t
  set Q2 := (((n : ℝ) + (t : ℝ) * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
  have hnt0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  have hQ1 : 0 ≤ Q1 := by positivity
  have hQ2 : 0 ≤ Q2 := by positivity
  have he2t : e0 ^ (2 * (n - 2 * t)) = e0 ^ (2 * (n - t)) * e0⁻¹ ^ (2 * t) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
    congr 1; omega
  have hfar : N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2
        ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity)
            (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hmid : Mid / ex p (s062W D) ^ 2 ≤ Mid / (N * π) ^ 2 :=
    div_le_div_of_nonneg_left hMid0 (by positivity) (pow_le_pow_left₀ (by positivity) hEW 2)
  have hcl : ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 ≤ Cl / (ι * (N * π)) := by
    rw [show ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 = Cl / (ι * ex p (s062W D)) by
      field_simp]
    exact div_le_div_of_nonneg_left hCl0 (by positivity) (mul_le_mul_of_nonneg_left hEW hι.le)
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + Mid + ex p (s062W D) / ι * Cl) /
          ex p (s062W D) ^ 2 := div_le_div_of_nonneg_right hmain' (by positivity)
    _ = N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 +
        Mid / ex p (s062W D) ^ 2 + ex p (s062W D) / ι * Cl / ex p (s062W D) ^ 2 := by
        rw [add_div, add_div]
    _ ≤ _ := by
        have := add_le_add (add_le_add hfar hmid) hcl
        convert this using 2

end ratio

end Modal.Random
