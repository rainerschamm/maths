import Maths.Random.S160First

/-!
# S161, part B4: the expected number in a window along a sequence of sizes (Claim 3(i), lower
half)

`s161b_EW_liminf_seq`: along every sequence of sizes `n_j` with integers `q_j → ∞` such that
`(n_j 2^{-q_j-1} - q_j)/√q_j → a`, `liminf E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))` for the window
`I_A` at `q_j`. This is `s160_EW_liminf` (`Maths/Random/S160First.lean`, the sizes
`n_q = ⌈2^{q+1}(q + a√q)⌉`) with the same proof for a general sequence; it is what makes the
upper bounds of Theorem 161 uniform in the size.
-/

namespace Modal.Random

open Real Filter Topology

/-- **Shifting the centre** along a sequence (`s160_shift` for sequences). -/
theorem s161b_shift {k : ℕ → ℕ} {μ : ℕ → ℝ} {a c : ℝ} (hk : Tendsto k atTop atTop)
    (hμ : Tendsto (fun j : ℕ => (μ j - k j) / √(k j : ℝ)) atTop (𝓝 a)) {e : ℕ → ℕ}
    (he : Tendsto (fun j : ℕ => (e j : ℝ) / √(k j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j : ℕ => (μ j - ((k j + e j : ℕ) : ℝ)) / √((k j + e j : ℕ) : ℝ)) atTop
      (𝓝 (a - c)) := by
  have hsq : Tendsto (fun j : ℕ => √(k j : ℝ)) atTop atTop := s160_sqrt_k hk
  have h1 : Tendsto (fun j : ℕ => 1 + (e j : ℝ) / √(k j : ℝ) / √(k j : ℝ)) atTop (𝓝 1) := by
    simpa using (he.div_atTop hsq).const_add 1
  have h2 : Tendsto (fun j : ℕ => √(1 + (e j : ℝ) / √(k j : ℝ) / √(k j : ℝ))) atTop
      (𝓝 (√1)) := (Real.continuous_sqrt.tendsto 1).comp h1
  have h3 : Tendsto (fun j : ℕ => ((μ j - k j) / √(k j : ℝ) - (e j : ℝ) / √(k j : ℝ)) /
      √(1 + (e j : ℝ) / √(k j : ℝ) / √(k j : ℝ))) atTop (𝓝 ((a - c) / √1)) :=
    (hμ.sub he).div h2 (by simp)
  rw [Real.sqrt_one, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with j hq
  generalize k j = q at hq ⊢
  generalize e j = eq
  generalize μ j = m
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have e1 : (1 + (eq : ℝ) / √(q : ℝ) / √(q : ℝ)) = ((q + eq : ℕ) : ℝ) / q := by
    rw [div_div, Real.mul_self_sqrt hq0.le]; push_cast; field_simp
  have hw : 0 < √(1 + (eq : ℝ) / √(q : ℝ) / √(q : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have e2 : √((q + eq : ℕ) : ℝ) = √(q : ℝ) * √(1 + (eq : ℝ) / √(q : ℝ) / √(q : ℝ)) := by
    rw [e1, ← Real.sqrt_mul hq0.le]; congr 1; field_simp
  rw [e2]
  generalize √(1 + (eq : ℝ) / √(q : ℝ) / √(q : ℝ)) = w at hw
  push_cast
  field_simp
  ring

/-- `q 2^q ≤ n ≤ 3 q 2^q` along a sequence with `(n 2^{-q-1} - q)/√q → a`. -/
lemma s161b_n_range {ns qs : ℕ → ℕ} {a : ℝ} (hqs : Tendsto qs atTop atTop)
    (hμt : Tendsto (fun j : ℕ => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1) - qs j) /
      √(qs j : ℝ)) atTop (𝓝 a)) :
    ∀ᶠ j : ℕ in atTop, qs j * 2 ^ qs j ≤ ns j ∧ ns j ≤ 3 * qs j * 2 ^ qs j := by
  have hr := s160_ratio (k := qs) (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hqs hμt 0
  simp only [zero_mul, sub_zero] at hr
  filter_upwards [hr.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hr.eventually (gt_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)),
    hqs.eventually (eventually_ge_atTop 1)] with j h1 h2 hq
  generalize qs j = q at h1 h2 hq ⊢
  generalize ns j = n at h1 h2 ⊢
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (1 / 2 : ℝ) ^ (q + 1) * 2 ^ (q + 1) = 1 := by rw [← mul_pow]; norm_num
  have hn : (n : ℝ) = (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1) * 2 ^ (q + 1) := by
    rw [mul_assoc, e, mul_one]
  rw [lt_div_iff₀ hq0] at h1
  rw [div_lt_iff₀ hq0] at h2
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  generalize (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1) = μ at h1 h2 hn
  constructor
  · have : (q : ℝ) * 2 ^ q ≤ (n : ℝ) := by rw [hn, pow_succ]; nlinarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ 3 * q * 2 ^ q := by rw [hn, pow_succ]; nlinarith
    exact_mod_cast this

/-- **Claim 3(i), lower half, along a sequence**: `liminf E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))`. -/
theorem s161b_EW_liminf_seq (a : ℝ) (A : ℕ) (β : Fin 4 → Bool) {ns qs : ℕ → ℕ}
    (hqs : Tendsto qs atTop atTop)
    (hμt : Tendsto (fun j : ℕ => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1) - qs j) /
      √(qs j : ℝ)) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, s160lamA a A - ε ≤
      ex (1 / 2 : ℝ) (s093W (n := ns j) β (qs j) (s160I A (qs j))) := by
  by_cases htriv : s160lamA a A - ε ≤ 0
  · exact Eventually.of_forall fun q => htriv.trans (s160_EW_nonneg β _ _)
  push Not at htriv
  have hs2π := s159_sqrt2pi_pos
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = exp (-a ^ 2 / 2) / √(2 * π) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = s159Phi a - 2 * s159Phi (a - A) := ⟨_, rfl⟩
  have hφ0 : 0 < φ := by rw [hφ]; positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ, div_le_one hs2π]
    have h1 : exp (-a ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
    have h2 : (1 : ℝ) ≤ √(2 * π) := by
      rw [Real.one_le_sqrt]; nlinarith [pi_gt_three]
    linarith
  have hφφ : φ * φ = exp (-a ^ 2) / (2 * π) := by
    rw [hφ, div_mul_div_comm, Real.mul_self_sqrt (by positivity), ← exp_add]; congr 2; ring
  have hlam : s160lamA a A = φ * φ * W := by rw [hφφ, hW]; rfl
  have hW1 : W ≤ 1 := by
    have := s159Phi_le_one a; have := s159Phi_nonneg (a - A); rw [hW]; linarith
  have hφφ0 : 0 < φ * φ := mul_pos hφ0 hφ0
  have hφφ1 : φ * φ ≤ 1 := by nlinarith
  have hW0 : 0 < W := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 6 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    have : φ * φ * W ≤ 1 := by nlinarith
    rw [hδ]; linarith
  -- the sequences
  have hsqs : Tendsto (fun j : ℕ => √(qs j : ℝ)) atTop atTop := s160_sqrt_k hqs
  have hk1 : Tendsto (fun j : ℕ => qs j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hqs
  have he1 : Tendsto (fun j : ℕ => ((1 : ℕ) : ℝ) / √(qs j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqs
  have hd1 := s161b_shift hqs hμt (e := fun _ => 1) he1
  rw [sub_zero] at hd1
  have L1 := s160_local_limit (k := qs)
    (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hqs hμt hδ0
  have L2 := s160_local_limit (k := fun j => qs j + 1)
    (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hk1 hd1 hδ0
  have L3 := (s160_ratio (k := fun j => qs j + 1)
    (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hk1 hd1 0).eventually
    (lt_mem_nhds (show (1 : ℝ) - δ < 1 by linarith))
  have he2q : Tendsto (fun q : ℕ => ((2 * Nat.clog 2 q - 1 : ℕ) : ℝ) / √(q : ℝ)) atTop
      (𝓝 0) := by
    have hup : Tendsto (fun q : ℕ => 2 * ((Nat.clog 2 q : ℝ) / √(q : ℝ))) atTop (𝓝 0) := by
      simpa using s160_clog_div.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun q => by positivity) (fun q => ?_)
    change ((2 * Nat.clog 2 q - 1 : ℕ) : ℝ) / √(q : ℝ) ≤ 2 * ((Nat.clog 2 q : ℝ) / √(q : ℝ))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact_mod_cast Nat.sub_le _ _
  have he2 : Tendsto (fun j : ℕ => ((2 * Nat.clog 2 (qs j) - 1 : ℕ) : ℝ) / √(qs j : ℝ)) atTop
      (𝓝 0) := he2q.comp hqs
  have hd2 := s161b_shift hqs hμt (e := fun j => 2 * Nat.clog 2 (qs j) - 1) he2
  rw [sub_zero] at hd2
  have hkk2 : Tendsto (fun j : ℕ => qs j + (2 * Nat.clog 2 (qs j) - 1)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right (qs j) _) hqs
  have T1 := s160_tail_liminf (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hkk2 hd2
    (C := A) (Nat.cast_nonneg A) hδ0
  have he3q : Tendsto (fun q : ℕ => ((s160D A q : ℕ) : ℝ) / √(q : ℝ)) atTop (𝓝 A) := by
    have := (s160_clog_div.const_mul 2).add (s160_nsqrt_div.const_mul (A : ℝ))
    simp only [mul_zero, zero_add, mul_one] at this
    refine this.congr fun q => ?_
    unfold s160D; push_cast; ring
  have he3 : Tendsto (fun j : ℕ => ((s160D A (qs j) : ℕ) : ℝ) / √(qs j : ℝ)) atTop (𝓝 A) :=
    he3q.comp hqs
  have hd3 := s161b_shift hqs hμt (e := fun j => s160D A (qs j)) he3
  have hkk3 : Tendsto (fun j : ℕ => qs j + s160D A (qs j)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right (qs j) _) hqs
  have T2 := s160_tail_limsup (μ := fun j => (ns j : ℝ) * (1 / 2 : ℝ) ^ (qs j + 1)) hkk3 hd3 hδ0
  have hq12 : ∀ᶠ j : ℕ in atTop, 12 ≤ δ * qs j := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hqs).eventually
      (eventually_ge_atTop (12 / δ))] with j hq
    rw [div_le_iff₀ hδ0] at hq
    simp only [Function.comp] at hq
    linarith
  filter_upwards [hqs.eventually (s160_facts_ev A hδ0), s161b_n_range hqs hμt, hq12, L1, L2, L3,
    T1, T2] with j F hr h12 l1 l2 l3 t1 t2
  simp only [zero_mul, sub_zero] at l3
  rw [← hφ] at l1 l2
  generalize ns j = n at *
  generalize qs j = q at *
  obtain ⟨hn1, hn2⟩ := hr
  have hq := s160_q_ge F
  have hL : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) (by omega)
  rw [s093_ex_W_eq]
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hsq1 : 0 < √((q + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  -- the sum over the window
  have hwin0 : 0 ≤ ∑ t ∈ s160I A q, s159p μ t :=
    Finset.sum_nonneg fun t _ => s159p_nonneg hμ0 t
  have hwin : W - 2 * δ ≤ ∑ t ∈ s160I A q, s159p μ t := by
    unfold s160I
    rw [s160_window_eq μ (by unfold s160t0; omega) (by unfold s160t0 s160M s160D; omega)]
    have e1 : s160t0 q - 1 + 1 = q + (2 * Nat.clog 2 q - 1) + 1 := by unfold s160t0; omega
    have e2 : s160M A q + 1 = q + s160D A q + 1 := rfl
    rw [e1, e2, hW]; linarith
  have hsum : (1 - δ) * (μ * (s159p μ (q + 1) * s159p μ q * ∑ t ∈ s160I A q, s159p μ t)) ≤
      ∑ t ∈ s160I A q, ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => s160_term_lb F hδ0 hδ1 hn1 hn2 h12 ht
  refine le_trans ?_ hsum
  -- the factors
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ, G = √(q : ℝ) * s159p μ q := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ, G = √((q + 1 : ℕ) : ℝ) * s159p μ (q + 1) := ⟨_, rfl⟩
  obtain ⟨G3, hG3⟩ : ∃ G : ℝ, G = μ / (√(q : ℝ) * √((q + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hG1] at l1
  rw [← hG2] at l2
  have hG10 : 0 ≤ G1 := by rw [hG1]; exact mul_nonneg hsq.le (s159p_nonneg hμ0 _)
  have hG20 : 0 ≤ G2 := by rw [hG2]; exact mul_nonneg hsq1.le (s159p_nonneg hμ0 _)
  have hG30 : 0 ≤ G3 := by rw [hG3]; positivity
  have hG3' : 1 - δ ≤ G3 := by
    refine l3.le.trans ?_
    rw [hG3]
    refine div_le_div_of_nonneg_left hμ0 (by positivity) ?_
    have h1 : √(q : ℝ) ≤ √((q + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    calc √(q : ℝ) * √((q + 1 : ℕ) : ℝ) ≤ √((q + 1 : ℕ) : ℝ) * √((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hsq1.le
      _ = ((q + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hid : μ * (s159p μ (q + 1) * s159p μ q) = G3 * G1 * G2 := by
    rw [hG1, hG2, hG3]; field_simp
  have c1 := s160_prod_ge (X := 1) (Y := 1) (dx := δ) (dy := δ) (x := 1 - δ) (y := G3)
    zero_le_one le_rfl zero_le_one le_rfl hδ0.le hδ0.le (by linarith) hG30 le_rfl hG3'
  have c2 := s160_prod_ge (X := 1 * 1) (Y := φ) (dx := δ + δ) (dy := δ) (y := G1)
    (by norm_num) (by norm_num) hφ0.le hφ1 (by linarith) hδ0.le
    (mul_nonneg (by linarith) hG30) hG10 c1 l1
  have c3 := s160_prod_ge (X := 1 * 1 * φ) (Y := φ) (dx := δ + δ + δ) (dy := δ) (y := G2)
    (by simpa using hφ0.le) (by simpa using hφ1) hφ0.le hφ1 (by linarith) hδ0.le
    (mul_nonneg (mul_nonneg (by linarith) hG30) hG10) hG20 c2 l2
  have c4 := s160_prod_ge (X := 1 * 1 * φ * φ) (Y := W) (dx := δ + δ + δ + δ) (dy := 2 * δ)
    (y := ∑ t ∈ s160I A q, s159p μ t)
    (by simpa using hφφ0.le) (by simpa using hφφ1) hW0.le hW1 (by linarith) (by linarith)
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hG30) hG10) hG20) hwin0 c3 hwin
  rw [hlam]
  calc φ * φ * W - ε = 1 * 1 * φ * φ * W - (δ + δ + δ + δ + 2 * δ) := by rw [hδ]; ring
    _ ≤ (1 - δ) * G3 * G1 * G2 * ∑ t ∈ s160I A q, s159p μ t := c4
    _ = (1 - δ) * ((G3 * G1 * G2) * ∑ t ∈ s160I A q, s159p μ t) := by ring
    _ = (1 - δ) * (μ * (s159p μ (q + 1) * s159p μ q * ∑ t ∈ s160I A q, s159p μ t)) := by
        rw [← hid]; ring

end Modal.Random
