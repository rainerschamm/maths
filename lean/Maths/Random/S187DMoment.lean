import Maths.Random.S187DSame

/-!
# S187D, part 7: the ratio of the moments, with the tiny cluster

`s187d_ratio_le`: the proof of `s186g_ratio_le` with the tiny cluster. The first moment uses
`s187d_pr_ge` (`ι⁺ = 1 - T⁺(2m ε + ε_j)`); the far, close and same-seed parts are
`s187d_far_part`, `s187d_close_part`, `s187d_same_part`. The same-seed far term has the
denominator `N⁺ q^{|E|} e₀^{2κ} ι⁺²` in place of `N e₀^{2κ} ι²`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

/-- **The ratio of the moments, with the tiny cluster.** -/
theorem s187d_ratio_le (hsc : S186gIs RF ch) (hYn : ¬ ch.InSub Y) (hYZ : ¬ ch.sc.HasZ Y)
    {k : Fin (m + 1 + 1) → ℕ} (hQ : ch.u = none ∨ k (Fin.last m).castSucc = 0)
    {ε εj η θ θ' δ : ℝ} (x₀ i₁ m₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ ε) (hεj0 : 0 ≤ εj)
    (hεj : (1 - 1 / 2 : ℝ) ^ k (Fin.last (m + 1)) ≤ εj) (hη0 : 0 ≤ η)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ η)
    (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ') (he0 : 0 < s187dE0 ch k)
    (hΛ : ∀ ω ∈ s062Cfg n k, ∀ ω' ∈ s062Cfg n k,
      (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁ →
        (2 : ℝ) ^ (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card ≤
          θ ^ (s062U ω ∩ s062U ω').card)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc.castSucc + m₀ + 1)
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc.castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (hι : 0 < 1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj))
    (htn : 2 * (∑ a, k a) + k ch.sc.s.castSucc.castSucc +
      ∑ t ∈ s186gCh ch, k t.castSucc.castSucc ≤ n)
    (ht2 : ((∑ a, k a : ℕ) : ℝ) ^ 2 < n) (hN : 0 < (s062Cfg n k).card) :
    ex (1 / 2) (fun x => s187dW RF ch Y lp k (n := n) x ^ 2) /
        ex (1 / 2) (s187dW RF ch Y lp k (n := n)) ^ 2 ≤
      s186gFarB n (∑ a, k a) (m + m) x₀ (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj))
          (s187dE0 ch k) ε θ θ' +
        ((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose
            (k ch.c.castSucc.castSucc) : ℝ) *
          (1 - 1 / 2) ^ (k ch.sc.s.castSucc.castSucc * k ch.sc.s.castSucc.castSucc) *
          s186gSigC n (k ch.sc.s.castSucc.castSucc) (∑ a, k a) i₁ /
          (((s062Cfg n k).card * ((1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k *
            s187dE0 ch k ^ (n - ∑ a, k a)) *
            (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj))) *
            (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj)) *
            s187dE0 ch k ^ k ch.sc.s.castSucc.castSucc) +
        s077bNcl (k ch.c.castSucc.castSucc)
            (k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc) m₀ /
          (((s062Cfg n k).card * ((1 - 1 / 2 : ℝ) ^ s187dAl RF ch Y lp k *
            s187dE0 ch k ^ (n - ∑ a, k a)) *
            (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj))) *
            (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj))) +
        2 ^ (s186gAl RF ch (s187dKo k) - s186gAlc ch (s187dKo k)) *
          (1 + δ / s187dE0 ch k ^ 2) ^ n *
          ((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose
            (k ch.c.castSucc.castSucc) : ℝ) *
          (∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc.castSucc)
            (k ch.c.castSucc.castSucc - (m₀ + 1))) /
          ((s062Cfg n k).card * (1 - 1 / 2 : ℝ) ^ s187dEn Y lp k *
            s187dE0 ch k ^ (2 * ∑ t ∈ s186gCh ch, k t.castSucc.castSucc) *
            (1 - (∑ a, k a : ℕ) * ((m + m : ℕ) * ε + εj)) ^ 2) := by
  classical
  set Cf := s062Cfg n k
  set t := ∑ a, k a with ht
  set ks := k ch.sc.s.castSucc.castSucc
  set κ := ∑ t ∈ s186gCh ch, k t.castSucc.castSucc
  set ι := 1 - (t : ℕ) * ((m + m : ℕ) * ε + εj) with hιdef
  set e0 := s187dE0 ch k with he0def
  set N : ℝ := (Cf.card : ℝ) with hNdef
  set α := s187dAl RF ch Y lp k with hα
  set q : ℝ := 1 - 1 / 2 with hq
  set α₀ := s186gAl RF ch (s187dKo k) with hα₀
  set t₀ := ∑ a, s187dKo k a with ht₀
  set jj := k (Fin.last (m + 1)) with hjj
  set En := s187dEn Y lp k with hEn
  have hαe : α = α₀ + En := rfl
  have hte : t = t₀ + jj := by
    rw [ht, ht₀, hjj, Fin.sum_univ_castSucc]
  set P0 := q ^ α * e0 ^ (n - t) with hP0
  set Cb := ((k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc).choose
    (k ch.c.castSucc.castSucc) : ℝ)
  set SD := ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc.castSucc)
    (k ch.c.castSucc.castSucc - (m₀ + 1))
  have hq0 : 0 < q := by norm_num [hq]
  have hN0 : 0 < N := Nat.cast_pos.2 hN
  have hP0pos : 0 < P0 := mul_pos (by positivity) (pow_pos he0 _)
  set Elow := N * P0 * ι with hElow
  have hElow0 : 0 < Elow := by positivity
  -- the first moment
  have hEW : Elow ≤ ex (1 / 2) (s187dW RF ch Y lp k (n := n)) := by
    unfold s187dW; rw [gsm_ex_W]
    calc Elow = ∑ ω ∈ Cf, P0 * ι := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [hElow, hNdef]; ring
      _ ≤ _ := Finset.sum_le_sum fun ω hω => by
          rw [one_mul]; exact s187d_pr_ge hω hε0 hεj0 hε hεj
  -- the three parts
  set XF := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * s062P n k θ +
      s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * s062P n k (θ * θ'))
  set XC := Cb * (q ^ α * q ^ (ks * ks) * e0 ^ (n - t - ks) * s186gSigC n ks t i₁)
  set XS := s077bNcl (k ch.c.castSucc.castSucc)
    (k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc) m₀ * P0 +
    q ^ En / e0 ^ (2 * jj) *
      (q ^ (2 * α₀) * 2 ^ (α₀ - s186gAlc ch (s187dKo k)) *
        (e0 ^ (2 * (n - t₀ - κ)) * (1 + δ / e0 ^ 2) ^ n) * Cb * SD)
  have hinner : ∀ ω ∈ Cf, ∑ ω' ∈ Cf,
      pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) ≤ XF + XC + XS := by
    intro ω hω
    rw [← Finset.sum_filter_add_sum_filter_not Cf
      (fun ω' => ω' ch.sc.s.castSucc.castSucc = ω ch.sc.s.castSucc.castSucc)]
    rw [← Finset.sum_filter_add_sum_filter_not
      (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc.castSucc = ω ch.sc.s.castSucc.castSucc)
      (fun ω' => (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁)]
    have h1 := s187d_far_part hω x₀ i₁ hε0 hε hθ hθ' he0 (hΛ ω hω)
    have h2 := s187d_close_part (lp := lp) hsc hYn hYZ hQ hω i₁
    have h3 := s187d_same_part (lp := lp) hsc hYn hYZ hω hQ hε0 hη0 hε hη hδ he0
    have e1 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc.castSucc = ω
        ch.sc.s.castSucc.castSucc).filter
          (fun ω' => (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
          (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) := by
      rw [Finset.filter_filter]
    have e2 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' ch.sc.s.castSucc.castSucc = ω
        ch.sc.s.castSucc.castSucc).filter
          (fun ω' => ¬ (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁),
          pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
          i₁ < (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card),
          pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'; simp only [mem_filter, not_le]
    rw [e1, e2]
    refine (add_le_add h3 (add_le_add h1 h2)).trans (le_of_eq ?_)
    simp only [XF, XC, XS, P0, Cb, SD, e0, q, α, t, ks, κ]
    ring
  -- the second moment
  have hEW2 : ex (1 / 2) (fun x => s187dW RF ch Y lp k (n := n) x ^ 2) ≤ N * (XF + XC + XS) := by
    unfold s187dW; rw [gsm_ex_W_sq]
    calc ∑ ω ∈ Cf, ∑ ω' ∈ Cf, (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
          pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x)
        ≤ ∑ ω ∈ Cf, (XF + XC + XS) := Finset.sum_le_sum fun ω hω => by
          simp only [one_mul]; exact hinner ω hω
      _ = N * (XF + XC + XS) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the ratio
  have hW0 : 0 ≤ ex (1 / 2) (fun x => s187dW RF ch Y lp k (n := n) x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have hr1 : ex (1 / 2) (fun x => s187dW RF ch Y lp k (n := n) x ^ 2) /
      ex (1 / 2) (s187dW RF ch Y lp k (n := n)) ^ 2 ≤ N * (XF + XC + XS) / Elow ^ 2 :=
    div_le_div₀ (hW0.trans hEW2) hEW2 (by positivity) (pow_le_pow_left₀ hElow0.le hEW 2)
  refine hr1.trans ?_
  have hsplit : N * (XF + XC + XS) / Elow ^ 2 =
      N * XF / Elow ^ 2 + N * XC / Elow ^ 2 + N * XS / Elow ^ 2 := by ring
  rw [hsplit]
  have he0k : e0 ^ (n - t) = e0 ^ (n - t - ks) * e0 ^ ks := by
    rw [← pow_add]; congr 1; omega
  -- close
  have hC : N * XC / Elow ^ 2 = Cb * q ^ (ks * ks) * s186gSigC n ks t i₁ /
      ((N * P0 * ι) * ι * e0 ^ ks) := by
    simp only [XC, hElow, hP0, he0k]
    field_simp
  -- same seed
  have hS : N * XS / Elow ^ 2 =
      s077bNcl (k ch.c.castSucc.castSucc)
    (k ch.c.castSucc.castSucc + k (s186gRi ch).castSucc) m₀ / ((N * P0 * ι) * ι) +
      2 ^ (α₀ - s186gAlc ch (s187dKo k)) * (1 + δ / e0 ^ 2) ^ n * Cb * SD /
        (N * q ^ En * e0 ^ (2 * κ) * ι ^ 2) := by
    set a := n - t - κ with ha
    have p1 : e0 ^ (n - t) = e0 ^ a * e0 ^ κ := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - t₀ - κ)) = (e0 ^ a) ^ 2 * (e0 ^ jj) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have p3 : e0 ^ (2 * κ) = (e0 ^ κ) ^ 2 := by rw [← pow_mul, mul_comm]
    have p4 : q ^ (2 * α₀) = (q ^ α₀) ^ 2 := by rw [← pow_mul, mul_comm]
    have p5 : e0 ^ (2 * jj) = (e0 ^ jj) ^ 2 := by rw [← pow_mul, mul_comm]
    have p6 : q ^ α = q ^ α₀ * q ^ En := by rw [hαe, pow_add]
    simp only [XS, hElow, hP0]
    rw [p1, p2, p3, p4, p5, p6]
    have : 0 < e0 ^ a := pow_pos he0 _
    have : 0 < e0 ^ κ := pow_pos he0 _
    have : 0 < e0 ^ jj := pow_pos he0 _
    have : 0 < q ^ En := pow_pos hq0 _
    have : 0 < q ^ α₀ := pow_pos hq0 _
    field_simp
  -- far
  have hF : N * XF / Elow ^ 2 ≤ s186gFarB n t (m + m) x₀ ι e0 ε θ θ' := by
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) ht2
      exact_mod_cast this
    have hts : ∑ a, k a < n := by
      have : ((∑ a, k a : ℕ) : ℝ) < n := by
        rcases Nat.eq_zero_or_pos (∑ a, k a) with h | h
        · rw [h]; exact_mod_cast hn1
        · have : ((∑ a, k a : ℕ) : ℝ) ≤ ((∑ a, k a : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((∑ a, k a : ℕ) : ℝ) := by exact_mod_cast h
            nlinarith
          linarith
      exact_mod_cast this
    have hP1 := s062_P_le k hθ hts
    have hP2 := s062_P_le k (mul_nonneg hθ (zero_le_one.trans hθ')) hts
    have hcard := s062_card_cfg_ge k hn1 (n := n)
    have hsr : ∑ a, (k a : ℝ) = (t : ℝ) := by rw [ht]; push_cast; rfl
    rw [hsr] at hP1 hP2 hcard
    set PC := ∏ a, (n.choose (k a) : ℝ)
    have hPC0 : 0 ≤ PC := Finset.prod_nonneg fun _ _ => by positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact ht2
    have hPCN : PC ≤ N / (1 - (t : ℝ) ^ 2 / n) := by
      rw [le_div_iff₀ hfrac]; exact hcard
    set Q1 := (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t
    set Q2 := (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
    set D1 := s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0
    set D2 := s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1)
    have hD1 : 0 ≤ D1 := s062Dl_nonneg (m + m) n (by positivity)
    have hD2 : 0 ≤ D2 := div_nonneg (s062Dl_nonneg (m + m) n hε0) (pow_nonneg (by linarith) _)
    have hY : D1 * s062P n k θ + D2 * s062P n k (θ * θ') ≤
        N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2) := by
      have hQ1 : 0 ≤ Q1 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        positivity
      have hQ2 : 0 ≤ Q2 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
        positivity
      calc D1 * s062P n k θ + D2 * s062P n k (θ * θ')
          ≤ D1 * (PC * Q1) + D2 * (PC * Q2) := by gcongr
        _ = PC * (D1 * Q1 + D2 * Q2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPCN (by positivity)
    have hXF : XF ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
        (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2)) :=
      mul_le_mul_of_nonneg_left hY (mul_nonneg (by positivity) (pow_nonneg he0.le _))
    have p1 : e0 ^ (n - t) = e0 ^ (n - 2 * t) * e0 ^ t := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - 2 * t)) = (e0 ^ (n - 2 * t)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : e0⁻¹ ^ (2 * t) = ((e0 ^ t)⁻¹) ^ 2 := by rw [← inv_pow, ← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    calc N * XF / Elow ^ 2 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
          (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2))) / Elow ^ 2 := by gcongr
      _ = s186gFarB n t (m + m) x₀ ι e0 ε θ θ' := by
          simp only [s186gFarB, hElow, hP0, D1, D2, Q1, Q2]
          rw [p1, p2, p3, p4]
          have : 0 < e0 ^ (n - 2 * t) := pow_pos he0 _
          have : 0 < e0 ^ t := pow_pos he0 _
          field_simp
  rw [hC, hS]
  linarith [hF]

end Modal.GenSM
