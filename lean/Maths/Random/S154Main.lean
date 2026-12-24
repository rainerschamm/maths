import Maths.Random.S154First

/-!
# S154, part 6: the close count, the far factor, and the lemma

* `s154_close_card`: the `V'` with `|V \ V'| < j₀` number at most `∑_{j < j₀} (v |D|)^j`
  (`V' ↦ (V \ V', V' \ V)` is injective).
* `s154_K_le`: at the sizes, with `j₀ = y`, this is at most `e^{L/40}`.
* `s154_F_le`: with `B = 2^{v - y}`, `F/C² ≤ e^{30/L}/(1 - 1/L²)²`.
* `s154_main`: eventually, `Pr(Ev) ≥ 1/(e^{-L/40} + e^{30/L}/(1 - 1/L²)²)` for all admissible
  `D, T, O`; `s154ε n` is one minus this bound, and `s154_ε_tendsto`: `s154ε → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.GenSM Modal.S045

variable {n : ℕ}

/-- **The close count.** -/
theorem s154_close_card {D V : Finset (Fin n)} {v j₀ : ℕ} (hV : V ∈ powersetCard v D) :
    (((powersetCard v D).filter (fun V' => (V \ V').card < j₀)).card : ℝ) ≤
      ∑ j ∈ range j₀, ((v * D.card : ℕ) : ℝ) ^ j := by
  classical
  obtain ⟨hVs, hVc⟩ := mem_powersetCard.1 hV
  set S := (range j₀).biUnion (fun j => powersetCard j V ×ˢ powersetCard j D)
  have hmaps : ∀ V' ∈ (powersetCard v D).filter (fun V' => (V \ V').card < j₀),
      (V \ V', V' \ V) ∈ S := by
    intro V' hV'
    obtain ⟨hV'm, hlt⟩ := mem_filter.1 hV'
    obtain ⟨hV's, hV'c⟩ := mem_powersetCard.1 hV'm
    have hcard : (V' \ V).card = (V \ V').card := by
      have h1 := card_sdiff_add_card_inter V V'
      have h2 := card_sdiff_add_card_inter V' V
      rw [inter_comm] at h2
      omega
    refine mem_biUnion.2 ⟨(V \ V').card, mem_range.2 hlt, mem_product.2 ⟨?_, ?_⟩⟩
    · exact mem_powersetCard.2 ⟨sdiff_subset, rfl⟩
    · exact mem_powersetCard.2 ⟨sdiff_subset.trans hV's, hcard⟩
  have hinj : Set.InjOn (fun V' : Finset (Fin n) => (V \ V', V' \ V))
      ↑((powersetCard v D).filter (fun V' => (V \ V').card < j₀)) := by
    intro A _ B _ hAB
    simp only [Prod.mk.injEq] at hAB
    obtain ⟨h1, h2⟩ := hAB
    ext z
    by_cases hz : z ∈ V
    · have e1 : z ∈ A ↔ z ∉ V \ A := by simp [hz]
      have e2 : z ∈ B ↔ z ∉ V \ B := by simp [hz]
      rw [e1, e2, h1]
    · have e1 : z ∈ A ↔ z ∈ A \ V := by simp [hz]
      have e2 : z ∈ B ↔ z ∈ B \ V := by simp [hz]
      rw [e1, e2, h2]
  have hc := card_le_card_of_injOn _ hmaps hinj
  have hS : (S.card : ℝ) ≤ ∑ j ∈ range j₀, ((v * D.card : ℕ) : ℝ) ^ j := by
    have h1 := card_biUnion_le (s := range j₀)
      (t := fun j => powersetCard j V ×ˢ powersetCard j D)
    have h2 : (S.card : ℝ) ≤ ∑ j ∈ range j₀, ((powersetCard j V ×ˢ powersetCard j D).card : ℝ)
      := by exact_mod_cast h1
    refine h2.trans (sum_le_sum fun j _ => ?_)
    rw [card_product, card_powersetCard, card_powersetCard, hVc]
    have : v.choose j * D.card.choose j ≤ (v * D.card) ^ j := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.choose_le_pow v j) (Nat.choose_le_pow _ j)
    exact_mod_cast this
  exact (by exact_mod_cast hc : _ ≤ (S.card : ℝ)).trans hS

/-- The close count at the sizes. -/
theorem s154_K_le : ∀ᶠ n : ℕ in atTop,
    ∑ j ∈ range (s131y n), ((s154v n * s154m n : ℕ) : ℝ) ^ j ≤ Real.exp (s059L n / 40) := by
  filter_upwards [s154_facts] with n hf
  obtain ⟨hn, hL, hl1, hl2, hl3, y2, y5, -, -, -, -, -, -, -, v1, vL, -, -⟩ := hf
  set L := s059L n with hLdef
  set ℓ := Real.log L with hℓ
  set y := s131y n
  set v := s154v n
  have hL0 : 0 < L := by linarith
  have hm : (s154m n : ℝ) ≤ 2 * L := by
    have e : s154m n = v + (v + 1) / 2 := rfl
    have : s154m n ≤ 2 * v := by omega
    have : (s154m n : ℝ) ≤ 2 * v := by exact_mod_cast this
    linarith
  set a : ℝ := ((v * s154m n : ℕ) : ℝ) with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    have e : s154m n = v + (v + 1) / 2 := rfl
    have : 0 < v * s154m n := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have haL : a ≤ 2 * L ^ 2 := by
    rw [ha]; push_cast
    have hv0 : (0 : ℝ) ≤ v := by positivity
    calc (v : ℝ) * s154m n ≤ L * (2 * L) := mul_le_mul vL hm (by positivity) hL0.le
      _ = 2 * L ^ 2 := by ring
  have hsum : ∑ j ∈ range y, a ^ j ≤ (2 * L ^ 2) ^ (y + 1) := by
    calc ∑ j ∈ range y, a ^ j ≤ ∑ _j ∈ range y, (2 * L ^ 2) ^ y :=
          sum_le_sum fun j hj => (pow_le_pow_right₀ ha1 (mem_range.1 hj).le).trans
            (pow_le_pow_left₀ (by linarith) haL y)
      _ = y * (2 * L ^ 2) ^ y := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2 * L ^ 2) * (2 * L ^ 2) ^ y := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (y : ℝ) ≤ 5 * ℓ := y5
          have hLL : L ≤ L ^ 2 := by nlinarith
          linarith
      _ = _ := by rw [pow_succ]; ring
  refine hsum.trans ?_
  have hlog : Real.log (2 * L ^ 2) ≤ 3 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * L ^ 2) ^ (y + 1)), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have hy : ((y + 1 : ℕ) : ℝ) ≤ 5 * ℓ + 1 := by push_cast; linarith
  have h0 : 0 ≤ Real.log (2 * L ^ 2) := Real.log_nonneg (by nlinarith)
  calc ((y + 1 : ℕ) : ℝ) * Real.log (2 * L ^ 2) ≤ (5 * ℓ + 1) * (3 * ℓ) :=
        mul_le_mul hy hlog h0 (by linarith)
    _ = 15 * ℓ ^ 2 + 3 * ℓ := by ring
    _ ≤ L / 40 := by linarith

set_option maxHeartbeats 1000000 in
/-- The far factor at the sizes. -/
theorem s154_F_le : ∀ᶠ n : ℕ in atTop, ∀ o : ℕ, o ≤ n → (n : ℝ) - 6 * s059L n ≤ o →
    s154F n (s154v n) o (s154x n) ((2 : ℝ) ^ (s154v n - s131y n)) /
      s154Cc n (s154v n) (s154x n) ^ 2 ≤
      Real.exp (30 / s059L n) / (1 - 1 / s059L n ^ 2) ^ 2 := by
  filter_upwards [s154_facts] with n hf o hon hoL
  obtain ⟨hn, hL, hl1, hl2, -, y2, y5, yL2, hj1, -, hx2, hxL, win1, win2, v1, vL, vlow,
    hn4⟩ := hf
  set L := s059L n with hLdef
  set ℓ := Real.log L with hℓ
  set y := s131y n
  set v := s154v n
  set xs := s154x n with hxdef
  set q := (1 / 2 : ℝ) ^ v with hqdef
  have hxj0 : (1 / 2 : ℝ) ^ xs = (1 / 2 : ℝ) ^ s062j30639 n * (1 / 2 : ℝ) ^ y := by
    rw [hxdef, s154x, pow_add]
  have hyv : y ≤ v := by
    have : (y : ℝ) ≤ v := by linarith
    exact_mod_cast this
  have hqB : q * (2 : ℝ) ^ (v - y) = (1 / 2 : ℝ) ^ y := by
    rw [hqdef]
    have : (1 / 2 : ℝ) ^ v = (1 / 2 : ℝ) ^ (v - y) * (1 / 2 : ℝ) ^ y := by
      rw [← pow_add, Nat.sub_add_cancel hyv]
    rw [this, mul_comm ((1 / 2 : ℝ) ^ (v - y)), mul_assoc, ← mul_pow]; norm_num
  set B := (2 : ℝ) ^ (v - y) with hBdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  clear_value q B xs v y ℓ L
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hLL2 : L ≤ L ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx0 : (0 : ℝ) < xs := by linarith
  have hy0 : (1 / 2 : ℝ) ^ y ≤ 1 / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnq2 : (n : ℝ) * q ≤ 2 * L := by
    have : xs / √2 ≤ xs := div_le_self hx0.le (by linarith)
    linarith
  have hq2L : q ≤ 2 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hqx : q * xs ≤ 1 / (4 * L) := by
    have h1 : q * xs ≤ 2 * L / n * (2 * L) := mul_le_mul hq2L hx2 hx0.le (by positivity)
    have h2 : 2 * L / n * (2 * L) ≤ 1 / (4 * L) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 (by positivity)]; linarith
    linarith
  have hqh : q ≤ 1 / 2 := by
    have : q ≤ q * xs := le_mul_of_one_le_right hq0.le (by linarith)
    have : 1 / (4 * L) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1q : 1 / 2 ≤ 1 - q := by linarith
  -- term 1
  have ht1 : 2 * n * (q ^ 2 * B / (1 - q) ^ 2) ≤ 16 / L := by
    have e : q ^ 2 * B = q * (1 / 2 : ℝ) ^ y := by rw [← hqB]; ring
    rw [e]
    have h4 : (1 / 4 : ℝ) ≤ (1 - q) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) h1q 2
      norm_num at this ⊢; linarith
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hL0]
    have h5 : (n : ℝ) * q * (1 / 2 : ℝ) ^ y ≤ 2 * L * (1 / L ^ 2) :=
      mul_le_mul hnq2 hy0 (by positivity) (by positivity)
    have h6 : 2 * L * (1 / L ^ 2) * L = 2 := by field_simp
    have h7 : 2 * n * (q * (1 / 2 : ℝ) ^ y) * L = 2 * (n * q * (1 / 2 : ℝ) ^ y) * L := by ring
    rw [h7]
    have h8 := mul_le_mul_of_nonneg_right h5 hL0.le
    linarith
  -- term 2
  have ho2 : (n : ℝ) / 2 ≤ ((o + 1 - xs : ℕ) : ℝ) := by
    have hxo : xs ≤ o := by
      have : (xs : ℝ) ≤ o := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have ht2 : (xs : ℝ) ^ 2 * B / ((o + 1 - xs : ℕ) : ℝ) ≤ 12 / L := by
    have hB : B = (1 / 2 : ℝ) ^ y / q := by rw [← hqB]; field_simp
    rw [hB, div_le_div_iff₀ (by linarith) hL0]
    have hnq : xs / (2 * √2) < n * q := win1
    -- `x² 2^{-y}/q · L ≤ 12 (o + 1 - x)`
    have h1 : (xs : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ y / q) * L ≤ xs ^ 2 * (1 / L ^ 2 / q) * L := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hL0.le
      exact div_le_div_of_nonneg_right hy0 hq0.le
    have h2 : (xs : ℝ) ^ 2 * (1 / L ^ 2 / q) * L = xs * (xs / (n * q)) * n / L := by
      field_simp
    have h3 : (xs : ℝ) / (n * q) ≤ 2 * √2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * √2)).1 hnq
      linarith
    have h4 : (xs : ℝ) * (xs / (n * q)) * n / L ≤ 2 * L * (2 * √2) * n / L := by
      refine div_le_div_of_nonneg_right ?_ hL0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul hx2 h3 (by positivity) (by positivity))
        hn0.le
    have h5 : 2 * L * (2 * √2) * n / L = 4 * √2 * n := by field_simp; norm_num
    have h6 := mul_le_mul_of_nonneg_right s2 hn0.le
    linarith
  -- term 3
  have ht3 : 1 / (1 - q) ^ (2 * xs) ≤ Real.exp (1 / L) := by
    have h1 := log_one_sub_ge hqh
    have h2 : Real.exp (-(2 * q)) ≤ 1 - q := by
      calc Real.exp (-(2 * q)) ≤ Real.exp (Real.log (1 - q)) :=
            Real.exp_le_exp.2 (by
              have := mul_le_mul_of_nonneg_left hqh hq0.le
              rw [sq] at h1; linarith)
        _ = 1 - q := Real.exp_log (by linarith)
    have h3 : Real.exp (-(4 * q * xs)) ≤ (1 - q) ^ (2 * xs) := by
      calc Real.exp (-(4 * q * xs)) = Real.exp (-(2 * q)) ^ (2 * xs) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = Real.exp (1 / L) * Real.exp (-(1 / L)) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (1 / L) * Real.exp (-(4 * q * xs)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          have : 4 * (q * xs) ≤ 1 / L := by
            have := hqx
            rw [show (1 : ℝ) / (4 * L) = 1 / L / 4 by ring] at this
            linarith
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  -- the (C) factor
  have hCc : 1 - 1 / L ^ 2 ≤ s154Cc n v xs := by
    rw [s154Cc]
    have hb := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ xs) (by
      have : (1 / 2 : ℝ) ^ xs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (n - v)
    have hjn : (1 / 2 : ℝ) ^ s062j30639 n ≤ 1 / n := by
      rw [s059_half_pow, le_div_iff₀ hn0]
      have h1 : (2 : ℝ) ^ (-(s062j30639 n : ℝ)) ≤ (2 : ℝ) ^ (-L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-L) * n = 1 := by
        rw [Real.rpow_neg (by norm_num), hLdef, s059_two_pow_L hn, inv_mul_cancel₀ hn0.ne']
      have := mul_le_mul_of_nonneg_right h1 hn0.le
      linarith
    have hnv : ((n - v : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n v
    have hprod : ((n - v : ℕ) : ℝ) * (1 / 2 : ℝ) ^ xs ≤ 1 / L ^ 2 := by
      calc ((n - v : ℕ) : ℝ) * (1 / 2 : ℝ) ^ xs
          ≤ n * ((1 / 2 : ℝ) ^ s062j30639 n * (1 / 2 : ℝ) ^ y) :=
            mul_le_mul hnv hxj0.le (by positivity) hn0.le
        _ ≤ n * (1 / n * (1 / L ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hjn hy0 (by positivity) (by positivity))
              hn0.le
        _ = 1 / L ^ 2 := by field_simp
    have e : (1 : ℝ) + ((n - v : ℕ) : ℝ) * -(1 / 2 : ℝ) ^ xs ≤
        (1 + -(1 / 2 : ℝ) ^ xs) ^ (n - v) := hb
    rw [← sub_eq_add_neg] at e
    linarith
  have hL2 : 1 / L ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hC0 : 0 < 1 - 1 / L ^ 2 := by linarith
  rw [s154F, ← hqdef]
  have hF : Real.exp (2 * n * (q ^ 2 * B / (1 - q) ^ 2)) *
      Real.exp ((xs : ℝ) ^ 2 * B / ((o + 1 - xs : ℕ) : ℝ)) / (1 - q) ^ (2 * xs) ≤
      Real.exp (30 / L) := by
    rw [div_eq_mul_one_div]
    calc Real.exp (2 * n * (q ^ 2 * B / (1 - q) ^ 2)) *
          Real.exp ((xs : ℝ) ^ 2 * B / ((o + 1 - xs : ℕ) : ℝ)) * (1 / (1 - q) ^ (2 * xs))
        ≤ Real.exp (16 / L) * Real.exp (12 / L) * Real.exp (1 / L) := by
          refine mul_le_mul (mul_le_mul (Real.exp_le_exp.2 ht1) (Real.exp_le_exp.2 ht2)
            (Real.exp_pos _).le (Real.exp_pos _).le) ht3 (by positivity) (by positivity)
      _ = Real.exp (29 / L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (30 / L) := Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num)
          hL0.le)
  have hCc0 : 0 < s154Cc n v xs := lt_of_lt_of_le hC0 hCc
  calc _ ≤ Real.exp (30 / L) / s154Cc n v xs ^ 2 :=
        div_le_div_of_nonneg_right hF (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (pow_le_pow_left₀ hC0.le hCc 2)

/-- The failure probability bound of Lemma 154. -/
noncomputable def s154ε (n : ℕ) : ℝ :=
  1 - 1 / (Real.exp (-(s059L n / 40)) + Real.exp (30 / s059L n) / (1 - 1 / s059L n ^ 2) ^ 2)

theorem s154_ε_tendsto : Tendsto s154ε atTop (𝓝 0) := by
  have hL := s059_tendsto_L
  have h1 : Tendsto (fun n => Real.exp (-(s059L n / 40))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hL.atTop_div_const (by norm_num)))
  have hinv : Tendsto (fun n => 1 / s059L n) atTop (𝓝 0) := by
    exact hL.inv_tendsto_atTop.congr fun n => by simp
  have h2 : Tendsto (fun n => Real.exp (30 / s059L n)) atTop (𝓝 1) := by
    have : Tendsto (fun n => 30 * (1 / s059L n)) atTop (𝓝 (30 * 0)) := hinv.const_mul 30
    rw [mul_zero] at this
    have h := (Real.continuous_exp.tendsto 0).comp this
    simp only [Real.exp_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp]; ring_nf
  have h3 : Tendsto (fun n => (1 - 1 / s059L n ^ 2) ^ 2) atTop (𝓝 1) := by
    have : Tendsto (fun n => (1 - (1 / s059L n) ^ 2) ^ 2) atTop (𝓝 ((1 - 0 ^ 2) ^ 2)) :=
      ((tendsto_const_nhds.sub (hinv.pow 2)).pow 2)
    norm_num at this
    refine this.congr fun n => ?_
    ring
  have h4 := (h1.add (h2.div h3 one_ne_zero))
  norm_num at h4
  have h5 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h4.inv₀ one_ne_zero)
  norm_num at h5
  refine h5.congr fun n => ?_
  simp [s154ε, one_div]

/-- **Lemma 154 at the sizes**: eventually `Pr(Ev) ≥ 1 - s154ε n` for all admissible `D, T, O`. -/
theorem s154_main : ∀ᶠ n : ℕ in atTop, ∀ D T O : Finset (Fin n), Disjoint D O →
    D.card = s154m n → (n : ℝ) - 6 * s059L n ≤ O.card →
    1 - s154ε n ≤ pr (1 / 2) (s154Ev D T O (s154v n) (s154x n)) := by
  filter_upwards [s154_facts, s154_E_ge, s154_K_le, s154_F_le] with n hf hE hK hF D T O hDO
    hDc hO
  obtain ⟨hn, hL, -, -, -, y2, y5, -, -, -, hx2, hxL, -, -, v1, vL, vlow, hn4⟩ := hf
  set L := s059L n with hLdef
  have hL0 : 0 < L := by linarith
  have hon : O.card ≤ n := by
    calc O.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  have htn : T.card ≤ n := by
    calc T.card ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  have hE' := hE T.card O.card htn hon hO
  have hF' := hF O.card hon hO
  have hxo : s154x n ≤ O.card := by
    have : L ≤ L ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have : (s154x n : ℝ) ≤ O.card := by linarith
    exact_mod_cast this
  have hq : (1 / 2 : ℝ) ^ s154v n ≤ 1 / 2 := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) v1
    simpa using this
  have hKV : ∀ V ∈ powersetCard (s154v n) D,
      (((powersetCard (s154v n) D).filter (fun V' => (V \ V').card < s131y n)).card : ℝ) ≤
        Real.exp (L / 40) := by
    intro V hV
    refine (s154_close_card hV).trans ?_
    rw [hDc]; exact hK
  have hE0 : 0 < s154E n T.card O.card := lt_of_lt_of_le (Real.exp_pos _) hE'
  have hEeq : (D.card.choose (s154v n) : ℝ) * O.card.choose (s154x n) *
      (s154π₀ n T.card (s154v n) O.card (s154x n) * s154Cc n (s154v n) (s154x n)) =
      s154E n T.card O.card := by rw [hDc, s154E]
  have hmain := s154_pr_ge (T := T) (j₀ := s131y n) (K := Real.exp (L / 40))
    (B := (2 : ℝ) ^ (s154v n - s131y n)) hDO hxo hq le_rfl hKV (by rw [hEeq]; exact hE0)
  rw [hEeq] at hmain
  refine le_trans ?_ hmain
  have hden : 0 < Real.exp (L / 40) / s154E n T.card O.card +
      s154F n (s154v n) O.card (s154x n) ((2 : ℝ) ^ (s154v n - s131y n)) /
        s154Cc n (s154v n) (s154x n) ^ 2 := by
    have h1 : 0 < Real.exp (L / 40) / s154E n T.card O.card := div_pos (Real.exp_pos _) hE0
    have h2 : 0 ≤ s154F n (s154v n) O.card (s154x n) ((2 : ℝ) ^ (s154v n - s131y n)) /
        s154Cc n (s154v n) (s154x n) ^ 2 := by
      refine div_nonneg ?_ (sq_nonneg _)
      rw [s154F]
      refine div_nonneg (by positivity) (pow_nonneg ?_ _)
      have : (1 / 2 : ℝ) ^ s154v n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    linarith
  have hKE : Real.exp (L / 40) / s154E n T.card O.card ≤ Real.exp (-(L / 40)) := by
    rw [div_le_iff₀ hE0]
    calc Real.exp (L / 40) = Real.exp (-(L / 40)) * Real.exp (L / 20) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hE' (Real.exp_pos _).le
  rw [s154ε, sub_sub_cancel]
  exact one_div_le_one_div_of_le hden (add_le_add hKE hF')

end Modal.Random
