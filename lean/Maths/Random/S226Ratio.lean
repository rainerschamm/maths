import Maths.Random.S226Moment

/-!
# S226: the ratio `E[Y²]/E[Y]²` in a window, and its limit

For `n` in the window `θ₁ k 2^k ≤ n ≤ θ₂ k 2^k` (`Win` of Theorem 223) the terms `T_i` of `Rr6`
are bounded in three ranges:

* `i = 0` and the small overlaps `1 ≤ i`, `2^i k² ≤ 2^k`: `T_i` (Theorem 226) `≤ T_i` (Theorem
  223, which has the extra factor `2^{i²} ≥ 1`), so Theorem 223's bounds `Tm0_le`, `Tm_mid_le`
  apply;
* the large overlaps `2^i k² > 2^k` (`Tm6_top_le`): no term `2^{i²}`, so the binomial factor
  `C(n, k-i)/C(n, k) ≤ (k/(n-k))^i ≤ (2·2^{-k}/θ₁)^i` alone pays everything:
  `T_i ≤ 2^s K^s (θ₂ k)^{N₂} B_k^k` with `B_k = 2 max(1, 2/θ₁) e^{4θ₂} 2^{N₂} k² 2^{-k} → 0`.
  This is the book's "the count `binom(n,h)` is superpolynomial": no condition like (H3).

`Rr6_le`: `Rr6 ≤ Rmaj6 k` for `k` large (`CondR6`), and `Rmaj6 → 1` (`Rmaj6_tendsto`).
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Dat6 ι} {n k : ℕ} {θ₁ θ₂ : ℝ}

/-- `t^i ≤ (k² t)^k` when `2^k < 2^i k²` (`t = 2^{-k}`). -/
lemma t_pow_le {i : ℕ} (hi : i ≤ k) (h : (2 : ℝ) ^ k < 2 ^ i * k ^ 2) :
    ((1 / 2 : ℝ) ^ k) ^ i ≤ ((k : ℝ) ^ 2 * (1 / 2) ^ k) ^ k := by
  have h1 : (2 : ℝ) ^ (k - i) ≤ k ^ 2 := by
    have e : (2 : ℝ) ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have : (0 : ℝ) < 2 ^ i := by positivity
    nlinarith
  have hb : (1 / 2 : ℝ) ^ k * 2 ^ (k - i) = (1 / 2) ^ i := by
    have : (1 / 2 : ℝ) ^ k * 2 ^ (k - i) * 2 ^ i = (1 / 2) ^ i * 2 ^ i := by
      rw [mul_assoc, ← pow_add, show k - i + i = k by omega, ← mul_pow, ← mul_pow]; norm_num
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    exact mul_right_cancel₀ h2.ne' this
  have e2 : ((1 / 2 : ℝ) ^ k) ^ i = ((1 / 2 : ℝ) ^ k) ^ k * ((2 : ℝ) ^ (k - i)) ^ k := by
    rw [← mul_pow, hb, ← pow_mul, ← pow_mul, mul_comm]
  rw [e2, mul_pow, mul_comm (((k : ℝ) ^ 2) ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) (by positivity)

/-- The base of the large overlaps. -/
noncomputable def Bk (N2 : ℕ) (θ₁ θ₂ : ℝ) (k : ℕ) : ℝ :=
  2 * max 1 (2 / θ₁) * exp (4 * θ₂) * 2 ^ N2 * ((k : ℝ) ^ 2 * (1 / 2) ^ k)

section window

variable (hw : Win (ι := ι) θ₁ θ₂ n k)
include hw

/-- **`T_i` for large overlaps** (`2^i k² > 2^k`). -/
lemma Tm6_top_le {i : ℕ} (hi : i ≤ k) (h : (2 : ℝ) ^ k < 2 ^ i * k ^ 2) :
    Tm6 e.d n k i ≤ 2 ^ Fintype.card ι * Kc (Fintype.card ι) θ₁ ^ Fintype.card ι *
      (θ₂ * k) ^ e.d.N2 * Bk e.d.N2 θ₁ θ₂ k ^ k := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k with ht
  set c : ℝ := max 1 (2 / θ₁)
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hkn : k ≤ n := by have := hw.big; omega
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by have := hw.big; have := hw.k1; omega
    exact_mod_cast this
  have hp := pok_pos (d := e.d) hw.k1
  have hp2 := pok_sq_ge (d := e.d) hw.k1
  have hq : q0 e.d k ≤ t := q0_le_t
  have hq0 := q0_nonneg (d := e.d) (k := k)
  have ht2 : t * 2 ^ k = 1 := t_mul_two_pow k
  have hθ₂ : 0 ≤ θ₂ := by
    have := hw.low; have := hw.up
    have : 0 ≤ θ₁ * k := by positivity
    nlinarith
  -- the binomial factors
  have h1 : ((k + s).choose i : ℝ) ≤ 2 ^ (k + s) := by
    exact_mod_cast Nat.choose_le_two_pow (k + s) i
  have h2 : ((n - (k + s)).choose (k - i) : ℝ) ≤ (n.choose (k - i) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - i) (Nat.sub_le _ _)
  have h3 : (n.choose (k - i) : ℝ) * ((n - k : ℕ) : ℝ) ^ i ≤ n.choose k * (k : ℝ) ^ i := by
    exact_mod_cast Modal.S207.choose_shift hkn i hi
  have h4 : ((n - (k + s)).choose (k - i) : ℝ) / n.choose k ≤ ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ i
      := by
    refine (div_le_div_of_nonneg_right h2 hch.le).trans ?_
    rw [div_pow, div_le_div_iff₀ hch (by positivity)]; linarith
  have h5 : (k : ℝ) / ((n - k : ℕ) : ℝ) ≤ (2 / θ₁) * t := by
    have hn2 : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - k) := by have := hw.big; omega
      exact_mod_cast this
    have hlow := hw.low
    rw [div_le_iff₀ hnk]
    have : (k : ℝ) * 1 ≤ (2 / θ₁) * t * ((n - k : ℕ) : ℝ) := by
      have e : (2 / θ₁) * t * ((n - k : ℕ) : ℝ) * θ₁ = 2 * (t * ((n - k : ℕ) : ℝ)) := by
        field_simp
      have h' : θ₁ * k ≤ 2 * (t * ((n - k : ℕ) : ℝ)) := by nlinarith
      nlinarith
    linarith
  have h6 : ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ i ≤ c ^ k * ((k : ℝ) ^ 2 * t) ^ k := by
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc2 : 2 / θ₁ ≤ c := le_max_right _ _
    calc ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ i ≤ ((2 / θ₁) * t) ^ i :=
          pow_le_pow_left₀ (by positivity) h5 i
      _ = (2 / θ₁) ^ i * t ^ i := mul_pow _ _ _
      _ ≤ c ^ k * ((k : ℝ) ^ 2 * t) ^ k := by
          gcongr
          · exact (pow_le_pow_left₀ (by positivity) hc2 i).trans
              (pow_le_pow_right₀ hc1 hi)
          · exact t_pow_le hi h
  -- the outside points
  have hW : (1 + q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2) ^ n ≤ exp (4 * θ₂) ^ k := by
    rw [← Real.exp_natCast_mul]
    refine (one_add_pow_le_exp (by positivity) n).trans (exp_le_exp.2 ?_)
    have hle : (1 / 2 : ℝ) ^ (k - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e1 : q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2 ≤ 4 * t := by
      rw [div_le_iff₀ (by positivity)]
      have : q0 e.d k * (1 / 2) ^ (k - i) ≤ t := by nlinarith
      nlinarith
    have hup := hw.up
    calc (n : ℝ) * (q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2) ≤ n * (4 * t) :=
          mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)
      _ = 4 * (n * t) := by ring
      _ ≤ 4 * (θ₂ * k) := by linarith
      _ = k * (4 * θ₂) := by ring
  -- the roles
  have hP := P_top_le (d := e.d) hw hi
  have hn : (n : ℝ) ^ e.d.N2 ≤ (θ₂ * k) ^ e.d.N2 * ((2 : ℝ) ^ e.d.N2) ^ k := by
    have hup : (n : ℝ) ≤ θ₂ * k * 2 ^ k := by
      have := mul_le_mul_of_nonneg_right hw.up (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rwa [mul_assoc (n : ℝ), ht2, mul_one] at this
    rw [← pow_mul, mul_comm e.d.N2 k, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hup _
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; positivity
  unfold Tm6
  simp only
  have hc0 : 0 ≤ c := le_trans zero_le_one (le_max_left _ _)
  calc ((k + s).choose i : ℝ) * ((n - (k + s)).choose (k - i) : ℝ) / n.choose k *
        (1 + q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2) ^ n *
        ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (e.d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ))
      = ((k + s).choose i : ℝ) * (((n - (k + s)).choose (k - i) : ℝ) / n.choose k) *
        (1 + q0 e.d k * (1 / 2) ^ (k - i) / pok e.d k ^ 2) ^ n *
        ∏ j : ι, (1 + ((k + s : ℕ) : ℝ) * 2 ^ (e.d.cnt j * i + s) / ((n - (k + s) : ℕ) : ℝ)) := by
        ring
    _ ≤ 2 ^ (k + s) * (c ^ k * ((k : ℝ) ^ 2 * t) ^ k) * exp (4 * θ₂) ^ k *
        (Kc s θ₁ ^ s * ((θ₂ * k) ^ e.d.N2 * ((2 : ℝ) ^ e.d.N2) ^ k)) := by
        gcongr
        · exact h4.trans h6
        · exact hP.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = _ := by
        unfold Bk; rw [pow_add]
        simp only [mul_pow]; ring

end window

/-! ## The sum of the terms and the majorant -/

/-- The majorant of the ratio. -/
noncomputable def Rmaj6 (s N2 : ℕ) (θ₁ θ₂ : ℝ) (k : ℕ) : ℝ :=
  (exp (4 * θ₂ * k * (1 / 2) ^ k) * (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s +
    exp (4 * θ₂) * 2 ^ (s + 1) * (2 * (2 ^ s * (4 / (θ₁ * k)))) +
    (k + 1) * (2 ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ N2 * Bk N2 θ₁ θ₂ k)) /
  (1 - 2 * (k + s) * (1 / 2) ^ k)

/-- The conditions on `k` (all hold for large `k`). -/
structure CondR6 (s N2 : ℕ) (θ₁ θ₂ : ℝ) (k : ℕ) : Prop where
  c : 2 ^ (s + 2) ≤ θ₁ * k ^ 2
  x : 2 ^ s * (4 / (θ₁ * k)) ≤ 1 / 2
  t1 : (1 / 2 : ℝ) ^ k ≤ 1 / 4
  b : 2 * (k + s) * (1 / 2 : ℝ) ^ k ≤ 1 / 2
  B : Bk N2 θ₁ θ₂ k ≤ 1

/-- **The ratio at one size.** -/
theorem Rr6_le (hw : Win (ι := ι) θ₁ θ₂ n k) (hc : CondR6 (Fintype.card ι) e.d.N2 θ₁ θ₂ k) :
    Rr6 e.d n k ≤ Rmaj6 (Fintype.card ι) e.d.N2 θ₁ θ₂ k := by
  classical
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k
  set x : ℝ := 2 ^ s * (4 / (θ₁ * k))
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hθ := hw.pos
  have hθ₂ : 0 ≤ θ₂ := by
    have := hw.low; have := hw.up
    have : 0 ≤ θ₁ * k := by positivity
    nlinarith
  have hx0 : 0 ≤ x := by positivity
  have hTnn : ∀ i, 0 ≤ Tm6 e.d n k i := fun i => Tm6_nonneg n k i hw.k1
  have hB0 : 0 ≤ Bk e.d.N2 θ₁ θ₂ k := by
    unfold Bk
    have : 0 ≤ max 1 (2 / θ₁) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; positivity
  set top : ℝ := 2 ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ e.d.N2 * Bk e.d.N2 θ₁ θ₂ k
  have htop0 : 0 ≤ top := by positivity
  have hsplit := sum_union3_le {0}
    ((range (k + 1)).filter fun i => 1 ≤ i ∧ (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k)
    ((range (k + 1)).filter fun i => (2 : ℝ) ^ k < 2 ^ i * k ^ 2) (range (k + 1)) (Tm6 e.d n k)
    hTnn (by
      intro i hi
      simp only [mem_union, mem_singleton, mem_filter]
      by_cases h0 : i = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hL : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k
        · exact Or.inl (Or.inr ⟨hi, by omega, hL⟩)
        · exact Or.inr ⟨hi, lt_of_not_ge hL⟩)
  have hsum : ∑ i ∈ range (k + 1), Tm6 e.d n k i ≤
      exp (4 * θ₂ * k * t) * (1 + 2 ^ (s + 2) * t / θ₁) ^ s +
        exp (4 * θ₂) * 2 ^ (s + 1) * (2 * x) + (k + 1) * top := by
    refine hsplit.trans ?_
    rw [sum_singleton]
    refine add_le_add (add_le_add ((Tm6_le_Tm n k 0 hw.k1).trans (Tm0_le (d := e.d) hw)) ?_) ?_
    · have hmid : ∀ i ∈ (range (k + 1)).filter (fun i => 1 ≤ i ∧ (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k),
          Tm6 e.d n k i ≤ exp (4 * θ₂) * 2 ^ (s + 1) * (if 1 ≤ i then x ^ i else 0) := by
        intro i hi
        obtain ⟨hi1, hi2, hi3⟩ := mem_filter.1 hi
        rw [if_pos hi2]
        exact (Tm6_le_Tm n k i hw.k1).trans
          (Tm_mid_le (d := e.d) hw (by rw [mem_range] at hi1; omega) hi3 hc.c)
      refine (Finset.sum_le_sum hmid).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i ∈ (range (k + 1)).filter (fun i => 1 ≤ i ∧ (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k),
            (if 1 ≤ i then x ^ i else 0)
          ≤ ∑ i ∈ range (k + 1), (if 1 ≤ i then x ^ i else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
              split_ifs <;> positivity
        _ = x * ∑ i ∈ range k, x ^ i := by
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp only [Nat.le_add_left, ↓reduceIte, Nat.one_le_iff_ne_zero, ne_eq,
              not_true_eq_false, add_zero]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ x * 2 := mul_le_mul_of_nonneg_left (geom_le2 hx0 hc.x k) hx0
        _ = 2 * x := by ring
    · have htop : ∀ i ∈ (range (k + 1)).filter (fun i => (2 : ℝ) ^ k < 2 ^ i * k ^ 2),
          Tm6 e.d n k i ≤ top := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        have hik : i ≤ k := by rw [mem_range] at hi1; omega
        refine (Tm6_top_le (e := e) hw hik hi2).trans ?_
        have hBk : Bk e.d.N2 θ₁ θ₂ k ^ k ≤ Bk e.d.N2 θ₁ θ₂ k := by
          calc Bk e.d.N2 θ₁ θ₂ k ^ k ≤ Bk e.d.N2 θ₁ θ₂ k ^ 1 :=
                pow_le_pow_of_le_one hB0 hc.B hw.k1
            _ = _ := pow_one _
        exact mul_le_mul_of_nonneg_left hBk (by positivity)
      refine (Finset.sum_le_sum htop).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ htop0
      have := card_le_card (filter_subset (fun i => (2 : ℝ) ^ k < 2 ^ i * k ^ 2) (range (k + 1)))
      rw [card_range] at this
      exact_mod_cast this
  -- the denominator
  have hpok : 1 - t ≤ pok e.d k := by
    have := mul_le_of_le_one_right ht0.le (lam_le_one (d := e.d))
    unfold pok; linarith
  have hden : 1 - 2 * (k + s) * t ≤ pok e.d k ^ (2 * (k + s)) := by
    have h1 : 1 + ((2 * (k + s) : ℕ) : ℝ) * (-t) ≤ (1 + -t) ^ (2 * (k + s)) :=
      one_add_mul_le_pow (by linarith [hc.t1]) _
    have h2 : (1 - t) ^ (2 * (k + s)) ≤ pok e.d k ^ (2 * (k + s)) :=
      pow_le_pow_left₀ (by linarith [hc.t1]) hpok _
    push_cast at h1
    rw [← sub_eq_add_neg] at h1
    linarith
  have hden0 : 0 < 1 - 2 * (k + s) * t := by linarith [hc.b]
  have hnum0 : 0 ≤ ∑ i ∈ range (k + 1), Tm6 e.d n k i := Finset.sum_nonneg fun i _ => hTnn i
  unfold Rr6 Rmaj6
  calc (∑ i ∈ range (k + 1), Tm6 e.d n k i) / pok e.d k ^ (2 * (k + s))
      ≤ (∑ i ∈ range (k + 1), Tm6 e.d n k i) / (1 - 2 * (k + s) * t) :=
        div_le_div_of_nonneg_left hnum0 hden0 hden
    _ ≤ _ := by
        gcongr

/-! ## The limit -/

lemma tendsto_Bk (N2 : ℕ) (θ₁ θ₂ : ℝ) : Tendsto (Bk N2 θ₁ θ₂) atTop (𝓝 0) := by
  have := (tendsto_kt 2).const_mul (2 * max 1 (2 / θ₁) * exp (4 * θ₂) * 2 ^ N2)
  rw [mul_zero] at this
  exact this.congr fun k => by unfold Bk; ring

lemma Rmaj6_tendsto (s N2 : ℕ) (θ₁ θ₂ : ℝ) :
    Tendsto (Rmaj6 s N2 θ₁ θ₂) atTop (𝓝 1) := by
  have h1 := tendsto_kt 1
  simp only [pow_one] at h1
  have ht := tendsto_t
  have hA : Tendsto (fun k : ℕ => exp (4 * θ₂ * k * (1 / 2) ^ k) *
      (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s) atTop (𝓝 1) := by
    have e1 : Tendsto (fun k : ℕ => exp (4 * θ₂ * k * (1 / 2) ^ k)) atTop (𝓝 1) := by
      have := (h1.const_mul (4 * θ₂))
      rw [mul_zero] at this
      have h := (continuous_exp.tendsto 0).comp this
      rw [exp_zero] at h
      exact h.congr fun k => by simp only [Function.comp]; ring_nf
    have e2 : Tendsto (fun k : ℕ => (1 + 2 ^ (s + 2) * (1 / 2) ^ k / θ₁) ^ s) atTop (𝓝 1) := by
      have := ((ht.const_mul (2 ^ (s + 2))).div_const θ₁).const_add 1
      rw [mul_zero, zero_div, add_zero] at this
      have h := this.pow s
      rw [one_pow] at h
      exact h.congr fun k => by ring
    simpa using e1.mul e2
  have hB : Tendsto (fun k : ℕ => exp (4 * θ₂) * 2 ^ (s + 1) *
      (2 * (2 ^ s * (4 / (θ₁ * k))))) atTop (𝓝 0) := by
    have := (tendsto_inv_k (4 / θ₁)).const_mul (exp (4 * θ₂) * 2 ^ (s + 1) * (2 * 2 ^ s))
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    by_cases hθ : θ₁ = 0
    · simp [hθ]
    field_simp
  have hC : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (2 ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ N2 *
      Bk N2 θ₁ θ₂ k)) atTop (𝓝 0) := by
    set C : ℝ := 2 ^ s * Kc s θ₁ ^ s * θ₂ ^ N2 * (2 * max 1 (2 / θ₁) * exp (4 * θ₂) * 2 ^ N2)
    have := ((tendsto_kt (N2 + 3)).add (tendsto_kt (N2 + 2))).const_mul C
    rw [add_zero, mul_zero] at this
    refine this.congr fun k => ?_
    simp only [C, Bk, mul_pow]
    ring
  have hD : Tendsto (fun k : ℕ => 1 - 2 * ((k : ℝ) + s) * (1 / 2) ^ k) atTop (𝓝 1) := by
    have := ((h1.const_mul 2).add (ht.const_mul (2 * (s : ℝ))))
    rw [mul_zero, mul_zero, add_zero] at this
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rw [sub_zero] at h
    exact h.congr fun k => by ring
  have := ((hA.add hB).add hC).div hD one_ne_zero
  rw [add_zero, add_zero, div_one] at this
  exact this.congr fun k => rfl

/-- The conditions hold for large `k`. -/
lemma condR6_eventually (s N2 : ℕ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) :
    ∀ᶠ k in atTop, CondR6 s N2 θ₁ θ₂ k := by
  have ht := tendsto_t
  have h1 := tendsto_kt 1
  simp only [pow_one] at h1
  have hk := tendsto_natCast_atTop_atTop (R := ℝ)
  have e1 : ∀ᶠ k : ℕ in atTop, max 1 (2 ^ (s + 2) / θ₁) ≤ (k : ℝ) := hk.eventually_ge_atTop _
  have e2 : ∀ᶠ k : ℕ in atTop, 2 ^ s * 4 / θ₁ / k ≤ 1 / 2 :=
    (tendsto_inv_k (2 ^ s * 4 / θ₁)).eventually (ge_mem_nhds (by norm_num))
  have e4 : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ k ≤ 1 / 4 :=
    ht.eventually (ge_mem_nhds (by positivity))
  have e6 : ∀ᶠ k : ℕ in atTop, 2 * ((k : ℝ) * (1 / 2) ^ k) + 2 * s * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    have := (h1.const_mul 2).add (ht.const_mul (2 * (s : ℝ)))
    rw [mul_zero, mul_zero, add_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have e7 : ∀ᶠ k : ℕ in atTop, Bk N2 θ₁ θ₂ k ≤ 1 :=
    (tendsto_Bk N2 θ₁ θ₂).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [e1, e2, e4, e6, e7] with k hk1 hk2 hk4 hk6 hk7
  have hkk1 : (1 : ℝ) ≤ k := le_trans (le_max_left _ _) hk1
  have hkk2 : 2 ^ (s + 2) / θ₁ ≤ (k : ℝ) := le_trans (le_max_right _ _) hk1
  refine ⟨?_, ?_, hk4, ?_, hk7⟩
  · rw [div_le_iff₀ hθ₁] at hkk2
    have : (k : ℝ) * θ₁ ≤ k * θ₁ * k := le_mul_of_one_le_right (by positivity) hkk1
    nlinarith
  · have hk0 : (0 : ℝ) < k := by linarith
    calc (2 : ℝ) ^ s * (4 / (θ₁ * k)) = 2 ^ s * 4 / θ₁ / k := by field_simp
      _ ≤ 1 / 2 := hk2
  · linarith

end Modal.S226
