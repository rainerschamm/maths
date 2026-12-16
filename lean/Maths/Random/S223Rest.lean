import Maths.Random.S223Ratio

/-!
# S223: the large overlaps and the first moment (the book's condition (H3))

`Rest_le`: if `f(θ) = 1 + ln θ - λθ - N₂ ln 2 ≥ 2δ` on `[θ₁, θ₂]` and `t = 2^{-k}` is small,
then for `n` in the window

  `Rest ≤ e k (k+s)^s K^s (θ₂ k)^{N₂} e^{-δk}`.

This is the book's large-overlap bound `n^{c_Q - q} k^{O(1)}/(M e^{-uλ}) → 0`, with the binomial
coefficient bounded below by Stirling (`C(n,k) ≥ (n-k)^k/k!`, `k! ≤ e √k (k/e)^k`).

`f_lower`: by concavity of `f`, `f ≥ min(f(θ₁), f(θ₂))` on `[θ₁, θ₂]`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Modal.S222 Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Dat ι}

/-- The exponent of (H3): `f(θ) = 1 + ln θ - λθ - N₂ ln 2`. -/
noncomputable def fH3 (d : Dat ι) (θ : ℝ) : ℝ := 1 + log θ - d.lam * θ - d.N2 * log 2

/-- **Concavity**: `f ≥ min(f θ₁, f θ₂)` on `[θ₁, θ₂]`. -/
lemma f_lower {θ₁ θ₂ θ : ℝ} (h0 : 0 < θ₁) (h1 : θ₁ ≤ θ) (h2 : θ ≤ θ₂) :
    min (fH3 d θ₁) (fH3 d θ₂) ≤ fH3 d θ := by
  have hc : ConcaveOn ℝ (Set.Ioi 0) (fH3 d) := by
    have hlog := strictConcaveOn_log_Ioi.concaveOn
    have hlin : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun θ => 1 - d.lam * θ - d.N2 * log 2) := by
      refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have : b = 1 - a := by linarith
      subst this
      nlinarith
    have := hlog.add hlin
    refine this.congr fun θ _ => ?_
    simp only [Pi.add_apply, fH3]; ring
  exact hc.min_le_of_mem_Icc (Set.mem_Ioi.2 h0) (Set.mem_Ioi.2 (h0.trans_le (h1.trans h2)))
    ⟨h1, h2⟩

variable {n k : ℕ} {θ₁ θ₂ : ℝ}

/-- **The large overlaps.** -/
lemma Rest_le (hw : Win (ι := ι) θ₁ θ₂ n k) {δ : ℝ}
    (hf : ∀ θ, θ₁ ≤ θ → θ ≤ θ₂ → 2 * δ ≤ fH3 d θ)
    (ht1 : (1 / 2 : ℝ) ^ k ≤ 1 / 4) (ht2 : (1 / 2 : ℝ) ^ k ≤ θ₁ / 2)
    (ht3 : (2 / θ₁ + 4 * θ₂) * (1 / 2) ^ k ≤ δ) :
    Rest d θ₁ n k ≤ exp 1 * k * ((k + Fintype.card ι : ℕ) : ℝ) ^ Fintype.card ι *
      Kc (Fintype.card ι) θ₁ ^ Fintype.card ι * (θ₂ * k) ^ d.N2 * exp (-(δ * k)) := by
  set s := Fintype.card ι
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hw.k1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hw.k1
  have hθ₁ := hw.pos
  have hkn : k ≤ n := by have := hw.big; omega
  have ht2k : t * 2 ^ k = 1 := t_mul_two_pow k
  -- `θ` and `θ'`
  set θ : ℝ := n * t / k with hθdef
  have hθ1 : θ₁ ≤ θ := by rw [hθdef, le_div_iff₀ hk]; exact hw.low
  have hθ2 : θ ≤ θ₂ := by rw [hθdef, div_le_iff₀ hk]; exact hw.up
  have hθ0 : 0 < θ := lt_of_lt_of_le hθ₁ hθ1
  have hnk : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hkn]
  set θ' : ℝ := ((n - k : ℕ) : ℝ) * t / k with hθ'def
  have hθ'e : θ' = θ - t := by
    rw [hθ'def, hθdef, hnk]; field_simp
  have hθ'1 : θ₁ / 2 ≤ θ' := by rw [hθ'e]; linarith
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by positivity) hθ'1
  -- the binomial coefficient
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hnk0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by have := hw.big; have := hw.k1; omega
    exact_mod_cast this
  have hC : ((n - k : ℕ) : ℝ) ^ k / k.factorial ≤ n.choose k := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
    gcongr
    omega
  have hfact := s093_fact_le (k := k) hw.k1
  have hsq : √(k : ℝ) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfact' : (k.factorial : ℝ) ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by
    calc (k.factorial : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := hfact
      _ ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by gcongr
  -- `2^{k²}/C(n,k) ≤ e k (e θ')^{-k}`
  have hB : (2 : ℝ) ^ (k ^ 2) / n.choose k ≤ exp 1 * k / (exp 1 * θ') ^ k := by
    have e1 : (2 : ℝ) ^ (k ^ 2) = (2 ^ k) ^ k := by rw [← pow_mul, sq]
    have e3 : exp 1 * θ' * 2 ^ k * ((k : ℝ) / exp 1) = ((n - k : ℕ) : ℝ) := by
      have h1 : θ' * k = ((n - k : ℕ) : ℝ) * t := by rw [hθ'def]; field_simp
      calc exp 1 * θ' * 2 ^ k * ((k : ℝ) / exp 1) = (θ' * k) * 2 ^ k := by field_simp
        _ = ((n - k : ℕ) : ℝ) * (t * 2 ^ k) := by rw [h1]; ring
        _ = _ := by rw [ht2k, mul_one]
    have e2 : (exp 1 * θ') ^ k * (2 : ℝ) ^ (k ^ 2) * ((k : ℝ) / exp 1) ^ k =
        ((n - k : ℕ) : ℝ) ^ k := by
      rw [e1, ← mul_pow, ← mul_pow, e3]
    have hke : (0 : ℝ) < ((k : ℝ) / exp 1) ^ k := by positivity
    have h3 : ((n - k : ℕ) : ℝ) ^ k ≤ n.choose k * (exp 1 * k * ((k : ℝ) / exp 1) ^ k) := by
      rw [div_le_iff₀ hfpos] at hC
      exact hC.trans (mul_le_mul_of_nonneg_left hfact' hch.le)
    rw [div_le_div_iff₀ hch (by positivity)]
    calc (2 : ℝ) ^ (k ^ 2) * (exp 1 * θ') ^ k
        = (exp 1 * θ') ^ k * (2 : ℝ) ^ (k ^ 2) * ((k : ℝ) / exp 1) ^ k /
          ((k : ℝ) / exp 1) ^ k := by field_simp
      _ = ((n - k : ℕ) : ℝ) ^ k / ((k : ℝ) / exp 1) ^ k := by rw [e2]
      _ ≤ n.choose k * (exp 1 * k * ((k : ℝ) / exp 1) ^ k) / ((k : ℝ) / exp 1) ^ k := by
          gcongr
      _ = exp 1 * k * n.choose k := by field_simp
  -- `n^{N₂} ≤ (θ₂ k)^{N₂} 2^{k N₂}`
  have hn : (n : ℝ) = θ * k * 2 ^ k := by
    rw [hθdef]; field_simp; rw [mul_assoc, ht2k, mul_one]
  have hnN : (n : ℝ) ^ d.N2 ≤ (θ₂ * k) ^ d.N2 * (2 ^ k) ^ d.N2 := by
    rw [hn, ← mul_pow]
    gcongr
  -- the exponent
  have hpok : 1 - t ≤ pok d k := by
    have := mul_le_of_le_one_right ht0.le (lam_le_one (d := d))
    unfold pok; rw [← htdef]; linarith
  have hpok2 : 1 / pok d k ^ 2 ≤ 1 + 4 * t := by
    have hp := pok_pos (d := d) hw.k1
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 - t) ^ 2 ≤ pok d k ^ 2 := pow_le_pow_left₀ (by linarith) hpok 2
    have h2 : 1 ≤ (1 + 4 * t) * (1 - t) ^ 2 := by
      have h5 : 0 ≤ t * (2 - 7 * t) := mul_nonneg ht0.le (by linarith)
      have h6 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    nlinarith
  have hlam0 := lam_nonneg (d := d)
  have hlam1 := lam_le_one (d := d)
  have hexp1 : d.lam * (n * t) / pok d k ^ 2 ≤ k * (d.lam * θ + 4 * t * θ₂) := by
    have e : d.lam * (n * t) / pok d k ^ 2 = k * (d.lam * θ) * (1 / pok d k ^ 2) := by
      rw [hθdef]; field_simp
    rw [e]
    have hlt : d.lam * θ ≤ θ₂ := by nlinarith
    have h0 : 0 ≤ k * (d.lam * θ) := by positivity
    calc k * (d.lam * θ) * (1 / pok d k ^ 2) ≤ k * (d.lam * θ) * (1 + 4 * t) :=
          mul_le_mul_of_nonneg_left hpok2 h0
      _ = k * (d.lam * θ + 4 * t * (d.lam * θ)) := by ring
      _ ≤ k * (d.lam * θ + 4 * t * θ₂) := by gcongr
  have hlog : log θ - 2 * t / θ₁ ≤ log θ' := by
    have h := Real.one_sub_inv_le_log_of_pos (x := θ' / θ) (by positivity)
    rw [Real.log_div hθ'0.ne' hθ0.ne', inv_div] at h
    have hne : θ - t ≠ 0 := by rw [← hθ'e]; exact hθ'0.ne'
    have : 1 - θ / θ' = -(t / θ') := by rw [hθ'e]; field_simp; ring
    rw [this] at h
    have : t / θ' ≤ 2 * t / θ₁ := by
      rw [div_le_div_iff₀ hθ'0 hθ₁]; nlinarith
    linarith
  have hfθ := hf θ hθ1 hθ2
  unfold fH3 at hfθ
  -- assemble
  have hmain : (2 : ℝ) ^ (k ^ 2) / n.choose k * exp (d.lam * (n * t) / pok d k ^ 2) *
      (2 ^ k) ^ d.N2 ≤ exp 1 * k * exp (-(δ * k)) := by
    have h2N : ((2 : ℝ) ^ k) ^ d.N2 = exp (k * (d.N2 * log 2)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      congr 1; push_cast; ring
    have heθ : (exp 1 * θ') ^ k = exp (k * (1 + log θ')) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hθ'0]
    have hB' : (2 : ℝ) ^ (k ^ 2) / n.choose k ≤ exp 1 * k * exp (-(k * (1 + log θ'))) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← heθ]; exact hB
    calc (2 : ℝ) ^ (k ^ 2) / n.choose k * exp (d.lam * (n * t) / pok d k ^ 2) * (2 ^ k) ^ d.N2
        ≤ exp 1 * k * exp (-(k * (1 + log θ'))) * exp (k * (d.lam * θ + 4 * t * θ₂)) *
          exp (k * (d.N2 * log 2)) := by
          rw [h2N]; gcongr
      _ = exp 1 * k * exp (k * (-(1 + log θ') + (d.lam * θ + 4 * t * θ₂) + d.N2 * log 2)) := by
          rw [mul_assoc (exp 1 * k), mul_assoc (exp 1 * k), ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
      _ ≤ exp 1 * k * exp (-(δ * k)) := by
          have h4 : 4 * t * θ₂ + 2 * t / θ₁ ≤ δ := by
            have e : 4 * t * θ₂ + 2 * t / θ₁ = (2 / θ₁ + 4 * θ₂) * t := by ring
            rw [e]; exact ht3
          have hX : -(1 + log θ') + (d.lam * θ + 4 * t * θ₂) + d.N2 * log 2 ≤ -δ := by
            linarith only [hfθ, hlog, h4]
          have hkX : (k : ℝ) * (-(1 + log θ') + (d.lam * θ + 4 * t * θ₂) + d.N2 * log 2) ≤
              -(δ * k) := by
            calc (k : ℝ) * (-(1 + log θ') + (d.lam * θ + 4 * t * θ₂) + d.N2 * log 2)
                ≤ k * (-δ) := mul_le_mul_of_nonneg_left hX hk.le
              _ = -(δ * k) := by ring
          have h0 : (0 : ℝ) ≤ exp 1 * k := by positivity
          exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hkX) h0
  have hK0 : 0 ≤ Kc s θ₁ := by unfold Kc; positivity
  unfold Rest
  calc ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * (n : ℝ) ^ d.N2 * 2 ^ (k ^ 2) *
        exp (d.lam * (n * t) / pok d k ^ 2) / n.choose k
      = ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * (n : ℝ) ^ d.N2 *
        ((2 : ℝ) ^ (k ^ 2) / n.choose k * exp (d.lam * (n * t) / pok d k ^ 2)) := by ring
    _ ≤ ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * ((θ₂ * k) ^ d.N2 * (2 ^ k) ^ d.N2) *
        ((2 : ℝ) ^ (k ^ 2) / n.choose k * exp (d.lam * (n * t) / pok d k ^ 2)) := by
        gcongr
    _ = ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ d.N2 *
        ((2 : ℝ) ^ (k ^ 2) / n.choose k * exp (d.lam * (n * t) / pok d k ^ 2) *
          (2 ^ k) ^ d.N2) := by ring
    _ ≤ ((k + s : ℕ) : ℝ) ^ s * Kc s θ₁ ^ s * (θ₂ * k) ^ d.N2 *
        (exp 1 * k * exp (-(δ * k))) := by
        have : 0 ≤ θ₂ := by linarith
        gcongr
    _ = _ := by ring

end Modal.S223
