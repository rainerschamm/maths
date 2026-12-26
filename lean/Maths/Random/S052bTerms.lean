import Maths.Random.S054First

/-!
# Theorem 52(b) in the book's form, part 1: one term `(k, c)` of the first moment

Notation of the book's proof of Theorem 52(b) (monograph, chapter 6, `thm:type-E`):
`q = 1 - p`, `ℓ = log (1/q)`, `n = q^{-L}`, `U = n q^k = γ L`, `μ = n q^c = β L`,
`h(r; M) = r (1 + log M - log r)` (`s054h`). The term `(k, c)` of the sum of Proposition 30 is
`a_k b_{k,c} w_{k,c}` with `a_k = C(n,k) q^{k²}`, `b_{k,c}` the binomial probability
`s054bin (n - k) (q^k) c` and `w_{k,c} = (1 - q^c)^n D_{k,c}` (`s054D`).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s052bb_h_cmp`: `h(r; M) ≤ h(L; M) + (L - r)(log L - log M)` for `r, L > 0` (the book's
  comparison of `h(k; U_k)` and `h(c; U_k)` with `h(L; U_k)`, here for every `r`).
* `s052bb_pair`: `h(L; U) + h(c; U) - U ≤ L (1 + log 2) + (c - L)/2` for all `L, c, U > 0`.
* `s052bb_main_term` (the book's Step 5 at one `(k, c)`): for `1 ≤ k ≤ L` and
  `L - X < c ≤ L` the term is at most
  `exp (L (Φ₁(γ) + G(β)) + E) + exp (L Φ₁(γ) + E - L²)`,
  `E = (log L)²/(4ℓ) + 2 X log L + 1/ℓ`, under explicit conditions on `X` and `L`.
* `s052bb_high_term` (the book's Step 4, `c > L`, `2c ≤ n`): the term is at most
  `a_k b_{k,c} exp (-(n/2) q^{⌈L/2⌉}) + exp (B - (c - L))`,
  `B = L (1 + log 2) + (log L)²/(4ℓ) + 1/ℓ + (L/2)(1 - log (L/2))`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S052bB

open Modal.S054 Finset

/-! ## Real-variable lemmas -/

/-- `h(r; M) ≤ h(L; M) + (L - r)(log L - log M)`. -/
lemma s052bb_h_cmp {r L M : ℝ} (hr : 0 < r) (hL : 0 < L) :
    s054h r M ≤ s054h L M + (L - r) * (Real.log L - Real.log M) := by
  unfold s054h
  have h1 := s054_mul_log_sub_le hL hr
  nlinarith [h1]

/-- `d (a - ℓ d) ≤ a² / (4 ℓ)`. -/
lemma s052bb_quad {d a ℓ : ℝ} (hℓ : 0 < ℓ) : d * (a - ℓ * d) ≤ a ^ 2 / (4 * ℓ) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - 2 * ℓ * d)]

/-- `h(L; U) + h(c; U) - U ≤ L (1 + log 2) + (c - L)/2`. -/
lemma s052bb_pair {L c U : ℝ} (hL : 0 < L) (hc : 0 < c) (hU : 0 < U) :
    s054h L U + s054h c U - U ≤ L * (1 + Real.log 2) + (c - L) / 2 := by
  unfold s054h
  have hLc : 0 < L + c := by linarith
  have h1 := s054_mul_log_sub_le hU hLc
  have h2 := s054_mul_log_sub_le hLc hc
  have h3 := s054_mul_log_sub_le hLc (by linarith : (0 : ℝ) < 2 * L)
  have e : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hL.ne'
  rw [e] at h3
  nlinarith [h1, h2, h3]

/-- `Φ₁ ≤ 2 log 2`. -/
lemma s052bb_Φ1_le {γ : ℝ} (hγ : 0 < γ) : s054Φ1 γ ≤ 2 * Real.log 2 := by
  unfold s054Φ1
  have := s054_mul_log_sub_le hγ (by norm_num : (0 : ℝ) < 2)
  linarith

/-- The book's `G`: `Φ₂(β)` for `β ≤ 1`, `-β` for `β ≥ 1` (the same definition as
`Modal.S052P.s052G`, which lies downstream; equal by `s052bbG_eq` in `S052bBook`). -/
noncomputable def s052bbG (β : ℝ) : ℝ := if β ≤ 1 then s054Φ2 β else -β

/-- For `β ≥ 1 - X/L` with `2 X ≤ L`: `-β L ≤ L G(β) + 2 X² / L`. -/
lemma s052bb_G_lower {L β X : ℝ} (hL : 0 < L) (hXL : 2 * X ≤ L)
    (hβ : L - X ≤ β * L) : -(β * L) ≤ L * s052bbG β + 2 * X ^ 2 / L := by
  unfold s052bbG
  have hq : 0 ≤ 2 * X ^ 2 / L := by positivity
  split_ifs with h1
  · unfold s054Φ2
    have hβh : 1 / 2 ≤ β := by
      by_contra h
      push Not at h
      nlinarith
    have hβ0 : 0 < β := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos hβ0
    -- `0 ≤ L (1 - β) ≤ X`
    have ht0 : 0 ≤ L * (1 - β) := mul_nonneg hL.le (by linarith)
    have ht1 : L * (1 - β) ≤ X := by nlinarith
    have hsq : (L * (1 - β)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    -- `L (1 - β)² / β ≤ 2 L (1 - β)² ≤ 2 X² / L`
    have hinv : β⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
    have hk : L * (1 + Real.log β - 2 * β) + β * L ≥ -(2 * L * (1 - β) ^ 2) := by
      have e1 : L * (1 + Real.log β - 2 * β) + β * L = L * (1 + Real.log β - β) := by ring
      rw [e1]
      have h2 : 1 + Real.log β - β ≥ 2 - β⁻¹ - β := by linarith
      have h3 : 2 - β⁻¹ - β = -((1 - β) ^ 2 * β⁻¹) := by field_simp; ring
      have h4 : (1 - β) ^ 2 * β⁻¹ ≤ (1 - β) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      nlinarith
    have hk2 : 2 * L * (1 - β) ^ 2 ≤ 2 * X ^ 2 / L := by
      rw [le_div_iff₀ hL]
      nlinarith
    linarith
  · linarith

/-! ## One term in the main range -/

lemma s052bb_mu_eq {q : ℝ} (hq0 : 0 < q) {n : ℕ} {L : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (c : ℕ) :
    (n : ℝ) * q ^ c = Real.exp (-Real.log q * (L - c)) := by
  rw [hnL, s054_qpow hq0, ← Real.exp_add]; ring_nf

lemma s052bb_w_le_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) :
    (1 - q ^ c) ^ n * s054D q n k c ≤ Real.exp (-((n : ℝ) * q ^ c)) := by
  have hc1 : q ^ c ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have he0 : 0 ≤ (1 - q ^ c) ^ n := pow_nonneg (by linarith) _
  calc (1 - q ^ c) ^ n * s054D q n k c ≤ (1 - q ^ c) ^ n :=
        mul_le_of_le_one_right he0 (s054D_le_one hq0 hq1 n k c)
    _ ≤ Real.exp (-((n : ℝ) * q ^ c)) := by
        have := s054_one_sub_pow_le hc1 n
        simpa [mul_comm] using this

lemma s052bb_w_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k c : ℕ) :
    0 ≤ (1 - q ^ c) ^ n * s054D q n k c :=
  mul_nonneg (pow_nonneg (by linarith [pow_le_one₀ hq0.le hq1.le (n := c)]) _)
    (s054D_nonneg hq0 hq1 n k c)

/-- `a_k b_{k,c} ≤ exp (h(k; U) + h(c; U) - U + 1/ℓ)`, with
`h(k; U) ≤ h(L; U) + (log L)²/(4ℓ)`. -/
lemma s052bb_ab_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c : ℕ} {L : ℝ} (hL : 0 < L)
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c ≤
      Real.exp (s054h L ((n : ℝ) * q ^ k) + Real.log L ^ 2 / (4 * -Real.log q) +
        s054h c ((n : ℝ) * q ^ k) - (n : ℝ) * q ^ k + 1 / (-Real.log q)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine (s054_ab_le hq0 hq1 hn hk hc).trans (Real.exp_le_exp.2 ?_)
  have h1 := s052bb_h_cmp (M := (n : ℝ) * q ^ k) hk0 hL
  have hU := s052bb_mu_eq hq0 hnL k
  have hlogU : Real.log ((n : ℝ) * q ^ k) = -Real.log q * (L - k) := by
    rw [hU, Real.log_exp]
  rw [hlogU] at h1
  have h2 := s052bb_quad (d := L - k) (a := Real.log L) hl
  have e : (L - k) * (Real.log L - -Real.log q * (L - k)) =
      (L - k) * (Real.log L - -Real.log q * (L - k)) := rfl
  linarith

/-- `2 h(L; U) - U = L Φ₁(U / L)`. -/
lemma s052bb_two_h {L U : ℝ} (hL : 0 < L) (hU : 0 < U) :
    2 * s054h L U - U = L * s054Φ1 (U / L) := by
  have e : U = U / L * L := by field_simp
  conv_lhs => rw [e]
  rw [s054h_scale hL (div_pos hU hL)]
  unfold s054Φ1
  ring

/-- `h(L; μ) - 2 μ = L Φ₂(μ / L)`. -/
lemma s052bb_h_two {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    s054h L μ - 2 * μ = L * s054Φ2 (μ / L) := by
  have e : μ = μ / L * L := by field_simp
  conv_lhs => rw [e]
  rw [s054h_scale hL (div_pos hμ hL)]
  unfold s054Φ2
  ring

/-- `E = (log L)²/(4ℓ) + 2 X log L + 1/ℓ`. -/
noncomputable def s052bbE (q L X : ℝ) : ℝ :=
  Real.log L ^ 2 / (4 * -Real.log q) + 2 * X * Real.log L + 1 / (-Real.log q)

/-- **One term in the main range** (`1 ≤ k ≤ L`, `L - X < c ≤ L`). -/
lemma s052bb_main_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c : ℕ} {L X : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c)
    (hkL : (k : ℝ) ≤ L) (hcX : L - X < c) (hcL : (c : ℝ) ≤ L)
    (hL1 : 1 ≤ L) (hX1 : 1 ≤ X) (hXL : 2 * X ≤ L) (hXlog : 2 * X ≤ L * Real.log L)
    (hj : 2 * L ^ 2 ≤ Real.exp (-Real.log q * (X - 1))) (hn2 : 2 * L ≤ n) :
    (n.choose k : ℝ) * q ^ (k ^ 2) *
        (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤
      Real.exp (L * (s054Φ1 ((n : ℝ) * q ^ k / L) + s052bbG ((n : ℝ) * q ^ c / L)) +
        s052bbE q L X) +
      Real.exp (L * s054Φ1 ((n : ℝ) * q ^ k / L) + s052bbE q L X - L ^ 2) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  set U := (n : ℝ) * q ^ k with hUdef
  set μ := (n : ℝ) * q ^ c with hμdef
  have hU := s052bb_mu_eq hq0 hnL k
  have hμ := s052bb_mu_eq hq0 hnL c
  rw [← hUdef] at hU
  rw [← hμdef] at hμ
  have hU1 : 1 ≤ U := by
    rw [hU, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hμ1 : 1 ≤ μ := by
    rw [hμ, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  have hU0 : 0 < U := by linarith
  have hμ0 : 0 < μ := by linarith
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogμ : 0 ≤ Real.log μ := Real.log_nonneg hμ1
  -- the factor `a_k b_{k,c}`
  have hab := s052bb_ab_le hq0 hq1 hL0 hnL hn hk hc
  rw [← hUdef] at hab
  have hcU := s052bb_h_cmp (M := U) hc0 hL0
  have hcU2 : (L - c) * (Real.log L - Real.log U) ≤ X * Real.log L := by
    have h1 : (L - c) * (Real.log L - Real.log U) ≤ (L - c) * Real.log L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (L - c) * Real.log L ≤ X * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlogL
    linarith
  have h2h := s052bb_two_h hL0 hU0
  set A := L * s054Φ1 (U / L) + Real.log L ^ 2 / (4 * -Real.log q) + X * Real.log L +
    1 / (-Real.log q) with hA
  have hab2 : (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c ≤ Real.exp A :=
    hab.trans (Real.exp_le_exp.2 (by rw [hA]; linarith))
  -- the factor `w`
  set w := (1 - q ^ c) ^ n * s054D q n k c with hw
  have hw0 : 0 ≤ w := s052bb_w_nonneg hq0 hq1 n k c
  have hXlog' : 2 * X ^ 2 / L ≤ X * Real.log L := by
    rw [div_le_iff₀ hL0]; nlinarith
  have hwle : w ≤ Real.exp (L * s052bbG (μ / L) + X * Real.log L) + Real.exp (-L ^ 2) := by
    obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, j0 = ⌈L - X⌉₊ := ⟨_, rfl⟩
    have hj0a : L - X ≤ j0 := by rw [hj0]; exact Nat.le_ceil _
    have hj0b : (j0 : ℝ) < L - X + 1 := by rw [hj0]; exact Nat.ceil_lt_add_one (by linarith)
    have hj01 : 1 ≤ j0 := by
      have : (0 : ℝ) < j0 := by linarith
      exact_mod_cast this
    by_cases hcase : (j0 : ℝ) ≤ μ
    · have h1 : w ≤ Real.exp (-μ) := s052bb_w_le_exp hq0 hq1 n k c
      have hβ : L - X ≤ μ / L * L := by
        rw [div_mul_cancel₀ _ hL0.ne']; linarith
      have h2 := s052bb_G_lower hL0 hXL hβ
      rw [div_mul_cancel₀ _ hL0.ne'] at h2
      have h3 : Real.exp (-μ) ≤ Real.exp (L * s052bbG (μ / L) + X * Real.log L) :=
        Real.exp_le_exp.2 (by linarith)
      have := Real.exp_pos (-L ^ 2)
      linarith
    · push Not at hcase
      have h2c : 2 * c ≤ n := by
        have : (2 * c : ℝ) ≤ n := by linarith
        exact_mod_cast this
      have h1 := s054_eD_le hq0 hq1 (k := k) hn hj01 h2c hcase.le
      rw [← hμdef, ← hw] at h1
      -- the small classes `P`
      have hν : 2 * L ^ 2 ≤ (n : ℝ) * q ^ j0 := by
        rw [s052bb_mu_eq hq0 hnL j0]
        refine hj.trans (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_left (by linarith) hl.le
      have h3 : Real.exp (-((n : ℝ) / 2 * q ^ j0)) ≤ Real.exp (-L ^ 2) :=
        Real.exp_le_exp.2 (by linarith)
      -- the classes `P` of about `L` points
      have hj00 : (0 : ℝ) < j0 := by exact_mod_cast hj01
      have h4 := s052bb_h_cmp (M := μ) hj00 hL0
      have h5 : (L - j0) * (Real.log L - Real.log μ) ≤ X * Real.log L := by
        have h6 : (L - j0) * (Real.log L - Real.log μ) ≤ (L - j0) * Real.log L :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h7 : (L - j0) * Real.log L ≤ X * Real.log L :=
          mul_le_mul_of_nonneg_right (by linarith) hlogL
        linarith
      have hβ1 : μ / L ≤ 1 := by rw [div_le_one hL0]; linarith
      have hG : s052bbG (μ / L) = s054Φ2 (μ / L) := by unfold s052bbG; simp [hβ1]
      have h8 := s052bb_h_two hL0 hμ0
      have h9 : Real.exp (s054h j0 μ - 2 * μ) ≤
          Real.exp (L * s052bbG (μ / L) + X * Real.log L) :=
        Real.exp_le_exp.2 (by rw [hG]; linarith)
      linarith
  -- together
  have hE : A + X * Real.log L = L * s054Φ1 (U / L) + s052bbE q L X := by
    rw [hA]; unfold s052bbE; ring
  have hE2 : A ≤ L * s054Φ1 (U / L) + s052bbE q L X := by
    rw [hA]; unfold s052bbE; nlinarith
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * (s054bin (n - k) (q ^ k) c * w)
      = (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c * w := by ring
    _ ≤ Real.exp A * (Real.exp (L * s052bbG (μ / L) + X * Real.log L) + Real.exp (-L ^ 2)) :=
        mul_le_mul hab2 hwle hw0 (Real.exp_pos _).le
    _ = Real.exp (A + X * Real.log L + L * s052bbG (μ / L)) + Real.exp (A - L ^ 2) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        rw [hE]
        refine add_le_add (Real.exp_le_exp.2 (le_of_eq (by ring)))
          (Real.exp_le_exp.2 (by linarith))

/-! ## One term with `c > L` -/

/-- `B = L (1 + log 2) + (log L)²/(4ℓ) + 1/ℓ + (L/2)(1 - log (L/2))`. -/
noncomputable def s052bbB (q L : ℝ) : ℝ :=
  L * (1 + Real.log 2) + Real.log L ^ 2 / (4 * -Real.log q) + 1 / (-Real.log q) +
    L / 2 * (1 - Real.log (L / 2))

/-- **One term with `c > L` and `2c ≤ n`.** -/
lemma s052bb_high_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k c : ℕ} {L : ℝ}
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L)) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcL : L < c) (h2c : 2 * c ≤ n) (hL0 : 0 < L) (hLe : 1 ≤ Real.log (L / 2))
    (hLl : 3 ≤ L * -Real.log q) :
    (n.choose k : ℝ) * q ^ (k ^ 2) *
        (s054bin (n - k) (q ^ k) c * ((1 - q ^ c) ^ n * s054D q n k c)) ≤
      (n.choose k : ℝ) * q ^ (k ^ 2) * (s054bin (n - k) (q ^ k) c *
        Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1))))) +
      Real.exp (s052bbB q L - (c - L)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) < c := by linarith
    exact_mod_cast this
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  set U := (n : ℝ) * q ^ k with hUdef
  set μ := (n : ℝ) * q ^ c with hμdef
  have hU := s052bb_mu_eq hq0 hnL k
  have hμ := s052bb_mu_eq hq0 hnL c
  rw [← hUdef] at hU
  rw [← hμdef] at hμ
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hμ0 : 0 < μ := by rw [hμ]; exact Real.exp_pos _
  have hμ1 : μ ≤ 1 := by
    rw [hμ, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith)
  obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, j1 = ⌈L / 2⌉₊ := ⟨_, rfl⟩
  have hj1a : L / 2 ≤ j1 := by rw [hj1]; exact Nat.le_ceil _
  have hj1b : (j1 : ℝ) < L / 2 + 1 := by rw [hj1]; exact Nat.ceil_lt_add_one (by linarith)
  have hj11 : 1 ≤ j1 := by
    have : (0 : ℝ) < j1 := by linarith
    exact_mod_cast this
  have hj10 : (0 : ℝ) < j1 := by exact_mod_cast hj11
  have hμj : μ ≤ j1 := by
    have : (1 : ℝ) ≤ j1 := by exact_mod_cast hj11
    linarith
  have hD := s054_eD_le hq0 hq1 (k := k) hn hj11 h2c hμj
  rw [← hμdef] at hD
  set w := (1 - q ^ c) ^ n * s054D q n k c with hw
  have hw0 : 0 ≤ w := s052bb_w_nonneg hq0 hq1 n k c
  -- the first part of `w`
  have hsm : Real.exp (-((n : ℝ) / 2 * q ^ j1)) ≤
      Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1)))) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : (n : ℝ) / 2 * q ^ j1 = 1 / 2 * ((n : ℝ) * q ^ j1) := by ring
    rw [h1, s052bb_mu_eq hq0 hnL j1]
    have h2 : Real.exp (-Real.log q * (L / 2 - 1)) ≤ Real.exp (-Real.log q * (L - j1)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hl.le)
    linarith
  -- the second part: `a_k b_{k,c} exp (h(j₁; μ) - 2μ) ≤ exp (B - (c - L))`
  have hab := s052bb_ab_le hq0 hq1 hL0 hnL hn hk hc1
  rw [← hUdef] at hab
  have hpair := s052bb_pair hL0 hc0 hU0
  have hlogμ : Real.log μ = -Real.log q * (L - c) := by rw [hμ, Real.log_exp]
  have hhj : s054h j1 μ - 2 * μ ≤
      L / 2 * (1 - Real.log (L / 2)) - L / 2 * -Real.log q * (c - L) := by
    unfold s054h
    rw [hlogμ]
    have hlj : Real.log (L / 2) ≤ Real.log j1 := Real.log_le_log (by linarith) hj1a
    have h1 : (j1 : ℝ) * (1 - Real.log j1) ≤ L / 2 * (1 - Real.log (L / 2)) := by
      have h2 : (j1 : ℝ) * (1 - Real.log j1) ≤ j1 * (1 - Real.log (L / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hj10.le
      have h3 : (j1 : ℝ) * (1 - Real.log (L / 2)) ≤ L / 2 * (1 - Real.log (L / 2)) :=
        mul_le_mul_of_nonpos_right hj1a (by linarith)
      linarith
    have h4 : (j1 : ℝ) * (-Real.log q * (L - c)) ≤ L / 2 * (-Real.log q * (L - c)) :=
      mul_le_mul_of_nonpos_right hj1a (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith))
    nlinarith
  have hsum : s054h L U + Real.log L ^ 2 / (4 * -Real.log q) + s054h c U - U +
      1 / (-Real.log q) + (s054h j1 μ - 2 * μ) ≤ s052bbB q L - (c - L) := by
    unfold s052bbB
    have h5 : L / 2 * -Real.log q * (c - L) ≥ 3 / 2 * (c - L) := by nlinarith
    linarith
  have hb0 := s054bin_nonneg (n - k) (pow_nonneg hq0.le k) (pow_le_one₀ hq0.le hq1.le) c
  have ha0 := s054_a_nonneg hq0 n k
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * (s054bin (n - k) (q ^ k) c * w)
      ≤ (n.choose k : ℝ) * q ^ (k ^ 2) * (s054bin (n - k) (q ^ k) c *
          (Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1)))) +
            Real.exp (s054h j1 μ - 2 * μ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb0) ha0
        linarith
    _ = (n.choose k : ℝ) * q ^ (k ^ 2) * (s054bin (n - k) (q ^ k) c *
          Real.exp (-(1 / 2 * Real.exp (-Real.log q * (L / 2 - 1))))) +
        (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c *
          Real.exp (s054h j1 μ - 2 * μ) := by ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc (n.choose k : ℝ) * q ^ (k ^ 2) * s054bin (n - k) (q ^ k) c *
              Real.exp (s054h j1 μ - 2 * μ)
            ≤ Real.exp (s054h L U + Real.log L ^ 2 / (4 * -Real.log q) + s054h c U - U +
                1 / (-Real.log q)) * Real.exp (s054h j1 μ - 2 * μ) :=
              mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le
          _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 hsum

end Modal.S052bB
