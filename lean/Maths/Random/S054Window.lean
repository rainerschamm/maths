import Maths.Random.S054Bound
import Maths.Statements.S030
import Maths.Statements.S052
import Maths.Statements.S056

/-!
# S54, part 4: Theorem 52(b) along the sizes at a bad position (`S052b_window`)

* `s054_pi_le`: for every frame of type E, `π_n ≤ E Y_n`, the sum of Proposition 30
  (Lemma 51 with `S030_markov`, `S030_formula`; the suitable sets of `S052` and of `S030` are
  the same notion).
* `S052b_window`: if the lattice point in `[c₁, c₂]` and its neighbours give negative
  exponents, `π_n → 0` along the sizes `n` with a lattice point `n q^m / L` in `[c₁, c₂]`.
-/

namespace Modal.S054

open Modal.Random Finset Filter Topology

/-! ## `π_n ≤ E Y_n` -/

lemma s054_suitable_bridge {n : ℕ} (E : Config n)
    (h : ∃ S : Set (Fin n), S052.Suitable (rel E) S) : 1 ≤ S030.s030_Y E := by
  classical
  obtain ⟨S, hne, hind, hCne, hb, hc⟩ := h
  have hmem : ∀ v, v ∈ univ.filter (fun v => v ∈ S) ↔ v ∈ S := by intro v; simp
  have hC : ∀ u, u ∈ S030.s030_C E (univ.filter (fun v => v ∈ S)) ↔
      u ∈ S052.Cset (rel E) S := by
    intro u
    rw [S030.s030_mem_C]
    simp only [hmem]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun v hv hr => by simp [rel, h2 v hv] at hr, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun v hv => ?_⟩
      have := h1 v hv
      simpa [rel] using this
  have hP : ∀ v, v ∈ S030.s030_P E (univ.filter (fun v => v ∈ S)) ↔
      v ∈ S052.Pset (rel E) S := by
    intro v
    rw [S030.s030_mem_P]
    simp only [hmem, hC]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun w hw hr => by simp [rel, h3 w hw] at hr⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun w hw => ?_⟩
      have := h3 w hw
      simpa [rel] using this
  have hsuit : S030.s030_Suitable E (univ.filter (fun v => v ∈ S)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hne; exact ⟨v, (hmem v).2 hv⟩
    · intro u hu v hv
      have := hind u ((hmem u).1 hu) v ((hmem v).1 hv)
      simpa [rel] using this
    · obtain ⟨u, hu⟩ := hCne; exact ⟨u, (hC u).2 hu⟩
    · intro u; obtain ⟨v, hv, huv⟩ := hb u; exact ⟨v, (hC v).2 hv, huv⟩
    · intro u hu
      obtain ⟨v, hv, huv⟩ := hc u (fun h => hu ((hC u).2 h))
      exact ⟨v, (hP v).2 hv, huv⟩
  unfold S030.s030_Y
  exact Finset.card_pos.2 ⟨univ.filter (fun v => v ∈ S), mem_filter.2 ⟨mem_univ _, hsuit⟩⟩

/-- **Lemma 51 with Proposition 30**: the probability of a partition for a frame of type E is
at most the sum of Proposition 30, for every `r` and every `0 < p < 1`. -/
theorem s054_pi_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r n : ℕ) :
    s071pi p (S052.typeE r) n ≤ s054EY (1 - p) n := by
  unfold s071pi
  refine (S052.S051_prob hp0.le hp1.le r n).trans ?_
  refine (prob_mono hp0.le hp1.le (fun E h => s054_suitable_bridge E h)).trans ?_
  refine (S030.S030_markov hp0.le hp1.le n).2.trans (le_of_eq ?_)
  rw [S030.S030_formula]
  rfl

lemma s054_pi_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r n : ℕ) :
    0 ≤ s071pi p (S052.typeE r) n := prob_nonneg hp0.le hp1.le _

lemma s054_pi_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r n : ℕ) :
    s071pi p (S052.typeE r) n ≤ 1 := prob_le_one hp0.le hp1.le _

/-! ## Asymptotics -/

lemma s054_ev_le_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L ≤ a * Real.exp (b * L) := by
  have h := s055_tendsto_pow_exp 1 hb
  filter_upwards [h.eventually (ge_mem_nhds ha)] with L hL
  calc L = L ^ 1 * Real.exp (-b * L) * Real.exp (b * L) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ a * Real.exp (b * L) := mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le

lemma s054_n_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) = Real.exp (-Real.log (1 - p) * coverL p n) := by
  have h := s055_n_eq hp0 hp1 hn
  unfold s055β at h
  rwa [one_div, Real.log_inv] at h

/-- `Φ₂^ε → Φ₂` as `ε → 0`, with an explicit error. -/
lemma s054Φ2e_le {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    s054Φ2e ε β ≤ s054Φ2 β + ε * (2 + |1 + Real.log β|) := by
  unfold s054Φ2e s054Φ2
  have hε' : 0 < 1 - ε := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hε'
  have h2 : -ε ≤ (1 - ε) * Real.log (1 - ε) := by
    have := mul_le_mul_of_nonneg_left h1 hε'.le
    have e : (1 - ε) * (1 - (1 - ε)⁻¹) = -ε := by field_simp; ring
    linarith
  have h3 : -(1 + Real.log β) ≤ |1 + Real.log β| := neg_le_abs _
  have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
  nlinarith

/-- The bound of `s054_bound_at` with the conditions "`L` is large" in the form in which they
hold eventually. -/
lemma s054_window_at {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n m : ℕ}
    {L c1 c2 ε ρ0 η M1 M2 A Q : ℝ}
    (hA : A = 2 + Real.log (c2 / q) + |M1|) (hQ : Q = 2 + Real.log (c2 / q))
    (hnL : (n : ℝ) = Real.exp (-Real.log q * L))
    (hw1 : c1 * L ≤ (n : ℝ) * q ^ m) (hw2 : (n : ℝ) * q ^ m ≤ c2 * L)
    (hc1 : 1 / 2 ≤ c1) (hc12 : c1 ≤ c2) (hε0 : 0 < ε) (hc2 : c2 ≤ 1 - ε)
    (hqc : 2 * q ≤ c1) (hqc2 : 2 * (c2 * q) ≤ 1 - ε)
    (hρ : Real.exp 1 * c2 * q ≤ ρ0 * (1 - ε)) (hρ1 : ρ0 < 1)
    (hρη : (1 - ε) * Real.log ρ0 ≤ -η)
    (hΓ : q ^ 2 ≤ c1 * (1 - q))
    (hζ : 1 + Real.log (c1 / q ^ 2) - Real.log q - (1 - q) * (c1 / q ^ 2) ≤ -η)
    (hW : 1 + Real.log (c2 / q) - c1 / q ≤ -η)
    (hM1a : s054Φ1 c2 ≤ M1) (hM1b : s054Φ1 (c1 / q) ≤ M1)
    (hM2a : s054Φ2e ε c1 ≤ M2) (hM2b : s054Φ2e ε (c2 * q) ≤ M2)
    (hM : M1 + M2 ≤ -η) (hη1 : η ≤ 1)
    (e1 : 1 / ε ≤ L) (e2 : Real.log L ≤ ε * -Real.log q * L)
    (e3 : L ≤ q / (2 * A) * Real.exp (ε * -Real.log q * L))
    (e4 : L ≤ -Real.log q / (2 * (Q + -Real.log q)) * Real.exp (-Real.log q * L))
    (e5 : Real.exp (1 + Q / (1 - ε)) / (1 - ε) ≤ L)
    (e6 : Real.log L ≤ η * -Real.log q / 4 * L) :
    s054EY q n ≤ (7 + 1 / (1 - ρ0)) * Real.exp (1 / (-Real.log q)) *
      (L ^ 2 * Real.exp (-(η / 2) * L)) := by
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hε' : 0 < 1 - ε := by linarith
  have hc20 : 0 < c2 := by linarith
  have hcq : 1 ≤ c2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hQ0 : 0 ≤ Real.log (c2 / q) := Real.log_nonneg hcq
  have hA0 : 0 < A := by rw [hA]; linarith [abs_nonneg M1]
  have hQpos : 0 < Q := by rw [hQ]; linarith
  have hL1 : 1 ≤ ε * L := by
    rw [div_le_iff₀ hε0] at e1; linarith only [e1]
  have hL0 : 0 < L := lt_of_lt_of_le (one_div_pos.2 hε0) e1
  have hc2L : c2 * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
  -- `(1 - ε) L ≤ m`
  have hm : (1 - ε) * L ≤ m := by
    have hμeq : (n : ℝ) * q ^ m = Real.exp (-Real.log q * (L - m)) := by
      rw [hnL, s054_qpow hq0, ← Real.exp_add]; ring_nf
    have h1 : Real.exp (-Real.log q * (L - m)) ≤ L := by
      rw [← hμeq]; linarith only [hw2, hc2L]
    have h2 := (Real.le_log_iff_exp_le hL0).2 h1
    have h3 : -Real.log q * (L - m) ≤ -Real.log q * (ε * L) := by linarith only [h2, e2]
    have h4 := le_of_mul_le_mul_left h3 hl
    linarith only [h4]
  have hs3 : (2 + Real.log (c2 / q) + |M1|) * L ≤
      q / 2 * Real.exp (ε * (-Real.log q) * L) := by
    rw [← hA]
    have h1 := mul_le_mul_of_nonneg_left e3 hA0.le
    have e : A * (q / (2 * A) * Real.exp (ε * -Real.log q * L)) =
        q / 2 * Real.exp (ε * -Real.log q * L) := by field_simp
    linarith only [h1, e]
  have hs4 : 2 * (2 + Real.log (c2 / q) + -Real.log q) * L ≤ -Real.log q * n := by
    rw [← hQ, hnL]
    have hQl : 0 < 2 * (Q + -Real.log q) := by linarith
    have h1 := mul_le_mul_of_nonneg_left e4 hQl.le
    have e : 2 * (Q + -Real.log q) * (-Real.log q / (2 * (Q + -Real.log q)) *
        Real.exp (-Real.log q * L)) = -Real.log q * Real.exp (-Real.log q * L) := by
      field_simp
    linarith only [h1, e]
  have hs5 : 1 + (2 + Real.log (c2 / q)) / (1 - ε) ≤ Real.log ((1 - ε) * L) := by
    rw [← hQ, Real.le_log_iff_exp_le (mul_pos hε' hL0)]
    rw [div_le_iff₀ hε'] at e5
    linarith only [e5]
  have hbound := s054_bound_at hq0 hq1 hnL hw1 hw2 hc1 hc12 hε0 hc2 hqc hqc2 hρ hρ1 hρη hΓ hζ
    hW hM1a hM1b hM2a hM2b hM hη1 hL1 hm hs3 hs4 hs5
  refine hbound.trans ?_
  have hρpos : 0 < ρ0 := by
    by_contra h
    push Not at h
    have h1 : 0 < Real.exp 1 * c2 * q := by positivity
    have h2 : ρ0 * (1 - ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hε'.le
    linarith
  have hC0 : 0 ≤ 7 + 1 / (1 - ρ0) := by
    have : 0 < 1 / (1 - ρ0) := one_div_pos.2 (by linarith)
    linarith
  have hexp : Real.exp (1 / (-Real.log q) + 2 * Real.log L / (-Real.log q) - η * L) ≤
      Real.exp (1 / (-Real.log q)) * Real.exp (-(η / 2) * L) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 2 * Real.log L / (-Real.log q) ≤ η / 2 * L := by
      rw [div_le_iff₀ hl]
      linarith only [e6]
    linarith only [h1]
  calc (7 + 1 / (1 - ρ0)) * L ^ 2 *
        Real.exp (1 / (-Real.log q) + 2 * Real.log L / (-Real.log q) - η * L)
      ≤ (7 + 1 / (1 - ρ0)) * L ^ 2 *
        (Real.exp (1 / (-Real.log q)) * Real.exp (-(η / 2) * L)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0 (sq_nonneg L))
    _ = (7 + 1 / (1 - ρ0)) * Real.exp (1 / (-Real.log q)) *
        (L ^ 2 * Real.exp (-(η / 2) * L)) := by ring

/-- **Theorem 52(b) along the sizes at a bad position.** Let `q = 1 - p` and
`1/2 ≤ c₁ ≤ c₂ < 1` with `c₁/q ≥ 2`, `c₂ q < 1/2`, `e c₂ q < 1`. If
`max (Φ₁(c₂), Φ₁(c₁/q)) + max (Φ₂(c₁), Φ₂(c₂ q)) < 0` (the exponent `Ψ` at the lattices with a
point in `[c₁, c₂]`) and two cruder exponents are negative (`hζ` for the lattice points
`≥ c₁/q²`, `hW` for the classes `C` with `n q^c ≥ c₁ L / q`), then for every frame of type E
the probability of a partition tends to `0` along the sizes `n` with `c₁ L ≤ n q^m ≤ c₂ L` for
some `m`. -/
theorem S052b_window {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {c1 c2 : ℝ}
    (hc1 : 1 / 2 ≤ c1) (hc12 : c1 ≤ c2) (hc2 : c2 < 1) (hqc : 2 * (1 - p) ≤ c1)
    (hqc2 : 2 * (c2 * (1 - p)) < 1) (he : Real.exp 1 * c2 * (1 - p) < 1)
    (hΓ : (1 - p) ^ 2 ≤ c1 * p)
    (hζ : 1 + Real.log (c1 / (1 - p) ^ 2) - Real.log (1 - p) - p * (c1 / (1 - p) ^ 2) < 0)
    (hW : 1 + Real.log (c2 / (1 - p)) - c1 / (1 - p) < 0)
    (hM : max (s054Φ1 c2) (s054Φ1 (c1 / (1 - p))) +
      max (s054Φ2 c1) (s054Φ2 (c2 * (1 - p))) < 0) :
    Tendsto (s071pi p (S052.typeE r))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, c1 * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ m ≤ c2 * coverL p n}) (𝓝 0) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - p := ⟨_, rfl⟩
  have hpq : p = 1 - q := by linarith
  rw [← hq] at hqc hqc2 he hΓ hζ hW hM ⊢
  rw [hpq] at hΓ hζ
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hl : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hc10 : 0 < c1 := by linarith
  have hc20 : 0 < c2 := by linarith
  have hcq : 1 ≤ c2 / q := by rw [le_div_iff₀ hq0]; linarith
  have hQ0 : 0 ≤ Real.log (c2 / q) := Real.log_nonneg hcq
  -- the constants
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = max (s054Φ1 c2) (s054Φ1 (c1 / q)) := ⟨_, rfl⟩
  obtain ⟨M2', hM2'⟩ : ∃ M2' : ℝ, M2' = max (s054Φ2 c1) (s054Φ2 (c2 * q)) := ⟨_, rfl⟩
  rw [← hM1, ← hM2'] at hM
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = -(M1 + M2') := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨g, hg0, hg1, hg2, hg3⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ 1 - c2 ∧ g ≤ 1 - 2 * (c2 * q) ∧
      g ≤ 1 - Real.exp 1 * c2 * q :=
    ⟨min (1 - c2) (min (1 - 2 * (c2 * q)) (1 - Real.exp 1 * c2 * q)),
      lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 + |1 + Real.log c1| + |1 + Real.log (c2 * q)| := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε0, hεg, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ g / 2 ∧ ε * K ≤ d / 2 := by
    refine ⟨min (g / 2) (d / (2 * K)), lt_min (by linarith) (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (g / 2) (d / (2 * K)) ≤ d / (2 * K) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hK0.le
    have e : d / (2 * K) * K = d / 2 := by field_simp
    linarith
  have hε1 : ε < 1 := by linarith
  have hε' : 0 < 1 - ε := by linarith
  have hM2a : s054Φ2e ε c1 ≤ M2' + d / 2 := by
    have h1 := s054Φ2e_le (β := c1) hε0 hε1
    have h2 : s054Φ2 c1 ≤ M2' := by rw [hM2']; exact le_max_left _ _
    have h3 : ε * (2 + |1 + Real.log c1|) ≤ ε * K := by
      refine mul_le_mul_of_nonneg_left ?_ hε0.le
      rw [hK]; linarith [abs_nonneg (1 + Real.log (c2 * q))]
    linarith
  have hM2b : s054Φ2e ε (c2 * q) ≤ M2' + d / 2 := by
    have h1 := s054Φ2e_le (β := c2 * q) hε0 hε1
    have h2 : s054Φ2 (c2 * q) ≤ M2' := by rw [hM2']; exact le_max_right _ _
    have h3 : ε * (2 + |1 + Real.log (c2 * q)|) ≤ ε * K := by
      refine mul_le_mul_of_nonneg_left ?_ hε0.le
      rw [hK]; linarith [abs_nonneg (1 + Real.log c1)]
    linarith
  have hM1a : s054Φ1 c2 ≤ M1 := by rw [hM1]; exact le_max_left _ _
  have hM1b : s054Φ1 (c1 / q) ≤ M1 := by rw [hM1]; exact le_max_right _ _
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = Real.exp 1 * c2 * q / (1 - ε) := ⟨_, rfl⟩
  have hρpos : 0 < ρ0 := by rw [hρ0]; positivity
  have hρ1 : ρ0 < 1 := by rw [hρ0, div_lt_one hε']; linarith
  have hρ : Real.exp 1 * c2 * q ≤ ρ0 * (1 - ε) := by
    rw [hρ0, div_mul_cancel₀ _ hε'.ne']
  have hlρ : 0 < -((1 - ε) * Real.log ρ0) := by
    have := mul_neg_of_pos_of_neg hε' (Real.log_neg hρpos hρ1)
    linarith
  obtain ⟨η, hη0, hη1, hηd, hηρ, hηζ, hηW⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ d / 2 ∧
      η ≤ -((1 - ε) * Real.log ρ0) ∧
      η ≤ -(1 + Real.log (c1 / q ^ 2) - Real.log q - (1 - q) * (c1 / q ^ 2)) ∧
      η ≤ -(1 + Real.log (c2 / q) - c1 / q) :=
    ⟨min 1 (min (d / 2) (min (-((1 - ε) * Real.log ρ0))
      (min (-(1 + Real.log (c1 / q ^ 2) - Real.log q - (1 - q) * (c1 / q ^ 2)))
        (-(1 + Real.log (c2 / q) - c1 / q))))),
      lt_min one_pos (lt_min (by linarith) (lt_min hlρ (lt_min (by linarith) (by linarith)))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 + Real.log (c2 / q) + |M1| := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; linarith [abs_nonneg M1]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 + Real.log (c2 / q) := ⟨_, rfl⟩
  have hQpos : 0 < Q := by rw [hQ]; linarith
  -- the limit of the bound
  have hL := tendsto_coverL hp0 hp1
  have hG : Tendsto (fun L : ℝ => (7 + 1 / (1 - ρ0)) * Real.exp (1 / (-Real.log q)) *
      (L ^ 2 * Real.exp (-(η / 2) * L))) atTop (𝓝 0) := by
    have := (s055_tendsto_pow_exp 2 (b := η / 2) (by linarith)).const_mul
      ((7 + 1 / (1 - ρ0)) * Real.exp (1 / (-Real.log q)))
    rwa [mul_zero] at this
  have hlim := (hG.comp hL).mono_left (inf_le_left (b := 𝓟 {n : ℕ | ∃ m : ℕ,
    c1 * coverL p n ≤ (n : ℝ) * q ^ m ∧ (n : ℝ) * q ^ m ≤ c2 * coverL p n}))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => s054_pi_nonneg hp0 hp1 r n) ?_
  rw [eventually_inf_principal]
  filter_upwards [hL.eventually_ge_atTop (1 / ε),
    hL.eventually (s056_log_le_eventually (c := ε * (-Real.log q)) (by positivity)),
    hL.eventually (s054_ev_le_exp (a := q / (2 * A)) (b := ε * (-Real.log q))
      (by positivity) (by positivity)),
    hL.eventually (s054_ev_le_exp (a := -Real.log q / (2 * (Q + -Real.log q)))
      (b := -Real.log q) (by positivity) hl),
    hL.eventually_ge_atTop (Real.exp (1 + Q / (1 - ε)) / (1 - ε)),
    hL.eventually (s056_log_le_eventually (c := η * (-Real.log q) / 4) (by positivity)),
    eventually_ge_atTop 1] with n e1 e2 e3 e4 e5 e6 hn hmem
  obtain ⟨m, hw1, hw2⟩ := hmem
  simp only [Function.comp]
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = coverL p n := ⟨_, rfl⟩
  have hnL : (n : ℝ) = Real.exp (-Real.log q * L) := by
    rw [hLdef, hq]; exact s054_n_eq hp0 hp1 hn
  rw [← hLdef] at e1 e2 e3 e4 e5 e6 hw1 hw2 ⊢
  refine (s054_pi_le hp0 hp1 r n).trans ?_
  rw [← hq]
  exact s054_window_at hq0 hq1 (M2 := M2' + d / 2) hA hQ hnL hw1 hw2 hc1 hc12 hε0
    (by linarith) hqc (by linarith) hρ hρ1 (by linarith) hΓ (by linarith) (by linarith)
    hM1a hM1b hM2a hM2b (by linarith) hη1 e1 e2 e3 e4 e5 e6

end Modal.S054
