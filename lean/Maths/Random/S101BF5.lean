import Maths.Random.S101BLim

/-!
# Lemma 101(a): frame 5 satisfies (X) and (Y), every `0 < p < 1` (file `S101BF5`)

Statement file `101-three-joins-present.md`, "The extension step for frame 5", "(Y) for frame 5",
"(X) for frame 5"; monograph chapter 7 (`st:101`).

Sizes: `k = s101bk p n` with `2L < n q^k ≤ 2L/q` (the book's `Λ = n q^k`), class sizes between
`m₁ = ⌈6L/5⌉` and `m₂ = ⌈3L/q⌉` (the book: `3L/2 ≤ |C| ≤ 3L/q`; Chebyshev instead of Chernoff),
`β_n = ⌈L⌉²` for the total size of the witnesses (the book: `pn/8`).

* `s101b_f5_facts`: the sizes, eventually; the failure probability of the extension step is at
  most `s101bg p L → 0` (`s101bg_tendsto`) times `Pr(S independent)`, for every `|U| ≤ L²`.
* `S101Ba_Y` (**Lemma 101(a), the (Y) half**): there is `δ_n → 0` with
  `Pr(¬H^{β_n}_U) ≤ δ_n` for every `n` and every `U` with `|U| ≤ L²`.
* `s101bX5`, `S101Ba_X3` (**Lemma 101(a), the (X) half**): the configurations are the pairs
  `(S, C)` of disjoint sets with `|S| = k`, `m₁ ≤ |C| ≤ m₂`; `G_ω = A_ω ∧ I_ω` with `A_ω`
  on the arrows inside `S ∪ C` (`S` independent, no arrow from `C` into `S`, every point of
  `S ∪ C` sends an arrow into `C`) and `I_ω` on the cross arrows (every point outside sends
  an arrow into `S` and into `C`; increasing); (X2) holds without `D`; (X3):
  `E[W] ≤ M_n = C(n,k) q^{k²}` (for each `S` at most one `C`) and `Pr(W < M_n/4) → 0`.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

set_option linter.style.openClassical false

open scoped Classical

variable {p : ℝ}

/-! ## The sizes -/

/-- `k`: `2L < n q^k ≤ 2L/q` (at least `1`). -/
noncomputable def s101bk (p : ℝ) (n : ℕ) : ℕ := max (rhoN p 2 n) 1

/-- `m₁ = ⌈6L/5⌉` (at least `1`). -/
noncomputable def s101bm₁ (p : ℝ) (n : ℕ) : ℕ := max ⌈6 * coverL p n / 5⌉₊ 1

/-- `m₂ = ⌈3L/q⌉`. -/
noncomputable def s101bm₂ (p : ℝ) (n : ℕ) : ℕ := ⌈3 * coverL p n / (1 - p)⌉₊

/-- The bound for the extension step, as a function of `L`. -/
noncomputable def s101bg (p L : ℝ) : ℝ :=
  8 / ((1 - p) * L) + 2 * (1 - p) / L + 2 / (1 - p) * (L ^ 3 * exp (-s055β p * L)) +
    L ^ 0 * exp (-(s055β p / 5) * L)

lemma s101bg_tendsto (hp0 : 0 < p) (hp1 : p < 1) : Tendsto (s101bg p) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have h1 : Tendsto (fun L : ℝ => 8 / ((1 - p) * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hq0)
  have h2 : Tendsto (fun L : ℝ => 2 * (1 - p) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 := (s055_tendsto_pow_exp 3 hβ).const_mul (2 / (1 - p))
  have h4 := s055_tendsto_pow_exp 0 (b := s055β p / 5) (by positivity)
  have := ((h1.add h2).add h3).add h4
  simp only [add_zero, mul_zero] at this
  exact this

lemma s101b_one_le_k (p : ℝ) (n : ℕ) : 1 ≤ s101bk p n := le_max_right _ _

lemma s101b_one_le_m₁ (p : ℝ) (n : ℕ) : 1 ≤ s101bm₁ p n := le_max_right _ _

/-- The sizes for frame 5, eventually. -/
lemma s101b_f5_facts (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, 9 ≤ coverL p n ∧ (s101bk p n : ℝ) ≤ coverL p n ∧
      2 * coverL p n < n * (1 - p) ^ s101bk p n ∧
      (n : ℝ) * (1 - p) ^ s101bk p n ≤ 2 / (1 - p) * coverL p n ∧
      (s101bm₁ p n : ℝ) < (n - s101bk p n) * (1 - p) ^ s101bk p n ∧
      ((n : ℝ) - s101bk p n) * (1 - p) ^ s101bk p n < s101bm₂ p n ∧
      s101bk p n + s101bm₂ p n ≤ s100β p n ∧
      ((s101bk p n + s101bm₂ p n : ℕ) : ℝ) ≤ coverL p n ^ 2 ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ coverL p n ^ 2 →
        s055epsC p n (s101bk p n) (s101bm₁ p n) (s101bm₂ p n) + u * (1 - p) ^ s101bk p n +
          n * (1 - p) ^ s101bm₁ p n ≤ s101bg p (coverL p n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have hpoly := (s101_poly_div_tendsto hp0 hp1 2 0 0).eventually (gt_mem_nhds hq0)
  filter_upwards [hL.eventually_ge_atTop (9 + 3 / (1 - p)),
    eventually_coverL_le hp0 hp1 (2 / (1 - p)) 1 1 one_pos, hpoly, eventually_ge_atTop 1]
    with n hL9 hbig hpoly hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hn0] at hpoly
  have h3q : 0 < 3 / (1 - p) := by positivity
  have hneq := s055_n_eq hp0 hp1 hn1
  have hqnat := s055_qpow_nat (p := p) hp1
  have hbig' : 2 * coverL p n / (1 - p) < n := by
    have : 2 * coverL p n / (1 - p) = 2 / (1 - p) * coverL p n := by ring
    linarith
  obtain ⟨hk1, hk2⟩ := rhoN_spec hp0 hp1 (γ := 2) (n := n) (by linarith) hbig'
  have hm1def : s101bm₁ p n = max ⌈6 * coverL p n / 5⌉₊ 1 := rfl
  have hm2def : s101bm₂ p n = ⌈3 * coverL p n / (1 - p)⌉₊ := rfl
  have hβdef : s100β p n = ⌈coverL p n⌉₊ ^ 2 := rfl
  have hgdef : s101bg p (coverL p n) = 8 / ((1 - p) * coverL p n) + 2 * (1 - p) / coverL p n +
      2 / (1 - p) * (coverL p n ^ 3 * exp (-s055β p * coverL p n)) +
      coverL p n ^ 0 * exp (-(s055β p / 5) * coverL p n) := rfl
  set L := coverL p n with hLdef
  set r := rhoN p 2 n with hr
  set β := s055β p with hβdef'
  have hL9' : 9 ≤ L := by linarith
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, pow_zero, mul_one] at hk2
    linarith
  have hkeq : s101bk p n = r := max_eq_left hr1
  rw [hkeq]
  have hna : (n : ℝ) * (1 - p) ^ r = Real.exp (β * L - β * r) := by
    rw [hqnat, hneq, ← Real.exp_add]; ring_nf
  have hnm : (n : ℝ) * (1 - p) ^ s101bm₁ p n = Real.exp (β * L - β * s101bm₁ p n) := by
    rw [hqnat, hneq, ← Real.exp_add]; ring_nf
  set a := (1 - p) ^ r with ha
  have ha0 : 0 < a := pow_pos hq0 r
  have hrL : (r : ℝ) < L := by
    have : (1 : ℝ) < Real.exp (β * L - β * r) := by rw [← hna]; linarith
    have := Real.one_lt_exp_iff.1 this
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hβ.le
    linarith
  have hk2' : (n : ℝ) * a ≤ 2 / (1 - p) * L := by
    have : 2 * L / (1 - p) = 2 / (1 - p) * L := by ring
    linarith
  have haq : a ≤ 2 / (1 - p) * L * Real.exp (-β * L) := by
    rw [neg_mul, Real.exp_neg, ← hneq, ← div_eq_mul_inv, le_div_iff₀ hn0]; linarith [mul_comm a n]
  have hra : (r : ℝ) * a ≤ 1 := by
    have h1 : (r : ℝ) * (n * a) ≤ L * (2 / (1 - p) * L) :=
      mul_le_mul hrL.le hk2' (by positivity) (by linarith)
    have h2 : L * (2 / (1 - p) * L) ≤ n := by
      have : L * (2 / (1 - p) * L) = 2 * L ^ 2 / (1 - p) := by ring
      rw [this, div_le_iff₀ hq0]; linarith
    have h3 : (r : ℝ) * a * n ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right h3 hn0
  have hμ : ((n : ℝ) - r) * a = n * a - r * a := by ring
  have hm1a : 6 * L / 5 ≤ s101bm₁ p n := by
    rw [hm1def]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hm1b : (s101bm₁ p n : ℝ) ≤ 6 * L / 5 + 1 := by
    rw [hm1def, Nat.cast_max]
    exact max_le (Nat.ceil_lt_add_one (by linarith)).le (by push_cast; linarith)
  have hm2a : 3 * L / (1 - p) ≤ s101bm₂ p n := by rw [hm2def]; exact Nat.le_ceil _
  have hm2b : (s101bm₂ p n : ℝ) ≤ 3 * L / (1 - p) + 1 := by
    rw [hm2def]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h3L : 3 * L / (1 - p) = 3 / (1 - p) * L := by ring
  have h2L : 2 * L ≤ 2 / (1 - p) * L := by
    have : 2 ≤ 2 / (1 - p) := by rw [le_div_iff₀ hq0]; linarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hsum : ((r + s101bm₂ p n : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    have : (9 + 3 / (1 - p)) * L ≤ L * L := mul_le_mul_of_nonneg_right hL9 (by linarith)
    nlinarith
  have h23 : 3 / (1 - p) * L - 2 / (1 - p) * L = L / (1 - p) := by ring
  have hLq : 0 < L / (1 - p) := by positivity
  have hra0 : 0 ≤ (r : ℝ) * a := by positivity
  refine ⟨hL9', hrL.le, hk1, hk2', by rw [hμ]; linarith, by rw [hμ]; linarith, ?_, hsum, ?_⟩
  · have h1 : L ^ 2 ≤ ((⌈L⌉₊ ^ 2 : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2
    rw [hβdef]
    exact_mod_cast hsum.trans h1
  · intro u hu0 hu
    have e : s055epsC p n r (s101bm₁ p n) (s101bm₂ p n) = ((n : ℝ) - r) * a /
        (((n : ℝ) - r) * a - s101bm₁ p n) ^ 2 +
        ((n : ℝ) - r) * a / (s101bm₂ p n - ((n : ℝ) - r) * a) ^ 2 := rfl
    rw [e, hgdef]
    set μ := ((n : ℝ) - r) * a with hμdef
    have hμ1 : 2 * L - 1 < μ := by rw [hμ]; linarith
    have hμ2 : μ ≤ 2 / (1 - p) * L := by rw [hμ]; nlinarith
    have hμ0 : 0 ≤ μ := by linarith
    have hd1 : L / 2 ≤ μ - s101bm₁ p n := by linarith
    have hd2 : L / (1 - p) ≤ s101bm₂ p n - μ := by
      have : L / (1 - p) = 3 / (1 - p) * L - 2 / (1 - p) * L := by ring
      linarith
    have t1 : μ / (μ - s101bm₁ p n) ^ 2 ≤ 8 / ((1 - p) * L) := by
      have h := div_le_div₀ (c := 2 / (1 - p) * L) (by positivity) hμ2
        (by positivity : 0 < (L / 2) ^ 2) (pow_le_pow_left₀ (by linarith) hd1 2)
      refine h.trans (le_of_eq ?_)
      field_simp
      ring
    have t2 : μ / (s101bm₂ p n - μ) ^ 2 ≤ 2 * (1 - p) / L := by
      have h := div_le_div₀ (c := 2 / (1 - p) * L) (by positivity) hμ2
        (by positivity : 0 < (L / (1 - p)) ^ 2) (pow_le_pow_left₀ (by positivity) hd2 2)
      refine h.trans (le_of_eq ?_)
      field_simp
    have t3 : u * a ≤ 2 / (1 - p) * (L ^ 3 * Real.exp (-β * L)) := by
      calc u * a ≤ L ^ 2 * (2 / (1 - p) * L * Real.exp (-β * L)) :=
            mul_le_mul hu haq ha0.le (by positivity)
        _ = _ := by ring
    have t4 : (n : ℝ) * (1 - p) ^ s101bm₁ p n ≤ L ^ 0 * Real.exp (-(β / 5) * L) := by
      rw [hnm, pow_zero, one_mul]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hm1a hβ.le
      linarith
    linarith

/-! ## (Y) for frame 5 -/

/-- The extension step for frame 5 with the sizes above, uniformly in `|U| ≤ L²`. -/
lemma s101b_f5_bad (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), (U.card : ℝ) ≤ coverL p n ^ 2 →
      ∀ S ∈ (univ \ U).powersetCard (s101bk p n),
        pr p (fun x => s055Ind S x ∧ ¬ s101bG5 U (s101bm₁ p n) (s101bm₂ p n) S x) ≤
          s101bg p (coverL p n) * (1 - p) ^ (s101bk p n ^ 2) := by
  filter_upwards [s101b_f5_facts hp0 hp1] with n ⟨_, _, _, _, h1, h2, _, _, hg⟩ U hU S hS
  obtain ⟨hSsub, hSk⟩ := mem_powersetCard.1 hS
  have hSU : Disjoint S U := Finset.disjoint_left.2 fun v hv hvU =>
    (Finset.mem_sdiff.1 (hSsub hv)).2 hvU
  have := s101b_ext5 hp0.le hp1.le U S hSU (s101bm₁ p n) (s101bm₂ p n)
    (by rw [hSk]; exact h1) (by rw [hSk]; exact h2)
  rw [hSk] at this
  exact this.trans (mul_le_mul_of_nonneg_right (hg _ (Nat.cast_nonneg _) hU)
    (pow_nonneg (by linarith) _))

lemma s101b_f5_hk (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ s101bk p n ∧ (s101bk p n : ℝ) ≤ coverL p n ∧
      2 * coverL p n ≤ Real.exp 1 * (n * (1 - p) ^ s101bk p n) ∧
      (n : ℝ) * (1 - p) ^ s101bk p n ≤ 2 / (1 - p) * coverL p n := by
  filter_upwards [s101b_f5_facts hp0 hp1] with n ⟨hL9, hkL, hk1, hk2, _⟩
  refine ⟨s101b_one_le_k p n, hkL, ?_, hk2⟩
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h0 : 0 ≤ (n : ℝ) * (1 - p) ^ s101bk p n := by linarith
  nlinarith

/-- **(Y) for frame 5**, in the form "for every `ε`, eventually for all `|U| ≤ L²`". -/
theorem s101b_f5_Y_eps (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), (U.card : ℝ) ≤ coverL p n ^ 2 →
      pr p (fun x => ¬ s100H (pattern2 5) (s100β p n) U x) ≤ ε := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have h33 := s101b_lemma33 hp0 hp1 (s101bk p) (ϑ := 2) (by norm_num) (s101b_f5_hk hp0 hp1)
    (ε := ε' / 2) (by positivity) (by have := min_le_right ε 1; linarith)
  have hg := (tendsto_coverL hp0 hp1).eventually ((s101bg_tendsto hp0 hp1).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε' / 8)))
  filter_upwards [h33, s101b_f5_bad hp0 hp1, s101b_f5_facts hp0 hp1, hg]
    with n h33 hbad ⟨_, _, _, _, _, _, hβ, _⟩ hg U hU
  obtain ⟨hM, hI⟩ := h33 U hU
  have := s101b_count_ex hp0.le hp1.le (univ \ U) (s101bk p n)
    (s101bG5 U (s101bm₁ p n) (s101bm₂ p n)) hM (hbad U hU)
    (s100H (pattern2 5) (s100β p n) U) (fun S hS x hind hG => by
      obtain ⟨hSsub, hSk⟩ := mem_powersetCard.1 hS
      have hSU : Disjoint S U := Finset.disjoint_left.2 fun v hv hvU =>
        (Finset.mem_sdiff.1 (hSsub hv)).2 hvU
      exact s101b_H5 hSU (by rw [hSk]; exact s101b_one_le_k p n) (s101b_one_le_m₁ p n)
        (by rw [hSk]; exact hβ) hind hG)
  have hle : ε' ≤ ε := min_le_left _ _
  linarith

/-- **Lemma 101(a), the (Y) half: frame 5 satisfies (Y)**, every `0 < p < 1`: there is
`δ_n → 0` with `Pr(¬H^{β_n}_U) ≤ δ_n` for all `n` and all `U` with `|U| ≤ L²`
(`β_n = ⌈L⌉²`). -/
theorem S101Ba_Y (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n (U : Finset (Fin n)),
      (U.card : ℝ) ≤ coverL p n ^ 2 →
      pr p (fun x => ¬ s100H (pattern2 5) (s100β p n) U x) ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := s101b_delta (fun n => ⌊coverL p n ^ 2⌋₊)
    (fun n U => pr p (fun x => ¬ s100H (pattern2 5) (s100β p n) U x))
    (fun n U => pr_nonneg hp0.le hp1.le _) (fun ε hε => by
      filter_upwards [s101b_f5_Y_eps hp0 hp1 hε] with n hn U hU
      exact hn U (le_trans (by exact_mod_cast hU) (Nat.floor_le (sq_nonneg _))))
  exact ⟨δ, hδ, fun n U hU => h n U (Nat.le_floor hU)⟩

/-! ## (X) for frame 5 -/

section X

variable {n : ℕ}

/-- The configurations `(S, C)`. -/
def s101bΩs (n k m₁ m₂ : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((univ.powersetCard k) ×ˢ univ).filter fun ω =>
    Disjoint ω.1 ω.2 ∧ m₁ ≤ ω.2.card ∧ ω.2.card ≤ m₂

/-- The part of `G_ω` on the arrows inside `S ∪ C`. -/
def s101bA5 (ω : Finset (Fin n) × Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s055Ind ω.1 x ∧ (∀ u ∈ ω.2, ∀ v ∈ ω.1, x (u, v) = false) ∧
    ∀ u ∈ ω.1 ∪ ω.2, ∃ v ∈ ω.2, x (u, v) = true

/-- The part of `G_ω` on the arrows with one end in `S ∪ C`. -/
def s101bI5 (ω : Finset (Fin n) × Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ u ∉ ω.1 ∪ ω.2, (∃ v ∈ ω.1, x (u, v) = true) ∧ ∃ v ∈ ω.2, x (u, v) = true

lemma s101b_mem_Ωs {k m₁ m₂ : ℕ} {ω : Finset (Fin n) × Finset (Fin n)} :
    ω ∈ s101bΩs n k m₁ m₂ ↔ ω.1.card = k ∧ Disjoint ω.1 ω.2 ∧ m₁ ≤ ω.2.card ∧
      ω.2.card ≤ m₂ := by
  simp [s101bΩs, mem_powersetCard]

/-- `G_ω` says: `S` is independent, `C` is its class, and every point sends an arrow into
`C`. -/
lemma s101b_good_iff {ω : Finset (Fin n) × Finset (Fin n)} (hd : Disjoint ω.1 ω.2)
    (x : Fin n × Fin n → Bool) :
    s101bA5 ω x ∧ s101bI5 ω x ↔
      s055Ind ω.1 x ∧ s055cls x ω.1 = ω.2 ∧ ∀ w, s055Sees x w ω.2 := by
  obtain ⟨S, C⟩ := ω
  simp only [s101bA5, s101bI5] at *
  constructor
  · rintro ⟨⟨hind, hCS, hin⟩, hI⟩
    refine ⟨hind, ?_, fun w => ?_⟩
    · ext w
      rw [s055_mem_cls, s055_mem_Z]
      constructor
      · rintro ⟨hz, hwS⟩
        by_contra hwC
        obtain ⟨v, hv, hx⟩ := (hI w (by simp [hwS, hwC])).1
        rw [hz v hv] at hx; exact Bool.false_ne_true hx
      · intro hwC
        exact ⟨hCS w hwC, fun hwS => Finset.disjoint_left.1 hd hwS hwC⟩
    · by_cases hw : w ∈ S ∪ C
      · exact hin w hw
      · exact (hI w hw).2
  · rintro ⟨hind, hcls, hsee⟩
    have hC : ∀ w, w ∈ C ↔ (∀ v ∈ S, x (w, v) = false) ∧ w ∉ S := fun w => by
      rw [← hcls, s055_mem_cls, s055_mem_Z]
    refine ⟨⟨hind, fun u hu => ((hC u).1 hu).1, fun u _ => hsee u⟩, fun u hu => ⟨?_, hsee u⟩⟩
    simp only [mem_union, not_or] at hu
    by_contra hno
    push Not at hno
    refine hu.2 ((hC u).2 ⟨fun v hv => ?_, hu.1⟩)
    have := hno v hv
    simpa using this

/-- **(X1), (X2) for frame 5** with sizes `k, m₁ ≥ 1`. -/
def s101bX5 (p : ℝ) (n k m₁ m₂ : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m₁) :
    s100X (pattern2 5) p n (k + m₂) where
  Ω := Finset (Fin n) × Finset (Fin n)
  Ωs := s101bΩs n k m₁ m₂
  U ω := ω.1 ∪ ω.2
  P ω := s101bP5 ω.2 ω.1
  A := s101bA5
  I := s101bI5
  card_U ω hω := by
    obtain ⟨h1, -, -, h2⟩ := s101b_mem_Ωs.1 hω
    exact (card_union_le _ _).trans (by omega)
  fam ω hω := by
    obtain ⟨h1, hd, h2, -⟩ := s101b_mem_Ωs.1 hω
    exact s101b_fam5 (card_pos.1 (by omega)) (card_pos.1 (by omega)) hd.symm
  sub ω hω t := by
    fin_cases t
    · exact subset_union_right
    · exact subset_union_left
  depA ω hω := by
    intro x y hxy
    have e : ∀ u ∈ ω.1 ∪ ω.2, ∀ v ∈ ω.1 ∪ ω.2, x (u, v) = y (u, v) := fun u hu v hv =>
      hxy (u, v) ⟨hu, hv⟩
    have hS : ∀ u ∈ ω.1, u ∈ ω.1 ∪ ω.2 := fun u hu => mem_union_left _ hu
    have hC : ∀ u ∈ ω.2, u ∈ ω.1 ∪ ω.2 := fun u hu => mem_union_right _ hu
    simp only [s101bA5, s055Ind]
    refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [e u (hS u hu) v (hS v hv)])
      (and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by
        rw [e u (hC u hu) v (hS v hv)])
      (forall₂_congr fun u hu => exists_congr fun v => and_congr_right fun hv => by
        rw [e u hu v (hC v hv)]))
  depI ω hω := by
    intro x y hxy
    have hcr : ∀ u ∉ ω.1 ∪ ω.2, ∀ v ∈ ω.1 ∪ ω.2, x (u, v) = y (u, v) := by
      intro u hu v hv
      exact hxy (u, v) (by simp only [s100cross, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq]; exact Or.inr ⟨hu, hv⟩)
    simp only [s101bI5]
    refine forall₂_congr fun u hu => and_congr
      (exists_congr fun v => and_congr_right fun hv => by
        rw [hcr u hu v (mem_union_left _ hv)])
      (exists_congr fun v => and_congr_right fun hv => by
        rw [hcr u hu v (mem_union_right _ hv)])
  incI ω hω := s100_incr_of_mono (fun x y hxy h u hu => by
    obtain ⟨⟨v1, h1, e1⟩, ⟨v2, h2, e2⟩⟩ := h u hu
    exact ⟨⟨v1, h1, hxy _ e1⟩, ⟨v2, h2, hxy _ e2⟩⟩) _
  eqs ω hω x hA hI _ := by
    obtain ⟨-, hd, -, -⟩ := s101b_mem_Ωs.1 hω
    obtain ⟨hind, hcls, hsee⟩ := (s101b_good_iff hd x).1 ⟨hA, hI⟩
    refine s101b_eqs5 (fun w => ?_) hsee
    rw [s101b_Z_iff hind w, hcls]

variable {k m₁ m₂ : ℕ} {hk : 1 ≤ k} {hm : 1 ≤ m₁}

/-- `W` as the number of configurations with `G_ω`. -/
lemma s101b_W_eq (x : Fin n × Fin n → Bool) :
    (s101bX5 p n k m₁ m₂ hk hm).W x =
      (((s101bΩs n k m₁ m₂).filter fun ω => s101bA5 ω x ∧ s101bI5 ω x).card : ℝ) := by
  unfold s100X.W
  rw [Finset.sum_boole]
  rfl

/-- For each `S` at most one `C`: `W ≤ I`. -/
lemma s101b_W_le (x : Fin n × Fin n → Bool) :
    (s101bX5 p n k m₁ m₂ hk hm).W x ≤ s055I k x := by
  rw [s101b_W_eq]
  have hI : s055I k x =
      ((((univ : Finset (Fin n)).powersetCard k).filter fun S => s055Ind S x).card : ℝ) := by
    unfold s055I
    rw [Finset.sum_boole]
  rw [hI]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun ω => ω.1) ?_ ?_)
  · intro ω hω
    rw [mem_coe, mem_filter] at hω
    obtain ⟨h1, hd, -, -⟩ := s101b_mem_Ωs.1 hω.1
    rw [mem_coe, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, h1⟩, ((s101b_good_iff hd x).1 hω.2).1⟩
  · intro ω hω ω' hω' h
    rw [mem_coe, mem_filter] at hω hω'
    obtain ⟨-, hd, -, -⟩ := s101b_mem_Ωs.1 hω.1
    obtain ⟨-, hd', -, -⟩ := s101b_mem_Ωs.1 hω'.1
    have e1 := ((s101b_good_iff hd x).1 hω.2).2.1
    have e2 := ((s101b_good_iff hd' x).1 hω'.2).2.1
    have h' : ω.1 = ω'.1 := h
    refine Prod.ext h' ?_
    rw [← e1, ← e2, h']

/-- Every independent good `S` gives a configuration: `W ≥` their number. -/
lemma s101b_W_ge (x : Fin n × Fin n → Bool) :
    ((((univ \ (∅ : Finset (Fin n))).powersetCard k).filter fun S =>
      s055Ind S x ∧ s101bG5 ∅ m₁ m₂ S x).card : ℝ) ≤ (s101bX5 p n k m₁ m₂ hk hm).W x := by
  rw [s101b_W_eq]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun S => (S, s055cls x S)) ?_ ?_)
  · intro S hS
    rw [mem_coe, mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨-, hSk⟩, hind, ⟨hr1, hr2⟩, -, hsee⟩ := hS
    have hd : Disjoint S (s055cls x S) :=
      Finset.disjoint_left.2 fun u huS hu => (s055_mem_cls.1 hu).2 huS
    rw [mem_coe, mem_filter]
    exact ⟨s101b_mem_Ωs.2 ⟨hSk, hd, hr1, hr2⟩,
      (s101b_good_iff (ω := (S, s055cls x S)) hd x).2 ⟨hind, rfl, hsee⟩⟩
  · intro S _ S' _ h
    exact (Prod.ext_iff.1 h).1

end X

/-- **(X) for frame 5**: the configurations with the sizes above. -/
noncomputable def s101bd5 (p : ℝ) (n : ℕ) :
    s100X (pattern2 5) p n (s101bk p n + s101bm₂ p n) :=
  s101bX5 p n (s101bk p n) (s101bm₁ p n) (s101bm₂ p n) (s101b_one_le_k p n)
    (s101b_one_le_m₁ p n)

/-- `M_n = E[I] = C(n,k) q^{k²}`. -/
noncomputable def s101bM5 (p : ℝ) (n : ℕ) : ℝ :=
  (n.choose (s101bk p n) : ℝ) * (1 - p) ^ (s101bk p n ^ 2)

/-- `E[W] ≤ M_n`. -/
lemma s101b_EW_le (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ ω ∈ (s101bd5 p n).Ωs, pr p (fun x => (s101bd5 p n).A ω x ∧ (s101bd5 p n).I ω x) ≤
      s101bM5 p n := by
  rw [← s100_ex_count, s101bM5, ← s055_ex_I (p := p) (n := n)]
  exact s055_ex_mono hp0.le hp1.le fun x => s101b_W_le x

/-- **Lemma 101(a), the (X) half: (X3) for frame 5**, every `0 < p < 1`: eventually
`0 < M_n` and `E[W] ≤ M_n`, and `Pr(W < M_n/4) → 0`. -/
theorem S101Ba_X3 (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ᶠ n in atTop, 0 < s101bM5 p n ∧
      ∑ ω ∈ (s101bd5 p n).Ωs, pr p (fun x => (s101bd5 p n).A ω x ∧ (s101bd5 p n).I ω x) ≤
        s101bM5 p n) ∧
    Tendsto (fun n => pr p (fun x => (s101bd5 p n).W x < 1 / 4 * s101bM5 p n)) atTop
      (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n : ℕ in atTop, 0 < s101bM5 p n ∧
      pr p (fun x => (s101bd5 p n).W x < 1 / 4 * s101bM5 p n) ≤ ε := by
    intro ε hε hε1
    have h33 := s101b_lemma33 hp0 hp1 (s101bk p) (ϑ := 2) (by norm_num) (s101b_f5_hk hp0 hp1)
      (ε := ε / 2) (by positivity) (by linarith)
    have hg := (tendsto_coverL hp0 hp1).eventually ((s101bg_tendsto hp0 hp1).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 8)))
    filter_upwards [h33, s101b_f5_bad hp0 hp1, hg] with n h33 hbad hg
    have hU : (((∅ : Finset (Fin n)).card : ℕ) : ℝ) ≤ coverL p n ^ 2 := by
      rw [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hM, hI⟩ := h33 ∅ hU
    have hcount := s101b_count hp0.le hp1.le (univ \ (∅ : Finset (Fin n))) (s101bk p n)
      (s101bG5 ∅ (s101bm₁ p n) (s101bm₂ p n)) hM (hbad ∅ hU)
    have hcard : (univ \ (∅ : Finset (Fin n))).card = n := by simp
    rw [hcard] at hM hI hcount
    refine ⟨hM, ?_⟩
    refine (pr_mono hp0.le hp1.le fun x hx => ?_).trans (hcount.trans (by linarith))
    have hge := s101b_W_ge (p := p) (hk := s101b_one_le_k p n) (hm := s101b_one_le_m₁ p n)
      (m₂ := s101bm₂ p n) x
    have hx' : (s101bd5 p n).W x < 1 / 4 * s101bM5 p n := hx
    have hW : (s101bd5 p n).W x =
        (s101bX5 p n (s101bk p n) (s101bm₁ p n) (s101bm₂ p n) (s101b_one_le_k p n)
          (s101b_one_le_m₁ p n)).W x := rfl
    rw [hW] at hx'
    unfold s101bM5 at hx'
    linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [key 1 one_pos le_rfl] with n hn
    exact ⟨hn.1, s101b_EW_le hp0 hp1 n⟩
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha (pr_nonneg hp0.le hp1.le _), fun a ha => ?_⟩
    filter_upwards [key (min (a / 2) 1) (lt_min (by linarith) one_pos) (min_le_right _ _)]
      with n hn
    exact lt_of_le_of_lt (hn.2.trans (min_le_left _ _)) (by linarith)

end Modal
