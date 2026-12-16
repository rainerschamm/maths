import Maths.Random.S178BAsym

/-!
# S178B, part 5: Theorem 178 (b), frame 38621150199 (`ℱ_C`), present at `p = 1/2`

The configurations `ω = (Q, R, T, V)` of Theorem 79, type B (frame 40699, `S079Defs`) with
`|V| = J = ⌈L⌉ + 2 j₁` (`s178DC`), the good event `s178σC` (`S178BSpec`), and the second moment of
Theorem 79 (`s079_ratio_le`) in the form `s178_present_half_b` (`θ = 2^{(63/64)(L+1)}`).

* Far pairs (`s178c_Lam`): `4|R ∩ R'| ≤ 3J` and `4|Q ∩ R'| ≤ 3J`; Lemma 80 with `M = J`
  (`s079_far_Lam`) gives `32|A ∩ A'| ≤ 31 J |U ∩ U'| ≤ 32 (63/64)(L + 1) |U ∩ U'|` (the book:
  "Lemma 80 assumes only that all eight sets have at most `M` points").
* Near and swapped pairs (`s178c_close`): the device of `S079Close` (`s079_close_pr`,
  `s079_sum_RQ`) with `M = J`, applied to the old event (implied by the new one); they contribute
  `Pr(G'_ω) · 8J ι'⁻¹ e₀^{-(c+k)} = O(L) Pr(G'_ω)`.
* First moment (`s178_Elow_rel`): at least `e^{-L/100}` times that of frame 30639, since
  `2ck + bk + bJ ≤ k² + ck + b(c + J)` (`c = k + 1 ≤ b + 1`).
* The partition (`s178σC_map`) on the event of the uniform facts.

**`s178c_present`: `Modal.Present (1/2) frameC`.**
-/

namespace Modal.S178B

open Finset Filter Topology Modal Modal.Random Modal.GenSM Modal.S178 Modal.S045

/-- The configurations of (b): those of Theorem 79, type B, with `|V| = J`, and the good event
`s178σC`. -/
noncomputable def s178DC (n : ℕ) : S062Data n 4 5 :=
  { s079D false n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s178J n) with
    Good := fun ω x => (s178σC (s178j1 n) ω).Holds x }

/-- The number of forbidden arrows `2ck + bk + bJ`. -/
noncomputable def s178αC (n : ℕ) : ℕ :=
  s079α (s062k30639 n) (s062c30639 n) (s062b30639 n) (s178J n)

/-- `e₀` of (b). -/
noncomputable def s178e0C (n : ℕ) : ℝ :=
  s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s062b30639 n, s178J n] s079rq

/-- The close term `Cl = 8 J ι'⁻¹ e₀^{-(c+k)}`. -/
noncomputable def s178Cl (n : ℕ) : ℝ :=
  8 * s178J n * (s178ι n)⁻¹ * (s178e0C n)⁻¹ ^ (s062c30639 n + s062k30639 n)

lemma s178DC_valid (n : ℕ) : S079Valid (s178DC n) where
  rq_inj := s079_rq_inj
  A_sub := s079_A_sub false
  good_A := fun _ _ _ hg i hi => (s178σC_holds_G hg).1 i hi
  good_E := fun _ _ _ hg _ hv => s079_good_E (s178σC_holds_G hg) hv

lemma s178DC_t (n : ℕ) : ∑ a, (s178DC n).s a = s178t n := by
  simp [s178DC, s079D, Fin.sum_univ_four, s178t]

/-- **One configuration.** -/
lemma s178c_pi : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s178DC n).s,
    (1 - 1 / 2 : ℝ) ^ s178αC n * s178ι n *
      s062e0 (1 - 1 / 2) (s178DC n).s (s178DC n).rq ^ (n - ∑ a, (s178DC n).s a) ≤
      pr (1 / 2) ((s178DC n).Good ω) := by
  filter_upwards [s178_facts] with n F
  intro ω hω
  obtain ⟨ek, ec, eb, eJ, e1⟩ := F.eps
  have hj : s178j1 n ≤ s178J n := by unfold s178J; omega
  have h := s178σC_pr_ge (n := n) (j₁ := s178j1 n) (ω := ω) hω hj F.ε_nonneg ek ec eb eJ e1
    (by have := F.tε_le; unfold s178t at this; exact this)
  rw [s178DC_t]
  have e0 : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) (s178DC n).s (s178DC n).rq ^ (n - s178t n) :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s178αC n := by positivity
  refine le_trans ?_ h
  have hι := F.ι_le
  unfold s178t at hι e0 ⊢
  calc (1 - 1 / 2 : ℝ) ^ s178αC n * s178ι n * s062e0 (1 - 1 / 2) (s178DC n).s (s178DC n).rq ^
        (n - (s062k30639 n + s062c30639 n + s062b30639 n + s178J n))
      ≤ (1 - 1 / 2 : ℝ) ^ s178αC n * ((1 - ((n - (s062k30639 n + s062c30639 n + s062b30639 n +
          s178J n) : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n)) *
          (1 - ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) *
            (6 * s178ε n))) *
        s062e0 (1 - 1 / 2) (s178DC n).s (s178DC n).rq ^
          (n - (s062k30639 n + s062c30639 n + s062b30639 n + s178J n)) := by
        gcongr
    _ = _ := rfl

/-- Every requirement set has `2^{-|X|} ≤ 3L/n`. -/
lemma s178c_eps : ∀ᶠ n : ℕ in atTop, ∀ r : Fin 5,
    (1 - 1 / 2 : ℝ) ^ (![s062k30639 n, s062c30639 n, s062b30639 n, s178J n] : Fin 4 → ℕ)
      (s079rq r).1 ≤ 3 * s059L n / n := by
  filter_upwards [s178_facts] with n F
  obtain ⟨hk, hc, hb, hj⟩ := F.req_le
  have hJ : (1 - 1 / 2 : ℝ) ^ s178J n ≤ (1 - 1 / 2 : ℝ) ^ s062j30639 n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold s178J; omega)
  intro r
  fin_cases r
  · exact hk
  · exact hc
  · exact hb
  · exact hJ.trans hj
  · exact hb

/-- **The far pairs** (Lemma 80 with `M = J`). -/
lemma s178c_Lam : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s178DC n).s,
    ∀ ω' ∈ s062Cfg n (s178DC n).s, s079far (s178J n) ω ω' →
      (2 : ℝ) ^ ((s178DC n).A ω ∩ (s178DC n).A ω').card ≤
        s178θb n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s178_facts] with n F
  intro ω hω ω' hω' hfar
  have hJ := F.J_le
  have hL := F.L
  have hjJ : (s062j30639 n : ℝ) ≤ s178J n := by
    have : s062j30639 n ≤ s178J n := by unfold s178J; omega
    exact_mod_cast this
  have hM : ∀ i, (s178DC n).s i ≤ s178J n := by
    have hk : s062k30639 n ≤ s178J n := by exact_mod_cast F.k2.trans (F.j1.trans hjJ)
    have hc : s062c30639 n ≤ s178J n := by exact_mod_cast F.c2.trans (F.j1.trans hjJ)
    have hb : s062b30639 n ≤ s178J n := by exact_mod_cast F.b2.trans (F.j1.trans hjJ)
    intro i; fin_cases i
    exacts [hk, hc, hb, le_rfl]
  have h := s079_far_Lam false hω hω' hM hfar.1 hfar.2
  set Λ := ((s178DC n).A ω ∩ (s178DC n).A ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hΛ : (Λ : ℝ) ≤ 63 / 64 * (s059L n + 1) * σ := by
    have : (0 : ℝ) ≤ σ := by positivity
    change 32 * (Λ : ℝ) ≤ 31 * s178J n * σ at h
    have h31 : 31 * (s178J n : ℝ) ≤ 32 * (63 / 64 * (s059L n + 1)) := by linarith
    nlinarith
  unfold s178θb
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- The conditions `M W_f ≤ 1/2`, `M W_g ≤ 1/2` of `s079_sum_RQ`, with `M = J`. -/
lemma s178c_W : ∀ᶠ n : ℕ in atTop,
    (s178J n : ℝ) * (s062b30639 n * (1 / 2 : ℝ) ^ s062k30639 n +
      n * (1 / 4 : ℝ) ^ s062k30639 n) ≤ 1 / 2 ∧
    (s178J n : ℝ) * (4 * s178J n * (8 ^ (s178J n / 4) *
      (1 / 2 : ℝ) ^ s062c30639 n) + n * (4 ^ (s178J n / 4) * (1 / 4 : ℝ) ^ s062c30639 n))
      ≤ 1 / 2 := by
  filter_upwards [s062_sizes30639, s059_eventually_L3,
    s062_ev_small 3 (b := 1 / 5) (by norm_num) 160 (c := 1) one_pos, s178_facts]
    with n hs hL3 hsm F
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, hnL, -, -⟩ := hL3
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL' : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hL0 : 0 < L := by linarith
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s062b30639 n
  set j := s178J n
  have hJL := F.J_le
  have hj : (j : ℝ) ≤ 2 * L := by linarith
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  set x := (1 / 2 : ℝ) ^ k with hx
  set y := (1 / 2 : ℝ) ^ c with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hnx : (n : ℝ) * x ≤ 3 * L := by nlinarith
  have hny : (n : ℝ) * y ≤ 2 * L := by nlinarith
  have h4k : (1 / 4 : ℝ) ^ k = x ^ 2 := by rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h4c : (1 / 4 : ℝ) ^ c = y ^ 2 := by rw [hy, ← pow_mul, mul_comm, pow_mul]; norm_num
  constructor
  · rw [h4k]
    -- `j (b x + n x²) ≤ 2L (L · 3L/n + 9L²/n) = 24 L³/n`
    have e1 : (j : ℝ) * (b * x + n * x ^ 2) * n = j * b * (n * x) + j * (n * x) ^ 2 := by ring
    have h1 : (j : ℝ) * (b * x + n * x ^ 2) * n ≤ 24 * L ^ 3 := by
      rw [e1]
      have := mul_le_mul hj b2 hb0 (by linarith)
      have h2 : (j : ℝ) * b * (n * x) ≤ 2 * L * L * (3 * L) :=
        mul_le_mul this hnx (by positivity) (by positivity)
      have h3 : (j : ℝ) * (n * x) ^ 2 ≤ 2 * L * (3 * L) ^ 2 :=
        mul_le_mul hj (pow_le_pow_left₀ (by positivity) hnx 2) (by positivity) (by positivity)
      nlinarith
    rw [← le_div_iff₀ hn0] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ hn0]; nlinarith
  · rw [h4c]
    have hA1 : (8 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (4 / 5 * L) := by
      have e : (8 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]; norm_num
      rw [e]
      have h1 : ((3 * (j / 4) : ℕ) : ℝ) ≤ 4 / 5 * L + 1 := by
        have : 4 * (3 * (j / 4)) ≤ 3 * j := by omega
        have : (4 * (3 * (j / 4) : ℕ) : ℝ) ≤ 3 * j := by exact_mod_cast this
        push_cast at this ⊢; linarith
      calc (2 : ℝ) ^ ((3 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 / 5 * L + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 * (2 : ℝ) ^ (4 / 5 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hA2 : (4 : ℝ) ^ (j / 4) ≤ 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      have e : (4 : ℝ) ^ (j / 4) = (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]; norm_num
      rw [e]
      have h1 : ((2 * (j / 4) : ℕ) : ℝ) ≤ 3 / 5 * L + 1 := by
        have : 4 * (2 * (j / 4)) ≤ 2 * j := by omega
        have : (4 * (2 * (j / 4) : ℕ) : ℝ) ≤ 2 * j := by exact_mod_cast this
        push_cast at this ⊢; linarith
      calc (2 : ℝ) ^ ((2 * (j / 4) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 2 * (2 : ℝ) ^ (3 / 5 * L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hA10 : (0 : ℝ) ≤ (8 : ℝ) ^ (j / 4) := by positivity
    have hA20 : (0 : ℝ) ≤ (4 : ℝ) ^ (j / 4) := by positivity
    -- `y ≤ 2L 2^{-L}`
    have hinv : (n : ℝ)⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hy' : y ≤ 2 * L * (2 : ℝ) ^ (-L) := by
      rw [← hinv, ← div_eq_mul_inv, le_div_iff₀ hn0]; linarith
    have e2 : (2 : ℝ) ^ (4 / 5 * L) * (2 : ℝ) ^ (-L) = (2 : ℝ) ^ (-(1 / 5 * L)) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have e3 : (n : ℝ) * (2 : ℝ) ^ (3 / 5 * L) * ((2 : ℝ) ^ (-L)) ^ 2 =
        (2 : ℝ) ^ (-(2 / 5 * L)) := by
      rw [hnL', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]; ring_nf
    have e4 : (2 : ℝ) ^ (-(2 / 5 * L)) ≤ (2 : ℝ) ^ (-(1 / 5 * L)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-L) := by positivity
    have hT1 : (j : ℝ) * (4 * j * (8 ^ (j / 4) * y)) ≤ 64 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 5 * L))) := by
      calc (j : ℝ) * (4 * j * (8 ^ (j / 4) * y))
          ≤ (2 * L) * (4 * (2 * L) * ((2 * (2 : ℝ) ^ (4 / 5 * L)) * (2 * L * (2 : ℝ) ^ (-L)))) := by
            gcongr
        _ = 64 * (L ^ 3 * ((2 : ℝ) ^ (4 / 5 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = _ := by rw [e2]
    have hT2 : (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2)) ≤
        16 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 5 * L))) := by
      calc (j : ℝ) * (n * (4 ^ (j / 4) * y ^ 2))
          ≤ (2 * L) * (n * ((2 * (2 : ℝ) ^ (3 / 5 * L)) * (2 * L * (2 : ℝ) ^ (-L)) ^ 2)) := by
            gcongr
        _ = 16 * (L ^ 3 * ((n : ℝ) * (2 : ℝ) ^ (3 / 5 * L) * ((2 : ℝ) ^ (-L)) ^ 2)) := by ring
        _ = 16 * (L ^ 3 * (2 : ℝ) ^ (-(2 / 5 * L))) := by rw [e3]
        _ ≤ _ := by gcongr
    have : 160 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 5 * L))) ≤ 1 := hsm
    nlinarith



/-- `e₀⁻¹^{c+k} ≤ 3` and `e₀ > 0`. -/
lemma s178e0C_facts : ∀ᶠ n : ℕ in atTop, 0 < s178e0C n ∧
    (s178e0C n)⁻¹ ^ (s062c30639 n + s062k30639 n) ≤ 3 := by
  filter_upwards [s178c_eps, s062_sizes30639, s062_ev_small 2 (b := 1) one_pos 60 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hε hs h60 hL hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h60' : 60 * s059L n ^ 2 ≤ n := by
    have : 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h60
    rw [one_mul, ← hinv] at this
    have e : 60 * s059L n ^ 2 = 60 * (s059L n ^ 2 * (n : ℝ)⁻¹) * n := by field_simp
    rw [e]; nlinarith
  have hx : (15 : ℝ) * s059L n / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; nlinarith
  have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
    ![s062k30639 n, s062c30639 n, s062b30639 n, s178J n] s079rq hε
  push_cast at h
  have he : 1 - 15 * s059L n / n ≤ s178e0C n := by
    unfold s178e0C; rw [show (15 : ℝ) * s059L n / n = 5 * (3 * s059L n / n) by ring]; exact h
  have hx0 : (0 : ℝ) ≤ 15 * s059L n / n := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : (s178e0C n)⁻¹ ≤ Real.exp (2 * (15 * s059L n / n)) :=
    (inv_anti₀ (by linarith) he).trans (s062_inv_le_exp hx0 hx)
  have hck : ((s062c30639 n + s062k30639 n : ℕ) : ℝ) ≤ 2 * s059L n := by push_cast; linarith
  calc (s178e0C n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ Real.exp (2 * (15 * s059L n / n)) ^ (s062c30639 n + s062k30639 n) :=
        pow_le_pow_left₀ (by have : 0 < s178e0C n := by linarith
                             positivity) h1 _
    _ = Real.exp (((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (15 * s059L n / n))) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc ((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (15 * s059L n / n))
            ≤ 2 * s059L n * (2 * (15 * s059L n / n)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = 60 * s059L n ^ 2 / n := by ring
          _ ≤ 1 := by rw [div_le_one hn0]; exact h60'
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- **The near and swapped pairs** of one configuration. -/
lemma s178c_close : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s178DC n).s,
    ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far (s178J n) ω ω'),
      pr (1 / 2) (fun x => (s178DC n).Good ω x ∧ (s178DC n).Good ω' x) ≤
        pr (1 / 2) ((s178DC n).Good ω) * s178Cl n := by
  filter_upwards [s178_facts, s079_c_eq, s178c_W, s178c_pi, s178_ι_pos, s178c_eps]
    with n F hc hW hπ hι hε
  have k2 := F.k2; have c2 := F.c2; have b2 := F.b2; have j1 := F.j1; have hJL := F.J_le
  have hn := F.n1; have hL := F.L; have hnL := F.L2n
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s062b30639 n
  set j := s178J n
  have hjJ : s062j30639 n ≤ j := by unfold j s178J; omega
  have hjJ' : (s062j30639 n : ℝ) ≤ j := by exact_mod_cast hjJ
  have hkj : k ≤ j := by exact_mod_cast k2.trans (j1.trans hjJ')
  have hcj : c ≤ j := by exact_mod_cast c2.trans (j1.trans hjJ')
  have hbj : b ≤ j := by exact_mod_cast b2.trans (j1.trans hjJ')
  have hj1 : 1 ≤ j := by have := F.i1; unfold j s178J; omega
  have hck : k + c + b + j + (c + k) ≤ n := by
    have : ((k + c + b + j + (c + k) : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  set e0 := s178e0C n with he0
  have he0pos : 0 < e0 := by
    have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) ![k, c, b, j] s079rq
      hε
    have h2 : (5 : ℝ) * (3 * s059L n / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hn)]; nlinarith
    push_cast at h
    exact lt_of_lt_of_le (by linarith) h
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hιpos : 0 < s178ι n := hι
  intro ω hω
  have hω4 : ω ∈ s062Cfg n ![k, c, b, j] := hω
  have hA : (s079A false ω).card = s079α k c b j := s079_card_A false hω4
  -- one side
  have hside : ∀ xi yi : Fin 4, (xi = 1 ∧ yi = 0) ∨ (xi = 0 ∧ yi = 1) →
      ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => 3 * j < 4 * (ω xi ∩ ω' 1).card),
        pr (1 / 2) (fun x => s079Good false ω x ∧ s079Good false ω' x) ≤
      pr (1 / 2) ((s178DC n).Good ω) * ((s178ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
    intro xi yi hxy
    have h1 := s079_close_pr (a := false) (b := b) (j := j) hω (xi := xi) (M := j) hck
    have h2 := s079_sum_RQ (a := false) hω4 hxy hj1 hc hcj hbj le_rfl hW.1 hW.2
    refine h1.trans ?_
    rw [hA]
    have ht : ∑ i, (s178DC n).s i = k + c + b + j := by
      simp [s178DC, s079D, Fin.sum_univ_four, k, c, b, j]
    have hπω : (1 - 1 / 2 : ℝ) ^ s079α k c b j * s178ι n * e0 ^ (n - (k + c + b + j)) ≤
        pr (1 / 2) ((s178DC n).Good ω) := by
      have := hπ ω hω; rw [ht] at this; exact this
    have h12 : (1 / 2 : ℝ) ^ s079α k c b j = (1 - 1 / 2 : ℝ) ^ s079α k c b j := by norm_num
    rw [h12]
    change (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) * _ ≤ _
    have hsplit : e0 ^ (n - (k + c + b + j)) =
        e0 ^ (n - (k + c + b + j) - (c + k)) * e0 ^ (c + k) := by
      rw [← pow_add]; congr 1; omega
    have hπω' : (1 - 1 / 2 : ℝ) ^ s079α k c b j * s178ι n *
        e0 ^ (n - (k + c + b + j) - (c + k)) * e0 ^ (c + k) ≤
        pr (1 / 2) ((s178DC n).Good ω) := by
      calc _ = (1 - 1 / 2 : ℝ) ^ s079α k c b j * s178ι n * e0 ^ (n - (k + c + b + j)) := by
            rw [hsplit]; ring
        _ ≤ _ := hπω
    have hpow : 0 < e0 ^ (c + k) := pow_pos he0pos _
    have hS0 : 0 ≤ ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A false ω).card :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) *
          ∑ RQ ∈ s079PX ω xi c k j, (1 / 2 : ℝ) ^ (s079K RQ.1 RQ.2 \ s079A false ω).card
        ≤ (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) * (4 * j) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((1 - 1 / 2 : ℝ) ^ s079α k c b j * s178ι n * e0 ^ (n - (k + c + b + j) - (c + k)) *
            e0 ^ (c + k)) * ((s178ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := by
          have h1 : s178ι n * (s178ι n)⁻¹ = 1 := mul_inv_cancel₀ hιpos.ne'
          have h2 : e0 ^ (c + k) * e0⁻¹ ^ (c + k) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ he0pos.ne', one_pow]
          calc _ = (1 - 1 / 2 : ℝ) ^ s079α k c b j * e0 ^ (n - (k + c + b + j) - (c + k)) *
                (4 * j) * ((s178ι n * (s178ι n)⁻¹) * (e0 ^ (c + k) * e0⁻¹ ^ (c + k))) := by
                rw [h1, h2]; ring
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hπω' (by positivity)
  -- the two sides
  have hsub : (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far j ω ω') ⊆
      (s062Cfg n (s178DC n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card) ∪
        (s062Cfg n (s178DC n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card) := by
    intro ω' h
    simp only [mem_filter, mem_union, s079far, not_and_or, not_le] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s079Good false ω x ∧ s079Good false ω' x) with hfdef
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  set S1 := (s062Cfg n (s178DC n).s).filter (fun ω' => 3 * j < 4 * (ω 1 ∩ ω' 1).card)
  set S0 := (s062Cfg n (s178DC n).s).filter (fun ω' => 3 * j < 4 * (ω 0 ∩ ω' 1).card)
  have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S0) (f := f)
  have hi0 : 0 ≤ ∑ ω' ∈ S1 ∩ S0, f ω' := Finset.sum_nonneg fun ω' _ => hf0 ω'
  have hR : ∑ ω' ∈ S1, f ω' ≤ pr (1 / 2) ((s178DC n).Good ω) *
      ((s178ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 1 0 (Or.inl ⟨rfl, rfl⟩)
  have hQ : ∑ ω' ∈ S0, f ω' ≤ pr (1 / 2) ((s178DC n).Good ω) *
      ((s178ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j)) := hside 0 1 (Or.inr ⟨rfl, rfl⟩)
  have hmono : ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
      ∑ ω' ∈ S1 ∪ S0, f ω' := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω' _ _ => hf0 ω'
  have hG : ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far j ω ω'),
      pr (1 / 2) (fun x => (s178DC n).Good ω x ∧ (s178DC n).Good ω' x) ≤
      ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' :=
    Finset.sum_le_sum fun ω' _ => pr_mono (by norm_num) (by norm_num) fun x hx =>
      ⟨s178σC_holds_G hx.1, s178σC_holds_G hx.2⟩
  refine hG.trans ?_
  unfold s178Cl
  change ∑ ω' ∈ (s062Cfg n (s178DC n).s).filter (fun ω' => ¬ s079far j ω ω'), f ω' ≤
    pr (1 / 2) ((s178DC n).Good ω) * (8 * j * (s178ι n)⁻¹ * e0⁻¹ ^ (c + k))
  have e8 : pr (1 / 2) ((s178DC n).Good ω) * (8 * j * (s178ι n)⁻¹ * e0⁻¹ ^ (c + k)) =
      2 * (pr (1 / 2) ((s178DC n).Good ω) * ((s178ι n)⁻¹ * e0⁻¹ ^ (c + k) * (4 * j))) := by
    ring
  rw [e8]
  linarith

/-- The forbidden arrows grow by at most `b (J - j)` against frame 30639. -/
lemma s178c_α : ∀ᶠ n : ℕ in atTop, s178αC n ≤ s062α30639 (s062k30639 n) (s062c30639 n)
    (s062b30639 n) (s062j30639 n) + s062b30639 n * (s178J n - s062j30639 n) := by
  filter_upwards [s079_c_eq, s079_k_le_b] with n hc hkb
  unfold s178αC s079α s062α30639
  rw [← hc]
  have hJ : s178J n = s062j30639 n + 2 * s178j1 n := rfl
  rw [hJ, Nat.add_sub_cancel_left]
  set k := s062k30639 n
  set b := s062b30639 n
  set j := s062j30639 n
  set m := 2 * s178j1 n
  have : k * k ≤ b * k := Nat.mul_le_mul_right k hkb
  nlinarith

lemma s178c_Elow : ∀ᶠ n : ℕ in atTop, Real.exp (-(s059L n / 100)) * s062Elow30639 n ≤
    s062Elow (1 / 2) (s178DC n) (s178αC n) (s178ι n) :=
  s178_Elow_rel s178DC s178αC (fun _ => rfl) (fun _ => rfl) s178c_α

/-- The first moment is at least `e^{0.39 L - 24 ln² L - 38}`. -/
lemma s178c_Elow_exp : ∀ᶠ n : ℕ in atTop,
    Real.exp (39 / 100 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38) ≤
      s062Elow (1 / 2) (s178DC n) (s178αC n) (s178ι n) := by
  filter_upwards [s062_Elow30639_ev, s178c_Elow] with n hE hn
  obtain ⟨Y, -, h1, h2⟩ := hE
  refine le_trans ?_ hn
  have := h2.trans h1
  calc Real.exp (39 / 100 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38)
      = Real.exp (-(s059L n / 100)) *
        Real.exp (4 / 10 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- **`Cl / E_low → 0`.** -/
lemma s178c_ClE : Tendsto (fun n => s178Cl n / s062Elow (1 / 2) (s178DC n) (s178αC n)
    (s178ι n)) atTop (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 29 / 100) (by norm_num) 24 38).comp s059_tendsto_L
  have hlim : Tendsto (fun n : ℕ => 96 * Real.exp (-(29 / 100 * s059L n -
      24 * Real.log (s059L n) ^ 2 - 38))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul 96)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s178c_Elow_exp, s178e0C_facts, s178_ι_pos] with n h1 he hι
    unfold s178Cl
    have := he.1
    exact div_nonneg (by positivity) ((Real.exp_pos _).le.trans h1)
  · filter_upwards [s178c_Elow_exp, s178e0C_facts, s178_facts] with n hE he F
    set L := s059L n
    have hι' : 1 / 2 ≤ s178ι n := F.ι_half
    have hE0 : 0 < Real.exp (39 / 100 * L - 24 * Real.log L ^ 2 - 38) := Real.exp_pos _
    have hCl : s178Cl n ≤ 96 * Real.exp (L / 10) := by
      unfold s178Cl
      have hinvι : (s178ι n)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hq := Real.quadratic_le_exp_of_nonneg (x := L / 10) (by have := F.L; positivity)
      have hL := F.L
      have hL1 : L + 1 ≤ Real.exp (L / 10) := by nlinarith
      have hj : (s178J n : ℝ) ≤ 2 * (L + 1) := by have := F.J_le; linarith
      calc 8 * (s178J n : ℝ) * (s178ι n)⁻¹ * (s178e0C n)⁻¹ ^ (s062c30639 n + s062k30639 n)
          ≤ 8 * (2 * (L + 1)) * 2 * 3 := by
            have : 0 ≤ (s178ι n)⁻¹ := by have : 0 < s178ι n := by linarith
                                         positivity
            gcongr
            all_goals first | exact he.2 | (have := he.1; positivity)
        _ ≤ 96 * Real.exp (L / 10) := by nlinarith
    calc s178Cl n / s062Elow (1 / 2) (s178DC n) (s178αC n) (s178ι n)
        ≤ 96 * Real.exp (L / 10) / Real.exp (39 / 100 * L - 24 * Real.log L ^ 2 - 38) :=
          div_le_div₀ (by positivity) hCl hE0 hE
      _ = 96 * Real.exp (-(29 / 100 * L - 24 * Real.log L ^ 2 - 38)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; ring_nf

/-- **Theorem 178 (b)**: frame 38621150199 (`ℱ_C`) is present at `p = 1/2`. -/
theorem s178c_present : Modal.Present (1 / 2) frameC := by
  refine s178_present_half_b (m := 4) (R := 5) frameC s178DC
    (fun n x => s059E15831 (s178j1 n) (s178t n) x) s178αC s178ι s178Cl
    (fun n => s079far (s178J n)) (K := 5) (by norm_num) (Eventually.of_forall s178DC_valid)
    (Eventually.of_forall fun n ω hω => s079_card_A false hω) s178_ι_pos s178_ι_tendsto
    s178c_pi ?_ ?_ s178c_Lam ?_ s178c_close ?_ s178c_ClE ?_
    (s178_notE_tendsto s178j1 s178t s178_j1_facts s178_t8)
  · filter_upwards [s178_facts] with n F
    rw [s178DC_t]; have := F.t_le; linarith
  · filter_upwards [s178c_eps, s178_facts] with n hε F
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have hL := F.L
    have h35 : 3 * s059L n / n ≤ 5 * s059L n / n :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    exact fun r => (hε r).trans h35
  · filter_upwards [s178e0C_facts, s178_ι_pos] with n he hι
    unfold s178Cl
    have := he.1
    positivity
  · filter_upwards [s178c_Elow_exp] with n h
    exact (Real.exp_pos _).trans_le h
  · filter_upwards [s178_facts] with n F
    intro x ω hω hG hE
    have hcard := (s062_mem_cfg.1 hω).1
    have h1 : (ω 1).Nonempty := by
      rw [← card_pos, hcard 1]; exact F.c1
    have hj : s178j1 n ≤ (ω 3).card := by
      rw [hcard 3]; change s178j1 n ≤ s178J n; unfold s178J; omega
    refine s178σC_map hω h1 hj hG ?_
    rw [s062_card_U hω, s178DC_t]; exact hE

end Modal.S178B
