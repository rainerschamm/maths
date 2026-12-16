import Maths.Random.S178BSpec

/-!
# S178B, part 2: the sizes and the first moment

**Our sizes** (the book's for `S, C, B` resp. `Q, R, T`; the leaf class enlarged differently):
`L = log₂ n`, `k, c, b` those of frame 30639 (`S062A30639`: `n 2^{-k} ∈ [√2 L, 2√2 L]`,
`n 2^{-c} ∈ [L/√2, √2 L]`, `n 2^{-b} ∈ [L/(2√2), L/√2]`), `j = ⌈L⌉`, `j₁ = ⌈3 log₂ L⌉`
(`s178j1`), and the leaf class has `J = j + 2 j₁` points (`s178J`): `|L₁| = j₁`,
`|L₂| = j + j₁`. The book takes `|L₂| = j`; we take `j₁` more points so that `n 2^{-|L₂|} ≤ L^{-3}`
and the requirement into `L₂` costs only a factor `1 - o(1)` against the old requirement into
the whole class (this is what lets the generic second moments of `S062`/`S079`, whose outside
requirements are class requirements, be used unchanged).

Here:
* `s178_Elow_ge` (fixed `n`): the first-moment lower bound of a configuration space with the
  leaf class enlarged from `j` to `J` points, compared with the old one:
  `E_low' ≥ (1 - t'²/n) ι' ((n - J) 2^{-b} / J)^{J - j} E_low`, if the forbidden arrows grow by at
  most `b (J - j)`;
* `s178b_facts`: the size facts at large `n`;
* `s178ι`: the factor `ι' = (1 - 2^{-j₁}) (1 - 6 t' ε)` with `ε = 3L/n + 2^{-j₁}`, `ι' → 1`.
-/

namespace Modal.S178B

open Finset Filter Topology Modal Modal.Random Modal.GenSM Modal.S178 Modal.S045

/-! ## Fixed `n`: counting -/

/-- `C(n, j) ((n - J)/J)^{J - j} ≤ C(n, J)`. -/
lemma s178_choose_ge {n j J : ℕ} (hjJ : j ≤ J) (hJn : J ≤ n) (hJ : 0 < J) :
    (n.choose j : ℝ) * (((n : ℝ) - J) / J) ^ (J - j) ≤ n.choose J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnJ : (0 : ℝ) ≤ (n : ℝ) - J := by
    have : (J : ℝ) ≤ n := by exact_mod_cast hJn
    linarith
  have key : ∀ m, j + m ≤ J → (n.choose j : ℝ) * (((n : ℝ) - J) / J) ^ m ≤ n.choose (j + m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have e := Nat.choose_succ_right_eq n (j + m)
      have e' : ((n.choose (j + m + 1) : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) =
          (n.choose (j + m) : ℝ) * ((n - (j + m) : ℕ) : ℝ) := by exact_mod_cast e
      have hpos : (0 : ℝ) < ((j + m + 1 : ℕ) : ℝ) := by positivity
      have hle : ((n : ℝ) - J) / J ≤ ((n - (j + m) : ℕ) : ℝ) / ((j + m + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hJ0 hpos, Nat.cast_sub (by omega)]
        have : ((j + m + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hm
        push_cast at this ⊢
        nlinarith
      have hc0 : (0 : ℝ) ≤ n.choose (j + m) := by positivity
      have hx0 : 0 ≤ ((n : ℝ) - J) / J := div_nonneg hnJ hJ0.le
      calc (n.choose j : ℝ) * (((n : ℝ) - J) / J) ^ (m + 1)
          = (n.choose j : ℝ) * (((n : ℝ) - J) / J) ^ m * (((n : ℝ) - J) / J) := by ring
        _ ≤ (n.choose (j + m) : ℝ) * (((n - (j + m) : ℕ) : ℝ) / ((j + m + 1 : ℕ) : ℝ)) :=
            mul_le_mul h1 hle hx0 hc0
        _ = n.choose (j + (m + 1)) := by
            rw [show j + (m + 1) = j + m + 1 by ring]
            field_simp
            linarith [e']
  have := key (J - j) (by omega)
  rwa [show j + (J - j) = J by omega] at this

/-- `|Cfg| ≤ ∏ C(n, s_a)`. -/
lemma s178_card_cfg_le {n m : ℕ} (s : Fin m → ℕ) :
    ((s062Cfg n s).card : ℝ) ≤ ∏ a, (n.choose (s a) : ℝ) := by
  have h : (s062Cfg n s).card ≤ (Fintype.piFinset fun a =>
      powersetCard (s a) (univ : Finset (Fin n))).card := card_filter_le _ _
  rw [Fintype.card_piFinset] at h
  have h' : ((s062Cfg n s).card : ℝ) ≤ ((∏ a, (powersetCard (s a)
      (univ : Finset (Fin n))).card : ℕ) : ℝ) := by exact_mod_cast h
  refine h'.trans (le_of_eq ?_)
  push_cast
  exact Finset.prod_congr rfl fun a _ => by rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- `e₀` grows with the sizes. -/
lemma s178_e0_mono {m R : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {s s' : Fin m → ℕ}
    (hs : ∀ a, s a ≤ s' a) (rq : Fin R → Fin m × Bool) : s062e0 q s rq ≤ s062e0 q s' rq := by
  unfold s062e0
  refine Finset.prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
  · have := pow_le_one₀ hq0 hq1 (n := s (rq r).1); linarith
  · have := pow_le_pow_of_le_one hq0 hq1 (hs (rq r).1); linarith

/-- **The first moment with an enlarged leaf class.** `D` has the sizes `(k, c, b, j)`, `D'` the
sizes `(k, c, b, J)` and the same requirements; the forbidden arrows grow by at most
`b (J - j)`. -/
theorem s178_Elow_ge {n R : ℕ} (D D' : S062Data n 4 R) {k c b j J : ℕ}
    (hs : D.s = ![k, c, b, j]) (hs' : D'.s = ![k, c, b, J]) (hrq : D.rq = D'.rq)
    (hjJ : j ≤ J) (hJn : J ≤ n) (hJ : 0 < J) {α α' : ℕ} (hα : α' ≤ α + b * (J - j))
    {ι ι' : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hι'0 : 0 ≤ ι')
    (ht2 : ((k + c + b + J : ℕ) : ℝ) ^ 2 ≤ n) :
    (1 - ((k + c + b + J : ℕ) : ℝ) ^ 2 / n) * ι' *
      ((((n : ℝ) - J) * (1 - 1 / 2 : ℝ) ^ b) / J) ^ (J - j) * s062Elow (1 / 2) D α ι ≤
      s062Elow (1 / 2) D' α' ι' := by
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 ≤ q := by norm_num [hq]
  have hq1 : q ≤ 1 := by norm_num [hq]
  set e0 := s062e0 q D.s D.rq with he0
  set e0' := s062e0 q D'.s D'.rq with he0'
  have he00 : 0 ≤ e0 := s062e0_nonneg hq0 hq1 _ _
  have he01 : e0 ≤ 1 := s062e0_le_one hq0 hq1 _ _
  have hee : e0 ≤ e0' := by
    rw [he0, he0', hrq]
    refine s178_e0_mono hq0 hq1 (fun a => ?_) _
    rw [hs, hs']; fin_cases a <;> simp [hjJ]
  have ht : ∑ a, D.s a = k + c + b + j := by rw [hs]; simp [Fin.sum_univ_four]
  have ht' : ∑ a, D'.s a = k + c + b + J := by rw [hs']; simp [Fin.sum_univ_four]
  -- the old first moment from above
  have hold : s062Elow (1 / 2) D α ι ≤
      (n.choose k : ℝ) * n.choose c * n.choose b * n.choose j *
        (q ^ α * e0 ^ (n - (k + c + b + j))) := by
    unfold s062Elow
    rw [ht]
    have hc : ((s062Cfg n D.s).card : ℝ) ≤ (n.choose k : ℝ) * n.choose c * n.choose b *
        n.choose j := by
      have := s178_card_cfg_le (n := n) D.s
      rw [hs] at this ⊢
      simpa [Fin.prod_univ_four] using this
    have h1 : q ^ α * ι * e0 ^ (n - (k + c + b + j)) ≤ q ^ α * e0 ^ (n - (k + c + b + j)) := by
      have : 0 ≤ q ^ α * e0 ^ (n - (k + c + b + j)) := by positivity
      nlinarith
    exact mul_le_mul hc h1 (by positivity) (by positivity)
  -- the new one from below
  have hnew : (n.choose k : ℝ) * n.choose c * n.choose b * n.choose J *
      (1 - ((k + c + b + J : ℕ) : ℝ) ^ 2 / n) * (q ^ α' * ι' * e0' ^ (n - (k + c + b + J))) ≤
      s062Elow (1 / 2) D' α' ι' := by
    unfold s062Elow
    rw [ht']
    have hc : (n.choose k : ℝ) * n.choose c * n.choose b * n.choose J *
        (1 - ((k + c + b + J : ℕ) : ℝ) ^ 2 / n) ≤ ((s062Cfg n D'.s).card : ℝ) := by
      have := s062_card_cfg_ge D'.s hn
      rw [hs'] at this ⊢
      simpa [Fin.prod_univ_four, Fin.sum_univ_four] using this
    have he' : 0 ≤ e0' := s062e0_nonneg hq0 hq1 _ _
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  -- the pieces
  have hch := s178_choose_ge (n := n) hjJ hJn hJ
  have hpow : q ^ α * (q ^ b) ^ (J - j) ≤ q ^ α' := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_of_le_one hq0 hq1 hα
  have hexp : e0 ^ (n - (k + c + b + j)) ≤ e0' ^ (n - (k + c + b + J)) :=
    (pow_le_pow_of_le_one he00 he01 (by omega)).trans (pow_le_pow_left₀ he00 hee _)
  have hfr : 0 ≤ 1 - ((k + c + b + J : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one hn0]; exact ht2
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hnJ : (0 : ℝ) ≤ (n : ℝ) - J := by
    have : (J : ℝ) ≤ n := by exact_mod_cast hJn
    linarith
  have hsplit : (((n : ℝ) - J) * q ^ b / J) ^ (J - j) = (((n : ℝ) - J) / J) ^ (J - j) *
      (q ^ b) ^ (J - j) := by rw [← mul_pow]; congr 1; ring
  set X := (n.choose k : ℝ) * n.choose c * n.choose b
  have hX : 0 ≤ X := by positivity
  set F := 1 - ((k + c + b + J : ℕ) : ℝ) ^ 2 / n
  set Y := (((n : ℝ) - J) / J) ^ (J - j)
  have hY : 0 ≤ Y := by positivity
  set Z := (q ^ b) ^ (J - j)
  have hZ : 0 ≤ Z := by positivity
  set E := e0 ^ (n - (k + c + b + j))
  have hE : 0 ≤ E := by positivity
  set E' := e0' ^ (n - (k + c + b + J))
  calc F * ι' * (((n : ℝ) - J) * q ^ b / J) ^ (J - j) * s062Elow (1 / 2) D α ι
      ≤ F * ι' * (Y * Z) * (X * n.choose j * (q ^ α * E)) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hold (by positivity)
    _ = X * ((n.choose j : ℝ) * Y) * F * (ι' * ((q ^ α * Z) * E)) := by ring
    _ ≤ X * n.choose J * F * (ι' * (q ^ α' * E')) := by
        gcongr
    _ = X * n.choose J * F * (q ^ α' * ι' * E') := by ring
    _ ≤ _ := hnew

/-! ## The sizes -/

/-- The size of the leaf class: `J = ⌈L⌉ + 2 j₁`. -/
noncomputable def s178J (n : ℕ) : ℕ := s062j30639 n + 2 * s178j1 n

/-- The size of the support: `t' = k + c + b + J`. -/
noncomputable def s178t (n : ℕ) : ℕ := s062k30639 n + s062c30639 n + s062b30639 n + s178J n

/-- `ε = 3L/n + 2^{-j₁}`: a bound for `2^{-|X|}` for every requirement set. -/
noncomputable def s178ε (n : ℕ) : ℝ := 3 * s059L n / n + (1 - 1 / 2 : ℝ) ^ s178j1 n

/-- `ι' = (1 - 2^{-j₁}) (1 - 6 t' ε)`. -/
noncomputable def s178ι (n : ℕ) : ℝ :=
  (1 - (1 - 1 / 2 : ℝ) ^ s178j1 n) * (1 - (s178t n : ℝ) * (6 * s178ε n))

/-- `log₂ L ≤ L / 6000` for large `L`. -/
lemma s178_logb_small : ∀ᶠ L : ℝ in atTop, Real.logb 2 L ≤ L / 6000 := by
  have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl := Real.log_two_gt_d9
  filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
    eventually_gt_atTop (0 : ℝ)] with L h hL
  rw [div_le_iff₀ hL] at h
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

/-- **The size facts** at a large `n`. -/
structure S178Facts (n : ℕ) : Prop where
  n1 : 1 ≤ n
  L : 6000 ≤ s059L n
  L2n : 200 * s059L n ^ 2 ≤ n
  k1 : 1 ≤ s062k30639 n
  k2 : (s062k30639 n : ℝ) ≤ s059L n
  k5 : (n : ℝ) * (1 / 2 : ℝ) ^ s062k30639 n ≤ 2 * √2 * s059L n
  c1 : 1 ≤ s062c30639 n
  c2 : (s062c30639 n : ℝ) ≤ s059L n
  c5 : (n : ℝ) * (1 / 2 : ℝ) ^ s062c30639 n ≤ √2 * s059L n
  b1 : 1 ≤ s062b30639 n
  b2 : (s062b30639 n : ℝ) ≤ s059L n
  b4 : √2 / 2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s062b30639 n
  b5 : (n : ℝ) * (1 / 2 : ℝ) ^ s062b30639 n ≤ √2 / 2 * s059L n
  j1 : s059L n ≤ s062j30639 n
  j2 : (s062j30639 n : ℝ) < s059L n + 1
  i1 : 1 ≤ s178j1 n
  i2 : (s178j1 n : ℝ) ≤ s059L n / 1000
  i3 : (1 - 1 / 2 : ℝ) ^ s178j1 n * s059L n ^ 3 ≤ 1

lemma s178_facts : ∀ᶠ n : ℕ in atTop, S178Facts n := by
  have hlog := s059_tendsto_L.eventually s178_logb_small
  filter_upwards [s062_sizes30639, s178_j1_facts, hlog, s059_tendsto_L.eventually_ge_atTop 6000,
    s062_ev_small 2 (b := 1) one_pos 200 (c := 1) one_pos, eventually_ge_atTop 1]
    with n hs hj hlg hL h2 hn
  obtain ⟨⟨k1, k2, -, -, k5⟩, ⟨c1, c2, -, -, c5⟩, ⟨b1, b2, -, b4, b5⟩, ⟨j1, j2⟩⟩ := hs
  obtain ⟨i1, i2⟩ := hj
  have hL0 : 0 < s059L n := by linarith
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-s059L n) := s062_inv_n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hn, hL, ?_, k1, k2, k5, c1, c2, c5, b1, b2, b4, b5, j1, j2, i1, ?_, ?_⟩
  · have h2' : 200 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) ≤ 1 := by simpa using h2
    rw [← hinv] at h2'
    have : 200 * s059L n ^ 2 = 200 * (s059L n ^ 2 * (n : ℝ)⁻¹) * n := by field_simp
    rw [this]; nlinarith
  · linarith
  · -- `2^{-j₁} ≤ 2^{-3 log₂ L} = L^{-3}`
    have hge : 3 * Real.logb 2 (s059L n) ≤ s178j1 n := Nat.le_ceil _
    have e1 : (1 - 1 / 2 : ℝ) ^ s178j1 n = (2 : ℝ) ^ (-(s178j1 n : ℝ)) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s059_half_pow]
    have e2 : s059L n ^ 3 = (2 : ℝ) ^ (3 * Real.logb 2 (s059L n)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0]
      norm_cast
    rw [e1, e2, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

section Facts

variable {n : ℕ} (F : S178Facts n)
include F

lemma S178Facts.J_le : (s178J n : ℝ) ≤ s059L n + 1 + s059L n / 500 := by
  have := F.j2; have := F.i2
  unfold s178J; push_cast; linarith

lemma S178Facts.t_le : (s178t n : ℝ) ≤ 5 * s059L n := by
  have := F.J_le; have := F.k2; have := F.c2; have := F.b2; have := F.L
  unfold s178t; push_cast; linarith

lemma S178Facts.Lj₁ : (1 - 1 / 2 : ℝ) ^ s178j1 n ≤ 1 / s059L n ^ 3 := by
  have h := F.i3
  have hL : 0 < s059L n ^ 3 := by have := F.L; positivity
  rw [le_div_iff₀ hL]; exact h

lemma S178Facts.nj : (n : ℝ) * (1 - 1 / 2 : ℝ) ^ s062j30639 n ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have := s062_half_pow_le (i := s062j30639 n) (x := s059L n) F.j1
  rw [← s062_inv_n F.n1] at this
  calc (n : ℝ) * (1 - 1 / 2 : ℝ) ^ s062j30639 n ≤ n * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left this hn0.le
    _ = 1 := by field_simp

/-- Every requirement set has `2^{-|X|} ≤ 3L/n`. -/
lemma S178Facts.req_le : (1 - 1 / 2 : ℝ) ^ s062k30639 n ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ s062c30639 n ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ s062b30639 n ≤ 3 * s059L n / n ∧
    (1 - 1 / 2 : ℝ) ^ s062j30639 n ≤ 3 * s059L n / n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hL := F.L
  have hk := F.k5; have hc := F.c5; have hb := F.b5; have hj := F.nj
  rw [hq] at hj ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [le_div_iff₀ hn0] <;> nlinarith

lemma S178Facts.ε_nonneg : 0 ≤ s178ε n := by
  have := F.L; have := F.n1; unfold s178ε; positivity

lemma S178Facts.t_ε : (s178t n : ℝ) * (6 * s178ε n) ≤ 90 * s059L n ^ 2 / n + 30 / s059L n ^ 2 := by
  have ht := F.t_le
  have hj := F.Lj₁
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have hL0 : 0 < s059L n := by linarith
  have ht0 : (0 : ℝ) ≤ s178t n := by positivity
  unfold s178ε
  have h1 : (s178t n : ℝ) * (6 * (3 * s059L n / n)) ≤ 90 * s059L n ^ 2 / n := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hn0]; nlinarith
  have h2 : (s178t n : ℝ) * (6 * (1 - 1 / 2 : ℝ) ^ s178j1 n) ≤ 30 / s059L n ^ 2 := by
    calc (s178t n : ℝ) * (6 * (1 - 1 / 2 : ℝ) ^ s178j1 n)
        ≤ (5 * s059L n) * (6 * (1 / s059L n ^ 3)) := by gcongr
      _ = 30 / s059L n ^ 2 := by field_simp; norm_num
  nlinarith

end Facts

section Facts2

variable {n : ℕ} (F : S178Facts n)
include F

lemma S178Facts.ι_ge : (1 - 1 / s059L n ^ 3) * (1 - (90 * s059L n ^ 2 / n + 30 / s059L n ^ 2)) ≤
    s178ι n := by
  have h1 := F.Lj₁
  have h2 := F.t_ε
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have a : 1 / s059L n ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have b : 90 * s059L n ^ 2 / n + 30 / s059L n ^ 2 ≤ 1 := by
    have : 90 * s059L n ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; have := F.L2n; linarith
    have : 30 / s059L n ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  unfold s178ι
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma S178Facts.ι_half : 1 / 2 ≤ s178ι n := by
  refine le_trans ?_ F.ι_ge
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have a : 1 / s059L n ^ 3 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ s059L n ^ 3 := by
      have h1 : (6000 : ℝ) ^ 3 ≤ s059L n ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
      linarith
    linarith
  have b1 : 90 * s059L n ^ 2 / n ≤ 9 / 20 := by
    rw [div_le_iff₀ hn0]; have := F.L2n; linarith
  have b2 : 30 / s059L n ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  nlinarith

lemma S178Facts.ι_le_one : s178ι n ≤ 1 := by
  have h2 := F.t_ε
  have hε := F.ε_nonneg
  have ht : (0 : ℝ) ≤ s178t n := by positivity
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s178j1 n := by positivity
  have hq1 : (1 - 1 / 2 : ℝ) ^ s178j1 n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : 0 ≤ 1 - (s178t n : ℝ) * (6 * s178ε n) := by
    have := F.ι_half
    unfold s178ι at this
    by_contra hc; push Not at hc
    have : (1 - (1 - 1 / 2 : ℝ) ^ s178j1 n) * (1 - (s178t n : ℝ) * (6 * s178ε n)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hc.le
    linarith
  unfold s178ι
  have : (s178t n : ℝ) * (6 * s178ε n) ≥ 0 := by positivity
  nlinarith

/-- `t' · 6 ε ≤ 1`. -/
lemma S178Facts.tε_le : (s178t n : ℝ) * (6 * s178ε n) ≤ 1 := by
  have h2 := F.t_ε
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have b1 : 90 * s059L n ^ 2 / n ≤ 9 / 20 := by
    rw [div_le_iff₀ hn0]; have := F.L2n; linarith
  have b2 : 30 / s059L n ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-- The bounds `2^{-|X|} ≤ ε` for the six requirement sets, and the `ι` of one configuration. -/
lemma S178Facts.eps : (1 - 1 / 2 : ℝ) ^ s062k30639 n ≤ s178ε n ∧
    (1 - 1 / 2 : ℝ) ^ s062c30639 n ≤ s178ε n ∧ (1 - 1 / 2 : ℝ) ^ s062b30639 n ≤ s178ε n ∧
    (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n) ≤ s178ε n ∧
    (1 - 1 / 2 : ℝ) ^ s178j1 n ≤ s178ε n := by
  obtain ⟨hk, hc, hb, hj⟩ := F.req_le
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s178j1 n := by positivity
  have hL : (0 : ℝ) ≤ 3 * s059L n / n := by have := F.L; have := F.n1; positivity
  have hJ : (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n) ≤ (1 - 1 / 2 : ℝ) ^ s062j30639 n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold s178J; omega)
  unfold s178ε
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `ι' ≤ (1 - (n - t') 2^{-(J - j₁)}) (1 - 6 t' ε)`. -/
lemma S178Facts.ι_le :
    s178ι n ≤ (1 - ((n - s178t n : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n)) *
      (1 - (s178t n : ℝ) * (6 * s178ε n)) := by
  have h0 : 0 ≤ 1 - (s178t n : ℝ) * (6 * s178ε n) := by have := F.tε_le; linarith
  have e : (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n) =
      (1 - 1 / 2 : ℝ) ^ s062j30639 n * (1 - 1 / 2 : ℝ) ^ s178j1 n := by
    rw [← pow_add]; congr 1; unfold s178J; omega
  have hnt : ((n - s178t n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s062j30639 n := by positivity
  have hq1 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s178j1 n := by positivity
  have h1 : ((n - s178t n : ℕ) : ℝ) * ((1 - 1 / 2 : ℝ) ^ s062j30639 n *
      (1 - 1 / 2 : ℝ) ^ s178j1 n) ≤ (1 - 1 / 2 : ℝ) ^ s178j1 n := by
    have := F.nj
    have h2 : ((n - s178t n : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ s062j30639 n ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hnt hq) this
    nlinarith
  unfold s178ι
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) h0

/-- The factor `δ` of `s178_Elow_ge` is at least `e^{-L/100}`. -/
lemma S178Facts.δ_ge :
    Real.exp (-(s059L n / 100)) ≤ (1 - ((s062k30639 n + s062c30639 n + s062b30639 n +
      s178J n : ℕ) : ℝ) ^ 2 / n) * s178ι n * ((((n : ℝ) - s178J n) *
      (1 - 1 / 2 : ℝ) ^ s062b30639 n) / s178J n) ^ (s178J n - s062j30639 n) := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have ht := F.t_le
  have hJ := F.J_le
  have hJ1 : (1 : ℝ) ≤ s178J n := by
    have := F.j1; unfold s178J; push_cast; linarith
  -- `1 - t'²/n ≥ 1/2`
  have hF : 1 / 2 ≤
      1 - ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) ^ 2 / n := by
    have e : ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) = s178t n := by
      unfold s178t; rfl
    rw [e]
    have : (s178t n : ℝ) ^ 2 ≤ 25 * s059L n ^ 2 := by
      have : (0 : ℝ) ≤ s178t n := by positivity
      nlinarith
    have := F.L2n
    rw [le_sub_comm, div_le_iff₀ hn0]; nlinarith
  -- the base is at least `1/8`
  have hb : 1 / 8 ≤ (((n : ℝ) - s178J n) * (1 - 1 / 2 : ℝ) ^ s062b30639 n) / s178J n := by
    have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hq, le_div_iff₀ (by linarith)]
    have h4 := F.b4
    have hb0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s062b30639 n := by positivity
    have hJn : (s178J n : ℝ) ≤ n / 2 := by have := F.L2n; nlinarith
    have : ((n : ℝ) - s178J n) * (1 / 2 : ℝ) ^ s062b30639 n ≥
        n / 2 * (1 / 2 : ℝ) ^ s062b30639 n := mul_le_mul_of_nonneg_right (by linarith) hb0
    nlinarith
  -- `(1/8)^{2 j₁} ≥ e^{-L/200}`
  have hm : s178J n - s062j30639 n = 2 * s178j1 n := by unfold s178J; omega
  have h8 : Real.exp (-(s059L n / 200)) ≤ (1 / 8 : ℝ) ^ (s178J n - s062j30639 n) := by
    rw [hm]
    have e : (1 / 8 : ℝ) ^ (2 * s178j1 n) = Real.exp (-((2 * s178j1 n : ℕ) * Real.log 8)) := by
      rw [show -(((2 * s178j1 n : ℕ) : ℝ) * Real.log 8) = ((2 * s178j1 n : ℕ) : ℝ) *
        Real.log (1 / 8) by rw [one_div, Real.log_inv]; ring, Real.exp_natCast_mul,
        Real.exp_log (by norm_num)]
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have hl8 : Real.log 8 ≤ 21 / 10 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have hi := F.i2
    have hl0 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    push_cast
    nlinarith
  have hpow : (1 / 8 : ℝ) ^ (s178J n - s062j30639 n) ≤ ((((n : ℝ) - s178J n) *
      (1 - 1 / 2 : ℝ) ^ s062b30639 n) / s178J n) ^ (s178J n - s062j30639 n) :=
    pow_le_pow_left₀ (by norm_num) hb _
  have hι := F.ι_half
  have h4 : Real.exp (-(s059L n / 100)) * 4 ≤ Real.exp (-(s059L n / 200)) := by
    have : Real.exp (-(s059L n / 100)) * Real.exp (s059L n / 200) =
        Real.exp (-(s059L n / 200)) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := Real.add_one_le_exp (s059L n / 200)
    linarith
  have hP : 0 ≤ (1 / 8 : ℝ) ^ (s178J n - s062j30639 n) := by positivity
  calc Real.exp (-(s059L n / 100)) ≤ 1 / 2 * (1 / 2) * Real.exp (-(s059L n / 200)) := by linarith
    _ ≤ 1 / 2 * (1 / 2) * (1 / 8 : ℝ) ^ (s178J n - s062j30639 n) := by gcongr
    _ ≤ _ := by gcongr

end Facts2

/-! ## Asymptotics -/

lemma s178_ι_pos : ∀ᶠ n : ℕ in atTop, 0 < s178ι n := by
  filter_upwards [s178_facts] with n F
  have := F.ι_half; linarith

lemma s178_ι_tendsto : Tendsto s178ι atTop (𝓝 1) := by
  have hL3 : Tendsto (fun n : ℕ => 1 / s059L n ^ 3) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp s059_tendsto_L).inv_tendsto_atTop
    refine this.congr fun n => ?_
    simp [one_div, Function.comp_def]
  have hL2 : Tendsto (fun n : ℕ => 30 / s059L n ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp s059_tendsto_L).inv_tendsto_atTop
    have := this.const_mul 30
    simpa [div_eq_mul_inv, Function.comp_def] using this
  have hLn : Tendsto (fun n : ℕ => 90 * s059L n ^ 2 / n) atTop (𝓝 0) := by
    refine (s062_tendsto_L_pow 2 (b := 1) one_pos 90).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul, ← s062_inv_n hn]; ring
  have hg : Tendsto (fun n : ℕ => (1 - 1 / s059L n ^ 3) *
      (1 - (90 * s059L n ^ 2 / n + 30 / s059L n ^ 2))) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hL3).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hLn.add hL2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [s178_facts] with n F; exact F.ι_ge
  · filter_upwards [s178_facts] with n F; exact F.ι_le_one

/-- **The first moment with the enlarged leaf class is at least `e^{-L/100}` times that of frame
30639.** -/
theorem s178_Elow_rel (D' : (n : ℕ) → S062Data n 4 5) (α' : ℕ → ℕ)
    (hs' : ∀ n, (D' n).s = ![s062k30639 n, s062c30639 n, s062b30639 n, s178J n])
    (hrq : ∀ n, (D' n).rq = (s062D30639n n).rq)
    (hα : ∀ᶠ n in atTop, α' n ≤ s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n)
      (s062j30639 n) + s062b30639 n * (s178J n - s062j30639 n)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(s059L n / 100)) * s062Elow30639 n ≤
      s062Elow (1 / 2) (D' n) (α' n) (s178ι n) := by
  filter_upwards [s178_facts, hα] with n F hαn
  have hL := F.L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have hJ1 : 1 ≤ s178J n := by
    have := F.i1; unfold s178J; omega
  have hJn : s178J n ≤ n := by
    have : (s178J n : ℝ) ≤ n := by have := F.J_le; have := F.L2n; nlinarith
    exact_mod_cast this
  have h3 : 3 * s059L n / n ≤ 1 := by
    rw [div_le_one hn0]; have := F.L2n; nlinarith
  have hι0 : 0 ≤ s062ι30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n) := by
    unfold s062ι30639; exact pow_nonneg (by linarith) _
  have hι1 : s062ι30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n) ≤ 1 := by
    unfold s062ι30639
    exact pow_le_one₀ (by linarith) (by have : 0 ≤ 3 * s059L n / n := by positivity
                                        linarith)
  have ht2 : ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) ^ 2 ≤ n := by
    have e : ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) = s178t n := by
      unfold s178t; rfl
    rw [e]
    have ht := F.t_le
    have : (0 : ℝ) ≤ s178t n := by positivity
    have := F.L2n
    nlinarith
  have h := s178_Elow_ge (s062D30639n n) (D' n) (k := s062k30639 n) (c := s062c30639 n)
    (b := s062b30639 n) (j := s062j30639 n) (J := s178J n) rfl (hs' n) (hrq n).symm
    (by unfold s178J; omega) hJn hJ1 hαn hι0 hι1 (by have := F.ι_half; linarith) ht2
  have hE0 : 0 ≤ s062Elow30639 n := by
    unfold s062Elow30639 s062Elow
    have := s062e0_nonneg (q := 1 - 1 / 2) (by norm_num) (by norm_num) (s062D30639n n).s
      (s062D30639n n).rq
    positivity
  calc Real.exp (-(s059L n / 100)) * s062Elow30639 n
      ≤ (1 - ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) ^ 2 / n) *
        s178ι n * ((((n : ℝ) - s178J n) * (1 - 1 / 2 : ℝ) ^ s062b30639 n) / s178J n) ^
          (s178J n - s062j30639 n) * s062Elow30639 n :=
        mul_le_mul_of_nonneg_right F.δ_ge hE0
    _ ≤ _ := h

/-- With `s178_Elow_rel`: the first moment tends to infinity. -/
theorem s178_Elow_tendsto {R : ℕ} (D' : (n : ℕ) → S062Data n 4 R) (α' : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-(s059L n / 100)) * s062Elow30639 n ≤
      s062Elow (1 / 2) (D' n) (α' n) (s178ι n)) :
    Tendsto (fun n => s062Elow (1 / 2) (D' n) (α' n) (s178ι n)) atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := 39 / 100) (by norm_num) 24 38).comp s059_tendsto_L
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hg)
  filter_upwards [s062_Elow30639_ev, h] with n hE hn
  obtain ⟨Y, -, h1, h2⟩ := hE
  refine le_trans ?_ hn
  have := h2.trans h1
  calc Real.exp (39 / 100 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38)
      = Real.exp (-(s059L n / 100)) *
        Real.exp (4 / 10 * s059L n - 24 * Real.log (s059L n) ^ 2 - 38) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

end Modal.S178B
