import Maths.Random.S179BSize
import Maths.Random.S180Lam

/-!
# S179B, part 7: the terms of the second moment at our sizes

At a fixed `n` with `S179BFacts n` (sizes of `S179BSize.lean`): `t ≤ 7L`, `ε = 7L/n`,
`ι = 1 - 7tε`, the hypotheses of `s179b_ratio_le` (in particular Lemma 180 for the far pairs,
`s179b_hΛ`, with `M = L + 2` and `θ = 2^{0.95 L}`), and the three small terms, each at most
`e^{-L/100}`:
* close pairs (`s179b_close_bd`): `C(z,b) q^{k²} Σ_close / (N Π₀ ι² e₀^k) ≤ C(z,b) 84 L³/n /
  (0.49 C(z,b) e^{-0.43 L - 1})` (the book's ranges 2–4; margin `ln 2 - 0.43`);
* near choices (`s179b_ncl_bd`): `Ncl ≤ e^{L/1000}` against `N Π₀ ≥ e^{0.42 L - 1}`;
* far choices with the same seed (`s179b_same_bd`; the book's Step 3): at most
  `e^{2U + 10} / (0.49 [C(n,k) 2^{-k²}]² C(n,z) 2^{-kz}) ≤ e^{10 - 1.1 L}/0.49` by `s179b_E1`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045 Modal.S180

noncomputable def s179bEps (n : ℕ) : ℝ := 7 * s059L n / n
noncomputable def s179bIota (n : ℕ) : ℝ := 1 - 7 * ((s179bT n : ℕ) : ℝ) * s179bEps n
noncomputable def s179bE0 (n : ℕ) : ℝ :=
  s179bE (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)
noncomputable def s179bDel (n : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ s077bK n + (1 - 1 / 2) ^ s077bK n +
    2 * (1 - 1 / 2) ^ (s179bB n + s077bM0 n + 1) + 3 * (1 - 1 / 2) ^ s179bWn n +
    4 * (1 - 1 / 2) ^ s077bD n + 49 * s179bEps n ^ 2

/-! ## Lemma 180 for our configurations -/

section lam

variable {n k c b w d : ℕ}

/-- A configuration as an `S180Conf`. -/
def s179bConf (ω : Fin 5 → Finset (Fin n)) : S180Conf (Fin n) := ⟨ω 0, ω 1, ω 2, ω 3, ω 4⟩

lemma s179b_forb (ω : Fin 5 → Finset (Fin n)) : s180Forb (s179bConf ω) = s179bA ω := by
  ext ⟨u, v⟩
  simp only [s180Forb, s179bConf, s179bA, mem_union, mem_product]
  tauto

lemma s179b_disj {ω : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) :
    (s179bConf ω).Disj := by
  have hd := (s062_mem_cfg.1 hω).2
  exact ⟨hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 0 4 (by decide),
    hd 1 2 (by decide), hd 1 3 (by decide), hd 1 4 (by decide), hd 2 3 (by decide),
    hd 2 4 (by decide), hd 3 4 (by decide)⟩

lemma s179b_card_UU {ω ω' : Fin 5 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s179bsz k c b w d))
    (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d)) :
    s180A (s179bConf ω) (s179bConf ω') + (ω 0 ∩ ω' 0).card = (s062U ω ∩ s062U ω').card := by
  rw [s062_card_inter_U hω' (s062U ω)]
  have h : ∀ j, (s062U ω ∩ ω' j).card = ∑ a, (ω a ∩ ω' j).card := fun j => by
    rw [inter_comm, s062_card_inter_U hω (ω' j)]
    exact Finset.sum_congr rfl fun a _ => by rw [inter_comm]
  simp only [h, Fin.sum_univ_five]
  unfold s180A S180Conf.classes s179bConf
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- **Lemma 180 for the far pairs**: `Λ ≤ (i₁ + 0.92 M) |U ∩ U'|`. -/
theorem s179b_Lam {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (hω' : ω' ∈ s062Cfg n (s179bsz k c b w d))
    {M i₁ : ℝ} (hk : (k : ℝ) ≤ M) (hc : (c : ℝ) ≤ M) (hb : (b : ℝ) ≤ M) (hw : (w : ℝ) ≤ M)
    (hd : (d : ℝ) ≤ M) (hi : ((ω 0 ∩ ω' 0).card : ℝ) ≤ i₁) :
    ((s179bA ω ∩ s179bA ω').card : ℝ) ≤ (i₁ + 0.92 * M) * (s062U ω ∩ s062U ω').card := by
  have hD : ∀ ω₁ ∈ s062Cfg n (s179bsz k c b w d), ((s179bConf ω₁).D.card : ℝ) ≤ 2 * M :=
    fun ω₁ h => by
      simp only [s179bConf]; rw [s179b_card4 h]; push_cast; linarith
  have h := s180_coinciding (s179bConf ω) (s179bConf ω') (s179b_disj hω) (s179b_disj hω') M
    (by simp only [s179bConf]; rw [s179b_card0 hω]; exact hk)
    (by simp only [s179bConf]; rw [s179b_card1 hω]; exact hc)
    (by simp only [s179bConf]; rw [s179b_card2 hω]; exact hb)
    (by simp only [s179bConf]; rw [s179b_card3 hω]; exact hw) (hD ω hω)
    (by simp only [s179bConf]; rw [s179b_card0 hω']; exact hk)
    (by simp only [s179bConf]; rw [s179b_card1 hω']; exact hc)
    (by simp only [s179bConf]; rw [s179b_card2 hω']; exact hb)
    (by simp only [s179bConf]; rw [s179b_card3 hω']; exact hw) (hD ω' hω')
  rw [s179b_forb, s179b_forb] at h
  have hU := s179b_card_UU hω hω'
  set a := s180A (s179bConf ω) (s179bConf ω')
  set i := (ω 0 ∩ ω' 0).card
  have h' : ((s179bA ω ∩ s179bA ω').card : ℝ) ≤ (i : ℝ) ^ 2 + i * a + 0.92 * M * a := h
  have hU' : ((s062U ω ∩ s062U ω').card : ℝ) = a + i := by rw [← hU]; push_cast; ring
  rw [hU']
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hk
  nlinarith

end lam

variable {n : ℕ}

/-- The sum over `D'`, rewritten: `Σ_D ≤ C(n,2d) (1 + 2d 2^a/(n-2d))^{2d}` is `s077b_SigD_le`. -/
lemma s179b_SigD_le {n b d m₀ : ℕ} (hdn : 2 * d < n) :
    s077bSigD n b (2 * d) m₀ ≤ (n.choose (2 * d) : ℝ) *
      (1 + (2 * d : ℕ) * 2 ^ (b - (m₀ + 1)) / ((n - 2 * d : ℕ) : ℝ)) ^ (2 * d) :=
  s077b_SigD_le hdn

section facts

variable (G : S179BFacts n)
include G

lemma s179b_n0 : (0 : ℝ) < n := by exact_mod_cast G.F.n1

lemma s179b_eps0 : 0 ≤ s179bEps n := by
  simp only [s179bEps]; have := G.F.L1; have := s179b_n0 G; positivity

lemma s179b_eps_small : 7 * ((s179bT n : ℕ) : ℝ) * s179bEps n ≤ 1 / 1000 := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  have ht := s179b_t_le G
  have hc := G.F.cube
  have ht0 : (0 : ℝ) ≤ ((s179bT n : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [s179bEps]
  rw [show 7 * ((s179bT n : ℕ) : ℝ) * (7 * s059L n / n) = 49 * (s179bT n : ℝ) * s059L n / n by
    ring, div_le_iff₀ hn]
  have h1 : (s179bT n : ℝ) * s059L n ≤ 7 * s059L n * s059L n :=
    mul_le_mul_of_nonneg_right ht (by linarith)
  have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
  nlinarith

lemma s179b_iota : 999 / 1000 ≤ s179bIota n ∧ s179bIota n ≤ 1 := by
  have := s179b_eps_small G
  have h0 : 0 ≤ 7 * ((s179bT n : ℕ) : ℝ) * s179bEps n := by
    have := s179b_eps0 G; positivity
  simp only [s179bIota]; constructor <;> linarith

lemma s179b_t2' : ((s179bT n : ℕ) : ℝ) ^ 2 < n := by
  have := s179b_t2 G; have hn := s179b_n0 G
  rw [div_le_iff₀ hn] at this; linarith

lemma s179b_htn : 2 * s179bT n + s077bK n + 2 * s077bD n ≤ n := by
  have hL := G.F.L1
  have ht := s179b_t_le G
  have hc := G.F.cube
  have : (2 * s179bT n + s077bK n + 2 * s077bD n : ℝ) ≤ n := by
    have h1 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith [G.F.kL, G.F.d2]
  exact_mod_cast this

/-- The requirements: every `q^{|X|}` is at most `ε = 7L/n`. -/
lemma s179b_heps (r : Fin 7) :
    (1 - 1 / 2 : ℝ) ^ s179bXs (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n) r ≤
      s179bEps n := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  have key : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 7 * s059L n →
      (1 - 1 / 2 : ℝ) ^ j ≤ s179bEps n := fun j h => by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s179bEps, le_div_iff₀ hn, mul_comm]
    exact h
  have hk : (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n ≤ 7 * s059L n := by
    have := G.F.U2; have := s077b_sqrt2.2; nlinarith
  have hb : (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n ≤ 7 * s059L n := by
    have := G.la2; have := s077b_sqrt2.2; nlinarith
  have hw : (n : ℝ) * (1 / 2 : ℝ) ^ s179bWn n ≤ 7 * s059L n := by
    have := s179b_nqw G; linarith
  have hd : (n : ℝ) * (1 / 2 : ℝ) ^ s077bD n ≤ 7 * s059L n := by
    have := s077b_nx_le G.F (s077bD n) G.F.d1; linarith
  fin_cases r
  · exact key _ hk
  · exact key _ hk
  · exact key _ hb
  · exact key _ hw
  · exact key _ hb
  · exact key _ hd
  · exact key _ hd

/-- `e₀ ≥ 1 - 7ε`. -/
lemma s179b_e0_ge : 1 - 7 * s179bEps n ≤ s179bE0 n := by
  have h0 := s179b_heps G 0
  have h2 := s179b_heps G 2
  have h3 := s179b_heps G 3
  have h5 := s179b_heps G 5
  simp only [s179bXs, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons] at h0 h2 h3 h5
  have h5' : (1 - 1 / 2 : ℝ) ^ s077bD n ≤ s179bEps n := by simpa using h5
  unfold s179bE0 s179bE
  set a := (1 - 1 / 2 : ℝ) ^ s077bK n
  set b := (1 - 1 / 2 : ℝ) ^ s179bB n
  set c := (1 - 1 / 2 : ℝ) ^ s179bWn n
  set d := (1 - 1 / 2 : ℝ) ^ s077bD n
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := by positivity
  have he := s179b_eps_small G
  have ht : (1 : ℝ) ≤ ((s179bT n : ℕ) : ℝ) := by
    have := G.F.d1; have := G.F.L1
    simp only [s179bT, s179bt]; push_cast
    have : (0 : ℝ) ≤ s077bK n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s179bB n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s179bWn n := Nat.cast_nonneg _
    linarith
  have hε0 := s179b_eps0 G
  have hε1 : s179bEps n ≤ 1 / 7000 := by nlinarith
  have step : ∀ X S y : ℝ, S ≤ X → S ≤ 1 → 0 ≤ y → y ≤ 1 → S - y ≤ X * (1 - y) := by
    intro X S y h1 h2 h3 h4
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - y by linarith)
    nlinarith
  have p1 := step (1 - a) (1 - a) a le_rfl (by linarith) ha (by linarith)
  have p2 := step _ _ b p1 (by linarith) hb (by linarith)
  have p3 := step _ _ c p2 (by linarith) hc (by linarith)
  have p4 := step _ _ b p3 (by linarith) hb (by linarith)
  have p5 := step _ _ d p4 (by linarith) hd (by linarith)
  have p6 := step _ _ d p5 (by linarith) hd (by linarith)
  linarith

/-- **Lemma 180 at our sizes**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, `θ = 2^{0.95 L}`. -/
lemma s179b_hΛ : ∀ ω ∈ s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
      (s077bD n)),
    ∀ ω' ∈ s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)),
    (ω 0 ∩ ω' 0).card ≤ s077bI1 n →
      (2 : ℝ) ^ (s179bA ω ∩ s179bA ω').card ≤ s184θ (19 / 20) n ^ (s062U ω ∩ s062U ω').card := by
  intro ω hω ω' hω' hi
  have hL := G.F.L1
  have h := s179b_Lam hω hω' (M := s059L n + 2) (i₁ := s059L n / 50)
    (by linarith [G.F.kL]) (by linarith [G.F.kL]) (by linarith [G.bL])
    (by linarith [s179b_w_le G]) (by linarith [G.F.d2])
    (le_trans (by exact_mod_cast hi) G.F.i1)
  have hc : (s059L n / 50 + 0.92 * (s059L n + 2)) ≤ 19 / 20 * s059L n := by linarith
  have h2 : ((s179bA ω ∩ s179bA ω').card : ℝ) ≤
      19 / 20 * s059L n * (s062U ω ∩ s062U ω').card :=
    h.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- `e₀^j ≥ 1/2` for `j ≤ 4(L + 1)`. -/
lemma s179b_e0_pow (j : ℕ) (hj : (j : ℝ) ≤ 4 * (s059L n + 1)) : 1 / 2 ≤ s179bE0 n ^ j := by
  have he := s179b_e0_ge G
  have hε := s179b_eps0 G
  have hL := G.F.L1
  have hn := s179b_n0 G
  have hc := G.F.cube
  have hεL : (j : ℝ) * (7 * s179bEps n) ≤ 1 / 2 := by
    simp only [s179bEps]
    rw [show (j : ℝ) * (7 * (7 * s059L n / n)) = 49 * j * s059L n / n by ring, div_le_iff₀ hn]
    have h1 : (j : ℝ) * s059L n ≤ 4 * (s059L n + 1) * s059L n :=
      mul_le_mul_of_nonneg_right hj (by linarith)
    have h3 : 4 * (s059L n + 1) * s059L n ≤ 8 * s059L n ^ 2 := by nlinarith
    have h2 : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hε1 : s179bEps n ≤ 1 / 7 := by
    simp only [s179bEps]; rw [div_le_iff₀ hn]
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hb := one_add_mul_le_pow (a := s179bE0 n - 1) (by linarith) j
  rw [show 1 + (s179bE0 n - 1) = s179bE0 n by ring] at hb
  have : (j : ℝ) * (s179bE0 n - 1) ≥ -((j : ℝ) * (7 * s179bEps n)) := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  linarith

lemma s179b_he0 : 0 < s179bE0 n := by
  have := s179b_e0_pow G 0 (by have := G.F.L1; push_cast; linarith)
  have h1 := s179b_e0_ge G
  have h2 := s179b_eps_small G
  have h3 := s179b_eps0 G
  have ht : (1 : ℝ) ≤ ((s179bT n : ℕ) : ℝ) := by
    have := G.F.d1; have := G.F.L1
    simp only [s179bT, s179bt]; push_cast
    have : (0 : ℝ) ≤ s077bK n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s179bB n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ s179bWn n := Nat.cast_nonneg _
    linarith
  nlinarith

lemma s179b_hm0 : s077bM0 n + 1 ≤ s179bB n := by
  have := G.F.m02; have := G.bD; have := G.F.lgL'; have := G.F.L1
  have : ((s077bM0 n + 1 : ℕ) : ℝ) ≤ s179bB n := by push_cast; linarith
  exact_mod_cast this

/-- The near choices: `Ncl ≤ e^{L/1000}`. -/
lemma s179b_Ncl_le : s077bNcl (s179bB n) (s179bB n + s179bWn n) (s077bM0 n) ≤
    Real.exp (s059L n / 1000) := by
  have hL := G.F.L1
  set L := s059L n
  set m₀ := s077bM0 n
  have hbL : (s179bB n : ℝ) ≤ L := G.bL
  have hw : ((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ≤ 2 * L := by
    rw [show s179bB n + s179bWn n - s179bB n = s179bWn n by omega]
    linarith [s179b_w_le G]
  have hterm : ∀ j ∈ range (m₀ + 1), ((s179bB n).choose j : ℝ) *
      (((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ^ j / j.factorial) ≤ (2 * L ^ 2) ^ m₀ := by
    intro j hj
    have hjm : j ≤ m₀ := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 : ((s179bB n).choose j : ℝ) ≤ (s179bB n : ℝ) ^ j := by
      exact_mod_cast Nat.choose_le_pow _ _
    have h2 : ((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ^ j / j.factorial ≤
        ((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ^ j :=
      div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))
    calc ((s179bB n).choose j : ℝ) *
          (((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ^ j / j.factorial)
        ≤ (s179bB n : ℝ) ^ j * ((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ) ^ j :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((s179bB n : ℝ) * ((s179bB n + s179bWn n - s179bB n : ℕ) : ℝ)) ^ j := by
          rw [mul_pow]
      _ ≤ (2 * L ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (by nlinarith) j
      _ ≤ (2 * L ^ 2) ^ m₀ := pow_le_pow_right₀ (by nlinarith) hjm
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hm01 := G.F.m02
  have hlg := s077b_lgle G.F
  have hlg0 := G.F.lgL
  have hlogL := s077b_logL G.F
  have h1 : ((m₀ + 1 : ℕ) : ℝ) ≤ Real.exp m₀ := by
    push_cast; exact Real.add_one_le_exp _
  have h2 : (2 * L ^ 2) ^ m₀ = Real.exp (m₀ * Real.log (2 * L ^ 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    ring_nf
  have hlog2L : Real.log (2 * L ^ 2) ≤ 1 + 2 * Real.logb 2 L := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  rw [h2]
  calc ((m₀ + 1 : ℕ) : ℝ) * Real.exp (m₀ * Real.log (2 * L ^ 2))
      ≤ Real.exp m₀ * Real.exp (m₀ * Real.log (2 * L ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (m₀ + m₀ * Real.log (2 * L ^ 2)) := by rw [← Real.exp_add]
    _ ≤ Real.exp (L / 1000) := by
        refine Real.exp_le_exp.2 ?_
        have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
        have h3 : (m₀ : ℝ) * Real.log (2 * L ^ 2) ≤ (2 * Real.logb 2 L + 1) *
            (1 + 2 * Real.logb 2 L) := by
          have hl0 : 0 ≤ Real.log (2 * L ^ 2) := Real.log_nonneg (by nlinarith)
          exact mul_le_mul hm01.le hlog2L hl0 (by linarith)
        have h4 := G.F.lg2
        nlinarith

lemma s179b_half_m0 : (1 / 2 : ℝ) ^ s077bM0 n ≤ 1 / s059L n ^ 2 := s077b_half_m0 G.F

/-- `n δ / e₀² ≤ 2U + 9`. -/
lemma s179b_ndel : (n : ℝ) * (s179bDel n / s179bE0 n ^ 2) ≤
    2 * (n * (1 / 2 : ℝ) ^ s077bK n) + 9 := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  have hε0 := s179b_eps0 G
  have he := s179b_e0_ge G
  have hc := G.F.cube
  have hε1 : s179bEps n ≤ 1 / 7000 := by
    simp only [s179bEps]; rw [div_le_iff₀ hn]
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n
  have hU : U ≤ 3 * s059L n := by have := G.F.U2; have := s077b_sqrt2.2; nlinarith
  have hU0 : 0 ≤ U := by positivity
  have hnd : (n : ℝ) * s179bDel n ≤ 2 * U + 8.5 := by
    simp only [s179bDel]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have h1 : (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (s179bB n + s077bM0 n + 1)) ≤ 2 := by
      have e : (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (s179bB n + s077bM0 n + 1)) =
          (n * (1 / 2 : ℝ) ^ s179bB n) * (1 / 2 : ℝ) ^ s077bM0 n := by
        rw [pow_succ, pow_add]; ring
      rw [e]
      have hla : (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n ≤ 2 * s059L n := by
        have := G.la2; have := s077b_sqrt2.2; nlinarith
      have hm0 := s179b_half_m0 G
      calc (n * (1 / 2 : ℝ) ^ s179bB n) * (1 / 2 : ℝ) ^ s077bM0 n
          ≤ 2 * s059L n * (1 / s059L n ^ 2) := mul_le_mul hla hm0 (by positivity) (by linarith)
        _ ≤ 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (n : ℝ) * (3 * (1 / 2 : ℝ) ^ s179bWn n) ≤ 1.5 := by
      have := s179b_nqw G; nlinarith
    have h3 : (n : ℝ) * (4 * (1 / 2 : ℝ) ^ s077bD n) ≤ 4 := by
      have := s077b_nx_le G.F _ G.F.d1; nlinarith
    have h4 : (n : ℝ) * (49 * s179bEps n ^ 2) ≤ 1 := by
      simp only [s179bEps]
      rw [show (n : ℝ) * (49 * (7 * s059L n / n) ^ 2) = 2401 * s059L n ^ 2 / n by
        field_simp; ring, div_le_one hn]
      have h0 : 1 ≤ s059L n := by linarith
      nlinarith
    have e : (n : ℝ) * ((1 / 2 : ℝ) ^ s077bK n + (1 / 2) ^ s077bK n +
        2 * (1 / 2) ^ (s179bB n + s077bM0 n + 1) + 3 * (1 / 2) ^ s179bWn n +
        4 * (1 / 2) ^ s077bD n + 49 * s179bEps n ^ 2) =
        2 * U + n * (2 * (1 / 2 : ℝ) ^ (s179bB n + s077bM0 n + 1)) +
        n * (3 * (1 / 2 : ℝ) ^ s179bWn n) + n * (4 * (1 / 2 : ℝ) ^ s077bD n) +
        n * (49 * s179bEps n ^ 2) := by
      simp only [U]; ring
    rw [e]; linarith
  have he2 : 1 - 14 * s179bEps n ≤ s179bE0 n ^ 2 := by nlinarith
  have he2pos : 0 < s179bE0 n ^ 2 := by linarith
  have hinv : 1 / s179bE0 n ^ 2 ≤ 1 + 28 * s179bEps n := by
    rw [div_le_iff₀ he2pos]; nlinarith
  have hδ0 : 0 ≤ (n : ℝ) * s179bDel n := by
    simp only [s179bDel]; positivity
  calc (n : ℝ) * (s179bDel n / s179bE0 n ^ 2) = (n * s179bDel n) * (1 / s179bE0 n ^ 2) := by
        ring
    _ ≤ (2 * U + 8.5) * (1 + 28 * s179bEps n) :=
        mul_le_mul hnd hinv (by positivity) (by linarith)
    _ ≤ 2 * U + 9 := by
        have hεL : s179bEps n * (2 * U + 8.5) ≤ 1 / 56 := by
          have h1 : 2 * U + 8.5 ≤ 7 * s059L n := by linarith
          have h2 : s179bEps n * (2 * U + 8.5) ≤ s179bEps n * (7 * s059L n) :=
            mul_le_mul_of_nonneg_left h1 hε0
          have h3 : s179bEps n * (7 * s059L n) ≤ 1 / 56 := by
            simp only [s179bEps]
            rw [show 7 * s059L n / n * (7 * s059L n) = 49 * s059L n ^ 2 / n by ring,
              div_le_iff₀ hn]
            have h0 : 1 ≤ s059L n := by linarith
            nlinarith
          linarith
        nlinarith

/-- `(1 + 2d 2^a/(n-2d))^{2d} ≤ e`, `a = b - (m₀ + 1)`. -/
lemma s179b_dsmall : (1 + ((2 * s077bD n : ℕ) : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) /
    ((n - 2 * s077bD n : ℕ) : ℝ)) ^ (2 * s077bD n) ≤ Real.exp 1 := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  have hc := G.F.cube
  have hd2 := G.F.d2
  have hd1 := G.F.d1
  set D := 2 * s077bD n with hDdef
  have hDR : (D : ℝ) = 2 * s077bD n := by simp only [hDdef]; push_cast; ring
  have hDn : (D : ℝ) ≤ n / 2 := by
    have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
    have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  have hnd : ((n - D : ℕ) : ℝ) = n - D := by
    rw [Nat.cast_sub]; exact_mod_cast (show (D : ℝ) ≤ n by linarith)
  have hnd2 : (n : ℝ) / 2 ≤ ((n - D : ℕ) : ℝ) := by rw [hnd]; linarith
  have hm0b := s179b_hm0 G
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ s179bB n
  have hla : s059L n / 3 ≤ la := by
    have := G.la1; have := s077b_sqrt2.2
    have : s059L n / 3 ≤ s059L n / √2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have h2a : (2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) * la ≤ n / (2 * s059L n ^ 2) := by
    have e : (2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) * la =
        n * (1 / 2 : ℝ) ^ (s077bM0 n + 1) := by
      have h : (1 / 2 : ℝ) ^ s179bB n =
          (1 / 2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) * (1 / 2) ^ (s077bM0 n + 1) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) *
          (1 / 2) ^ (s179bB n - (s077bM0 n + 1)) = 1 := by rw [← mul_pow]; norm_num
      simp only [la]; rw [h]
      calc (2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) * (n * ((1 / 2 : ℝ) ^
            (s179bB n - (s077bM0 n + 1)) * (1 / 2) ^ (s077bM0 n + 1)))
          = n * (1 / 2 : ℝ) ^ (s077bM0 n + 1) * ((2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) *
            (1 / 2) ^ (s179bB n - (s077bM0 n + 1))) := by ring
        _ = _ := by rw [h1, mul_one]
    rw [e, pow_succ]
    have hm0 := s179b_half_m0 G
    calc (n : ℝ) * ((1 / 2 : ℝ) ^ s077bM0 n * (1 / 2)) ≤ n * (1 / s059L n ^ 2 * (1 / 2)) := by
          gcongr
      _ = n / (2 * s059L n ^ 2) := by ring
  have hla0 : 0 < la := by linarith
  have hD0 : (0 : ℝ) < D := by rw [hDR]; linarith
  have hx : (D : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) / ((n - D : ℕ) : ℝ) ≤ 1 / D := by
    have hpos : (0 : ℝ) < ((n - D : ℕ) : ℝ) := by linarith
    rw [div_le_div_iff₀ hpos hD0]
    have h2a' : (2 : ℝ) ^ (s179bB n - (s077bM0 n + 1)) ≤ n / (2 * s059L n ^ 2) / la := by
      rw [le_div_iff₀ hla0]; exact h2a
    have h3 : n / (2 * s059L n ^ 2) / la ≤ n / (2 * s059L n ^ 2) / (s059L n / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hla
    have hDL : (D : ℝ) ≤ 2 * s059L n + 2 := by rw [hDR]; linarith
    have h4 : (D : ℝ) * D * (n / (2 * s059L n ^ 2) / (s059L n / 3)) ≤ n / 2 := by
      have e : (D : ℝ) * D * (n / (2 * s059L n ^ 2) / (s059L n / 3)) =
          n * (3 * (D : ℝ) * D / (2 * s059L n ^ 3)) := by
        field_simp
      rw [e]
      have : 3 * (D : ℝ) * D / (2 * s059L n ^ 3) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (D : ℝ) * D ≤ (2 * s059L n + 2) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have : (D : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) * D ≤
        (D : ℝ) * D * (n / (2 * s059L n ^ 2) / (s059L n / 3)) := by
      have := mul_le_mul_of_nonneg_left (h2a'.trans h3)
        (by positivity : (0 : ℝ) ≤ D * D)
      linarith
    nlinarith
  calc (1 + (D : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) / ((n - D : ℕ) : ℝ)) ^ D
      ≤ Real.exp (D * ((D : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) / ((n - D : ℕ) : ℝ))) :=
        one_add_pow_le_exp (by positivity) _
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc (D : ℝ) * ((D : ℝ) * 2 ^ (s179bB n - (s077bM0 n + 1)) / ((n - D : ℕ) : ℝ)) ≤
              D * (1 / D) := mul_le_mul_of_nonneg_left hx hD0.le
          _ = 1 := by field_simp

/-- **The close pairs are negligible.** -/
theorem s179b_close_bd :
    ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) * (1 - 1 / 2) ^ (s077bK n * s077bK n) *
        s077bSigC n (s077bK n) (s077bK n) (s179bB n + s179bWn n) 0 (s077bI1 n) /
      ((((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
          (s077bD n))).card : ℝ) *
        s179bPi0 n (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n) * s179bIota n) *
        s179bIota n * s179bE0 n ^ s077bK n) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  obtain ⟨hι1', hι2⟩ := s179b_iota G
  have hι1 : (0.999 : ℝ) ≤ s179bIota n := by norm_num at hι1' ⊢; linarith
  have hNP := s179b_NP0 G
  have he := s179b_e0_pow G (s077bK n) (by linarith [G.F.kL])
  set C := ((s179bB n + s179bWn n).choose (s179bB n) : ℝ)
  have hC : Real.exp (0.85 * s059L n) ≤ C := s179b_E3 G
  have hC0 : 0 < C := lt_of_lt_of_le (Real.exp_pos _) hC
  have hS := s077b_SigC_le (n := n) (k := s077bK n) (c := s077bK n)
    (b := s179bB n + s179bWn n) (d := 0) (i₁ := s077bI1 n) (L := s059L n) (by linarith)
    (by have := G.F.U2; have := s077b_sqrt2.2; nlinarith) G.F.kL G.F.kL
    (by have hz := s179b_z_le G; push_cast at hz ⊢; linarith)
    (by have := G.F.i1s; linarith)
  have hk : (1 / 2 : ℝ) ^ s077bK n ≤ 3 * s059L n / n := by
    rw [le_div_iff₀ hn, mul_comm]; have := G.F.U2; have := s077b_sqrt2.2; nlinarith
  have hnum : C * (1 - 1 / 2) ^ (s077bK n * s077bK n) *
      s077bSigC n (s077bK n) (s077bK n) (s179bB n + s179bWn n) 0 (s077bI1 n) ≤
      C * (84 * s059L n ^ 3 / n) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hS.trans ?_) hC0.le
    calc 28 * s059L n ^ 2 * (1 / 2 : ℝ) ^ s077bK n ≤ 28 * s059L n ^ 2 * (3 * s059L n / n) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 84 * s059L n ^ 3 / n := by ring
  set NP := ((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
    (s077bD n))).card : ℝ) * s179bPi0 n (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)
  have hden : 0.49 * (C * Real.exp (-0.43 * s059L n - 1)) ≤
      NP * s179bIota n * s179bIota n * s179bE0 n ^ s077bK n := by
    have h0 : 0 ≤ C * Real.exp (-0.43 * s059L n - 1) := by positivity
    have h1 : 0.999 * (C * Real.exp (-0.43 * s059L n - 1)) * 0.999 ≤ NP * s179bIota n :=
      mul_le_mul hNP hι1 (by norm_num) (le_trans (by positivity) hNP)
    have h2 : 0.999 * (C * Real.exp (-0.43 * s059L n - 1)) * 0.999 * 0.999 ≤
        NP * s179bIota n * s179bIota n :=
      mul_le_mul h1 hι1 (by norm_num) (le_trans (by positivity) h1)
    have h3 := mul_le_mul h2 he (by norm_num) (le_trans (by positivity) h2)
    nlinarith
  have hden0 : 0 < 0.49 * (C * Real.exp (-0.43 * s059L n - 1)) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
  refine hnum.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
  have hL3 := s077b_Lcube G.F
  have hlg := s077b_lgle G.F
  have hnL := s077b_nexp G.F
  have hl2 := s077b_l2.1
  have key : 84 * s059L n ^ 3 / n ≤ Real.exp (-(s059L n / 100)) *
      (0.49 * Real.exp (-0.43 * s059L n - 1)) := by
    rw [div_le_iff₀ hn, hnL]
    have h84 : (84 : ℝ) ≤ 0.49 * Real.exp 6 := by
      have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
      have h1 := Real.exp_one_gt_d9
      have h2 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      rw [e]; nlinarith
    calc 84 * s059L n ^ 3 ≤ 0.49 * Real.exp 6 * Real.exp (3 * Real.logb 2 (s059L n)) :=
          mul_le_mul h84 hL3 (by positivity) (by positivity)
      _ = 0.49 * Real.exp (6 + 3 * Real.logb 2 (s059L n)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ 0.49 * Real.exp (-(s059L n / 100) + (-0.43 * s059L n - 1) +
            s059L n * Real.log 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have := mul_le_mul_of_nonneg_left hl2.le (show 0 ≤ s059L n by linarith)
          linarith
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  calc C * (84 * s059L n ^ 3 / n) ≤ C * (Real.exp (-(s059L n / 100)) *
        (0.49 * Real.exp (-0.43 * s059L n - 1))) := mul_le_mul_of_nonneg_left key hC0.le
    _ = _ := by ring

/-- **The near choices are negligible.** -/
theorem s179b_ncl_bd :
    s077bNcl (s179bB n) (s179bB n + s179bWn n) (s077bM0 n) /
      ((((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
          (s077bD n))).card : ℝ) *
        s179bPi0 n (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n) * s179bIota n) *
        s179bIota n) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := G.F.L1
  obtain ⟨hι1', hι2⟩ := s179b_iota G
  have hι1 : (0.999 : ℝ) ≤ s179bIota n := by norm_num at hι1' ⊢; linarith
  have hNP := s179b_NP0 G
  set C := ((s179bB n + s179bWn n).choose (s179bB n) : ℝ)
  have hC : Real.exp (0.85 * s059L n) ≤ C := s179b_E3 G
  set NP := ((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
    (s077bD n))).card : ℝ) * s179bPi0 n (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)
  have hlow : 0.99 * Real.exp (0.42 * s059L n - 1) ≤ NP * s179bIota n * s179bIota n := by
    have h0 : Real.exp (0.42 * s059L n - 1) ≤ C * Real.exp (-0.43 * s059L n - 1) := by
      calc Real.exp (0.42 * s059L n - 1) = Real.exp (0.85 * s059L n) *
            Real.exp (-0.43 * s059L n - 1) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h1 : 0.999 * Real.exp (0.42 * s059L n - 1) ≤ NP := le_trans (by linarith) hNP
    have h2 : 0.999 * Real.exp (0.42 * s059L n - 1) * 0.999 ≤ NP * s179bIota n :=
      mul_le_mul h1 hι1 (by norm_num) (le_trans (by positivity) h1)
    have h3 : 0.999 * Real.exp (0.42 * s059L n - 1) * 0.999 * 0.999 ≤
        NP * s179bIota n * s179bIota n :=
      mul_le_mul h2 hι1 (by norm_num) (le_trans (by positivity) h2)
    have : 0 ≤ Real.exp (0.42 * s059L n - 1) := (Real.exp_pos _).le
    nlinarith
  have hlow0 : 0 < 0.99 * Real.exp (0.42 * s059L n - 1) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hlow0 hlow)]
  refine (s179b_Ncl_le G).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le)
  have e : Real.exp (-(s059L n / 100)) * (0.99 * Real.exp (0.42 * s059L n - 1)) =
      0.99 * Real.exp (-(s059L n / 100) + (0.42 * s059L n - 1)) := by
    rw [Real.exp_add]; ring
  rw [e]
  have h1 : Real.exp (s059L n / 1000) * Real.exp 1 ≤ Real.exp (-(s059L n / 100) +
      (0.42 * s059L n - 1)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : (1 : ℝ) ≤ 0.99 * Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  nlinarith [Real.exp_pos (s059L n / 1000)]

/-- **The far choices with the same seed are negligible** (the book's Step 3). -/
theorem s179b_same_bd :
    2 ^ (s077bK n * s077bK n + s077bK n * s077bK n + (s179bB n + s179bWn n) * s077bK n) *
        (1 + s179bDel n / s179bE0 n ^ 2) ^ n * ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) *
        s077bSigD n (s179bB n) (2 * s077bD n) (s077bM0 n) /
      (((s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
          (s077bD n))).card : ℝ) *
        s179bE0 n ^ (2 * (2 * s077bD n)) * s179bIota n ^ 2) ≤ Real.exp (-(s059L n / 100)) := by
  have hL := G.F.L1
  have hn := s179b_n0 G
  obtain ⟨hι1', hι2⟩ := s179b_iota G
  have hι1 : (0.999 : ℝ) ≤ s179bIota n := by norm_num at hι1' ⊢; linarith
  have hN := s179b_N_ge G
  have ht := s179b_t2 G
  have he := s179b_e0_pow G (2 * (2 * s077bD n)) (by push_cast; linarith [G.F.d2])
  have hE1 := s179b_E1 G
  set k := s077bK n; set b := s179bB n; set w := s179bWn n; set d := s077bD n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  have hdn : 2 * d < n := by
    have : (2 * d : ℝ) < n := by
      have := G.F.d2; have := G.F.cube
      have h0 : 1 ≤ s059L n ^ 2 := by nlinarith
      have h2 : s059L n ≤ s059L n ^ 3 := by nlinarith
      linarith
    exact_mod_cast this
  have hSD : s077bSigD n b (2 * d) (s077bM0 n) ≤ (n.choose (2 * d) : ℝ) * Real.exp 1 :=
    (s179b_SigD_le hdn).trans (mul_le_mul_of_nonneg_left (s179b_dsmall G) (Nat.cast_nonneg _))
  have hδ0 : 0 ≤ s179bDel n / s179bE0 n ^ 2 := by
    simp only [s179bDel]
    have := s179b_eps0 G
    positivity
  have hpow : (1 + s179bDel n / s179bE0 n ^ 2) ^ n ≤ Real.exp (2 * U + 9) :=
    (one_add_pow_le_exp hδ0 n).trans (Real.exp_le_exp.2 (s179b_ndel G))
  set X1 := ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k) ^ 2 *
    ((n.choose (b + w) : ℝ) * ((1 / 2 : ℝ) ^ k) ^ (b + w))
  have hX1 : Real.exp (1.1 * s059L n) * Real.exp (2 * U) ≤ X1 := by
    have e : X1 * Real.exp (-(2 * U)) * Real.exp (2 * U) = X1 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    calc Real.exp (1.1 * s059L n) * Real.exp (2 * U)
        ≤ X1 * Real.exp (-(2 * U)) * Real.exp (2 * U) :=
          mul_le_mul_of_nonneg_right hE1 (Real.exp_pos _).le
      _ = X1 := e
  have hX1' : X1 = (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) *
      (1 / 2 : ℝ) ^ (k * k + k * k + (b + w) * k) := by
    simp only [X1]
    rw [pow_add, pow_add, ← pow_mul, ← pow_mul, mul_comm (b + w) k]; ring
  set C := ((b + w).choose b : ℝ)
  have hC0 : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (s179b_E3 G)
  set Nd := (n.choose (2 * d) : ℝ)
  have hNd : 0 < Nd := by
    simp only [Nd]; exact_mod_cast Nat.choose_pos hdn.le
  set N := ((s062Cfg n (s179bsz k k b w d)).card : ℝ)
  have h2k : (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * X1 =
      (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) := by
    rw [hX1', show (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * ((n.choose k : ℝ) *
      (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * (1 / 2 : ℝ) ^ (k * k + k * k + (b + w) * k)) =
      (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) *
        ((2 : ℝ) * (1 / 2)) ^ (k * k + k * k + (b + w) * k) by rw [mul_pow]; ring]
    norm_num
  have hP3 : 0 < (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) := by
    rw [← h2k]; exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hX1)
  have hden : 0.49 * ((n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * C * Nd) ≤
      N * s179bE0 n ^ (2 * (2 * d)) * s179bIota n ^ 2 := by
    have hP : 0 ≤ (n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * C * Nd := by
      positivity
    have h1 : 0.999 * ((n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * C * Nd) ≤
        N := le_trans (mul_le_mul_of_nonneg_right (by linarith) hP) hN
    have h2 := mul_le_mul h1 he (by norm_num) (le_trans (by positivity) h1)
    have h3 : (0.999 : ℝ) ^ 2 ≤ s179bIota n ^ 2 := pow_le_pow_left₀ (by norm_num) hι1 2
    have h4 := mul_le_mul h2 h3 (by norm_num) (le_trans (by positivity) h2)
    nlinarith
  have hden0 : 0 < 0.49 * ((n.choose k : ℝ) * (n.choose k : ℝ) * (n.choose (b + w) : ℝ) * C *
      Nd) := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hden0 hden)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le)
  have hkey : (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U + 9) * Real.exp 1 ≤
      Real.exp (-(s059L n / 100)) * 0.49 * ((n.choose k : ℝ) * (n.choose k : ℝ) *
        (n.choose (b + w) : ℝ)) := by
    rw [← h2k]
    have e1 : Real.exp (2 * U + 9) * Real.exp 1 = Real.exp (2 * U) * Real.exp 10 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h5 : Real.exp 10 ≤ Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (1.1 * s059L n) := by
      have e2 : Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (1.1 * s059L n) =
          0.49 * Real.exp (1.09 * s059L n) := by
        rw [mul_comm (Real.exp _) 0.49, mul_assoc, ← Real.exp_add]; ring_nf
      rw [e2]
      have h6 : Real.exp 10 * Real.exp 1 ≤ Real.exp (1.09 * s059L n) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h7 : (1 : ℝ) ≤ 0.49 * Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      nlinarith [Real.exp_pos 10]
    have h2p : (0 : ℝ) < 2 ^ (k * k + k * k + (b + w) * k) := by positivity
    calc (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U + 9) * Real.exp 1
        = (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U) * Real.exp 10 := by
          rw [mul_assoc, e1, ← mul_assoc]
      _ ≤ (2 : ℝ) ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U) *
          (Real.exp (-(s059L n / 100)) * 0.49 * Real.exp (1.1 * s059L n)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = Real.exp (-(s059L n / 100)) * 0.49 * ((2 : ℝ) ^ (k * k + k * k + (b + w) * k) *
          (Real.exp (1.1 * s059L n) * Real.exp (2 * U))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX1 h2p.le)
          (by positivity)
  have hδpos : 0 ≤ (1 + s179bDel n / s179bE0 n ^ 2) ^ n := by positivity
  calc 2 ^ (k * k + k * k + (b + w) * k) * (1 + s179bDel n / s179bE0 n ^ 2) ^ n * C *
        s077bSigD n b (2 * d) (s077bM0 n)
      ≤ 2 ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U + 9) * C * (Nd * Real.exp 1) := by
        have hSD0 : 0 ≤ s077bSigD n b (2 * d) (s077bM0 n) := by
          unfold s077bSigD; exact Finset.sum_nonneg fun _ _ => by positivity
        gcongr
    _ = (2 ^ (k * k + k * k + (b + w) * k) * Real.exp (2 * U + 9) * Real.exp 1) * (C * Nd) := by
        ring
    _ ≤ (Real.exp (-(s059L n / 100)) * 0.49 * ((n.choose k : ℝ) * (n.choose k : ℝ) *
          (n.choose (b + w) : ℝ))) * (C * Nd) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = _ := by ring

end facts

end Modal.GenSM
