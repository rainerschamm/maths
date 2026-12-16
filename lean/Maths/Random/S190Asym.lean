import Maths.Random.S190Prob

/-!
# S190 (Theorem 190 (b)): the constants and the limit

Constants (`m = |S|`, `q = 1 - p`, `L = log_{1/q} n`): `π₀ = min(p, q)²`, `σ = π₀/(4m)`, cells of
size at least `s₀ = σ n`; for the levels `j` (`lev t = N₀ - rank t`, so a parent has a larger
level than its child) `g_0 = 8/σ`, `g_{j+1} = 8 κ_j/σ`, `κ_j = e^{(g_j+2)/q}` (`gg`, `kk`), and
`ρ_t = rhoN p g_{lev t} n` (so `g L < n q^{ρ_t} ≤ g L/q`). This replaces the book's constants
`c_u = (4/ε) max(1, max K_t)`, `K_u = e^{(c_u+2)/q}` (one constant per level instead of per point;
the same recursion from the leaves to the roots). Chebyshev replaces Chernoff throughout.
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Modal.S058 Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- `g_0 = 8/σ`, `g_{j+1} = 8 κ_j / σ`. -/
noncomputable def gg (σ q : ℝ) : ℕ → ℝ
  | 0 => 8 / σ
  | j + 1 => 8 * Real.exp ((gg σ q j + 2) / q) / σ

/-- `κ_j = e^{(g_j + 2)/q}`. -/
noncomputable def kk (σ q : ℝ) (j : ℕ) : ℝ := Real.exp ((gg σ q j + 2) / q)

section Consts

variable {σ q : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
include hσ hσ1 hq hq1

lemma gg_ge (j : ℕ) : 8 / σ ≤ gg σ q j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    show 8 / σ ≤ 8 * Real.exp ((gg σ q j + 2) / q) / σ
    have h8 : 0 < 8 / σ := by positivity
    have : 1 ≤ Real.exp ((gg σ q j + 2) / q) :=
      Real.one_le_exp (div_nonneg (by linarith) hq.le)
    rw [div_le_div_iff_of_pos_right hσ]; linarith

lemma gg_pos (j : ℕ) : 0 < gg σ q j := lt_of_lt_of_le (by positivity) (gg_ge hσ hσ1 hq hq1 j)

lemma one_le_kk (j : ℕ) : 1 ≤ kk σ q j :=
  Real.one_le_exp (by have := gg_pos hσ hσ1 hq hq1 j; positivity)

lemma exp_lt_kk (j : ℕ) : Real.exp ((gg σ q j + 1) / q) < kk σ q j :=
  Real.exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith) hq)

lemma sigma_gg_succ (j : ℕ) : σ * gg σ q (j + 1) = 8 * kk σ q j := by
  show σ * (8 * Real.exp ((gg σ q j + 2) / q) / σ) = 8 * kk σ q j
  unfold kk; field_simp

lemma gg_le_succ (j : ℕ) : gg σ q j ≤ gg σ q (j + 1) := by
  have h1 : gg σ q j + 2 ≤ (gg σ q j + 2) / q := by
    rw [le_div_iff₀ hq]; have := gg_pos hσ hσ1 hq hq1 j; nlinarith
  have h2 : (gg σ q j + 2) / q + 1 ≤ kk σ q j := Real.add_one_le_exp _
  have h3 := sigma_gg_succ hσ hσ1 hq hq1 j
  have h4 : kk σ q j ≤ gg σ q (j + 1) := by
    have : σ * gg σ q (j + 1) ≥ σ * kk σ q j := by
      rw [h3]; have := one_le_kk hσ hσ1 hq hq1 j; nlinarith
    exact le_of_mul_le_mul_left this hσ
  linarith

lemma gg_mono {j j' : ℕ} (h : j ≤ j') : gg σ q j ≤ gg σ q j' :=
  (monotone_nat_of_le_succ (gg_le_succ hσ hσ1 hq hq1)) h

/-- `4 κ_j ≤ σ g_{j'}` for `j < j'`. -/
lemma four_kk_le {j j' : ℕ} (h : j < j') : 4 * kk σ q j ≤ σ * gg σ q j' := by
  have := mul_le_mul_of_nonneg_left (gg_mono hσ hσ1 hq hq1 (show j + 1 ≤ j' by omega)) hσ.le
  rw [sigma_gg_succ hσ hσ1 hq hq1] at this
  have := one_le_kk hσ hσ1 hq hq1 j
  linarith

/-- `4 · 2 ≤ σ g_j`. -/
lemma eight_le (j : ℕ) : 4 * 2 ≤ σ * gg σ q j := by
  have := mul_le_mul_of_nonneg_left (gg_ge hσ hσ1 hq hq1 j) hσ.le
  rw [mul_div_cancel₀ _ hσ.ne'] at this; linarith

end Consts

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The number of levels. -/
def NL (D : HData S) : ℕ := univ.sup D.rank + 1

/-- The level of a point: `N₀ - rank`. -/
def lev (D : HData S) (t : S) : ℕ := NL D - D.rank t

lemma lev_le (D : HData S) (t : S) : lev D t ≤ NL D := Nat.sub_le _ _

lemma lev_lt_par (D : HData S) {t u : S} (h : D.par t = some u) : lev D t < lev D u := by
  have h1 := D.rank_lt t u h
  have h2 : D.rank t ≤ univ.sup D.rank := Finset.le_sup (mem_univ t)
  unfold lev NL; omega

variable {RF : S → S → Prop} {x0 y hy : S} {D : HData S}

/-- **Theorem 190 (b)**, the limit form. -/
theorem s190_eventually {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (H : S190Hyp RF x0 y hy D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤ ε := by
  classical
  have hp : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  let e := Fintype.equivFin S
  set m := Fintype.card S with hmdef
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨x0⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  set π₀ := min p (1 - p) ^ 2 with hπ
  have hmin : 0 < min p (1 - p) := lt_min hp0 hq
  have hmin1 : min p (1 - p) ≤ 1 := (min_le_left _ _).trans hp1'
  have hπ0 : 0 < π₀ := by positivity
  have hπ1 : π₀ ≤ 1 := by rw [hπ]; exact pow_le_one₀ hmin.le hmin1
  set σ := π₀ / (4 * m) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one (by positivity)]; linarith
  set δ := ε / (8 * m + 5) with hδ
  have hδ0 : 0 < δ := by positivity
  set N0 := NL D with hN0
  set M' := ⌈2 / σ⌉₊ with hM'
  have hM'1 : 1 ≤ M' := Nat.one_le_iff_ne_zero.2 (by
    intro h0; have := Nat.le_ceil (2 / σ); rw [← hM', h0] at this
    have : (0 : ℝ) < 2 / σ := by positivity
    linarith)
  -- the anchor constant
  set b := decide (RF y y) with hb
  set p' := 1 - af p (!b) with hp'
  have haf : af p (!b) = p ∨ af p (!b) = 1 - p := by cases (!b) <;> simp [af]
  have hp'0 : 0 < p' := by rcases haf with h' | h' <;> rw [hp', h'] <;> linarith
  have hp'1 : p' < 1 := by rcases haf with h' | h' <;> rw [hp', h'] <;> linarith
  -- the covering lemma at every level
  have hcovj : ∀ j ∈ range (N0 + 1), ∀ᶠ n : ℕ in atTop, ∀ (a W : Finset (Fin n)) (ρ : ℕ),
      1 ≤ coverL p n →
      2 * (⌈kk σ (1 - p) j * coverL p n⌉₊ : ℝ) ≤ W.card * (1 - p) ^ a.card →
      gg σ (1 - p) j * coverL p n < n * (1 - p) ^ ρ →
      (n : ℝ) * (1 - p) ^ ρ ≤ gg σ (1 - p) j * coverL p n / (1 - p) →
      pr p (fun x => ¬ ∃ Q, Q ⊆ missed a W x ∧ Q.card = ρ ∧
        ∀ s ∉ a, ∃ v ∈ Q, x (s, v) = true) ≤ 2 / coverL p n + δ := by
    intro j _
    obtain ⟨N1, hN1⟩ := stage_cover hp0 hp1 (gg σ (1 - p) j) (kk σ (1 - p) j)
      (gg_pos hσ0 hσ1 hq hq1 j) (exp_lt_kk hσ0 hσ1 hq hq1 j) (one_le_kk hσ0 hσ1 hq hq1 j) δ hδ0
    exact eventually_atTop.2 ⟨N1, fun n hn => hN1 n hn⟩
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [(eventually_all_finset _).2 hcovj,
    (eventually_all_finset (range (N0 + 1))).2 fun j _ =>
      eventually_coverL_le hp0 hp1 (2 * kk σ (1 - p) j) 2 σ hσ0,
    (eventually_all_finset (range (N0 + 1))).2 fun j _ =>
      eventually_coverL_le hp0 hp1 (gg σ (1 - p) j / (1 - p)) 1 1 one_pos,
    hLt.eventually_ge_atTop 1, hLt.eventually_ge_atTop (2 / δ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (m * (4 + 8 / (π₀ * δ)) + 1 / δ + 2 / σ + 1),
    eventually_nq hp0 hp1 (M' - 1) hδ0, eventually_nq hp'0 hp'1 (m - 1) hδ0]
    with n hcov hκL hγL hL1 hL2 hnbig hnq hnq'
  set L := coverL p n with hLdef
  have hn0 : 0 < n := pos_of_coverL hL1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set s₀ := σ * n with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hlevr : ∀ t, lev D t ∈ range (N0 + 1) := fun t =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (lev_le D t))
  set ρ : S → ℕ := fun t => rhoN p (gg σ (1 - p) (lev D t)) n with hρ
  have br : ∀ t, gg σ (1 - p) (lev D t) * L < n * (1 - p) ^ ρ t ∧
      (n : ℝ) * (1 - p) ^ ρ t ≤ gg σ (1 - p) (lev D t) * L / (1 - p) := by
    intro t
    refine rhoN_spec hp0 hp1 (by have := gg_pos hσ0 hσ1 hq hq1 (lev D t); positivity) ?_
    have := hγL _ (hlevr t)
    have e' : gg σ (1 - p) (lev D t) * L / (1 - p) = gg σ (1 - p) (lev D t) / (1 - p) * L := by
      ring
    rw [e']; linarith
  have h2L : 2 / L ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hδ0] at hL2
    linarith
  have h1n : 1 / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hnR]
    have : 1 / δ ≤ n := by
      have : (0 : ℝ) ≤ m * (4 + 8 / (π₀ * δ)) + 2 / σ + 1 := by positivity
      linarith
    rw [div_le_iff₀ hδ0] at this
    linarith
  -- `k = n / M'` with `k + 1 ≤ s₀`, and `n q^k ≤ δ`
  set k := n / M' with hkdef
  have hk : (k : ℝ) + 1 ≤ s₀ := by
    have h1 : ((n / M' : ℕ) : ℝ) ≤ (n : ℝ) / M' := Nat.cast_div_le
    have hM'R : 2 / σ ≤ (M' : ℝ) := Nat.le_ceil _
    have hM'0 : (0 : ℝ) < M' := by exact_mod_cast hM'1
    have h2 : (n : ℝ) / M' ≤ σ * n / 2 := by
      rw [div_le_iff₀ hM'0]
      have : 2 ≤ σ * M' := by rw [div_le_iff₀ hσ0] at hM'R; linarith
      have h5 : (n : ℝ) * 2 ≤ n * (σ * M') := mul_le_mul_of_nonneg_left this hnR.le
      linarith
    have h3 : 2 / σ ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ m * (4 + 8 / (π₀ * δ)) + 1 / δ + 1 := by positivity
      linarith
    have h4 : 2 ≤ σ * n := by rw [div_le_iff₀ hσ0] at h3; linarith
    rw [hs₀]; linarith
  have hnqk : (n : ℝ) * (1 - p) ^ k ≤ δ := by
    have := hnq
    rwa [Nat.sub_add_cancel hM'1] at this
  -- sizes of the parts
  have hpart : ∀ a : S, (n : ℝ) / m - 1 ≤ (s058part e n a).card := by
    intro a
    have h1 := s058_card_part_ge e n a
    have h2 : (n : ℝ) / m - 1 ≤ ((n / m : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := n) hm0
      have h3 : (n : ℝ) ≤ ((n / m : ℕ) : ℝ) * m + m := by exact_mod_cast this.le
      rw [div_sub_one hmR.ne', div_le_iff₀ hmR]; linarith
    exact h2.trans (by exact_mod_cast h1)
  -- small cells
  have hεS : ∀ v : Fin n, ∀ a, a ≠ y → ∀ i o : Bool,
      pr p (fun x => PS (s058io v (s058part e n a) i o x) s₀) ≤ δ := by
    intro v a _ i o
    set μ := (((s058part e n a).erase v).card : ℝ) * (af p i * af p o) with hμ
    have hR : (n : ℝ) / m - 2 ≤ ((s058part e n a).erase v).card := by
      have h1 := Finset.pred_card_le_card_erase (s := s058part e n a) (a := v)
      have h2 : ((s058part e n a).card : ℝ) - 1 ≤ ((s058part e n a).erase v).card := by
        have : (s058part e n a).card ≤ ((s058part e n a).erase v).card + 1 := by omega
        have : ((s058part e n a).card : ℝ) ≤ ((s058part e n a).erase v).card + 1 := by
          exact_mod_cast this
        linarith
      linarith [hpart a]
    have hio : π₀ ≤ af p i * af p o := by
      rw [hπ, sq]
      exact mul_le_mul (af_ge i) (af_ge o) hmin.le (af_nonneg hp hp1' i)
    have hμlow : (n / m - 2) * π₀ ≤ μ :=
      mul_le_mul hR hio hπ0.le (Nat.cast_nonneg _)
    have hn' : (m : ℝ) * (4 + 8 / (π₀ * δ)) ≤ n := by
      have : (0 : ℝ) ≤ 1 / δ + 2 / σ + 1 := by positivity
      linarith
    obtain ⟨h4, hpos, hhalf⟩ := s058_arith1 hmR hπ0 hδ0 hn' hμlow
    have hμ0 : 0 < μ := lt_of_lt_of_le (mul_pos hpos hπ0) hμlow
    refine (pr_io_lt hp hp1' v _ i o hμ0 ?_).trans ?_
    · have e1 : 2 * s₀ = π₀ * (n / (2 * m)) := by rw [hs₀, hσ]; field_simp; ring
      rw [e1]
      have : π₀ * (n / (2 * m)) ≤ π₀ * (n / m - 2) :=
        mul_le_mul_of_nonneg_left hhalf hπ0.le
      linarith [mul_comm π₀ ((n : ℝ) / m - 2)]
    · rw [div_le_iff₀ hμ0]
      linarith
  have hεB : ∀ v : Fin n, ∀ i o : Bool,
      pr p (fun x => PB (s058io v (s058part e n x0) i o x) s₀ v x) ≤ δ :=
    fun v i o => (pr_PB_le hp hp1' s₀ v _ i o k hk).trans hnqk
  -- the construction on fixed blocks
  have hfix : ∀ v : Fin n, ∀ Bk : S → Finset (Fin n), (∀ a b, a ≠ b → Disjoint (Bk a) (Bk b)) →
      (∀ a, Disjoint ({v} : Finset (Fin n)) (Bk a)) → (∀ a, Cn x0 y hy a → s₀ ≤ (Bk a).card) →
      pr p (Fail D Bk {v} ρ {x0, y, hy}) ≤ m * (2 * δ + 2 * δ + 2 * δ + δ) := by
    intro v Bk hdisj hv hbig
    have hD := H.ok
    -- the lower tail input: `2⌈T L⌉ ≤ |Bk t| q^{ρ u}` from `4T ≤ σ g_{lev u}`
    have tail : ∀ t u, Cn x0 y hy t → ∀ T : ℝ, 1 ≤ T → 4 * T ≤ σ * gg σ (1 - p) (lev D u) →
        2 * (⌈T * L⌉₊ : ℝ) ≤ (Bk t).card * (1 - p) ^ ρ u := by
      intro t u ht T hT hTγ
      have hXY : σ * (n * (1 - p) ^ ρ u) ≤ (Bk t).card * (1 - p) ^ ρ u := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbig t ht) (pow_nonneg hq.le _)
      exact two_ceil_le hT hL1 hσ0 hXY (br u).1 hTγ
    refine (pr_fail_le hp hp1' hD hdisj hv {x0, y, hy} (εC := 2 / L + δ)
      (εL := 2 / L + 1 / n) (εH := 2 / L + 1 / n) (εF := δ) (by positivity) (by positivity)
      (by positivity) hδ0.le ?_ ?_ ?_ ?_).trans ?_
    · intro t ht a ha
      have htc : Cn x0 y hy t := Cn_of_staged H (Or.inl ht)
      have hκ1 := one_le_kk hσ0 hσ1 hq hq1 (lev D t)
      refine hcov (lev D t) (hlevr t) a (Bk t) (ρ t) hL1 ?_ (br t).1 (br t).2
      rcases hpt : D.par t with _ | u
      · rw [ρpar_none hpt] at ha
        rw [Finset.card_eq_zero.1 ha, Finset.card_empty, pow_zero, mul_one]
        have h1 := hκL _ (hlevr t)
        have h2 : (⌈kk σ (1 - p) (lev D t) * L⌉₊ : ℝ) < kk σ (1 - p) (lev D t) * L + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h3 := hbig t htc
        linarith
      · rw [ρpar_some hpt] at ha
        rw [ha]
        exact tail t u htc _ hκ1 (four_kk_le hσ0 hσ1 hq hq1 (lev_lt_par D hpt))
    · intro t ht a ha
      have htc : Cn x0 y hy t := Cn_of_staged H (Or.inr ht)
      obtain ⟨u, hpt⟩ := Option.ne_none_iff_exists'.1 ht.2.1
      rw [ρpar_some hpt] at ha
      refine stage_last hp0 hp1 a (Bk t) hL1 ?_
      rw [ha]
      exact tail t u htc 2 (by norm_num) (eight_le hσ0 hσ1 hq hq1 _)
    · intro h g hg a ha hag
      have hhc : Cn x0 y hy h := Cn_of_host H ⟨g, hg⟩
      have hne : g ≠ h := (host_ne_guest hD hg).symm
      refine stage_host hp0 hp1 a (Bk h) ((hdisj g h hne).mono_left hag) hL1 ?_
      rw [ha]
      exact tail h g hhc 2 (by norm_num) (eight_le hσ0 hσ1 hq hq1 _)
    · intro t _ hE
      have htc : Cn x0 y hy t := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE
        exact ⟨hE.2.1, hE.1, hE.2.2⟩
      refine (pr_FF_le hp hp1' Bk {v} t k ?_).trans hnqk
      have := hk.trans (hbig t htc)
      exact_mod_cast (by linarith : (k : ℝ) ≤ (Bk t).card)
    · have hC : 2 / L + δ ≤ 2 * δ := by linarith
      have hLn : 2 / L + 1 / n ≤ 2 * δ := by linarith
      have hsum : 2 / L + δ + (2 / L + 1 / n) + (2 / L + 1 / n) + δ ≤
          2 * δ + 2 * δ + 2 * δ + δ := by linarith
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  have hv : ∀ v : Fin n, pr p (FA RF x0 y hy D e ρ s₀ v) ≤ (8 * m + 4) * δ := by
    intro v
    refine (pr_FA_le hp hp1' H s₀ v (by positivity) (hεS v) (hεB v) (hfix v)).trans ?_
    have c1 : ((univ.filter (Cn x0 y hy)).card : ℝ) ≤ m := by
      exact_mod_cast Finset.card_le_univ _
    have d1 := mul_le_mul_of_nonneg_right c1 hδ0.le
    nlinarith
  have hmain := pr_not_maps_le (e := e) hp hp1' H hs₀0 (by positivity) hv
  have hanc : af p (!decide (RF y y)) ^ (s058part e n y).card ≤ δ := by
    have e1 : af p (!decide (RF y y)) = 1 - p' := by rw [hp']; ring
    rw [e1]
    have h1 := s058_card_part_ge e n y
    have h2 : (1 - p') ^ (s058part e n y).card ≤ (1 - p') ^ (n / m) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) h1
    have h3 := hnq'
    rw [Nat.sub_add_cancel hm0] at h3
    have h4 : (1 - p') ^ (n / m) ≤ n * (1 - p') ^ (n / m) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      exact le_mul_of_one_le_left (pow_nonneg (by linarith) _) this
    linarith
  have hεδ : (8 * (m : ℝ) + 5) * δ = ε := by rw [hδ]; field_simp
  linarith

end Modal.S190
