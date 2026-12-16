import Maths.Random.S178BSize

/-!
# S178B, part 3: Theorem 178 (a), frame 33817100283 (`ℱ_A`), present at `p = 1/2`

The configurations `ω = (S, C, B, P)` of frame 30639 with `|P| = J = ⌈L⌉ + 2 j₁` (`s178DA`), the
good event `s178σA` (`S178BSpec`), and the generic second moment of determined configurations
`s062_present_half` (`S062Asym`, the book's Theorem 62 with Lemmas 63, 47–49): its hypotheses are
checked here for the enlarged class.

* Validity (`s178DA_valid`): the good event implies the event of frame 30639 (`s178σA_holds_G`),
  so the forbidden arrows, the outside requirements and "`S` determines the configuration" are
  those of `s062_valid30639` with the sizes `(k, c, b, J)`. (`L₁`, `L₂` are functions of `P`.)
* One configuration (`s178a_pi`): `q^α ι' e₀^{n-t} ≤ Pr(G'_ω)` from `s178σA_pr_ge`; `ι' → 1`.
* Far pairs (`s178a_Lam`): Lemma 63 (`s062_Lam_30639`) with `L + j₁` in place of `L`:
  `|A ∩ A'| ≤ (|S ∩ S'| + ⅔(L + j₁ + 1)) |U ∩ U'| ≤ (4/5) L |U ∩ U'|` for `|S ∩ S'| ≤ L/10`,
  since `j₁ ≤ L/1000` (the book: "the products are at most `⅔(L + j₁ + 2) a`").
* First moment (`s178_Elow_rel`): at least `e^{-L/100}` times that of frame 30639, so
  `E W' ≥ e^{0.39 L - 24 ln² L - 38} → ∞` and the middle range is negligible (`s178_Mid_tendsto`).
* The partition (`s178σA_map`, Lemma 38 via `s178a_mapsOnto`) on the event `s059E15831 j₁ t'`
  of the uniform facts, `Pr(¬ ...) → 0` (`s178_notE_tendsto`).

**`s178a_present`: `Modal.Present (1/2) frameA`.**
-/

namespace Modal.S178B

open Finset Filter Topology Modal Modal.Random Modal.GenSM Modal.S178 Modal.S045

/-- The determined configurations of (a): those of frame 30639 with `|P| = J`, and the good event
`s178σA`. -/
noncomputable def s178DA (n : ℕ) : S062Data n 4 5 :=
  { s062D30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s178J n) with
    Good := fun ω x => (s178σA (s178j1 n) ω).Holds x }

/-- The number of forbidden arrows. -/
noncomputable def s178αA (n : ℕ) : ℕ :=
  s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n) (s178J n)

lemma s178DA_valid (n : ℕ) : (s178DA n).Valid :=
  have V := s062_valid30639 (n := n) (s062k30639 n) (s062c30639 n) (s062b30639 n) (s178J n)
  { rq_inj := V.rq_inj
    A_sub := V.A_sub
    ind_sub := V.ind_sub
    good_A := fun ω hω x hg => V.good_A ω hω x (s178σA_holds_G hg)
    good_E := fun ω hω x hg => V.good_E ω hω x (s178σA_holds_G hg)
    uniq := fun ω hω ω' hω' x hg hg' h0 =>
      V.uniq ω hω ω' hω' x (s178σA_holds_G hg) (s178σA_holds_G hg') h0
    close := V.close }

lemma s178DA_t (n : ℕ) : ∑ a, (s178DA n).s a = s178t n := by
  simp [s178DA, s062D30639, Fin.sum_univ_four, s178t]

/-- **One configuration.** -/
lemma s178a_pi : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s178DA n).s,
    (1 - 1 / 2 : ℝ) ^ s178αA n * s178ι n *
      s062e0 (1 - 1 / 2) (s178DA n).s (s178DA n).rq ^ (n - ∑ a, (s178DA n).s a) ≤
      pr (1 / 2) ((s178DA n).Good ω) := by
  filter_upwards [s178_facts] with n F
  intro ω hω
  obtain ⟨ek, ec, eb, eJ, e1⟩ := F.eps
  have hj : s178j1 n ≤ s178J n := by unfold s178J; omega
  have h := s178σA_pr_ge (n := n) (j₁ := s178j1 n) (ω := ω) hω hj F.ε_nonneg ek ec eb eJ e1
    (by have := F.tε_le; unfold s178t at this; exact this)
  rw [s178DA_t]
  have e0 : (0 : ℝ) ≤ s062e0 (1 - 1 / 2) (s178DA n).s (s178DA n).rq ^ (n - s178t n) :=
    pow_nonneg (s062e0_nonneg (by norm_num) (by norm_num) _ _) _
  have hq : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s178αA n := by positivity
  refine le_trans ?_ h
  have hι := F.ι_le
  unfold s178t at hι e0 ⊢
  calc (1 - 1 / 2 : ℝ) ^ s178αA n * s178ι n * s062e0 (1 - 1 / 2) (s178DA n).s (s178DA n).rq ^
        (n - (s062k30639 n + s062c30639 n + s062b30639 n + s178J n))
      ≤ (1 - 1 / 2 : ℝ) ^ s178αA n * ((1 - ((n - (s062k30639 n + s062c30639 n + s062b30639 n +
          s178J n) : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ (s178J n - s178j1 n)) *
          (1 - ((s062k30639 n + s062c30639 n + s062b30639 n + s178J n : ℕ) : ℝ) *
            (6 * s178ε n))) *
        s062e0 (1 - 1 / 2) (s178DA n).s (s178DA n).rq ^
          (n - (s062k30639 n + s062c30639 n + s062b30639 n + s178J n)) := by
        gcongr
    _ = _ := rfl

/-- **The far pairs** (Lemma 63 with `L + j₁`). -/
lemma s178a_Lam : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s178DA n).s,
    ∀ ω' ∈ s062Cfg n (s178DA n).s, (ω (s178DA n).a0 ∩ ω' (s178DA n).a0).card ≤ s062i1_30639 n →
      (2 : ℝ) ^ ((s178DA n).A ω ∩ (s178DA n).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s178_facts] with n F
  intro ω hω ω' hω' hi
  have hL := F.L
  have hJ := F.J_le
  have hi2 := F.i2
  have hΛ := s062_Lam_30639 (k := s062k30639 n) (c := s062c30639 n) (b := s062b30639 n)
    (j := s178J n) hω hω' (L := s059L n + s178j1 n) (by positivity)
    (by have := F.b2; linarith)
    (by have := F.c2; have := F.j2; unfold s178J; push_cast; linarith)
    (by have := F.k2; linarith)
  have hi' : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s059L n / 10 := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i1_30639 n := by exact_mod_cast hi
    exact this.trans (Nat.floor_le (by positivity))
  unfold s062θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine hΛ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

/-- The forbidden arrows grow by `b (J - j)`. -/
lemma s178a_α : ∀ n : ℕ, s178αA n ≤ s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n)
    (s062j30639 n) + s062b30639 n * (s178J n - s062j30639 n) := by
  intro n
  unfold s178αA s062α30639
  have hJ : s062j30639 n ≤ s178J n := by unfold s178J; omega
  have : s062b30639 n * (s062c30639 n + s178J n) = s062b30639 n * (s062c30639 n + s062j30639 n) +
      s062b30639 n * (s178J n - s062j30639 n) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

lemma s178a_Elow : ∀ᶠ n : ℕ in atTop, Real.exp (-(s059L n / 100)) * s062Elow30639 n ≤
    s062Elow (1 / 2) (s178DA n) (s178αA n) (s178ι n) :=
  s178_Elow_rel s178DA s178αA (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall s178a_α)

/-- **The middle range is negligible** for any first-moment bound `E` with
`E ≥ e^{-L/100} E_low(30639)` (the proof of `s062_Mid30639_tendsto`, with `-7L` for `-6L`). -/
theorem s178_Mid_tendsto (E : ℕ → ℝ)
    (hEE : ∀ᶠ n : ℕ in atTop, Real.exp (-(s059L n / 100)) * s062Elow30639 n ≤ E n) :
    Tendsto (fun n => s062Mid (1 / 2) n (s062k30639 n)
    (s062i1_30639 n) (s062i2_30639 n) / E n ^ 2) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < Real.log 2 / 40 := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.exp (15 * s059L n + 0 - Real.log 2 / 40 * s059L n ^ 2))
      atTop (𝓝 0) := (tendsto_exp_quad 15 0 hc).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s062Mid
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
      (sq_nonneg _)
  have ez := s062_ev_small 2 (b := 3 / 20) (by norm_num) 2 (c := 1) one_pos
  filter_upwards [s062_Elow30639_ev, s062_sizes30639, ez, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1, hEE] with n hE hs hz hL100 hn hEn
  obtain ⟨Y0, hY6', hYE', -⟩ := hE
  obtain ⟨⟨k1, k2, -, -, -⟩, -, -, -⟩ := hs
  set L := s059L n with hL
  set k := s062k30639 n
  set i₁ := s062i1_30639 n
  set i₂ := s062i2_30639 n
  have hz' : 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 20 * L))) ≤ 1 := hz
  have h2L : 2 * L ^ 2 ≤ (2 : ℝ) ^ (3 / 20 * L) := by
    have := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 * L))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)] at this
    simpa using this
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set Tk := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k with hTk
  have hk2 : 2 * k ^ 2 ≤ n := by
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
      have h1 := h2L
      have h2 : (2 : ℝ) ^ (3 / 20 * L) ≤ (2 : ℝ) ^ L :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hnL]; linarith
    exact_mod_cast this
  have hchk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by nlinarith)
  have hTk0 : 0 < Tk := by positivity
  set Y := Y0 - L / 100 with hYdef
  have hY6 : -7 * L ≤ Y := by rw [hYdef]; linarith
  have hYE : Tk * Real.exp Y ≤ E n := by
    refine le_trans ?_ hEn
    rw [hYdef, sub_eq_add_neg, Real.exp_add]
    calc Tk * (Real.exp Y0 * Real.exp (-(L / 100)))
        = Real.exp (-(L / 100)) * (Tk * Real.exp Y0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYE' (Real.exp_pos _).le
  have hEpos : 0 < Tk * Real.exp Y := by positivity
  have hE0 : 0 < E n := lt_of_lt_of_le hEpos hYE
  -- the parameter `z`
  set z := L ^ 2 * (2 : ℝ) ^ (3 / 5 * L + 1) / n with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [hzdef, div_le_iff₀ hn0, hnL]
    have e1 : (2 : ℝ) ^ (3 / 5 * L + 1) = 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have e2 : (2 : ℝ) ^ (-(1 / 4 * L)) * (2 : ℝ) ^ L =
        (2 : ℝ) ^ (3 / 20 * L) * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h2L (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L))
    linarith
  have hz1 : z ≤ 1 := hzq.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  -- the terms
  have hi₂L : (i₂ : ℝ) ≤ 3 / 5 * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi₁L : L / 10 ≤ (i₁ : ℝ) + 1 := (Nat.lt_floor_add_one (L / 10)).le
  have hterm : ∀ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) *
      ((n - k).choose (k - i) : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)) ≤
      2 * Tk ^ 2 * z ^ (i₁ + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    by_cases hik : i ≤ k
    · have hr := s062_meet_ratio hik k1 hk2
      have hq : (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2) := by
        have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) =
            (1 / 2) ^ (2 * k ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (1 / 2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h3 : (1 / 2 : ℝ) ^ (2 * k ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)
            = (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * ((1 / 2) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2)) := by
              rw [h2, mul_one]
          _ = (1 / 2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (i ^ 2) := by rw [← mul_assoc, h1]
          _ = _ := by rw [h3]
      have hki : (k : ℝ) ^ 2 * (2 : ℝ) ^ i / n ≤ z := by
        rw [hzdef]
        refine div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) k2 2)
          ?_ (by positivity) (by positivity)) hn0.le
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ i₂ := by exact_mod_cast hi2
          linarith)
      have hzi : ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i ≤ z ^ (i₁ + 1) :=
        (pow_le_pow_left₀ (by positivity) hki i).trans (pow_le_pow_of_le_one hz0 hz1 hi1)
      rw [hq]
      have e : ((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2) = ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, sq i]; ring
      calc (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2)))
          ≤ (n.choose k : ℝ) * ((2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ)) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2))) := by
            gcongr
        _ = 2 * Tk ^ 2 * (((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2)) := by rw [hTk]; ring
        _ ≤ 2 * Tk ^ 2 * z ^ (i₁ + 1) := by rw [e]; gcongr
    · push Not at hik
      rw [Nat.choose_eq_zero_of_lt hik]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
  -- the sum
  have hsum : s062Mid (1 / 2) n k i₁ i₂ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
    unfold s062Mid
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2))
        ≤ ∑ _i ∈ Ioc i₁ i₂, 2 * Tk ^ 2 * z ^ (i₁ + 1) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℕ) : ℝ) * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((i₂ - i₁ : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast Nat.sub_le _ _
          linarith
  -- conclude
  have hzp : z ^ (i₁ + 1) ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
    calc z ^ (i₁ + 1) ≤ ((2 : ℝ) ^ (-(1 / 4 * L))) ^ (i₁ + 1) :=
          pow_le_pow_left₀ hz0 hzq _
      _ = (2 : ℝ) ^ (-(1 / 4 * L) * ((i₁ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
  have hYe : Real.exp (-(2 * Y)) ≤ Real.exp (14 * L) := Real.exp_le_exp.2 (by linarith)
  calc s062Mid (1 / 2) n k i₁ i₂ / E n ^ 2
      ≤ s062Mid (1 / 2) n k i₁ i₂ / (Tk * Real.exp Y) ^ 2 := by
        refine div_le_div_of_nonneg_left (by
          unfold s062Mid
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (by positivity) (pow_le_pow_left₀ hEpos.le hYE 2)
    _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) / (Tk * Real.exp Y) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * L * z ^ (i₁ + 1) * Real.exp (-(2 * Y)) := by
        have hT : Tk ≠ 0 := hTk0.ne'
        rw [show Real.exp (-(2 * Y)) = (Real.exp Y ^ 2)⁻¹ by
          rw [Real.exp_neg, ← Real.exp_natCast_mul]; norm_num]
        field_simp
    _ ≤ 2 * L * (2 : ℝ) ^ (-(1 / 4 * L) * (L / 10)) * Real.exp (14 * L) := by
        gcongr
    _ ≤ Real.exp (15 * L + 0 - Real.log 2 / 40 * L ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog : Real.log (2 * L) ≤ L := by
          have := Real.log_le_sub_one_of_pos hL0
          rw [Real.log_mul (by norm_num) hL0.ne']
          have := Real.log_two_lt_d9
          linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * L), ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : Real.log 2 * (-(1 / 4 * L) * (L / 10)) = -(Real.log 2 / 40 * L ^ 2) := by ring
        rw [e]; linarith

/-- `j₁ + 1 + t' ≤ 8L`. -/
lemma s178_t8 : ∀ᶠ n : ℕ in atTop, ((s178j1 n + 1 + s178t n : ℕ) : ℝ) ≤ 8 * s059L n := by
  filter_upwards [s178_facts] with n F
  have := F.t_le; have := F.i2; have := F.L
  push_cast; linarith

/-- **Theorem 178 (a)**: frame 33817100283 (`ℱ_A`) is present at `p = 1/2`. -/
theorem s178a_present : Modal.Present (1 / 2) frameA := by
  refine s062_present_half (m := 4) (R := 5) frameA s178DA
    (fun n x => s059E15831 (s178j1 n) (s178t n) x) s178αA s178ι s062i1_30639 s062i2_30639
    (K := 5) (by norm_num) (Eventually.of_forall s178DA_valid)
    (Eventually.of_forall fun n ω hω => s062_card_A30639 hω) s178_ι_pos s178_ι_tendsto
    s178a_pi ?_ ?_ s178a_Lam (Eventually.of_forall fun n => Nat.le_ceil _)
    (s178_Elow_tendsto s178DA s178αA s178a_Elow) (s178_Mid_tendsto _ s178a_Elow) ?_
    (s178_notE_tendsto s178j1 s178t s178_j1_facts s178_t8)
  · filter_upwards [s178_facts] with n F
    rw [s178DA_t]; have := F.t_le; linarith
  · filter_upwards [s178_facts] with n F
    obtain ⟨hk, hc, hb, hj⟩ := F.req_le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have hL := F.L
    have h35 : 3 * s059L n / n ≤ 5 * s059L n / n :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    have hJ : (1 - 1 / 2 : ℝ) ^ s178J n ≤ (1 - 1 / 2 : ℝ) ^ s062j30639 n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold s178J; omega)
    intro r
    fin_cases r
    · exact hk.trans h35
    · exact hc.trans h35
    · exact hb.trans h35
    · exact hJ.trans (hj.trans h35)
    · exact hb.trans h35
  · filter_upwards [s178_facts] with n F
    intro x ω hω hG hE
    have hcard := (s062_mem_cfg.1 hω).1
    have h0 : (ω 0).Nonempty := by
      rw [← card_pos, hcard 0]; exact F.k1
    have hj : s178j1 n ≤ (ω 3).card := by
      rw [hcard 3]; change s178j1 n ≤ s178J n; unfold s178J; omega
    refine s178σA_map hω h0 hj hG ?_
    rw [s062_card_U hω, s178DA_t]; exact hE

end Modal.S178B
