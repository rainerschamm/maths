import Maths.Random.S121Ev

/-!
# S121, part 10: Theorem 121, frame 25017853 is present at `p = 1/2`

The far pairs: `4|C_k ∩ R'| ≤ 3M` for `k = 0, 1, 2` (`C = R, Q, S`); by Lemma 120
(`s120_lemma120`) and `|U ∩ U'| ≤ |U| ≤ 4M`, `|A ∩ A'| ≤ (31/32) M |U ∩ U'|`, which is the bound
`θ = 2^{(31/32)(L+1)}` of `s079_present_half`. The other pairs are close with some rotation `k`
(`s121_close_k`): their sum is at most `Pr(G_ω)` for `ω' = ω` plus `Pr(G_ω) · O(L³ 2^{-L/8})`, so
`Cl = 6`. The first moment tends to infinity (`s121_Elow_ev`), `Pr(¬Ev) → 0` (`s121_ev_tendsto`),
and a good configuration with `Ev` gives a partition (`s121_map`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- The far pairs. -/
def s121far (M : ℕ) {n : ℕ} (ω ω' : Fin 4 → Finset (Fin n)) : Prop :=
  4 * (ω 0 ∩ ω' 0).card ≤ 3 * M ∧ 4 * (ω 1 ∩ ω' 0).card ≤ 3 * M ∧
    4 * (ω 2 ∩ ω' 0).card ≤ 3 * M

instance (M n : ℕ) : DecidableRel (@s121far M n) := fun _ _ => by
  unfold s121far; infer_instance

/-- **The far pairs**: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`. -/
lemma s121_Lam : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s121Dn n).s,
    ∀ ω' ∈ s062Cfg n (s121Dn n).s, s121far (s121M n) ω ω' →
      (2 : ℝ) ^ ((s121Dn n).A ω ∩ (s121Dn n).A ω').card ≤
        s079θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s121_sizes] with n hs
  obtain ⟨hL, -, -, -, hrL, -, -, -, -, -, ht2, j1, j2, hrM, -, hsum⟩ := hs
  intro ω hω ω' hω' hfar
  set M := s121M n
  have hc := (s062_mem_cfg.1 hω).1
  have hc' := (s062_mem_cfg.1 hω').1
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have htM : s121t n ≤ M := by
    have : (s121t n : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM : ∀ i, (ω i).card ≤ M := fun i => by
    rw [hc i]; fin_cases i <;> simp [s121Dn, s121D, s121s] <;> omega
  have hM' : ∀ i, (ω' i).card ≤ M := fun i => by
    rw [hc' i]; fin_cases i <;> simp [s121Dn, s121D, s121s] <;> omega
  have h := s120_lemma120 hd hd' hM hM' hfar.1 hfar.2.1 hfar.2.2
  rw [s120_tot_eq hd hd'] at h
  change _ ∨ _ at h
  set Λ := (s120Forb s120P ω ∩ s120Forb s120P ω').card
  set σ := (s062U ω ∩ s062U ω').card
  have hσ : σ ≤ 4 * M := by
    refine (card_le_card inter_subset_left).trans ?_
    rw [s062_card_U hω]
    change ∑ a, s121s (s121r n) (s121t n) a ≤ _
    rw [s121_sum_s]; exact hsum
  have hΛ : (Λ : ℝ) ≤ 31 / 32 * (s059L n + 1) * σ := by
    have hM1 : (M : ℝ) ≤ s059L n + 1 := j2.le
    have hσ0 : (0 : ℝ) ≤ σ := by positivity
    have hσR : (σ : ℝ) ≤ 4 * M := by exact_mod_cast hσ
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have h31 : (Λ : ℝ) ≤ 31 / 32 * M * σ := by
      rcases h with h | h
      · have : (4 * Λ : ℝ) ≤ 3 * M * σ := by exact_mod_cast h
        nlinarith
      · have : (8 * Λ + M ^ 2 : ℝ) ≤ 8 * M * σ := by exact_mod_cast h
        nlinarith
    nlinarith
  unfold s079θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-- `β_a` and `β_u`. -/
noncomputable def s121βa (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * ((s121r n : ℝ) - 1) - 3 / 4 * s121M n)
noncomputable def s121βu (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((s121r n : ℝ) - 2 - 3 / 4 * s121M n)

/-- The cost of the close pairs is small: `24 M² (n β_a + 4M β_u) ≤ 1/4`. -/
lemma s121_W : ∀ᶠ n : ℕ in atTop,
    24 * (s121M n : ℝ) * ((s121M n : ℝ) * (n * s121βa n + (4 * s121M n) * s121βu n)) ≤ 1 / 4 := by
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) ≤ s059L n / 32 := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / 32) (by norm_num)
    filter_upwards [s059_tendsto_L.eventually h, s059_tendsto_L.eventually_ge_atTop 2]
      with n h hL
    have h0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_nonneg h0,
      abs_of_nonneg (by linarith : 0 ≤ s059L n)] at h
    linarith
  filter_upwards [s121_sizes, hlog, s062_ev_small 3 (b := 1 / 8) (by norm_num) 49920
    (c := 1) one_pos] with n hs hlog hsm
  obtain ⟨hL, hn, -, -, hrL, hr3, -, -, -, -, -, j1, j2, -, -, -⟩ := hs
  set L := s059L n
  set M := s121M n
  set r := s121r n
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hA : n * s121βa n ≤ 2 ^ (7 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    unfold s121βa
    rw [s059_half_rpow, hnL, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hU : s121βu n ≤ 2 ^ (5 : ℝ) * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    unfold s121βu
    rw [s059_half_rpow, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 * L)) := by positivity
  have h7 : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
  have h5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
  rw [h7] at hA
  rw [h5] at hU
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hM2 : (M : ℝ) ≤ 2 * L := by linarith
  have hin : (n : ℝ) * s121βa n + (4 * M) * s121βu n ≤ 130 * L * (2 : ℝ) ^ (-(1 / 8 * L)) := by
    have : (4 * M : ℝ) * s121βu n ≤ (4 * (2 * L)) * (32 * (2 : ℝ) ^ (-(1 / 8 * L))) :=
      mul_le_mul (by linarith) hU (by unfold s121βu; positivity) (by positivity)
    nlinarith
  have hin0 : (0 : ℝ) ≤ (n : ℝ) * s121βa n + (4 * M) * s121βu n := by
    unfold s121βa s121βu; positivity
  have : 49920 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 8 * L))) ≤ 1 := hsm
  calc 24 * (M : ℝ) * ((M : ℝ) * (n * s121βa n + (4 * M) * s121βu n))
      ≤ 24 * (2 * L) * ((2 * L) * (130 * L * (2 : ℝ) ^ (-(1 / 8 * L)))) := by gcongr
    _ = 12480 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 8 * L))) := by ring
    _ ≤ 1 / 4 := by linarith

/-- **The close pairs** of one configuration: at most `6 Pr(G_ω)`. -/
lemma s121_close : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s121Dn n).s,
    ∑ ω' ∈ (s062Cfg n (s121Dn n).s).filter (fun ω' => ¬ s121far (s121M n) ω ω'),
      pr (1 / 2) (fun x => (s121Dn n).Good ω x ∧ (s121Dn n).Good ω' x) ≤
        pr (1 / 2) ((s121Dn n).Good ω) * 6 := by
  filter_upwards [s121_sizes, s121_W, s121_pi, s121_eps,
    s121_ι_tendsto.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hs hW hπ hε hι
  obtain ⟨hL, hn, hnL, hr2, hrL, -, -, -, -, -, -, j1, j2, hrM, h3M, hsum⟩ := hs
  set M := s121M n
  set r := s121r n
  set t := s121t n
  intro ω hω
  have hω' : ω ∈ s062Cfg n (s121s r t) := hω
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hU : (s062U ω).card ≤ 4 * M := by
    rw [s062_card_U hω]; change ∑ a, s121s r t a ≤ _; rw [s121_sum_s]; exact hsum
  have hUR : ((s062U ω).card : ℝ) ≤ 4 * M := by exact_mod_cast hU
  have hWω : (M : ℝ) * (n * s121βa n + (s062U ω).card * s121βu n) ≤
      M * (n * s121βa n + (4 * M) * s121βu n) := by
    have : 0 ≤ s121βu n := by unfold s121βu; positivity
    gcongr
  have hW0 : 0 ≤ (M : ℝ) * (n * s121βa n + (s062U ω).card * s121βu n) := by
    unfold s121βa s121βu; positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hMW : (M : ℝ) * (n * s121βa n + (s062U ω).card * s121βu n) ≤ 1 / 2 := by nlinarith
  have hr1 : 1 ≤ r := by omega
  -- `e₀^{3r-1} ≥ 1/2`
  set e0 := s062e0 (1 - 1 / 2) (s121s r t) s121rq
  have he0 : 1 - 3 * (3 * s059L n / n) ≤ e0 := by
    have := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s121s r t) s121rq
      (ε := 3 * s059L n / n) (fun r' => hε r')
    push_cast at this; exact this
  have hx : 3 * (3 * s059L n / n) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hn0]; nlinarith
  have hc : ∑ i : Fin 3, s121s r t i.castSucc = r + r + (r - 1) := by
    simp [s121s, Fin.sum_univ_three]
  set c := ∑ i : Fin 3, s121s r t i.castSucc
  have hcL : (c : ℝ) ≤ 3 * s059L n := by
    rw [hc]; push_cast [Nat.cast_sub hr1]; linarith
  have he0c : 1 / 2 ≤ e0 ^ c := by
    have h1 := Modal.S045.one_sub_pow_ge hx c
    have h2 : (c : ℝ) * (3 * (3 * s059L n / n)) ≤ 1 / 2 := by
      have : (c : ℝ) * (3 * (3 * s059L n / n)) ≤ 3 * s059L n * (3 * (3 * s059L n / n)) :=
        mul_le_mul_of_nonneg_right hcL (by positivity)
      have e : 3 * s059L n * (3 * (3 * s059L n / n)) = 27 * s059L n ^ 2 / n := by ring
      have : 27 * s059L n ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; nlinarith
      linarith
    exact le_trans (by linarith) (h1.trans (pow_le_pow_left₀ (by linarith) he0 c))
  have he0pos : 0 < e0 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 0) (le_refl _) c
    by_contra h; push Not at h
    have h0 : e0 = 0 ∨ e0 < 0 := by rcases h.lt_or_eq with h | h <;> [right; left] <;> linarith
    have hnn := s062e0_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num) (s121s r t) s121rq
    have : e0 = 0 := by linarith
    rw [this, zero_pow (by rw [hc]; omega)] at he0c; norm_num at he0c
  -- the size of `n - u - c`
  have hu : ∑ a, s121s r t a = r + r + (r - 1) + t := s121_sum_s _ _
  have hnu : ∑ a, s121s r t a + c ≤ n := by
    have : ((∑ a, s121s r t a + c : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_add]
      have h1 : ((∑ a, s121s r t a : ℕ) : ℝ) ≤ 4 * M := by rw [hu]; exact_mod_cast hsum
      nlinarith
    exact_mod_cast this
  -- one rotation
  have hk : ∀ k : Fin 3, ∑ ω' ∈ (s062Cfg n (s121s r t)).filter
      (fun ω' => 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card),
      pr (1 / 2) (fun x => s121Good s120P ω x ∧ s121Good s120P ω' x) ≤
      2 * pr (1 / 2) (s121Good s120P ω) := by
    intro k
    refine (s121_close_k k hω' hr1 hrM h3M hMW).trans ?_
    have hπω := hπ ω hω
    change (1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n * e0 ^ (n - ∑ a, s121s r t a) ≤
      pr (1 / 2) (s121Good s120P ω) at hπω
    rw [s121_card_A hω']
    have hse : ∑ i, s121e i = 1 := by decide
    rw [hse, pow_one]
    have hsplit : e0 ^ (n - ∑ a, s121s r t a) = e0 ^ (n - (∑ a, s121s r t a + c)) * e0 ^ c := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at hπω
    set W := 24 * (M : ℝ) * ((M : ℝ) * (n * s121βa n + (s062U ω).card * s121βu n))
    have hW' : W ≤ 1 / 4 := by
      have : W ≤ 24 * (M : ℝ) * ((M : ℝ) * (n * s121βa n + (4 * M) * s121βu n)) := by
        simp only [W]; gcongr
      linarith
    have hP0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ s121α r t * e0 ^ (n - (∑ a, s121s r t a + c)) := by
      positivity
    change pr (1 / 2) (s121Good s120P ω) + (1 - 1 / 2 : ℝ) ^ s121α r t *
      e0 ^ (n - (∑ a, s121s r t a + c)) * W ≤ 2 * pr (1 / 2) (s121Good s120P ω)
    have hιe : 1 / 4 ≤ s121ι n * e0 ^ c := by nlinarith
    have : (1 - 1 / 2 : ℝ) ^ s121α r t * e0 ^ (n - (∑ a, s121s r t a + c)) * W ≤
        (1 - 1 / 2 : ℝ) ^ s121α r t * s121ι n * (e0 ^ (n - (∑ a, s121s r t a + c)) * e0 ^ c) := by
      have h1 : (1 - 1 / 2 : ℝ) ^ s121α r t * e0 ^ (n - (∑ a, s121s r t a + c)) * W ≤
          (1 - 1 / 2 : ℝ) ^ s121α r t * e0 ^ (n - (∑ a, s121s r t a + c)) * (s121ι n * e0 ^ c) :=
        mul_le_mul_of_nonneg_left (by linarith) hP0
      linarith
    linarith
  -- the three rotations
  set f : (Fin 4 → Finset (Fin n)) → ℝ :=
    fun ω' => pr (1 / 2) (fun x => s121Good s120P ω x ∧ s121Good s120P ω' x)
  have hf0 : ∀ ω', 0 ≤ f ω' := fun _ => pr_nonneg (by norm_num) (by norm_num) _
  have hσ0 : ∀ k : Fin 3, s121σ k 0 = k.castSucc := by decide
  have hpt : ∀ ω' ∈ (s062Cfg n (s121Dn n).s).filter (fun ω' => ¬ s121far M ω ω'),
      f ω' ≤ ∑ k : Fin 3, if 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card then f ω' else 0 := by
    intro ω' hω'
    have hnf := (mem_filter.1 hω').2
    simp only [s121far, not_and_or, not_le] at hnf
    have hsum0 : ∀ k : Fin 3, 0 ≤ (if 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card then f ω' else 0) :=
      fun k => by split_ifs <;> simp [hf0]
    rw [Fin.sum_univ_three]
    have h0 := hsum0 0; have h1 := hsum0 1; have h2 := hsum0 2
    rcases hnf with h | h | h
    · have : (if 3 * M < 4 * (ω (s121σ 0 0) ∩ ω' 0).card then f ω' else 0) = f ω' := by
        rw [hσ0]; exact ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
    · have : (if 3 * M < 4 * (ω (s121σ 1 0) ∩ ω' 0).card then f ω' else 0) = f ω' := by
        rw [hσ0]; exact ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
    · have : (if 3 * M < 4 * (ω (s121σ 2 0) ∩ ω' 0).card then f ω' else 0) = f ω' := by
        rw [hσ0]; exact ite_eq_left_iff.2 fun h' => absurd h h'
      linarith
  calc ∑ ω' ∈ (s062Cfg n (s121Dn n).s).filter (fun ω' => ¬ s121far M ω ω'), f ω'
      ≤ ∑ ω' ∈ (s062Cfg n (s121Dn n).s).filter (fun ω' => ¬ s121far M ω ω'),
          ∑ k : Fin 3, if 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card then f ω' else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ k : Fin 3, ∑ ω' ∈ ((s062Cfg n (s121Dn n).s).filter (fun ω' => ¬ s121far M ω ω')).filter
          (fun ω' => 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card), f ω' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ k : Fin 3, ∑ ω' ∈ (s062Cfg n (s121s r t)).filter
          (fun ω' => 3 * M < 4 * (ω (s121σ k 0) ∩ ω' 0).card), f ω' := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun ω' _ _ => hf0 ω'
        intro ω' h
        simp only [mem_filter] at h ⊢
        exact ⟨h.1.1, h.2⟩
    _ ≤ ∑ _k : Fin 3, 2 * pr (1 / 2) (s121Good s120P ω) := Finset.sum_le_sum fun k _ => hk k
    _ = pr (1 / 2) ((s121Dn n).Good ω) * 6 := by
        rw [Fin.sum_univ_three]; change _ = pr (1 / 2) (s121Good s120P ω) * 6; ring

/-- **`Cl / E_low → 0`** with `Cl = 6`. -/
lemma s121_ClE : Tendsto (fun n => (6 : ℝ) / s062Elow (1 / 2) (s121Dn n)
    (s121α (s121r n) (s121t n)) (s121ι n)) atTop (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 91 / 100) (by norm_num) 30 60).comp s059_tendsto_L
  have hlim : Tendsto (fun n : ℕ => 6 * Real.exp (-(91 / 100 * s059L n -
      30 * Real.log (s059L n) ^ 2 - 60))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul 6)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s121_Elow_ev] with n h
    exact div_nonneg (by norm_num) ((Real.exp_pos _).le.trans h)
  · filter_upwards [s121_Elow_ev, s059_tendsto_L.eventually_ge_atTop 1] with n h hL
    have hℓ := Real.log_nonneg hL
    have h1 : Real.exp (91 / 100 * s059L n - 30 * Real.log (s059L n) ^ 2 - 60) ≤
        Real.exp (91 / 100 * s059L n - 30 * (1 + Real.log (s059L n))) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc (6 : ℝ) / s062Elow (1 / 2) (s121Dn n) (s121α (s121r n) (s121t n)) (s121ι n)
        ≤ 6 / Real.exp (91 / 100 * s059L n - 30 * Real.log (s059L n) ^ 2 - 60) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (h1.trans h)
      _ = 6 * Real.exp (-(91 / 100 * s059L n - 30 * Real.log (s059L n) ^ 2 - 60)) := by
          rw [Real.exp_neg]; ring

/-- **Theorem 121**: frame 25017853 is present at `p = 1/2`. -/
theorem s121_present : Modal.Present (1 / 2) (s017codeFrame 5 25017853) := by
  refine s079_present_half (m := 4) (R := 3) (s017codeFrame 5 25017853) s121Dn
    (fun n x => s121Ev (s121t n) (4 * s121M n) x)
    (fun n => s121α (s121r n) (s121t n)) s121ι (fun _ => 6)
    (fun n => s121far (s121M n)) (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s121_valid s120P n _) ?_
    (s121_ι_tendsto.eventually (lt_mem_nhds one_pos)) s121_ι_tendsto s121_pi ?_ ?_ s121_Lam
    (Eventually.of_forall fun _ => by norm_num) s121_close ?_ s121_ClE ?_ s121_ev_tendsto
  · exact Eventually.of_forall fun n ω hω => s121_card_A hω
  · filter_upwards [s121_sizes] with n hs
    obtain ⟨hL, -, -, -, -, -, -, -, -, -, -, -, j2, -, -, hsum⟩ := hs
    change ((∑ a, s121s (s121r n) (s121t n) a : ℕ) : ℝ) ≤ 5 * s059L n
    rw [s121_sum_s]
    have : ((s121r n + s121r n + (s121r n - 1) + s121t n : ℕ) : ℝ) ≤ 4 * s121M n := by
      exact_mod_cast hsum
    linarith
  · filter_upwards [s121_eps, s121_sizes] with n hε hs r'
    obtain ⟨hL, hn, -⟩ := hs
    refine (hε r').trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  · filter_upwards [s121_Elow_ev] with n h
    exact (Real.exp_pos _).trans_le h
  · filter_upwards [s121_sizes] with n hs x ω hω hG hE
    obtain ⟨hL, hn, hnL, hr2, -, -, -, -, ht1, -, -, j1, j2, -, -, hsum⟩ := hs
    have hU : (s062U ω).card ≤ 4 * s121M n := by
      rw [s062_card_U hω]; change ∑ a, s121s (s121r n) (s121t n) a ≤ _
      rw [s121_sum_s]; exact hsum
    have hbn : 4 * s121M n ≤ n := by
      have hL3 : s059L n ≤ s059L n ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have : ((4 * s121M n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this
    exact s121_map hω hr2 ht1 hU hbn hG hE

end Modal.Random
