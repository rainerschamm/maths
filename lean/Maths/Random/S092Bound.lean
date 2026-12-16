import Maths.Random.S092J

/-!
# S92: the bound `Pr(𝒢_n ↠ ℱ) ≤ (log n)^C e^{-K g(n)}`

`s092SharpEqW RF p S`: `S` is not excluded and there are choices `d` satisfying all conditions
of "sharply bounded with leaves" except (S) (`S090Data.ValidE`), with `∑_{R₀} δ = ∑_{paid} γ`
and a core point of weight `ρ_t = 1/2` (`S090Data.ρc`). `s092_bound`: if every `S ⊊ V` is
excluded, crudely bounded, sharply bounded with leaves, or `s092SharpEqW`, then for some
`c₅ > 0` and `C`, `Pr(𝒢_n ↠ ℱ) ≤ (log n)^C e^{-K g(n)}` for all large `n`,
`g = s092g (1 - p) c₅`, `K = s087K (1 - p) n`. The proof is that of Theorem 90 (`S090`) with
the sets of the last kind bounded by `s092_eq_ev`.
-/

set_option linter.unusedSectionVars false

namespace Modal.Random

open Finset Filter Topology

section bound

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

variable (RF) in
/-- **Sharply bounded with equality, weight form**: as "sharply bounded with leaves" with (S)
replaced by `∑_{t ∈ R₀} δ_t = ∑_{u paid} γ_u`, and a core point of weight `1/2` (a core point
whose cost is the line of a capped or a tied leaf and not the line `Θ < 1`, or one with
`Θ_t = 1/2`). -/
def s092SharpEqW (p : ℝ) (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ d : S090Data V, d.ValidE RF p S ∧
    ∑ t ∈ d.R0, d.δ t = ∑ u ∈ d.Pd, s090gain (1 - p) (d.dcnt u) (d.pins RF S u).card ∧
    ∃ t ∈ d.R0, d.ρc p t = 1 / 2

/-- One `c_max` and one `D` for finitely many sets. -/
lemma s092_uniform_eq {ι : Type*} [DecidableEq ι] (I : Finset ι) (J : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (P : ι → ℕ → ℕ → ℝ)
    (h : ∀ i ∈ I, ∃ cmax : ℝ, 0 < cmax ∧ ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ c5 : ℝ, 0 ≤ c5 →
      c5 ≤ cmax → ∀ j ≤ J, P i n j ≤ 1 / n + 2 * s087L q n ^ D *
        Real.exp (-(s087K q n * s092g q c5 n))) :
    ∃ cmax : ℝ, 0 < cmax ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ c5 : ℝ, 0 ≤ c5 →
      c5 ≤ cmax → ∀ j ≤ J, P i n j ≤ 1 / n + 2 * s087L q n ^ D *
        Real.exp (-(s087K q n * s092g q c5 n)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, le_rfl, Eventually.of_forall fun n i hi => absurd hi (by simp)⟩
  | insert a I ha ih =>
    obtain ⟨c1, hc1, D1, e1⟩ := h a (Finset.mem_insert_self a I)
    obtain ⟨c2, hc2, D2, hD2, e2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min c1 c2, lt_min hc1 hc2, max D1 D2, le_trans hD2 (le_max_right _ _), ?_⟩
    filter_upwards [e1, e2, s090_L_ge hq0 hq1 1] with n hn1 hn2 hL
    have hmono : ∀ D : ℝ, D ≤ max D1 D2 → ∀ c5 : ℝ,
        1 / (n : ℝ) + 2 * s087L q n ^ D * Real.exp (-(s087K q n * s092g q c5 n)) ≤
        1 / n + 2 * s087L q n ^ max D1 D2 * Real.exp (-(s087K q n * s092g q c5 n)) := by
      intro D hD c5
      have := Real.rpow_le_rpow_of_exponent_le hL hD
      have h0 := (Real.exp_pos (-(s087K q n * s092g q c5 n))).le
      nlinarith
    intro i hi c5 hc50 hc5 j hj
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hn1 c5 hc50 (hc5.trans (min_le_left _ _)) j hj).trans
        (hmono D1 (le_max_left _ _) c5)
    · exact (hn2 i hi c5 hc50 (hc5.trans (min_le_right _ _)) j hj).trans
        (hmono D2 (le_max_right _ _) c5)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The bound of Theorem 92** (weight form of the hypothesis). -/
theorem s092_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨
      s090SharpLeaves RF p S ∨ s092SharpEqW RF p S) :
    ∃ c5 : ℝ, 0 < c5 ∧ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        Real.log n ^ C * Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · refine ⟨1, one_pos, 0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun E _ => ?_
      have : ¬ MapsOnto (rel E) RF := fun ⟨f, _, _⟩ => hE.elim (f ⟨0, hn⟩)
      simp [this]
    rw [this]; positivity
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  set good : Finset V → Prop := fun S =>
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S with hgood
  set Ss1 := Ss.filter good with hSs1
  set Ss2 := Ss.filter (fun S => ¬ good S) with hSs2
  set Pf : Finset V → ℕ → ℕ → ℝ := fun S n j => prob p (fun E : Config n =>
    ∃ P ∈ s088Configs n (s088B p M n j) S, s088Ev RF S P (s088B p M n (j + 1)) E ∧
      s090N4 RF S P E) with hPf
  have hSev1 : ∀ S ∈ Ss1, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      Pf S n j ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨hS, hg⟩ := Finset.mem_filter.1 hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hg with h | h | ⟨hnex, d, hd⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inl h) hE1⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inr h) hE1⟩
    · exact s090_sharp_ev hp0 hp1 hM hnex hd
  have hSev2 : ∀ S ∈ Ss2, ∃ cmax : ℝ, 0 < cmax ∧ ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ c5 : ℝ,
      0 ≤ c5 → c5 ≤ cmax → ∀ j ≤ M, Pf S n j ≤ 1 / n + 2 * s087L (1 - p) n ^ D *
        Real.exp (-(s087K (1 - p) n * s092g (1 - p) c5 n)) := by
    intro S hS
    obtain ⟨hS, hg⟩ := Finset.mem_filter.1 hS
    obtain ⟨-, hSne, -⟩ := Finset.mem_filter.1 hS
    have hW : s092SharpEqW RF p S := by
      rcases hcrit S hSne with h | h | h | h
      · exact absurd (Or.inl h) hg
      · exact absurd (Or.inr (Or.inl h)) hg
      · exact absurd (Or.inr (Or.inr h)) hg
      · exact h
    obtain ⟨hnex, d, hd, heq, t0, ht0, hρ⟩ := hW
    exact s092_eq_ev hp0 hp1 hM hnex hd heq ht0 hρ
  obtain ⟨η0, hη0, hev1⟩ := s090_uniform Ss1 M Pf hSev1
  obtain ⟨cmax, hcmax, D, hD0, hev2⟩ := s092_uniform_eq Ss2 M hq0 hq1 Pf hSev2
  set η := min η0 1 with hη
  have hηpos : 0 < η := lt_min hη0 one_pos
  set c5 := min cmax (η * ω) with hc5
  have hc5pos : 0 < c5 := lt_min hcmax (by positivity)
  set Dn : ℕ := ⌈D⌉₊ with hDn
  set Cst : ℝ := 4 + 4 * ((M : ℝ) + 1) * 2 ^ M with hCst
  refine ⟨c5, hc5pos, Dn + 1, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev1, hev2, hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) hq0 hq1 (c0 := 1) one_pos.le 0,
    hlogn.eventually (eventually_ge_atTop (Cst / ω ^ Dn)),
    eventually_ge_atTop 1] with n hn1 hn2 hLn hKn hlogbig hn1'
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  obtain ⟨hL1, hK1, -, hKL, -, -, -, -⟩ := hKn
  have hnexp : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1'
  rw [← hnexp] at hMb'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  set L := s087L (1 - p) n with hL
  set K := s087K (1 - p) n with hK
  set g := s092g (1 - p) c5 n with hg
  set eG := Real.exp (-(K * g)) with heG
  have hg0 : 0 ≤ g := s092g_nonneg hq0 hc5pos.le hn1' hK1
  have hgc : g ≤ η * ω := (s092g_le_c5 _ _ _).trans (min_le_right _ _)
  have heG0 : 0 ≤ eG := (Real.exp_pos _).le
  -- `n^{-η} ≤ e^{-Kg}` and `1/n ≤ e^{-Kg}`
  have hnη : (n : ℝ) ^ (-η) ≤ eG := by
    rw [hnexp, ← Real.exp_mul, heG, Real.exp_le_exp]
    have h1 : K * g ≤ L * (η * ω) := mul_le_mul hKL hgc hg0 (by linarith)
    nlinarith
  have hn1η : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-η) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1r (by have := min_le_right η0 1; linarith)
  have hnη0 : (n : ℝ) ^ (-η0) ≤ (n : ℝ) ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_le hn1r (by have := min_le_left η0 1; linarith)
  have hLD : 1 ≤ L ^ D := Real.one_le_rpow hL1 hD0
  -- the master bound
  set B := s088B p M n with hB
  have hBmono : Monotone B := s088B_mono hp0 hp1 hM (by linarith)
  obtain ⟨hBM3, hBMmax, -⟩ := s088_param_facts hp0 hp1 hM (le_refl M) hL4 hcτL hε2 hτ1'
  have hmaster : M * B M < n := by
    have h1 : (M : ℝ) * B M ≤ M * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hBMmax (by positivity)
    have h2 : ((M * B M : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast h2
  have hA : prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ 1 / n := by
    refine (s088_prob_A hp0.le hp1.le (B 0)).trans ?_
    rw [s088_q_eq hp1]
    exact s088_A_tiny hω hnexp (by linarith) (by simpa [hB, s088B] using Nat.le_ceil (3 * L))
  have hcard1 : (Ss1.card : ℝ) ≤ 2 ^ M := by
    have : Ss1.card ≤ 2 ^ M := by
      calc Ss1.card ≤ Ss.card := Finset.card_filter_le _ _
        _ ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  have hcard2 : (Ss2.card : ℝ) ≤ 2 ^ M := by
    have : Ss2.card ≤ 2 ^ M := by
      calc Ss2.card ≤ Ss.card := Finset.card_filter_le _ _
        _ ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  -- each `j`
  have hjb : ∀ j ∈ range (M + 1), ∑ S ∈ Ss, Pf S n j ≤ 2 ^ M * (4 * L ^ D * eG) := by
    intro j hj
    have hjM : j ≤ M := by have := Finset.mem_range.1 hj; omega
    rw [← Finset.sum_filter_add_sum_filter_not Ss good]
    have h1 : ∑ S ∈ Ss1, Pf S n j ≤ Ss1.card * eG := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun S hS => ((hn1 S hS j hjM).trans hnη0).trans hnη
    have h2 : ∑ S ∈ Ss2, Pf S n j ≤ Ss2.card * (3 * L ^ D * eG) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun S hS => (hn2 S hS c5 hc5pos.le (min_le_left _ _) j hjM).trans ?_
      have : 1 / (n : ℝ) ≤ L ^ D * eG := by nlinarith
      linarith
    have h1' : (Ss1.card : ℝ) * eG ≤ 2 ^ M * (L ^ D * eG) := by
      have : eG ≤ L ^ D * eG := by nlinarith
      exact mul_le_mul hcard1 this heG0 (by positivity)
    have h2' : (Ss2.card : ℝ) * (3 * L ^ D * eG) ≤ 2 ^ M * (3 * L ^ D * eG) :=
      mul_le_mul_of_nonneg_right hcard2 (by positivity)
    show ∑ S ∈ Ss1, Pf S n j + ∑ S ∈ Ss2, Pf S n j ≤ 2 ^ M * (4 * L ^ D * eG)
    nlinarith
  have hsum : prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      Cst * L ^ D * eG := by
    calc prob p (fun E : Config n => MapsOnto (rel E) RF)
        ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
            ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss,
              ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) :=
          prob_mono hp0.le hp1.le fun E h => s090_master RF B hBmono hmaster E h
      _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss, Pf S n j := by
          refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
          refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact prob_exists_le hp0.le hp1.le _ _
      _ ≤ 1 / n + ∑ _j ∈ range (M + 1), 2 ^ M * (4 * L ^ D * eG) := by
          gcongr with j hj
          exact hjb j hj
      _ = 1 / n + (M + 1) * (2 ^ M * (4 * L ^ D * eG)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ Cst * L ^ D * eG := by
          have : 1 / (n : ℝ) ≤ 4 * L ^ D * eG := by nlinarith
          rw [hCst]; nlinarith
  -- `L^D ≤ L^{⌈D⌉} = (log n / ω)^{⌈D⌉}`
  have hLDn : L ^ D ≤ L ^ Dn := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil D)
  have hLeq : L = Real.log n / ω := by rw [hL, s087L]; rfl
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1r
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hfin : Cst * L ^ Dn ≤ Real.log n ^ (Dn + 1) := by
    rw [hLeq, div_pow, pow_succ]
    have hωD : 0 < ω ^ Dn := by positivity
    have : Cst ≤ Real.log n * ω ^ Dn := by rwa [div_le_iff₀ hωD] at hlogbig
    rw [mul_div_assoc', div_le_iff₀ hωD]
    have h0 : 0 ≤ Real.log n ^ Dn := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  calc _ ≤ Cst * L ^ D * eG := hsum
    _ ≤ Cst * L ^ Dn * eG := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin heG0

end bound

end Modal.Random
