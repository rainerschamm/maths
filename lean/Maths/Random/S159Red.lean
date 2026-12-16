import Maths.Statements.S090

/-!
# S159, part 1: the reduction to the small clusters of one set

Theorem 159, section 1 ("Which partitions matter"), in the form used later. Let `S₀` be a set
such that every other set `S ⊊ V` is excluded, crudely bounded, or sharply bounded with leaves
(the hypothesis (H2)). By the decomposition of Theorem 88 (`s090_master`), every `ℱ`-partition
gives one of:

* the event `A` of two disjoint `B₀`-sets with no arrows between them (probability `≤ 1/n`);
* for some `j ≤ M` and some set `S ≠ S₀`, the event of Theorem 90 (probability `≤ n^{-η}`, by
  `s090_crude_ev`, `s090_sharp_ev` and `s090_uniform`);
* for some `j ≤ M`, a *bad* configuration of `S₀` (a forced cluster with fewer than `K₁(j)`
  points; probability `≤ 1/n` for each `j`, `s159_bad`);
* for some `j ≤ M`, a *good* configuration of `S₀` with (N1)–(N4).

`s159_reduce`: if every good configuration of `S₀` gives an event `G n`, then
`Pr(𝒢_n ↠ ℱ) ≤ Pr(G n) + n^{-η}` for all large `n`, for some `η > 0`. There is no factor
`M + 1` in front of `Pr(G n)`: the union over the `j` lies in the one event `G n`.
-/

namespace Modal.Random

open Finset Filter Topology

section red

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The bad configurations of one `j`**: probability at most `1/n`. -/
theorem s159_bad {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {n j : ℕ} (hj : j ≤ Fintype.card V) (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p (Fintype.card V) ≤ s087L (1 - p) n)
    (hε2 : ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤
      s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hMb' : Fintype.card V * s088bmax p (Fintype.card V) (s087L (1 - p) n) ≤ n / 2)
    (S : Finset V) :
    prob p (fun E : Config n => ∃ P ∈ (s088Configs n (s088B p (Fintype.card V) n j) S).filter
        (fun P => ¬ ∀ t ∈ s088Forced RF S, s088K1 p (Fintype.card V) n j ≤ (P t).card),
        s088Ev RF S P (s088B p (Fintype.card V) n (j + 1)) E) ≤ 1 / n := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hb3, hbmax, -, hτ1, -, -, -, hK1lt, -, hτeq, -⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  set b := s088B p M n j with hb
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  have hτ0 : 0 ≤ τ := by linarith
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hbbm : (M : ℝ) * b ≤ M * s088bmax p M L := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hT1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr (by positivity) hτ0 hτeq
  set cfg := s088Configs n b S with hcfg
  refine (prob_exists_le hp0.le hp1.le _ _).trans ?_
  refine le_trans ?_ hT1
  calc ∑ P ∈ cfg.filter _, prob p (s088Ev RF S P (s088B p M n (j + 1))) ≤ ∑ _P ∈ cfg,
        Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
        refine le_trans (Finset.sum_le_sum fun P hP => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le)
        obtain ⟨hPc, hPb⟩ := Finset.mem_filter.1 hP
        push Not at hPb
        obtain ⟨t, ht, hkt⟩ := hPb
        exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hPc ht hkt
    _ = cfg.card * Real.exp (-(p ^ (2 * M) * τ * (((n : ℝ) - M * b) / n))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (Real.exp_pos _).le

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The reduction.** If every set other than `S₀` (and `V`) is excluded, crudely bounded or
sharply bounded with leaves, and every good configuration of `S₀` (at any `j ≤ M`) with
(N1)–(N4) gives the event `G n`, then `Pr(𝒢_n ↠ ℱ) ≤ Pr(G n) + n^{-η}` for large `n`. -/
theorem s159_reduce {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S0 : Finset V}
    (hcrit : ∀ S : Finset V, S ≠ univ → S ≠ S0 →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF p S)
    (G : (n : ℕ) → Config n → Prop)
    (hG : ∀ n j : ℕ, j ≤ Fintype.card V → ∀ E : Config n,
      ∀ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S0,
      (∀ t ∈ s088Forced RF S0, s088K1 p (Fintype.card V) n j ≤ (P t).card) →
      s088Ev RF S0 P (s088B p (Fintype.card V) n (j + 1)) E → s090N4 RF S0 P E → G n E) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        prob p (fun E : Config n => G n E) + (n : ℝ) ^ (-η) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun E _ => ?_
      have : ¬ MapsOnto (rel E) RF := fun ⟨f, _, _⟩ => hE.elim (f ⟨0, hn⟩)
      simp [this]
    rw [this]
    have := prob_nonneg hp0.le hp1.le (fun E : Config n => G n E)
    positivity
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  set Ss1 := Ss.filter (fun S => S ≠ S0) with hSs1
  set Pf : Finset V → ℕ → ℕ → ℝ := fun S n j => prob p (fun E : Config n =>
    ∃ P ∈ s088Configs n (s088B p M n j) S, s088Ev RF S P (s088B p M n (j + 1)) E ∧
      s090N4 RF S P E) with hPf
  have hSev1 : ∀ S ∈ Ss1, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j ≤ M,
      Pf S n j ≤ (n : ℝ) ^ (-η) := by
    intro S hS
    obtain ⟨hS, hS0⟩ := Finset.mem_filter.1 hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    rcases hcrit S hSne hS0 with h | h | ⟨hnex, d, hd⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inl h) hE1⟩
    · exact ⟨1 / 2, by norm_num, s090_crude_ev hp0 hp1 hM (Or.inr h) hE1⟩
    · exact s090_sharp_ev hp0 hp1 hM hnex hd
  obtain ⟨η0, hη0, hev1⟩ := s090_uniform Ss1 M Pf hSev1
  set η := min η0 1 / 2 with hη
  have hηpos : 0 < η := by positivity
  have hLt := s087_L_tendsto (q := 1 - p) hq0 hq1
  -- `(c n^{-η₀} + c/n) ≤ n^{-η}` eventually
  set Cst : ℝ := 2 + ((M : ℝ) + 1) * 2 ^ M + ((M : ℝ) + 1) with hCst
  have hsmall : ∀ᶠ n : ℕ in atTop, Cst * (n : ℝ) ^ (-min η0 1) ≤ (n : ℝ) ^ (-η) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop hηpos).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop Cst), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : (n : ℝ) ^ (-min η0 1) = (n : ℝ) ^ (-η) * (n : ℝ) ^ (-η) := by
      rw [← Real.rpow_add hn0, hη]; ring_nf
    have h1 : (n : ℝ) ^ η * (n : ℝ) ^ (-η) = 1 := by
      rw [← Real.rpow_add hn0]; simp
    have h2 : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
    have hn' : Cst ≤ (n : ℝ) ^ η := hn
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hn' (mul_nonneg h2 h2)]
  refine ⟨η, hηpos, ?_⟩
  filter_upwards [hev1, hLt.eventually (s088_large_L hp0 hp1 hM), hsmall,
    eventually_ge_atTop 1] with n hn1 hLn hsm hn1'
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  have hnexp : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1'
  rw [← hnexp] at hMb'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  set L := s087L (1 - p) n with hL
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
  set Bad : ℕ → Config n → Prop := fun j E => ∃ P ∈ (s088Configs n (B j) S0).filter
      (fun P => ¬ ∀ t ∈ s088Forced RF S0, s088K1 p M n j ≤ (P t).card),
      s088Ev RF S0 P (B (j + 1)) E with hBad
  have hbad : ∀ j ∈ range (M + 1), prob p (Bad j) ≤ 1 / n := fun j hj =>
    s159_bad hp0 hp1 hM (by have := Finset.mem_range.1 hj; omega) hn1' hL4 hωL hcτL hε2 hτ1'
      hMb' S0
  have hcover : ∀ E : Config n, MapsOnto (rel E) RF →
      ((∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
        ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨
      ∃ j ∈ range (M + 1), ∃ S ∈ Ss1, ∃ P ∈ s088Configs n (B j) S,
        s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) ∨
      (∃ j ∈ range (M + 1), Bad j E) ∨ G n E := by
    intro E h
    rcases s090_master RF B hBmono hmaster E h with hA | ⟨j, hj, S, hS, P, hP, hEv, hN4⟩
    · exact Or.inl (Or.inl hA)
    by_cases hS0 : S = S0
    · subst hS0
      by_cases hg : ∀ t ∈ s088Forced RF S, s088K1 p M n j ≤ (P t).card
      · exact Or.inr (Or.inr (hG n j (by have := Finset.mem_range.1 hj; omega) E P hP hg hEv
          hN4))
      · exact Or.inr (Or.inl ⟨j, hj, P, Finset.mem_filter.2 ⟨hP, hg⟩, hEv⟩)
    · exact Or.inl (Or.inr ⟨j, hj, S, Finset.mem_filter.2 ⟨hS, hS0⟩, P, hP, hEv, hN4⟩)
  have hnη0 : ∀ j ≤ M, ∀ S ∈ Ss1, Pf S n j ≤ (n : ℝ) ^ (-min η0 1) := fun j hj S hS =>
    (hn1 S hS j hj).trans (Real.rpow_le_rpow_of_exponent_le hn1r (by
      have := min_le_left η0 1; linarith))
  have hn1η : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-min η0 1) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1r (by have := min_le_right η0 1; linarith)
  set e := (n : ℝ) ^ (-min η0 1) with he
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (((∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨
        ∃ j ∈ range (M + 1), ∃ S ∈ Ss1, ∃ P ∈ s088Configs n (B j) S,
          s088Ev RF S P (B (j + 1)) E ∧ s090N4 RF S P E) ∨
        (∃ j ∈ range (M + 1), Bad j E)) ∨ G n E) :=
        prob_mono hp0.le hp1.le fun E h => by
          rcases hcover E h with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    _ ≤ ((1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss1, Pf S n j) +
          ∑ j ∈ range (M + 1), prob p (Bad j)) + prob p (fun E : Config n => G n E) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add ?_ le_rfl)
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add ?_ ?_)
        · refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
          refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact prob_exists_le hp0.le hp1.le _ _
        · exact prob_exists_le hp0.le hp1.le _ _
    _ ≤ ((e + ∑ _j ∈ range (M + 1), ∑ _S ∈ Ss1, e) + ∑ _j ∈ range (M + 1), e) +
          prob p (fun E : Config n => G n E) := by
        gcongr with j hj S hS j hj
        · exact hnη0 j (by have := Finset.mem_range.1 hj; omega) S hS
        · exact (hbad j hj).trans hn1η
    _ ≤ Cst * e + prob p (fun E : Config n => G n E) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        have he0 : 0 ≤ e := by positivity
        have : (Ss1.card : ℝ) * e ≤ 2 ^ M * e := mul_le_mul_of_nonneg_right hcard1 he0
        rw [hCst]; push_cast; nlinarith
    _ ≤ _ := by linarith

end red

end Modal.Random
