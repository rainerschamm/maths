import Maths.Statements.S159
import Maths.Random.S093Second

/-!
# S161, part B3: the upper side at a fixed size (Claims 3(ii) and 4 of Theorem 161)

Theorem 159 in Lean bounds `Pr(𝒢_n ↠ ℱ)` by `Pr(D) + Pr(C) + n^{-η}`, where `D` is the event
that some configuration `(v, R, Q, T)` of the box `[K, B]³` has its event `H_ω`, and then `Pr(D)`
by the first moment over the box. Here the configurations of one window `{q+1} × {q} × I` inside
the box are split off:

* `s161b_bound`: for large `n` and every window inside the box,
  `Pr(𝒢_n ↠ ℱ) - P(some configuration of the window holds) + E[W] ≤ R_n(T)` and
  `E[W] ≤ R_n(T)`, where `R_n(T) = s161bRhs M n T η` is the right side of `s159_bound` (`T` any
  bound for the near term) and `W` counts the configurations of the window. This is the book's
  Claim 4 (upper half: a partition of kind (D) is a configuration of the box) with Claim 3(ii)
  in the form `E[W_box - W_window] = (first moment of the box) - E[W_window]`.
* `s161b_rhs_le`: `R_n(T₀ + e) ≤ T₀ + ε` for a suitable `e > 0` and all large `n` (the
  analytic part of `s159_limsup_of_near_P`).

The proofs are those of `s159_bound` and `s159_limsup_of_near_P` (`Maths/Random/S159Main.lean`)
with a new last step.
-/

namespace Modal.Random

open Real Finset Filter Topology

/-- The right side of `s159_bound`: `e^Δ (T + (B+1)² τ e^{-K/200}) + (B+1)⁴ e² τ⁴ ((3/4)^K +
τ²/n) + n^{-η}`, with the parameters `K = K₁(M)`, `B = B_M`, `τ = τ_M` of Theorem 88. -/
noncomputable def s161bRhs (M n : ℕ) (T η : ℝ) : ℝ :=
  exp (3 * s088B (1 / 2) M n M * s088τ (1 / 2) M n M / n) *
      (T + ((s088B (1 / 2) M n M : ℝ) + 1) ^ 2 * s088τ (1 / 2) M n M *
        exp (-((s088K1 (1 / 2) M n M : ℝ) / 200))) +
    ((s088B (1 / 2) M n M : ℝ) + 1) ^ 4 *
      (exp 2 * s088τ (1 / 2) M n M ^ 4 *
        ((3 / 4 : ℝ) ^ s088K1 (1 / 2) M n M + s088τ (1 / 2) M n M ^ 2 / n)) +
    (n : ℝ) ^ (-η)

lemma s161b_pi_nonneg (n r q t : ℕ) : 0 ≤ s159pi n r q t := by
  unfold s159pi
  have h : ∀ k : ℕ, (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := fun k => by
    have := pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith
  have := h r; have := h q; have := h t
  positivity

section main

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

set_option maxHeartbeats 1000000 in
/-- **The bound of Theorem 159 with a window split off.** -/
theorem s161b_bound (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, S159Large (Fintype.card X) n ∧
      ∀ T : ℝ, 0 ≤ T →
      (∀ q ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
          (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)), s159Near n (q + 1) q →
        ((n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)) * s159p (n * (1 / 2 : ℝ) ^ (q + 1)) q *
          s159p (n * (1 / 2 : ℝ) ^ (q + 1)) (q + 1) *
          s159Psi n (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
            (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)) q ≤ T) →
      ∀ (qw : ℕ) (Iw : Finset ℕ),
        qw ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
          (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)) →
        qw + 1 ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
          (s088B (1 / 2) (Fintype.card X) n (Fintype.card X)) →
        (∀ t ∈ Iw, t ∈ Icc (s088K1 (1 / 2) (Fintype.card X) n (Fintype.card X))
          (s088B (1 / 2) (Fintype.card X) n (Fintype.card X))) →
        s071pi (1 / 2) RF n -
            pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ s093Cs n qw Iw, s093H (s159β RF cy cr cq ct) ω x) +
            ex (1 / 2 : ℝ) (s093W (n := n) (s159β RF cy cr cq ct) qw Iw) ≤
          s161bRhs (Fintype.card X) n T η ∧
        ex (1 / 2 : ℝ) (s093W (n := n) (s159β RF cy cr cq ct) qw Iw) ≤
          s161bRhs (Fintype.card X) n T η := by
  unfold s161bRhs
  classical
  set M := Fintype.card X with hMdef
  have hM : 1 ≤ M := Fintype.card_pos_iff.2 ⟨cx⟩
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set S0 : Finset X := {cy, cr, cq, ct} with hS0
  set β := s159β RF cy cr cq ct with hβ
  set G : (n : ℕ) → Config n → Prop := fun n E => ¬ S159Large M n ∨
    s159D β (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) E ∨
    s159Cev β (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) E with hG
  have hGimp : ∀ n j : ℕ, j ≤ M → ∀ E : Config n,
      ∀ P ∈ s088Configs n (s088B (1 / 2) M n j) S0,
      (∀ t ∈ s088Forced RF S0, s088K1 (1 / 2) M n j ≤ (P t).card) →
      s088Ev RF S0 P (s088B (1 / 2) M n (j + 1)) E → s090N4 RF S0 P E → G n E := by
    intro n j hj E P hP hgood hEv hN4
    by_cases hL : S159Large M n
    swap
    · exact Or.inl hL
    right
    have hK := s159_K1_anti hp0 hp1 hM hj hL.L4 hL.cτ hL.ε2 hL.τ1
    have hBm : s088B (1 / 2) M n j ≤ s088B (1 / 2) M n M :=
      s088B_mono hp0 hp1 hM (by linarith [hL.L4]) hj
    have hbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hP).1
    have hsz : ∀ c ∈ S0, 1 ≤ (P c).card ∧ (P c).card ≤ s088B (1 / 2) M n M := by
      intro c hc
      have := hbox c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, ↓reduceIte,
        Finset.mem_Icc] at this
      exact ⟨this.1, this.2.trans hBm⟩
    have hmem : ∀ c, (c = cy ∨ c = cr ∨ c = cq ∨ c = ct) → c ∈ S0 := fun c hc => by
      simp only [hS0, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hlow : ∀ c ∈ s088Forced RF S0, s088K1 (1 / 2) M n M ≤ (P c).card :=
      fun c hc => hK.trans (hgood c hc)
    have hr : (P cr).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow cr hforced.1, (hsz cr (hmem cr (by tauto))).2⟩
    have hq : (P cq).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow cq hforced.2.1, (hsz cq (hmem cq (by tauto))).2⟩
    have ht : (P ct).card ∈ Icc (s088K1 (1 / 2) M n M) (s088B (1 / 2) M n M) :=
      Finset.mem_Icc.2 ⟨hlow ct hforced.2.2, (hsz ct (hmem ct (by tauto))).2⟩
    have hω := s159_cfg H hP hEv hN4
    obtain ⟨hy1, hyB⟩ := hsz cy (hmem cy (by tauto))
    rcases Nat.lt_or_ge (P cy).card 2 with h1 | h2
    · have h1' : (P cy).card = 1 := by omega
      left
      refine ⟨_, hr, _, hq, _, ht, s159ω P cy cr cq ct, ?_, s159_good_H H hP hEv hN4 h1'⟩
      rw [← h1']; exact hω
    · right
      exact ⟨_, Finset.mem_Icc.2 ⟨h2, hyB⟩, _, hr, _, hq, _, ht, s159ω P cy cr cq ct, hω,
        s159_good_C H hP hEv hN4⟩
  obtain ⟨η, hη, hev⟩ := s159_reduce hp0 hp1 (S0 := S0) hcrit G hGimp
  refine ⟨η, hη, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, S159Large M n := by
    filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM)] with n hn
    exact ⟨hn.1, hn.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1⟩
  -- the remaining facts for large `n`
  set ω := s088ω (1 / 2 : ℝ) with hωd
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set cτ := s088cτ (1 / 2) M with hcτd
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1) with hcbd
  have hτsq := s159_pe_ev (cτ ^ 2) (2 * (M + 3)) hω one_pos
  have hBτ := s159_pe_ev (4 * cb * cτ) ((M + 2) + (M + 3)) hω one_pos
  filter_upwards [hev, hlarge, eventually_ge_atTop 1, hLt.eventually (eventually_ge_atTop 20),
    hτsq, hBτ] with n h1 hL hn hL20 hτsq hBτ
  refine ⟨hL, fun T hT0 hT => ?_⟩
  obtain ⟨hKL, hBb, hτ1, hτc, hτK⟩ := s159_params hM hn hL
  set L := s087L (1 - 1 / 2) n with hLd
  set K := s088K1 (1 / 2) M n M with hKd
  set B := s088B (1 / 2) M n M with hBd
  set τ := s088τ (1 / 2) M n M with hτd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnexp : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn
  have hnL : ∀ x : ℝ, x * Real.exp (-(ω * L)) ≤ 1 → x ≤ n := fun x hx => by
    rw [hnexp]
    have : Real.exp (-(ω * L)) * Real.exp (ω * L) = 1 := by rw [← Real.exp_add]; simp
    have h0 := Real.exp_pos (ω * L)
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  have hK10 : 10 ≤ K := by
    have : (10 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hcτ0 : 0 ≤ cτ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hL0 (M + 3))
    linarith
  have hτn : τ ^ 2 ≤ n := by
    refine hnL _ (le_trans ?_ hτsq)
    have : τ ^ 2 ≤ cτ ^ 2 * L ^ (2 * (M + 3)) := by
      have := pow_le_pow_left₀ (by linarith) hτc 2
      calc τ ^ 2 ≤ (cτ * L ^ (M + 3)) ^ 2 := this
        _ = cτ ^ 2 * L ^ (2 * (M + 3)) := by ring
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hBn : 4 * (B : ℝ) * τ ≤ n := by
    refine hnL _ (le_trans ?_ hBτ)
    have hbm : s088bmax (1 / 2) M L = cb * L ^ (M + 2) := by rw [s088bmax]
    have hB0 : (0 : ℝ) ≤ B := by positivity
    have : 4 * (B : ℝ) * τ ≤ 4 * cb * cτ * L ^ ((M + 2) + (M + 3)) := by
      rw [pow_add]
      have h1 : (B : ℝ) ≤ cb * L ^ (M + 2) := hbm ▸ hBb
      have := mul_le_mul h1 hτc (by linarith) (le_trans hB0 h1)
      nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  -- the probability
  have hGle : prob (1 / 2 : ℝ) (fun E : Config n => G n E) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => s159D β K B E) +
        prob (1 / 2 : ℝ) (fun E : Config n => s159Cev β K B E) := by
    refine le_trans (prob_mono hp0.le hp1.le fun E h => ?_) (prob_or_le hp0.le hp1.le _ _)
    rcases h with h | h
    · exact absurd hL h
    · exact h
  have hΔ : ∀ r ∈ Icc K B, ∀ q ∈ Icc K B, ∀ t ∈ Icc K B,
      (q : ℝ) * (1 / 2 : ℝ) ^ r + (r + t) * (1 / 2 : ℝ) ^ q ≤ 3 * B * τ / n := by
    intro r hr q hq t ht
    simp only [Finset.mem_Icc] at hr hq ht
    have hu : ∀ x, K ≤ x → (1 / 2 : ℝ) ^ x ≤ τ / n := fun x hx => by
      rw [le_div_iff₀ hn0]
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hx
      nlinarith
    have hqB : (q : ℝ) ≤ B := by exact_mod_cast hq.2
    have hrtB : (r : ℝ) + t ≤ 2 * B := by
      have : r + t ≤ 2 * B := by omega
      exact_mod_cast this
    have h1 := mul_le_mul hqB (hu r hr.1) (by positivity) (by positivity)
    have h2 := mul_le_mul hrtB (hu q hq.1) (by positivity) (by positivity)
    have e : (B : ℝ) * (τ / n) + 2 * B * (τ / n) = 3 * B * τ / n := by ring
    linarith
  have hDs := s159_Dsum_gen hn hK10 hτK hΔ hT0 hT
  have hβ : (β 2 = false ∧ β 3 = false) ∨ (β 1 = false ∧ β 3 = false) := by
    have h3 : β 3 = false := by simp [hβ, s159β, hH1.1]
    rcases hH1.2 with h | h
    · right; exact ⟨by simp [hβ, s159β, h], h3⟩
    · left; exact ⟨by simp [hβ, s159β, h], h3⟩
  have hC := (s159_prob_C β K B n).trans
    (s159_Csum β hβ hn (by omega) hτ1 hτK hτn hBn)
  intro qw Iw hqb hq1b hIb
  -- the window inside the box
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ × ℕ → ℝ, f = fun x =>
    ((s062Cfg n (s159sz 1 x.1 x.2.1 x.2.2)).card : ℝ) * s159pi n x.1 x.2.1 x.2.2 := ⟨_, rfl⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    rw [hf]; exact mul_nonneg (Nat.cast_nonneg _) (s161b_pi_nonneg _ _ _ _)
  obtain ⟨Tri, hTri⟩ : ∃ Tri : Finset (ℕ × ℕ × ℕ), Tri = Icc K B ×ˢ Icc K B ×ˢ Icc K B :=
    ⟨_, rfl⟩
  obtain ⟨Win, hWin⟩ : ∃ Win : Finset (ℕ × ℕ × ℕ), Win = Iw.image (fun t => (qw + 1, qw, t)) :=
    ⟨_, rfl⟩
  have hWT : Win ⊆ Tri := by
    intro x hx
    rw [hWin] at hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [hTri]
    exact Finset.mem_product.2 ⟨hq1b, Finset.mem_product.2 ⟨hqb, hIb t ht⟩⟩
  have hsumTri : ∑ x ∈ Tri, f x = ∑ r ∈ Icc K B, ∑ q ∈ Icc K B, ∑ t ∈ Icc K B,
      ((s062Cfg n (s159sz 1 r q t)).card : ℝ) * s159pi n r q t := by
    rw [hTri, hf, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product]
  have hsumWin : ∑ x ∈ Win, f x = ex (1 / 2 : ℝ) (s093W (n := n) β qw Iw) := by
    rw [hWin, hf, Finset.sum_image (fun a _ b _ h => by simpa using h), s093_ex_W_eq]
    rfl
  have hEle : ex (1 / 2 : ℝ) (s093W (n := n) β qw Iw) ≤ ∑ x ∈ Tri, f x := by
    rw [← hsumWin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hWT fun x _ _ => hf0 x
  have hDsplit : prob (1 / 2 : ℝ) (fun E : Config n => s159D β K B E) ≤
      pr (1 / 2 : ℝ) (fun x => ∃ ω ∈ s093Cs n qw Iw, s093H β ω x) + ∑ x ∈ Tri \ Win, f x := by
    have hsub : ∀ E : Config n, s159D β K B E →
        (∃ ω ∈ s093Cs n qw Iw, s093H β ω (fun e => E e.1 e.2)) ∨
          ∃ x ∈ Tri \ Win, ∃ ω ∈ s062Cfg n (s159sz 1 x.1 x.2.1 x.2.2),
            s093H β ω (fun e => E e.1 e.2) := by
      rintro E ⟨r, hr, q', hq', t, ht, ω, hω, hH⟩
      by_cases hw : (r, q', t) ∈ Win
      · left
        rw [hWin] at hw
        obtain ⟨t', ht', he⟩ := Finset.mem_image.1 hw
        simp only [Prod.mk.injEq] at he
        obtain ⟨e1, e2, e3⟩ := he
        subst e1 e2 e3
        exact ⟨ω, s093_mem_Cs.2 ⟨t', ht', hω⟩, hH⟩
      · right
        refine ⟨(r, q', t), Finset.mem_sdiff.2 ⟨?_, hw⟩, ω, hω, hH⟩
        rw [hTri]
        exact Finset.mem_product.2 ⟨hr, Finset.mem_product.2 ⟨hq', ht⟩⟩
    refine (prob_mono hp0.le hp1.le hsub).trans ((prob_or_le hp0.le hp1.le _ _).trans ?_)
    refine add_le_add
      (le_of_eq (s159_prob_eq (fun x => ∃ ω ∈ s093Cs n qw Iw, s093H β ω x))) ?_
    refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (prob_exists_le hp0.le hp1.le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun ω hω => by rw [s159_prob_eq, s159_pr_H_eq β hω],
      Finset.sum_const, nsmul_eq_mul, hf]
  have hsd : ∑ x ∈ Tri \ Win, f x = ∑ x ∈ Tri, f x - ∑ x ∈ Win, f x := by
    rw [← Finset.sum_sdiff hWT]; ring
  have hC0 : 0 ≤ ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n)) := by
    have : 0 ≤ τ := by linarith
    positivity
  have hn_eta : 0 ≤ (n : ℝ) ^ (-η) := Real.rpow_nonneg hn0.le _
  have h1' : prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2 : ℝ) (fun E : Config n => G n E) + (n : ℝ) ^ (-η) := h1
  unfold s071pi
  constructor
  · linarith
  · linarith

end main

set_option maxHeartbeats 1000000 in
/-- **The right side of the bound is at most `T₀ + ε`** when the near term is at most
`T₀ + e`, for a suitable `e > 0` and all large `n`. -/
theorem s161b_rhs_le (M : ℕ) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) {T0 : ℝ} (hT0 : 0 ≤ T0)
    (hT1 : T0 ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, S159Large M n → s161bRhs M n (T0 + e) η ≤ T0 + ε := by
  unfold s161bRhs
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  set e := min (ε / 8) 1 with he
  have he0 : 0 < e := lt_min (by positivity) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have he6 : 8 * e ≤ ε := by have := min_le_left (ε / 8) 1; linarith
  set ω := s088ω (1 / 2 : ℝ) with hωd
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set cτ := s088cτ (1 / 2) M with hcτd
  set cb := 4 * (s088c1 (1 / 2) M + 1) ^ (M + 1) with hcbd
  have hcb0 : 0 ≤ cb := by
    rw [hcbd]; have : 0 ≤ s088c1 (1 / 2) M := s088c1_nonneg hp0 hp1; positivity
  set c43 := Real.log (4 / 3) / 2 with hc43
  have hc43p : 0 < c43 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    rw [hc43]; positivity
  set δ := Real.log (1 + e) with hδ
  have hδ0 : 0 < δ := Real.log_pos (by linarith)
  have hLt := s087_L_tendsto (q := 1 - 1 / 2) (by norm_num) (by norm_num)
  refine ⟨e, he0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hLt.eventually (eventually_ge_atTop 20),
    s159_pe_ev (3 * cb * cτ) ((M + 2) + (M + 3)) hω hδ0,
    s159_pe_ev ((cb + 1) ^ 2 * cτ) (2 * (M + 2) + (M + 3)) (by norm_num : (0 : ℝ) < 1 / 400) he0,
    s159_pe_ev ((cb + 1) ^ 4 * exp 2 * cτ ^ 4) (4 * (M + 2) + 4 * (M + 3)) hc43p
      (by positivity : (0 : ℝ) < e / 2),
    s159_pe_ev ((cb + 1) ^ 4 * exp 2 * cτ ^ 6) (4 * (M + 2) + 6 * (M + 3)) hω
      (by positivity : (0 : ℝ) < e / 2),
    s159_pe_ev 1 0 (mul_pos hη hω) he0] with n hn hL20 hΔ hX2 hX3a hX3b hX4 hL
  obtain ⟨hKL, hBb, hτ1, hτc, hτK⟩ := s159_params hM hn hL
  set L := s087L (1 - 1 / 2) n with hLd
  set K := s088K1 (1 / 2) M n M with hKd
  set B := s088B (1 / 2) M n M with hBd
  set τ := s088τ (1 / 2) M n M with hτd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnexp : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hcτ0 : 0 ≤ cτ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hL0 (M + 3))
    linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hbm : s088bmax (1 / 2) M L = cb * L ^ (M + 2) := by rw [s088bmax]
  have hBc : (B : ℝ) ≤ cb * L ^ (M + 2) := hbm ▸ hBb
  have hB1 : (B : ℝ) + 1 ≤ (cb + 1) * L ^ (M + 2) := by
    have : (1 : ℝ) ≤ L ^ (M + 2) := one_le_pow₀ hL1
    nlinarith
  have hinvn : 1 / (n : ℝ) = Real.exp (-(ω * L)) := by
    rw [hnexp, one_div, ← Real.exp_neg]
  -- (i) the factor `e^Δ`
  have hΔ' : Real.exp (3 * B * τ / n) ≤ 1 + e := by
    have h1 : 3 * (B : ℝ) * τ / n ≤ δ := by
      refine le_trans ?_ hΔ
      rw [div_eq_mul_one_div, hinvn, pow_add]
      have := mul_le_mul hBc hτc hτ0 (by positivity)
      have h3 : 3 * (B : ℝ) * τ ≤ 3 * cb * cτ * (L ^ (M + 2) * L ^ (M + 3)) := by nlinarith
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    calc Real.exp (3 * B * τ / n) ≤ Real.exp δ := Real.exp_le_exp.2 h1
      _ = 1 + e := Real.exp_log (by linarith)
  -- (ii)
  have hK2 : (L / 2 : ℝ) ≤ K := hKL
  have hX2' : ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200)) ≤ e := by
    refine le_trans ?_ hX2
    have e1 : Real.exp (-((K : ℝ) / 200)) ≤ Real.exp (-(1 / 400 * L)) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : ((B : ℝ) + 1) ^ 2 ≤ ((cb + 1) * L ^ (M + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB1 2
    calc ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200))
        ≤ ((cb + 1) * L ^ (M + 2)) ^ 2 * (cτ * L ^ (M + 3)) * Real.exp (-(1 / 400 * L)) := by
          gcongr
      _ = _ := by ring
  -- (iii)
  have h34 : (3 / 4 : ℝ) ^ K ≤ Real.exp (-(c43 * L)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 4), ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have hl : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    rw [hl, hc43]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    nlinarith
  have hτn : τ ^ 2 / n ≤ cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)) := by
    rw [div_eq_mul_one_div, hinvn]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have := pow_le_pow_left₀ hτ0 hτc 2
    calc τ ^ 2 ≤ (cτ * L ^ (M + 3)) ^ 2 := this
      _ = _ := by ring
  have hX3' : ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n)) ≤ e := by
    have e2 : ((B : ℝ) + 1) ^ 4 ≤ ((cb + 1) * L ^ (M + 2)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hB1 4
    have e3 : τ ^ 4 ≤ (cτ * L ^ (M + 3)) ^ 4 := pow_le_pow_left₀ hτ0 hτc 4
    have hsum : (3 / 4 : ℝ) ^ K + τ ^ 2 / n ≤
        Real.exp (-(c43 * L)) + cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)) :=
      add_le_add h34 hτn
    calc ((B : ℝ) + 1) ^ 4 * (exp 2 * τ ^ 4 * ((3 / 4 : ℝ) ^ K + τ ^ 2 / n))
        ≤ ((cb + 1) * L ^ (M + 2)) ^ 4 * (exp 2 * (cτ * L ^ (M + 3)) ^ 4 *
            (Real.exp (-(c43 * L)) + cτ ^ 2 * L ^ (2 * (M + 3)) * Real.exp (-(ω * L)))) := by
          gcongr
      _ = (cb + 1) ^ 4 * exp 2 * cτ ^ 4 * L ^ (4 * (M + 2) + 4 * (M + 3)) *
            Real.exp (-(c43 * L)) +
          (cb + 1) ^ 4 * exp 2 * cτ ^ 6 * L ^ (4 * (M + 2) + 6 * (M + 3)) *
            Real.exp (-(ω * L)) := by ring
      _ ≤ e / 2 + e / 2 := add_le_add hX3a hX3b
      _ = e := by ring
  -- (iv)
  have hX4' : (n : ℝ) ^ (-η) ≤ e := by
    refine le_trans (le_of_eq ?_) hX4
    rw [hnexp, ← Real.exp_mul]; simp only [pow_zero, one_mul, mul_one]; ring_nf
  -- the total
  have hX20 : 0 ≤ ((B : ℝ) + 1) ^ 2 * τ * Real.exp (-((K : ℝ) / 200)) := by positivity
  calc _ ≤ (1 + e) * (T0 + e + e) + e + e := by
        gcongr
    _ ≤ T0 + ε := by nlinarith

end Modal.Random
