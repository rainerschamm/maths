import Maths.Random.S212Cond4

/-!
# S212: `P(D_σ ∧ H_σ) ≥ (1/8 - ε) P(D_σ)` for one configuration

`good_ge` collects the failure bounds of `S212Fail2`, `S212Fail3`, `S212Cond`, `S212Cond4`:
`P(D ∧ H) ≥ P(D ∧ (p)) - P(D ∧ ¬(rest of H)) ≥ (1/8 - ε) P(D)` with `ε = epsTot` explicit.
-/

namespace Modal.S212

open Finset Modal.Random Real

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

local notation "β" => Modal.S207.beta

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

/-- `H_σ` from its parts. -/
lemma Hev_of {x : St n} (hp : Pev x0 r x) (hs : Sev S x0 x) (h0 : H0cond S x0 r x)
    (h12 : H12cond S x0 r x) (h3 : H3cond S x0 r x) : Hev S x0 r x :=
  ⟨hp, hs, h0, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2, h3⟩

open Classical in
lemma SZok_QSz {L Lm : ℕ} {x : St n} (h : SZok S x0 r L Lm x) : QSz S x0 r L x := by
  intro a b
  have := (h (false, a, b)).1
  rw [card_smallSet_q] at this
  convert this using 2

/-- The parameters of the failure bounds. -/
structure Par where
  κ : ℕ
  L : ℕ
  Lm : ℕ
  Mb : ℕ
  T : Bool → Bool → ℕ
  Λ : ℝ
  s1 : ℝ
  s2 : ℝ
  μ0 : ℝ

/-- The total failure probability (relative to `P(D)`). -/
noncomputable def epsTot (n k N : ℕ) (P : Par) : ℝ :=
  2 * (3 / 4) ^ k / β k + k * (1 / 2) / P.s1 ^ 2 +
    8 * (N * ((1 / 2) ^ (k + 3) / β k) / P.s2 ^ 2) +
    N * (2 * (1 / 2) ^ P.κ / β k) / P.Mb +
    16 * (k + 1) * (4 / P.μ0) +
    N * ((1 / 2) ^ k * (2 * (1 / 2) ^ P.κ) / β k) / (1 / 2) +
    4 * k * (1 / 2) ^ P.L + eps12 n N P.L P.Lm P.Mb P.Λ

/-- The hypotheses on the parameters. -/
structure ParOk (n k N : ℕ) (P : Par) : Prop where
  hs1 : 0 < P.s1
  hκ : (P.κ : ℝ) + P.s1 ≤ k / 2
  hs2 : 0 < P.s2
  hL : (P.L : ℝ) + P.s2 ≤ N * ((1 / 2) ^ (k + 3) * (1 - (1 / 2) ^ k) / β k)
  hLm : N * ((1 / 2) ^ (k + 3) / β k) + P.s2 ≤ P.Lm
  hMb : 0 < P.Mb
  hμ0 : 0 < P.μ0
  hμ : ∀ A : ℕ, P.κ ≤ A → P.κ ≤ k - A → A ≤ k → ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) →
    P.μ0 ≤ N * ((1 / 2) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k)
  hT : ∀ A : ℕ, P.κ ≤ A → P.κ ≤ k - A → A ≤ k → ∀ h1 h0 : Bool, (h1 = true ∨ h0 = true) →
    (P.T h1 h0 : ℝ) + 1 ≤ N * ((1 / 2) ^ 3 * hp A h1 * hp (k - A) h0 * (1 / 2) ^ 1 / β k) / 2
  hΛ : ∀ κ' : Kd, P.Λ ≤ pk P.L P.Lm κ' * P.T κ'.h1 κ'.h0

lemma half_pow_sum_le {κ a b : ℕ} (ha : κ ≤ a) (hb : κ ≤ b) :
    (1 / 2 : ℝ) ^ a + (1 / 2) ^ b ≤ 2 * (1 / 2) ^ κ := by
  have h1 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ha
  have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hb
  linarith

include hS0 hSr hxr in
/-- **`P(D ∧ H) ≥ (1/8 - ε) P(D)`.** -/
theorem good_ge (P : Par) (hP : ParOk n S.card (OutF S x0 r).card P) :
    (1 / 8 - epsTot n S.card (OutF S x0 r).card P) * pr (1 / 2) (Dev S x0 r) ≤
      pr (1 / 2) (fun x => Dev S x0 r x ∧ Hev S x0 r x) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set k := S.card
  set N := (OutF S x0 r).card
  set PD := pr (1 / 2) (Dev S x0 r)
  have hβ := beta_pos' k
  have hPD := pr_nonneg (p := (1 / 2 : ℝ)) hp hp1 (Dev S x0 r)
  -- the bad events
  set Bad : St n → Prop := fun x => ¬ Sev S x0 x ∨ ¬ S1ok S x0 P.κ x ∨
    ¬ SZok S x0 r P.L P.Lm x ∨ (S1ok S x0 P.κ x ∧ ¬ Bok S x0 r P.Mb x) ∨
    (S1ok S x0 P.κ x ∧ ¬ Cok S x0 r P.T x) ∨ (S1ok S x0 P.κ x ∧ ¬ H0cond S x0 r x) ∨
    (QSz S x0 r P.L x ∧ ¬ H3cond S x0 r x) ∨ (Gb S x0 r P.L P.Lm P.Mb P.T x ∧ ¬ H12cond S x0 r x)
  have hcov : ∀ x, Dev S x0 r x ∧ Pev x0 r x → (Dev S x0 r x ∧ Hev S x0 r x) ∨
      (Dev S x0 r x ∧ Bad x) := by
    intro x ⟨hD, hpev⟩
    by_cases hB : Bad x
    · exact Or.inr ⟨hD, hB⟩
    · left
      refine ⟨hD, ?_⟩
      simp only [Bad, not_or, not_and, not_not] at hB
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hB
      exact Hev_of hpev h1 (h6 h2) (h8 ⟨h3, h4 h2, h5 h2⟩) (h7 (SZok_QSz h3))
  -- each bad event
  have e1 := pr_D_notS hS0 hSr hxr
  have e2 := pr_D_S1bad hS0 hSr hxr P.κ hP.hs1 hP.hκ
  have hμQ : muQ S x0 r = N * ((1 / 2) ^ (k + 3) / β k) := rfl
  have hμU : muU S x0 r = N * ((1 / 2) ^ (k + 3) * (1 - (1 / 2) ^ k) / β k) := rfl
  have e3 := pr_D_SZbad hS0 hSr hxr hP.hs2 (by rw [hμU]; exact hP.hL) (by rw [hμQ]; exact hP.hLm)
  rw [hμQ] at e3
  have hsdA : ∀ A ⊆ S, (S \ A).card = k - A.card := fun A hA => card_sdiff_of_subset hA
  have e4 := sum_S1 hS0 hSr hxr P.κ (fun x => ¬ Bok S x0 r P.Mb x)
    (ε := N * (2 * (1 / 2) ^ P.κ / β k) / P.Mb) (by have := hP.hMb; positivity)
    (fun A hA h1 h2 => by
      refine (le_of_eq (pr_congr fun x => by tauto)).trans
        ((pr_D_Bbad hS0 hSr hxr hA hP.hMb).trans ?_)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg hp hp1 _)
      have hMb : (0 : ℝ) < P.Mb := by exact_mod_cast hP.hMb
      gcongr
      exact half_pow_sum_le h1 h2)
  have e5 := sum_S1 hS0 hSr hxr P.κ (fun x => ¬ Cok S x0 r P.T x)
    (ε := 16 * (k + 1) * (4 / P.μ0)) (by have := hP.hμ0; positivity)
    (fun A hA h1 h2 => by
      have hAk : A.card ≤ k := card_le_card hA
      refine (le_of_eq (pr_congr fun x => by tauto)).trans ((pr_D_Cbad hS0 hSr hxr hA P.T hP.hμ0
        (fun h1' h0' hh => by
          have := hP.hμ A.card h1 (by rw [← hsdA A hA]; exact h2) hAk h1' h0' hh
          unfold tCa; rw [hsdA A hA]; exact this)
        (fun h1' h0' hh => by
          have := hP.hT A.card h1 (by rw [← hsdA A hA]; exact h2) hAk h1' h0' hh
          unfold tCa; rw [hsdA A hA]; exact this)).trans (le_of_eq (mul_comm _ _))))
  have e6 := sum_S1 hS0 hSr hxr P.κ (fun x => ¬ H0cond S x0 r x)
    (ε := N * ((1 / 2) ^ k * (2 * (1 / 2) ^ P.κ) / β k) / (1 / 2)) (by positivity)
    (fun A hA h1 h2 => by
      refine (le_of_eq (pr_congr fun x => by tauto)).trans ((pr_D_h0bad hS0 hSr hxr hA).trans ?_)
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg hp hp1 _)
      gcongr
      exact half_pow_sum_le h1 h2)
  have e7 := pr_D_h3bad hS0 hSr hxr (x0 := x0) (r := r) P.L
  have e8 := pr_D_h12bad hS0 hSr hxr P.L P.Lm P.Mb P.T hP.hΛ
  -- the union bound
  have hBad : pr (1 / 2) (fun x => Dev S x0 r x ∧ Bad x) ≤ epsTot n k N P * PD := by
    have u : ∀ x, Dev S x0 r x ∧ Bad x →
        (Dev S x0 r x ∧ ¬ Sev S x0 x) ∨ (Dev S x0 r x ∧ ¬ S1ok S x0 P.κ x) ∨
        (Dev S x0 r x ∧ ¬ SZok S x0 r P.L P.Lm x) ∨
        (Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ Bok S x0 r P.Mb x) ∨
        (Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ Cok S x0 r P.T x) ∨
        (Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ H0cond S x0 r x) ∨
        (Dev S x0 r x ∧ QSz S x0 r P.L x ∧ ¬ H3cond S x0 r x) ∨
        (Dev S x0 r x ∧ Gb S x0 r P.L P.Lm P.Mb P.T x ∧ ¬ H12cond S x0 r x) := by
      intro x ⟨hD, hB⟩
      rcases hB with h | h | h | h | h | h | h | h
      · exact Or.inl ⟨hD, h⟩
      · exact Or.inr (Or.inl ⟨hD, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hD, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hD, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hD, h⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, h⟩))))))
    refine (pr_mono hp hp1 u).trans ?_
    have o := fun A B => pr_or_le (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n) hp hp1 A B
    refine (o _ _).trans ?_
    refine (add_le_add le_rfl (o _ _)).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (o _ _))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (o _ _)))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (o _ _))))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (o _ _)))))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (add_le_add le_rfl (o _ _))))))).trans ?_
    have eq : epsTot n k N P * PD =
        2 * (3 / 4) ^ k / β k * PD + PD * (k * (1 / 2) / P.s1 ^ 2) +
        PD * (8 * (N * ((1 / 2) ^ (k + 3) / β k) / P.s2 ^ 2)) +
        N * (2 * (1 / 2) ^ P.κ / β k) / P.Mb * PD +
        16 * (k + 1) * (4 / P.μ0) * PD +
        N * ((1 / 2) ^ k * (2 * (1 / 2) ^ P.κ) / β k) / (1 / 2) * PD +
        PD * (4 * k * (1 / 2) ^ P.L) + PD * eps12 n N P.L P.Lm P.Mb P.Λ := by
      unfold epsTot; ring
    rw [eq]
    have e4' : pr (1 / 2) (fun x => Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ Bok S x0 r P.Mb x) ≤
        N * (2 * (1 / 2) ^ P.κ / β k) / P.Mb * PD := e4
    have e5' : pr (1 / 2) (fun x => Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ Cok S x0 r P.T x) ≤
        16 * (k + 1) * (4 / P.μ0) * PD := e5
    have e6' : pr (1 / 2) (fun x => Dev S x0 r x ∧ S1ok S x0 P.κ x ∧ ¬ H0cond S x0 r x) ≤
        N * ((1 / 2) ^ k * (2 * (1 / 2) ^ P.κ) / β k) / (1 / 2) * PD := e6
    have e1' : pr (1 / 2) (fun x => Dev S x0 r x ∧ ¬ Sev S x0 x) ≤ 2 * (3 / 4) ^ k / β k * PD := e1
    linarith [e1', e2, e3, e4', e5', e6', e7, e8]
  have hP8 := pr_D_P hS0 hSr hxr
  have hsplit := pr_mono hp hp1 hcov
  have hor := pr_or_le hp hp1 (fun x => Dev S x0 r x ∧ Hev S x0 r x)
    (fun x => Dev S x0 r x ∧ Bad x)
  have hP8' : PD / 8 ≤ pr (1 / 2) (fun x => Dev S x0 r x ∧ Pev x0 r x) := hP8
  have : (1 / 8 - epsTot n k N P) * PD = PD / 8 - epsTot n k N P * PD := by ring
  rw [this]
  linarith

end Modal.S212
