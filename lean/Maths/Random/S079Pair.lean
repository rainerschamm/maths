import Maths.Random.S079Lam

/-!
# S79, part 4: the generic second moment without an independent first set

The generic machinery of S062 (`S062Data`) assumes that the first set of a configuration is
independent (`S062Data.Valid`); the configurations of Theorem 79 have none. Here only the
properties used for the far pairs are kept (`S079Valid`): `rq` injective, the forbidden arrows
inside the configuration, and `G_ω` implying the forbidden arrows absent and the outside
requirements.

* `s079_far_pair`: the far-pair bound of S062 (`s062_far_pair`, the book's Lemma 48/63, step 1),
  verbatim, under `S079Valid`.
* `s079_pr_close_le`: `Pr(G_ω ∧ no arrow of K) ≤ q^{|A ∪ K|} e₀^{#(U ∪ S')ᶜ}` for any set `K` of
  arrows inside `S'` (the device for the near and swapped pairs; S062 has it for `K = S' × S'`).
* `s079_ratio_le`: for any notion of *far* pairs with `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, and a bound
  `∑_{ω' not far} Pr(G_ω ∧ G_ω') ≤ Pr(G_ω) Cl` for the others,
  `E[W²]/E[W]² ≤ ι⁻² e₀^{-2t} (1 - t²/n)⁻¹ (D₁ Q₁ + D₂ θ'^{-(x₀+1)} Q₂) + Cl / E_low`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The properties of a configuration used for the far pairs. -/
structure S079Valid (D : S062Data n m R) : Prop where
  rq_inj : Function.Injective D.rq
  A_sub : ∀ ω, D.A ω ⊆ s062U ω ×ˢ s062U ω
  good_A : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = false
  good_E : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ v ∉ s062U ω, s062E D.rq ω v x

section main

variable (D : S062Data n m R)

theorem s079_far_pair (hD : S079Valid D) (hp : 0 < p) (hp1 : p < 1) {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) (hω' : ω' ∈ s062Cfg n D.s) {α : ℕ} (hα : (D.A ω).card = α)
    (hα' : (D.A ω').card = α) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (he0 : 0 < s062e0 (1 - p) D.s D.rq)
    (hΛ : (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      (1 - p) ^ (2 * α) * s062e0 (1 - p) D.s D.rq ^ (2 * (n - 2 * ∑ a, D.s a)) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  set a := (s062U ω ∩ s062U ω').card with ha
  have h1 := s062_pr_pair_le hp.le hp1.le hω hω' hD.rq_inj (hD.A_sub ω) (hD.A_sub ω')
    (hD.good_A ω hω) (hD.good_E ω hω) (hD.good_A ω' hω') (hD.good_E ω' hω')
  rw [← hq] at h1
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := by
    have h2 := card_union_le (s062U ω) (s062U ω')
    rw [s062_card_U hω, s062_card_U hω'] at h2
    rw [hVc, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  -- the union of the forbidden arrows
  have hAA : q ^ (D.A ω ∪ D.A ω').card ≤ q ^ (2 * α) * θ ^ a := by
    have e := card_union_add_card_inter (D.A ω) (D.A ω')
    rw [hα, hα'] at e
    calc q ^ (D.A ω ∪ D.A ω').card ≤ q ^ (2 * α) * q⁻¹ ^ (D.A ω ∩ D.A ω').card :=
          Modal.S045.qpow_le hq0 hq1 (by omega)
      _ ≤ q ^ (2 * α) * θ ^ a := mul_le_mul_of_nonneg_left hΛ (by positivity)
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin R × Fin R,
      q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) →
        q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ ε ^ 2 * q⁻¹ ^ x₀) := by
    intro v hv rs
    have c1 := s062_card_H hω D.rq v rs.1
    have c2 := s062_card_H hω' D.rq v rs.2
    constructor
    · calc q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card ≤ q ^ D.s (D.rq rs.1).1 := by
            rw [← c1]; exact pow_le_pow_of_le_one hq0.le hq1 (card_le_card subset_union_left)
        _ ≤ ε := hε _
    · intro hsm
      have e := card_union_add_card_inter (s062H D.rq ω v rs.1) (s062H D.rq ω' v rs.2)
      have hi := (s062_card_HH D.rq ω ω' (hVout v hv) rs.1 rs.2).trans (hsm _ _)
      calc q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card
          ≤ q ^ (D.s (D.rq rs.1).1 + D.s (D.rq rs.2).1) * q⁻¹ ^ x₀ :=
            Modal.S045.qpow_le hq0 hq1 (by omega)
        _ ≤ ε ^ 2 * q⁻¹ ^ x₀ := by
            rw [pow_add, sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hε _) (hε _) (by positivity) hε0)
              (by positivity)
  have hf0 : ∀ v (rs : Fin R × Fin R),
      0 ≤ q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card := fun _ _ => by positivity
  have hD1 := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg R n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard
      (fun v rs => q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    refine h1.trans ?_
    calc q ^ (D.A ω ∪ D.A ω').card * ∏ v ∈ Vc, (e0 ^ 2 +
          ∑ rs : Fin R × Fin R, q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0) :=
          mul_le_mul hAA hP (Finset.prod_nonneg fun v _ => by
            have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin R × Fin R))) =>
              hf0 v rs
            positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          nlinarith
  · have hP := s062_prod_out he0 he1 hε0 hVcard
      (fun v rs => q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) hf0
      (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    refine h1.trans ?_
    calc q ^ (D.A ω ∪ D.A ω').card * ∏ v ∈ Vc, (e0 ^ 2 +
          ∑ rs : Fin R × Fin R, q ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl R n ε e0) :=
          mul_le_mul hAA hP (Finset.prod_nonneg fun v _ => by
            have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin R × Fin R))) =>
              hf0 v rs
            positivity) (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl R n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          have : s062Dl R n ε e0 * θ ^ a ≤ s062Dl R n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          nlinarith
      _ ≤ _ := by
          have : 0 ≤ s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ a := by positivity
          have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
          nlinarith

/-- **The second-moment ratio at a fixed `n`.** -/
theorem s079_ratio_le (hD : S079Valid D) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (far : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop) [DecidableRel far]
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, far ω ω' →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hclose : ∀ ω ∈ s062Cfg n D.s, ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => ¬ far ω ω'),
      pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤ pr p (D.Good ω) * Cl)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      Cl / s062Elow p D α ι := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  set t := ∑ a, D.s a with ht
  have htR : ((t : ℕ) : ℝ) = ∑ a, (D.s a : ℝ) := by rw [ht]; push_cast; rfl
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) ht2
    exact_mod_cast this
  have htn' : t < n := by
    have : ((t : ℕ) : ℝ) < n := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h]; push_cast; exact_mod_cast hn1
      · have : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast h
          nlinarith
        linarith
    exact_mod_cast this
  set π := q ^ α * ι * e0 ^ (n - t) with hπdef
  have hπ0 : 0 < π := by positivity
  set N := ((s062Cfg n D.s).card : ℝ) with hN
  set Cp := ∏ a, (n.choose (D.s a) : ℝ) with hCp
  have hCp0 : 0 < Cp := Finset.prod_pos fun a _ => by
    have : D.s a ≤ n := (Finset.single_le_sum (f := D.s) (fun _ _ => Nat.zero_le _)
      (mem_univ a)).trans htn'.le
    exact_mod_cast Nat.choose_pos this
  have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one (by exact_mod_cast hn1)]; exact ht2
  have hNge := s062_card_cfg_ge D.s hn1
  rw [← hCp, ← htR] at hNge
  have hN0 : 0 < N := lt_of_lt_of_le (mul_pos hCp0 hfrac) hNge
  have hEW : N * π ≤ ex p (s062W D) := by
    rw [s062_ex_W]
    calc N * π = ∑ ω ∈ s062Cfg n D.s, π := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω => hπ ω hω
  have hEW0 : 0 < ex p (s062W D) := lt_of_lt_of_le (mul_pos hN0 hπ0) hEW
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set FarB := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (D1 * s062P n D.s θ + D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) with hFarB
  set cfg := s062Cfg n D.s with hcfg
  set f : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → ℝ :=
    fun ω ω' => pr p (fun x => D.Good ω x ∧ D.Good ω' x) with hf
  -- the far pairs of one `ω`
  have hfar : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'), f ω ω' ≤ FarB := by
    intro ω hω
    calc ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'), f ω ω'
        ≤ ∑ ω' ∈ cfg.filter (fun ω' => far ω ω'),
            q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
              (D1 * θ ^ (s062U ω ∩ s062U ω').card +
                D2 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum fun ω' hω' => ?_
          obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
          exact s079_far_pair D hD hp hp1 hω hω'c (hα ω hω) (hα ω' hω'c) x₀ hε0 hε hθ hθ' he0
            (hΛ ω hω ω' hω'c hi)
      _ ≤ ∑ ω' ∈ cfg, q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
              (D1 * θ ^ (s062U ω ∩ s062U ω').card +
                D2 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => ?_
          positivity
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (D1 * ∑ ω' ∈ cfg, θ ^ (s062U ω ∩ s062U ω').card +
              D2 / θ' ^ (x₀ + 1) * ∑ ω' ∈ cfg, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ FarB := by
          have h1 := s062_sum_theta D.s hω hθ
          have h2 := s062_sum_theta D.s hω hθθ
          rw [hFarB]
          gcongr
  -- the second moment
  have hmain : ex p (fun x => s062W D x ^ 2) ≤ N * FarB + ex p (s062W D) * Cl := by
    rw [s062_ex_W_sq, s062_ex_W, Finset.sum_mul]
    have hN' : N * FarB = ∑ _ω ∈ cfg, FarB := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hN', ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [← Finset.sum_filter_add_sum_filter_not cfg (fun ω' => far ω ω')]
    exact add_le_add (hfar ω hω) (hclose ω hω)
  -- the far part of the ratio
  have hP1 := s062_P_le D.s hθ htn'
  have hP2 := s062_P_le D.s hθθ htn'
  rw [← hCp, ← ht, ← htR] at hP1 hP2
  set Q1 := (((n : ℝ) + (t : ℝ) * θ) / ((n - t : ℕ) : ℝ)) ^ t
  set Q2 := (((n : ℝ) + (t : ℝ) * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
  have hnt0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by
    have : 0 < n - t := by omega
    exact_mod_cast this
  have hQ1 : 0 ≤ Q1 := by positivity
  have hQ2 : 0 ≤ Q2 := by positivity
  have he2t : e0 ^ (2 * (n - 2 * t)) = e0 ^ (2 * (n - t)) * e0⁻¹ ^ (2 * t) := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ he0.ne'), ← pow_add]
    congr 1; omega
  have hFar : N * FarB / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * FarB := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * FarB / ex p (s062W D) ^ 2
        ≤ N * FarB / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity) (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hFarB, hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hcl : ex p (s062W D) * Cl / ex p (s062W D) ^ 2 ≤ Cl / s062Elow p D α ι := by
    rw [show ex p (s062W D) * Cl / ex p (s062W D) ^ 2 = Cl / ex p (s062W D) by field_simp]
    refine div_le_div_of_nonneg_left hCl (by unfold s062Elow; positivity) ?_
    unfold s062Elow; exact hEW
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * FarB + ex p (s062W D) * Cl) / ex p (s062W D) ^ 2 :=
        div_le_div_of_nonneg_right hmain (by positivity)
    _ = N * FarB / ex p (s062W D) ^ 2 + ex p (s062W D) * Cl / ex p (s062W D) ^ 2 := by
        rw [add_div]
    _ ≤ _ := add_le_add hFar hcl

end main

/-- **One configuration and a set of absent arrows inside `S'`.** -/
theorem s079_pr_close_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {s : Fin m → ℕ}
    {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    {rq : Fin R → Fin m × Bool} (hrq : Function.Injective rq)
    {A : Finset (Fin n × Fin n)} (hAU : A ⊆ s062U ω ×ˢ s062U ω)
    {G : (Fin n × Fin n → Bool) → Prop}
    (hGA : ∀ x, G x → ∀ i ∈ A, x i = false) (hGE : ∀ x, G x → ∀ v ∉ s062U ω, s062E rq ω v x)
    (S' : Finset (Fin n)) (K : Finset (Fin n × Fin n)) (hK : K ⊆ S' ×ˢ S') :
    pr p (fun x => G x ∧ ∀ i ∈ K, x i = false) ≤
      (1 - p) ^ (A ∪ K).card * s062e0 (1 - p) s rq ^ (univ \ (s062U ω ∪ S')).card := by
  classical
  set V := s062U ω ∪ S'
  set Vc := univ \ V
  have hVc : ∀ v ∈ Vc, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hmono : pr p (fun x => G x ∧ ∀ i ∈ K, x i = false) ≤
      pr p (fun x => (∀ i ∈ A ∪ K, x i = false) ∧ ∀ v ∈ Vc, s062E rq ω v x) := by
    refine pr_mono hp hp1 fun x ⟨hg, hI⟩ => ⟨fun i hi => ?_, fun v hv => hGE x hg v ?_⟩
    · rcases mem_union.1 hi with hi | hi
      · exact hGA x hg i hi
      · exact hI i hi
    · exact fun h => hVc v hv (mem_union_left _ h)
  refine hmono.trans (le_of_eq ?_)
  have hdep1 : ∀ v ∈ Vc, DependsOn (s062E rq ω v) ↑(s062KK V v) :=
    fun v _ => s062_dep_E (V := V) rq ω v subset_union_left
  have hdep := DependsOn.forall_finset Vc (fun v x => s062E rq ω v x)
    (fun v => ↑(s062KK V v)) hdep1
  have hAV : A ∪ K ⊆ V ×ˢ V := by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · have := hAU hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hK hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_right _ this.1, mem_union_right _ this.2⟩
  rw [pr_and (dep_allFalse _) hdep, pr_allFalse, pr_forall_finset Vc
    (fun v x => s062E rq ω v x) (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  · rw [Finset.prod_congr rfl fun v hv => s062_pr_E hω hrq
      (fun h => hVc v hv (mem_union_left _ h)), Finset.prod_const]
  · exact Set.disjoint_iUnion₂_right.2 fun v hv =>
      Finset.disjoint_coe.2 (s062_KK_disj_A hAV (hVc v hv))

end Modal.Random
