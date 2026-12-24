import Maths.Random.S153Defs

/-!
# S153, part 2: the far pairs (Lemma 152) and the pairs of its second alternative

Theorem 153 (monograph Theorem A.31), at `p = 1/2`. For two configurations `ω, ω'`
(`h = |U ∩ U'|`, `i = |S ∩ S'|`, `Λ = |F ω ∩ F ω'|` the number of arrows forbidden for both):

* `s153_inter_A`: `|A ω ∩ A ω'| ≤ Λ + h` (the prescribed loops add at most one arrow per common
  point);
* `s153_alt`: if `4i ≤ 3a` and `2^{|A ∩ A'|} > θ^h` with `θ ≥ 2^{a/4 + 1}`, then
  `2^{|A ∩ A'|} ≤ (2^{a+1})^h 2^{-a²/16}`: by Lemma 152 (`s152_lemma152_sharp` with `M = a`,
  using `|S|, |C₁|, |C₂| ≤ a`) the first alternative `4Λ ≤ ah` would give `2^{|A ∩ A'|} ≤ θ^h`,
  so the second, `16Λ + a² ≤ 16ah`, holds;
* `s153_pair_le`: every pair, `Pr(Good ω ∧ Good ω') ≤ 2^{-2α} 2^{|A ∩ A'|} e₀^{2(n-2t)} Δ` with
  `Δ = (1 + 49 · 2^{-k}/e₀²)^n` (the prescribed arrows of both and the outside points only, as
  in the book's (2));
* **`s153_alt_sum`**: the pairs of the second alternative contribute at most
  `Pr(Good ω) R` with `R = 2^{-α} e₀^{n-3t} ι⁻¹ Δ 2^{-a²/16} P(2^{a+1})` (`s153R`, `P` the
  engine's `s062P`). The book bounds these pairs among its far pairs; here they are moved into
  the close term of the engine (whose far bound is `θ^h` only), where `R / E_low → 0`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ} {k a m : ℕ}

/-- **The prescribed arrows common to two configurations.** -/
theorem s153_inter_A {ω ω' : Fin 5 → Finset (Fin n)} :
    (s153A ω ∩ s153A ω').card ≤ (s153F ω ∩ s153F ω').card + (s062U ω ∩ s062U ω').card := by
  have hsub : s153A ω ∩ s153A ω' ⊆ (s153F ω ∩ s153F ω') ∪ s153Dg (s062U ω ∩ s062U ω') := by
    rintro ⟨p, q⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    by_cases hpq : p = q
    · subst hpq
      refine mem_union_right _ (s153_mem_Dg.2 ⟨mem_inter.2 ⟨?_, ?_⟩, rfl⟩)
      · exact (mem_product.1 (s153_A_sub ω h1)).1
      · exact (mem_product.1 (s153_A_sub ω' h2)).1
    · refine mem_union_left _ (mem_inter.2 ⟨?_, ?_⟩)
      · rcases s153_mem_A.1 h1 with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact s153_mem_F.2 h
        · exact absurd h hpq
        · exact absurd h hpq
      · rcases s153_mem_A.1 h2 with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact s153_mem_F.2 h
        · exact absurd h hpq
        · exact absurd h hpq
  have hDg : (s153Dg (s062U ω ∩ s062U ω')).card = (s062U ω ∩ s062U ω').card :=
    card_image_of_injective _ fun u v h => (Prod.mk.inj h).1
  calc (s153A ω ∩ s153A ω').card ≤ ((s153F ω ∩ s153F ω') ∪ s153Dg (s062U ω ∩ s062U ω')).card :=
        card_le_card hsub
    _ ≤ _ := by rw [← hDg]; exact card_union_le _ _

lemma s153_disj (hω : ω ∈ s062Cfg n (s153S k a m)) : s120Disj ω :=
  (s062_mem_cfg.1 hω).2

/-- **The second alternative of Lemma 152.** -/
theorem s153_alt (hka : k ≤ a) {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) (hω' : ω' ∈ s062Cfg n (s153S k a m))
    (hi : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * a) {θ : ℝ} (hθ : (2 : ℝ) ^ ((a : ℝ) / 4 + 1) ≤ θ)
    (hno : ¬ (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤
      ((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card * (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16)) := by
  set h := (s062U ω ∩ s062U ω').card with hh
  set Λ := (s153F ω ∩ s153F ω').card with hΛ
  set A2 := (s153A ω ∩ s153A ω').card with hA2
  have hI := s153_inter_A (ω := ω) (ω' := ω')
  rw [← hh, ← hΛ, ← hA2] at hI
  have htot : s120Tot (s120Cell ω ω') = h := by
    rw [s120_tot_eq (s153_disj hω) (s153_disj hω')]; rfl
  have hM : ∀ i : Fin 5, i.val < 3 → (ω i).card ≤ a := by
    intro i hi3
    rw [s153_card hω]
    fin_cases i <;> simp [s153S] at hi3 ⊢ <;> omega
  have hL := s152_lemma152_sharp (s153_disj hω) (s153_disj hω') hM hi
  rw [htot] at hL
  change 4 * Λ ≤ a * h ∨ 16 * Λ + a ^ 2 ≤ 16 * a * h at hL
  have hrp : ∀ y : ℝ, (2 : ℝ) ^ y = (2 : ℝ) ^ y := fun _ => rfl
  rcases hL with h1 | h2
  · exfalso
    apply hno
    have hr : (A2 : ℝ) ≤ ((a : ℝ) / 4 + 1) * h := by
      have h1' : (4 * Λ : ℝ) ≤ a * h := by exact_mod_cast h1
      have hI' : (A2 : ℝ) ≤ Λ + h := by exact_mod_cast hI
      linarith
    calc (2 : ℝ) ^ A2 = (2 : ℝ) ^ (A2 : ℝ) := (Real.rpow_natCast 2 A2).symm
      _ ≤ (2 : ℝ) ^ (((a : ℝ) / 4 + 1) * h) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      _ = ((2 : ℝ) ^ ((a : ℝ) / 4 + 1)) ^ h := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ θ ^ h := pow_le_pow_left₀ (by positivity) hθ h
  · have hr : (A2 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * h + (-((a : ℝ) ^ 2 / 16)) := by
      have h2' : (16 * Λ + a ^ 2 : ℝ) ≤ 16 * a * h := by exact_mod_cast h2
      have hI' : (A2 : ℝ) ≤ Λ + h := by exact_mod_cast hI
      push_cast
      linarith
    calc (2 : ℝ) ^ A2 = (2 : ℝ) ^ (A2 : ℝ) := (Real.rpow_natCast 2 A2).symm
      _ ≤ (2 : ℝ) ^ (((a + 1 : ℕ) : ℝ) * h + (-((a : ℝ) ^ 2 / 16))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      _ = _ := by
          rw [Real.rpow_add (by norm_num), ← Nat.cast_mul, Real.rpow_natCast, pow_mul]

/-- `Δ = (1 + 49 · 2^{-k}/e₀²)^n`. -/
noncomputable def s153Δ (n k a m : ℕ) : ℝ := s062Dl 7 n ((1 / 2 : ℝ) ^ k) (s153E0 k a m)

lemma s153_Δ_nonneg (n k a m : ℕ) : 0 ≤ s153Δ n k a m :=
  s062Dl_nonneg 7 n (by positivity)

/-- **One pair**: `Pr(Good ω ∧ Good ω') ≤ 2^{-2α} 2^{|A ∩ A'|} e₀^{2(n-2t)} Δ`. -/
theorem s153_pair_le (hk : 1 ≤ k) (hka : k ≤ a) (hkm : k ≤ m) {ω ω' : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) (hω' : ω' ∈ s062Cfg n (s153S k a m)) :
    pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
      (1 / 2 : ℝ) ^ (2 * s153α k a m) * (2 : ℝ) ^ (s153A ω ∩ s153A ω').card *
        (s153E0 k a m ^ (2 * (n - 2 * (k + 2 * a + 2 * m))) * s153Δ n k a m) := by
  have hD := s153_valid (n := n) hk (hk.trans hka) (hk.trans hkm)
  have h1 := psm_far_pr_pair_le (s153D n k a m) hD rfl hω hω'
    (val := s153Val ω) (val' := s153Val ω') (fun _ hG i hi => hG.1.1 i hi)
    (fun _ hG i hi => hG.1.1 i hi)
  change pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
    (1 - 1 / 2 : ℝ) ^ (s153A ω ∪ s153A ω').card *
      ∏ v ∈ univ \ (s062U ω ∪ s062U ω'), (s153E0 k a m ^ 2 + ∑ rs : Fin 7 × Fin 7,
        (1 - 1 / 2 : ℝ) ^ (s062H s153Rq ω v rs.1 ∪ s062H s153Rq ω' v rs.2).card) at h1
  refine h1.trans ?_
  set t := k + 2 * a + 2 * m with ht
  have he0 := s153_E0_pos hk (hk.trans hka) (hk.trans hkm)
  have hVc : n - 2 * t ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
    have h2 := card_union_le (s062U ω) (s062U ω')
    rw [s153_card_U hω, s153_card_U hω'] at h2
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hsz : ∀ b, k ≤ s153S k a m b := by
    intro b; fin_cases b <;> simp [s153S] <;> omega
  have hP := s062_prod_out he0 (s153_E0_le k a m) (b := (1 / 2 : ℝ) ^ k) (by positivity) hVc
    (fun v rs => (1 - 1 / 2 : ℝ) ^ (s062H s153Rq ω v rs.1 ∪ s062H s153Rq ω' v rs.2).card)
    (fun _ _ => by positivity) (fun v _ rs => by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      calc k ≤ s153S k a m (s153Rq rs.1).1 := hsz _
        _ = (s062H s153Rq ω v rs.1).card := (s062_card_H hω s153Rq v rs.1).symm
        _ ≤ _ := card_le_card subset_union_left)
  have hA : (1 - 1 / 2 : ℝ) ^ (s153A ω ∪ s153A ω').card =
      (1 / 2 : ℝ) ^ (2 * s153α k a m) * (2 : ℝ) ^ (s153A ω ∩ s153A ω').card := by
    have e := card_union_add_card_inter (s153A ω) (s153A ω')
    rw [s153_card_A hω, s153_card_A hω'] at e
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have h2 : (1 / 2 : ℝ) ^ (s153A ω ∪ s153A ω').card * (1 / 2) ^ (s153A ω ∩ s153A ω').card *
        (2 : ℝ) ^ (s153A ω ∩ s153A ω').card = (1 / 2 : ℝ) ^ (s153A ω ∪ s153A ω').card := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [← h2, ← pow_add, e, two_mul]
  rw [hA]
  refine mul_le_mul_of_nonneg_left hP (by positivity)

/-- The factor `R` of the pairs of the second alternative. -/
noncomputable def s153R (n k a m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ s153α k a m * s153E0 k a m ^ (n - 3 * (k + 2 * a + 2 * m)) *
    (s153ι k a m)⁻¹ * s153Δ n k a m * (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16)) *
    s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1))

lemma s153_R_nonneg (n k a m : ℕ) (hι : 0 < s153ι k a m) : 0 ≤ s153R n k a m := by
  unfold s153R
  have := s153_Δ_nonneg n k a m
  have := s153_E0_nonneg k a m
  have := s062P_nonneg (n := n) (s153S k a m) (z := (2 : ℝ) ^ (a + 1)) (by positivity)
  have := hι.le
  positivity

/-- **The pairs of the second alternative**: at most `Pr(Good ω) R`. -/
theorem s153_alt_sum (hk : 1 ≤ k) (hka : k ≤ a) (hkm : k ≤ m)
    (hn : 3 * (k + 2 * a + 2 * m) ≤ n) (hι : 0 < s153ι k a m) {θ : ℝ}
    (hθ : (2 : ℝ) ^ ((a : ℝ) / 4 + 1) ≤ θ) {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s153S k a m)) :
    ∑ ω' ∈ (s062Cfg n (s153S k a m)).filter (fun ω' => 4 * (ω 0 ∩ ω' 0).card ≤ 3 * a ∧
        ¬ (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card),
      pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
        pr (1 / 2) (s153Good ω) * s153R n k a m := by
  classical
  set t := k + 2 * a + 2 * m with ht
  set e0 := s153E0 k a m with he0
  set C := (1 / 2 : ℝ) ^ (2 * s153α k a m) * (e0 ^ (2 * (n - 2 * t)) * s153Δ n k a m) *
    (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16)) with hC
  have hC0 : 0 ≤ C := by
    have := s153_Δ_nonneg n k a m
    have := s153_E0_nonneg k a m
    positivity
  have hz : (0 : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by positivity
  have hterm : ∀ ω' ∈ (s062Cfg n (s153S k a m)).filter (fun ω' =>
      4 * (ω 0 ∩ ω' 0).card ≤ 3 * a ∧
        ¬ (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card),
      pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x) ≤
        C * ((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card := by
    intro ω' hω'
    obtain ⟨hω'c, hi, hno⟩ := mem_filter.1 hω'
    refine (s153_pair_le hk hka hkm hω hω'c).trans ?_
    have h2 := s153_alt hka hω hω'c hi hθ hno
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (2 * s153α k a m) *
        (e0 ^ (2 * (n - 2 * t)) * s153Δ n k a m) := by
      have := s153_Δ_nonneg n k a m
      have := s153_E0_nonneg k a m
      positivity
    calc (1 / 2 : ℝ) ^ (2 * s153α k a m) * (2 : ℝ) ^ (s153A ω ∩ s153A ω').card *
          (e0 ^ (2 * (n - 2 * t)) * s153Δ n k a m)
        = ((1 / 2 : ℝ) ^ (2 * s153α k a m) * (e0 ^ (2 * (n - 2 * t)) * s153Δ n k a m)) *
            (2 : ℝ) ^ (s153A ω ∩ s153A ω').card := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (2 * s153α k a m) * (e0 ^ (2 * (n - 2 * t)) * s153Δ n k a m)) *
            (((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card *
              (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16))) := mul_le_mul_of_nonneg_left h2 h0
      _ = _ := by rw [hC]; ring
  have hsum := s062_sum_theta (s153S k a m) hω hz
  have hπ := s153_pr_good_ge hω hka hkm
  rw [s153_sum_s] at hπ
  calc ∑ ω' ∈ _, pr (1 / 2) (fun x => s153Good ω x ∧ s153Good ω' x)
      ≤ ∑ ω' ∈ (s062Cfg n (s153S k a m)).filter (fun ω' =>
          4 * (ω 0 ∩ ω' 0).card ≤ 3 * a ∧
            ¬ (2 : ℝ) ^ (s153A ω ∩ s153A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card),
          C * ((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card := Finset.sum_le_sum hterm
    _ ≤ ∑ ω' ∈ s062Cfg n (s153S k a m), C * ((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = C * ∑ ω' ∈ s062Cfg n (s153S k a m), ((2 : ℝ) ^ (a + 1)) ^ (s062U ω ∩ s062U ω').card :=
        by rw [Finset.mul_sum]
    _ ≤ C * s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1)) := mul_le_mul_of_nonneg_left hsum hC0
    _ ≤ pr (1 / 2) (s153Good ω) * s153R n k a m := by
        have he0p : 0 < e0 := s153_E0_pos hk (hk.trans hka) (hk.trans hkm)
        have hP0 := s062P_nonneg (n := n) (s153S k a m) hz
        have hsplit : e0 ^ (2 * (n - 2 * t)) = e0 ^ (n - t) * e0 ^ (n - 3 * t) := by
          rw [← pow_add]; congr 1; omega
        have hπ' : (1 / 2 : ℝ) ^ s153α k a m * s153ι k a m * e0 ^ (n - t) ≤
            pr (1 / 2) (s153Good ω) := by
          rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hπ; exact hπ
        have hΔ := s153_Δ_nonneg n k a m
        have hX : 0 ≤ (1 / 2 : ℝ) ^ s153α k a m * e0 ^ (n - 3 * t) * (s153ι k a m)⁻¹ *
            s153Δ n k a m * (2 : ℝ) ^ (-((a : ℝ) ^ 2 / 16)) *
            s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1)) := by
          have := hι.le; positivity
        have e : C * s062P n (s153S k a m) ((2 : ℝ) ^ (a + 1)) =
            ((1 / 2 : ℝ) ^ s153α k a m * s153ι k a m * e0 ^ (n - t)) * s153R n k a m := by
          rw [hC, s153R, ← he0, ← ht, hsplit, two_mul, pow_add]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hπ' hX

end Modal.Random
