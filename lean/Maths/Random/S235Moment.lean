import Maths.Random.S235Pair
import Maths.Random.S062Moment

/-!
# S235, part 4: the two moments at a fixed size

`Y` counts the cores with `F_ω`, `Z ≤ Y` those with the event `s235_good` (every point other than
`y_C`, `y_B` has an arrow into `E`, and some point outside `D ∪ E` is a candidate for `r`). With
`N` the number of configurations and `π = P(F_ω)`:

* `s235_ex_Y`: `E[Y] = N π`; `s235_ex_Z_ge`: `E[Z] ≥ N · (the bound of s235_pr_good)`;
* `s235_second` (**Lemma 3 at a fixed size**):
  `E[Y²] ≤ N (π (1 + k m 2^{-m} + k m S_A) + π² B^n ε^{-2(k+m)} P(2^{i₀+4}))`,
  the four terms being the diagonal, the pairs with the same `D`, the pairs with
  `i₀ < |D ∩ D'| < k`, and the pairs with `|D ∩ D'| ≤ i₀`;
* `s235_pz`: `E[Z]² ≤ E[Y²] P(Z ≠ 0)`; `s235_prob_ge`: `P(𝒢_n realises the type) ≥
  P(Z ≠ 0) - P(¬H)`.
-/

namespace Modal.S235

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

/-- `Y`: the number of cores with `F_ω`. -/
noncomputable def s235_Y (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) (fun ω => (s235_spec ω).Holds) x

/-- `Z`: the number of cores with the event `s235_good`. -/
noncomputable def s235_Z (fD fE : Bool) (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) (fun ω => s235_good fD fE ω) x

lemma s235_ex_Y {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ex (1 / 2) (s235_Y n k m) = ((s062Cfg n (s235_sz k m)).card : ℝ) * s235_pi n k m := by
  unfold s235_Y
  rw [gsm_ex_W, Finset.sum_congr rfl fun ω hω => by rw [one_mul, s235_pr_spec hω hk hm],
    Finset.sum_const, nsmul_eq_mul]

lemma s235_ex_Z_ge {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (fD fE : Bool) :
    ((s062Cfg n (s235_sz k m)).card : ℝ) * ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
        (((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) ^ (n - (k + m)) *
            (1 - ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) -
          ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) -
            (1 / 2 : ℝ) ^ 2 * (s235_q fD (k - 1) * s235_q fE (m - 1))) ^ (n - (k + m)))) ≤
      ex (1 / 2) (s235_Z fD fE n k m) := by
  unfold s235_Z
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  rw [one_mul]
  exact s235_pr_good hω hk hm fD fE

lemma s235_Z_nonneg (fD fE : Bool) (k m : ℕ) (x : Fin n × Fin n → Bool) :
    0 ≤ s235_Z fD fE n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s235_Z_le_Y (fD fE : Bool) (k m : ℕ) (x : Fin n × Fin n → Bool) :
    s235_Z fD fE n k m x ≤ s235_Y n k m x := by
  classical
  unfold s235_Z s235_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : s235_good fD fE ω x
  · simp only [h, s235_holds_of_Z h.1, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `Z`, with the second moment of `Y`. -/
theorem s235_pz (fD fE : Bool) (k m : ℕ) :
    ex (1 / 2) (s235_Z fD fE n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s235_Y n k m x ^ 2) *
        pr (1 / 2) (fun x => s235_Z fD fE n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s235_Z fD fE n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s235_Z_nonneg fD fE k m x) (s235_Z_le_Y fD fE k m x) 2

/-- **From `Z ≠ 0` to the type.** -/
theorem s235_prob_ge (fD fE : Bool) (k m : ℕ) :
    pr (1 / 2) (fun x => s235_Z fD fE n k m x ≠ 0) -
        prob (1 / 2) (fun E : Config n => ¬ Modal.S228.HH (rel E)) ≤
      prob (1 / 2) (fun E : Config n => Modal.S228.Realises (s235_type fD fE) E) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [prob_eq_pr, prob_eq_pr]
  have h : pr (1 / 2) (fun x => s235_Z fD fE n k m x ≠ 0) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        Modal.S228.Realises (s235_type fD fE) (fun u v => x (u, v))) +
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        ¬ Modal.S228.HH (rel fun u v => x (u, v))) := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases hH : Modal.S228.HH (rel fun u v => x (u, v))
    · obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
      exact Or.inl (s235_realises hω hG hH)
    · exact Or.inr hH
  linarith

/-! ## The second moment -/

/-- The factor of the far pairs. -/
noncomputable def s235_KF (n k m i0 : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
    (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m)) * s062P n (s235_sz k m) (2 ^ (i0 + 4))

section second

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s235_far_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m)) (i0 : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
          (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m ^ 2 * s235_KF n k m i0 := by
  classical
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  calc ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
          (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x)
      ≤ ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
            (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
          s235_pi n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m))) *
            ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
        refine Finset.sum_le_sum fun ω' hω' => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hω'
        refine (s235_far_pair hk hm hω h1 h2).trans (le_of_eq ?_)
        rw [← hεdef, ← hB]; ring
    _ ≤ ∑ ω' ∈ s062Cfg n (s235_sz k m),
          s235_pi n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m))) *
            ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = s235_pi n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m))) *
          ∑ ω' ∈ s062Cfg n (s235_sz k m), ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
        rw [Finset.mul_sum]
    _ ≤ s235_pi n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m))) *
          s062P n (s235_sz k m) (2 ^ (i0 + 4)) :=
        mul_le_mul_of_nonneg_left (s062_sum_theta _ hω (by positivity)) (by positivity)
    _ = _ := by unfold s235_KF; rw [← hεdef, ← hB]; ring

lemma s235_same_term (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    {ω' : Fin 4 → Finset (Fin n)} (h1 : ω' ∈ s062Cfg n (s235_sz k m))
    (h2 : s235_D ω' = s235_D ω) {c : ℝ} (hc : c = s235_pi n k m * (1 / 2 : ℝ) ^ m) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      (if ω' = ω then s235_pi n k m else 0) + (if s235_E ω' = s235_E ω then c else 0) := by
  classical
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  by_cases he : ω' = ω
  · rw [he]
    simp only [↓reduceIte]
    have : pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω).Holds x) =
        s235_pi n k m := by
      rw [← s235_pr_spec hω hk hm]; exact pr_congr fun x => and_self_iff
    linarith
  · simp only [he, ↓reduceIte, zero_add]
    by_cases hE : s235_E ω' = s235_E ω
    · simp only [hE, ↓reduceIte]; rw [hc]; exact s235_closeB_pair hk hm hω h1 h2 hE he
    · simp only [hE, ↓reduceIte]; exact le_of_eq (s235_pair_zero hω h1 h2 hE)

lemma s235_same_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter (fun ω' => s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m * (1 + ((k * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) := by
  classical
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s235_pi n k m * (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = (s062Cfg n (s235_sz k m)).filter
      (fun ω' => s235_D ω' = s235_D ω) := ⟨_, rfl⟩
  have hωS : ω ∈ S := by rw [hS]; exact mem_filter.2 ⟨hω, rfl⟩
  have hcard : (S.filter fun ω' => s235_E ω' = s235_E ω).card ≤ k * m :=
    s235_card_same (k := k) hk hm (s235_D ω) (s235_E ω) _ fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      rw [hS] at h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact ⟨h3, h4, h2⟩
  have e1 : ∑ ω' ∈ S, (if ω' = ω then s235_pi n k m else 0) = s235_pi n k m := by
    rw [Finset.sum_ite_eq' S ω]; simp only [hωS, ↓reduceIte]
  have e2 : ∑ ω' ∈ S, (if s235_E ω' = s235_E ω then c else 0) =
      ((S.filter fun ω' => s235_E ω' = s235_E ω).card : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← hS]
  calc ∑ ω' ∈ S, pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x)
      ≤ ∑ ω' ∈ S, ((if ω' = ω then s235_pi n k m else 0) +
          (if s235_E ω' = s235_E ω then c else 0)) :=
        Finset.sum_le_sum fun ω' hω' => by
          rw [hS] at hω'
          obtain ⟨h1, h2⟩ := mem_filter.1 hω'
          exact s235_same_term hk hm hω h1 h2 hc
    _ = s235_pi n k m + ((S.filter fun ω' => s235_E ω' = s235_E ω).card : ℝ) * c := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ s235_pi n k m + ((k * m : ℕ) : ℝ) * c :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hc0)
    _ = _ := by rw [hc]; ring

lemma s235_closeA_total (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) (i0 : ℕ) :
    ∑ ω' ∈ ((s062Cfg n (s235_sz k m)).filter
            (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => ¬ s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m * (((k * m : ℕ) : ℝ) * s229b_SA n k m i0) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set C := s062Cfg n (s235_sz k m) with hC
  set N := (powersetCard k (univ : Finset (Fin n))).filter
    (fun κ => i0 < (s235_D ω ∩ κ).card ∧ (s235_D ω ∩ κ).card < k) with hN
  have hclose := gsm_close_le (p := (1 / 2 : ℝ)) hp hp1 C (fun _ => (1 : ℝ))
    (fun ω' => (s235_spec ω').Holds) (fun ω' => s235_D ω') N (fun _ => ((k * m : ℕ) : ℝ))
    (fun κ => (s229b_ind κ).Pre) (s235_spec ω).Holds
    ((C.filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
      (fun ω' => ¬ s235_D ω' = s235_D ω))
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have hc' := s235_card_D h3 hk
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc'⟩, by omega, ?_⟩
      have hle : (s235_D ω ∩ s235_D ω').card ≤ k := by
        rw [← s235_card_D hω hk]; exact card_le_card inter_subset_left
      refine lt_of_le_of_ne hle fun heq => h2 ?_
      have e1 : s235_D ω ∩ s235_D ω' = s235_D ω :=
        eq_of_subset_of_card_le inter_subset_left (by rw [heq, s235_card_D hω hk])
      have hsub : s235_D ω ⊆ s235_D ω' := by rw [← e1]; exact inter_subset_right
      exact (eq_of_subset_of_card_le hsub (by rw [hc', s235_card_D hω hk])).symm)
    (fun _ _ => zero_le_one) (fun κ _ x => s235_mult hk hm κ x)
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hε := s229b_eps_pos hk
  calc ∑ ω' ∈ (C.filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => ¬ s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x)
      = ∑ ω' ∈ (C.filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => ¬ s235_D ω' = s235_D ω),
          (fun _ => (1 : ℝ)) ω' *
            pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) :=
        Finset.sum_congr rfl fun _ _ => (one_mul _).symm
    _ ≤ ∑ κ ∈ N, ((k * m : ℕ) : ℝ) *
          pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x) := hclose
    _ = ((k * m : ℕ) : ℝ) * ∑ κ ∈ N,
          pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x) := by
        rw [Finset.mul_sum]
    _ = ((k * m : ℕ) : ℝ) * ∑ i ∈ Finset.Ioo i0 k, ∑ κ ∈ N with (s235_D ω ∩ κ).card = i,
          pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x) := by
        rw [Finset.sum_fiberwise_of_maps_to (g := fun κ => (s235_D ω ∩ κ).card) fun κ hκ =>
          Finset.mem_Ioo.2 (mem_filter.1 hκ).2]
    _ ≤ ((k * m : ℕ) : ℝ) * ∑ i ∈ Finset.Ioo i0 k,
          (s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ((k.choose i : ℝ) * (((n : ℝ) + m * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        refine le_trans ?_ (s235_closeA_sum hk hm hn hω (Finset.mem_Ioo.1 hi).2)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_)
          fun _ _ _ => pr_nonneg hp hp1 _
        obtain ⟨h1, h2⟩ := mem_filter.1 hκ
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    _ = _ := by
        unfold s229b_SA
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **The second moment of `Y` at a fixed size** (Lemma 3). -/
theorem s235_second (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m ≤ n) (i0 : ℕ) :
    ex (1 / 2) (fun x => s235_Y n k m x ^ 2) ≤
      ((s062Cfg n (s235_sz k m)).card : ℝ) *
        (s235_pi n k m * (1 + ((k * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m +
            ((k * m : ℕ) : ℝ) * s229b_SA n k m i0) +
          s235_pi n k m ^ 2 * s235_KF n k m i0) := by
  classical
  unfold s235_Y
  rw [gsm_ex_W_sq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  have e : ∑ ω' ∈ s062Cfg n (s235_sz k m), (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) =
      ∑ ω' ∈ s062Cfg n (s235_sz k m),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) :=
    Finset.sum_congr rfl fun _ _ => by simp
  rw [e, ← Finset.sum_filter_add_sum_filter_not (s062Cfg n (s235_sz k m))
    (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
    ← Finset.sum_filter_add_sum_filter_not
      ((s062Cfg n (s235_sz k m)).filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0))
      (fun ω' => s235_D ω' = s235_D ω)]
  have h1 := s235_far_sum hk hm hω i0
  have h2 := s235_closeA_total hk hm hn hω i0
  have h3 : ∑ ω' ∈ ((s062Cfg n (s235_sz k m)).filter
        (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => s235_D ω' = s235_D ω),
      pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m * (1 + ((k * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) := by
    refine le_trans ?_ (s235_same_sum hk hm hω)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hω' => ?_)
      fun _ _ _ => pr_nonneg (by norm_num) (by norm_num) _
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
  linarith

end second

end Modal.S235
