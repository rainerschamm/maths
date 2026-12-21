import Maths.Random.S233Pair
import Maths.Random.S062Moment

/-!
# S233, part 4: the two moments at a fixed size

`Y` counts the configurations with `F_ω`, `Z ≤ Y` those with the stronger event of `Z`. With `N`
the number of configurations, `π` the probability of the core of `F_ω`, `M = n (k + m)` and
`ε = 1 - 2^{-k}`:

* `s233_ex_Z_ge`: `E[Z] ≥ N π (1 - 2^{-m})^{n-k-m-1} (1 - k 2^{-m} - 2·2^{-(k-1)})`;
* `s233_second` (**Lemma 3 at a fixed size**):
  `E[Y²] ≤ N (π (1 + M 2^{-m}/ε + M S_A) + π² K_F)`, the four terms being the diagonal, the
  pairs with the same `D`, the pairs with `i₀ < |D ∩ D'| < k`, and the pairs with
  `|D ∩ D'| ≤ i₀`;
* `s233_pz`: `E[Z]² ≤ E[Y²] P(Z ≠ 0)`; `s233_prob_ge`: `P(𝒢_n realises ψ) ≥ P(Z ≠ 0) - P(¬H)`.
-/

namespace Modal.S233

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

/-- `Y`: the number of configurations with `F_ω`. -/
noncomputable def s233_Y (t : Bool) (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s233_sz t k m)) (fun _ => (1 : ℝ)) (fun ω => (s233_spec t ω).Holds) x

/-- `Z`: the number of configurations with the stronger event. -/
noncomputable def s233_Z (t : Bool) (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s233_sz t k m)) (fun _ => (1 : ℝ)) (fun ω => (s233_specZ t ω).Holds) x

/-- **The first moment of `Z`, from below.** -/
lemma s233_ex_Z_ge {t : Bool} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((s062Cfg n (s233_sz t k m)).card : ℝ) *
        (s233_pi t n k m * (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m + 1)) *
          (1 - (k * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ (k - 1)))) ≤
      ex (1 / 2) (s233_Z t n k m) := by
  unfold s233_Z
  rw [gsm_ex_W, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  rw [one_mul]
  exact s233_pr_specZ_ge hk (s233_facts hk hm hω)

lemma s233_Z_nonneg (t : Bool) (k m : ℕ) (x : Fin n × Fin n → Bool) : 0 ≤ s233_Z t n k m x :=
  gsm_W_nonneg (fun _ _ => zero_le_one) _ x

lemma s233_Z_le_Y (t : Bool) (k m : ℕ) (x : Fin n × Fin n → Bool) :
    s233_Z t n k m x ≤ s233_Y t n k m x := by
  classical
  unfold s233_Z s233_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : (s233_specZ t ω).Holds x
  · simp only [h, s233_holds_of_Z h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `Z`, with the second moment of `Y`. -/
theorem s233_pz (t : Bool) (k m : ℕ) :
    ex (1 / 2) (s233_Z t n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s233_Y t n k m x ^ 2) *
        pr (1 / 2) (fun x => s233_Z t n k m x ≠ 0) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 (s233_Z t n k m)).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  exact pow_le_pow_left₀ (s233_Z_nonneg t k m x) (s233_Z_le_Y t k m x) 2

/-- **From `Z ≠ 0` to the type.** -/
theorem s233_prob_ge {t : Bool} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (fun x => s233_Z t n k m x ≠ 0) -
        prob (1 / 2) (fun E : Config n => ¬ Modal.S228.HH (rel E)) ≤
      prob (1 / 2) (fun E : Config n => Modal.S228.Realises (s233_psi t) E) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [prob_eq_pr, prob_eq_pr]
  have h : pr (1 / 2) (fun x => s233_Z t n k m x ≠ 0) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        Modal.S228.Realises (s233_psi t) (fun u v => x (u, v))) +
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        ¬ Modal.S228.HH (rel fun u v => x (u, v))) := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases hH : Modal.S228.HH (rel fun u v => x (u, v))
    · obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
      exact Or.inl (s233_realises hk hm hω hG hH)
    · exact Or.inr hH
  linarith

/-! ## The second moment -/

/-- The sum for the pairs with `i₀ < |D ∩ D'| < k`. -/
noncomputable def s233_SA (n k m i0 : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ioo i0 k, (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
    ((k.choose i : ℝ) *
      (((n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial))

/-- The factor of the far pairs. -/
noncomputable def s233_KF (t : Bool) (n k m i0 : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
    (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m + 1)) * s062P n (s233_sz t k m) (2 ^ (i0 + 5))

section second

variable {t : Bool} {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s233_far_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s233_sz t k m)) (i0 : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s233_sz t k m)).filter
          (fun ω' => (s233_D t ω ∩ s233_D t ω').card ≤ i0),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m ^ 2 * s233_KF t n k m i0 := by
  classical
  have F := s233_facts hk hm hω
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  calc ∑ ω' ∈ (s062Cfg n (s233_sz t k m)).filter
          (fun ω' => (s233_D t ω ∩ s233_D t ω').card ≤ i0),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x)
      ≤ ∑ ω' ∈ (s062Cfg n (s233_sz t k m)).filter
            (fun ω' => (s233_D t ω ∩ s233_D t ω').card ≤ i0),
          s233_pi t n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m + 1))) *
            ((2 : ℝ) ^ (i0 + 5)) ^ (s062U ω ∩ s062U ω').card := by
        refine Finset.sum_le_sum fun ω' hω' => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hω'
        refine (s233_far_pair hk F (s233_facts hk hm h1) h2).trans (le_of_eq ?_)
        rw [← hεdef, ← hB]; ring
    _ ≤ ∑ ω' ∈ s062Cfg n (s233_sz t k m),
          s233_pi t n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m + 1))) *
            ((2 : ℝ) ^ (i0 + 5)) ^ (s062U ω ∩ s062U ω').card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = s233_pi t n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m + 1))) *
          ∑ ω' ∈ s062Cfg n (s233_sz t k m),
            ((2 : ℝ) ^ (i0 + 5)) ^ (s062U ω ∩ s062U ω').card := by
        rw [Finset.mul_sum]
    _ ≤ s233_pi t n k m ^ 2 * (B ^ n / ε ^ (2 * (k + m + 1))) *
          s062P n (s233_sz t k m) (2 ^ (i0 + 5)) :=
        mul_le_mul_of_nonneg_left (s062_sum_theta _ hω (by positivity)) (by positivity)
    _ = _ := by unfold s233_KF; rw [← hεdef, ← hB]; ring

lemma s233_same_term (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : k + m + 2 ≤ n)
    (hω : ω ∈ s062Cfg n (s233_sz t k m))
    {ω' : Fin 4 → Finset (Fin n)} (h1 : ω' ∈ s062Cfg n (s233_sz t k m))
    (h2 : s233_D t ω' = s233_D t ω)
    {c : ℝ} (hc : c = s233_pi t n k m * (1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) :
    pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      (if ω' = ω then s233_pi t n k m else 0) +
        (if s233_E t ω' = s233_E t ω then c else 0) := by
  classical
  have F := s233_facts hk hm hω
  have F' := s233_facts hk hm h1
  have hπ := s233_pi_nonneg (t := t) (n := n) (m := m) hk
  have hε := s229b_eps_pos hk
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  by_cases he : ω' = ω
  · rw [he]
    simp only [↓reduceIte]
    have : pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω).Holds x) ≤
        s233_pi t n k m := by
      rw [pr_congr fun x => and_self_iff]; exact s233_pr_spec_le F
    linarith
  · simp only [he, ↓reduceIte, zero_add]
    by_cases hE : s233_E t ω' = s233_E t ω
    · simp only [hE, ↓reduceIte]; rw [hc]; exact s233_closeB_pair hk hn F F' h2 hE he
    · simp only [hE, ↓reduceIte]; exact le_of_eq (s233_pair_zero F F' h2 hE)

lemma s233_same_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : k + m + 2 ≤ n)
    (hω : ω ∈ s062Cfg n (s233_sz t k m)) :
    ∑ ω' ∈ (s062Cfg n (s233_sz t k m)).filter (fun ω' => s233_D t ω' = s233_D t ω),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m * (1 + ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m /
        (1 - (1 / 2 : ℝ) ^ k))) := by
  classical
  have hπ := s233_pi_nonneg (t := t) (n := n) (m := m) hk
  have hε := s229b_eps_pos hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s233_pi t n k m * (1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = (s062Cfg n (s233_sz t k m)).filter
    (fun ω' => s233_D t ω' = s233_D t ω) := ⟨_, rfl⟩
  have hωS : ω ∈ S := by rw [hS]; exact mem_filter.2 ⟨hω, rfl⟩
  have hcard : (S.filter fun ω' => s233_E t ω' = s233_E t ω).card ≤ n * (k + m) :=
    s233_card_same (t := t) (k := k) (m := m) (s233_D t ω) (s233_E t ω) _ fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      rw [hS] at h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact ⟨s233_facts hk hm h3, h4, h2⟩
  have e1 : ∑ ω' ∈ S, (if ω' = ω then s233_pi t n k m else 0) = s233_pi t n k m := by
    rw [Finset.sum_ite_eq' S ω]; simp only [hωS, ↓reduceIte]
  have e2 : ∑ ω' ∈ S, (if s233_E t ω' = s233_E t ω then c else 0) =
      ((S.filter fun ω' => s233_E t ω' = s233_E t ω).card : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← hS]
  calc ∑ ω' ∈ S, pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x)
      ≤ ∑ ω' ∈ S, ((if ω' = ω then s233_pi t n k m else 0) +
          (if s233_E t ω' = s233_E t ω then c else 0)) :=
        Finset.sum_le_sum fun ω' hω' => by
          rw [hS] at hω'
          obtain ⟨h1, h2⟩ := mem_filter.1 hω'
          exact s233_same_term hk hm hn hω h1 h2 hc
    _ = s233_pi t n k m + ((S.filter fun ω' => s233_E t ω' = s233_E t ω).card : ℝ) * c := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ s233_pi t n k m + ((n * (k + m) : ℕ) : ℝ) * c :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hc0)
    _ = _ := by rw [hc]; ring

lemma s233_closeA_total (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s233_sz t k m)) (i0 : ℕ) :
    ∑ ω' ∈ ((s062Cfg n (s233_sz t k m)).filter
          (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0)).filter
          (fun ω' => ¬ s233_D t ω' = s233_D t ω),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m * (((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0) := by
  classical
  have F := s233_facts hk hm hω
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set C := s062Cfg n (s233_sz t k m) with hC
  set N := (powersetCard k (univ : Finset (Fin n))).filter
    (fun κ => i0 < (s233_D t ω ∩ κ).card ∧ (s233_D t ω ∩ κ).card < k) with hN
  have hclose := gsm_close_le (p := (1 / 2 : ℝ)) hp hp1 C (fun _ => (1 : ℝ))
    (fun ω' => (s233_spec t ω').Holds) (fun ω' => s233_D t ω') N
    (fun _ => ((n * (k + m) : ℕ) : ℝ))
    (fun κ => (s229b_ind κ).Pre) (s233_spec t ω).Holds
    ((C.filter (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0)).filter
      (fun ω' => ¬ s233_D t ω' = s233_D t ω))
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have hc' := (s233_facts hk hm h3).cD
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc'⟩, by omega, ?_⟩
      have hle : (s233_D t ω ∩ s233_D t ω').card ≤ k := by
        rw [← F.cD]; exact card_le_card inter_subset_left
      refine lt_of_le_of_ne hle fun heq => h2 ?_
      have e1 : s233_D t ω ∩ s233_D t ω' = s233_D t ω :=
        eq_of_subset_of_card_le inter_subset_left (by rw [heq, F.cD])
      have hsub : s233_D t ω ⊆ s233_D t ω' := by rw [← e1]; exact inter_subset_right
      exact (eq_of_subset_of_card_le hsub (by rw [hc', F.cD])).symm)
    (fun _ _ => zero_le_one) (fun κ _ x => s233_mult hk hm κ x)
  have hπ := s233_pi_nonneg (t := t) (n := n) (m := m) hk
  have hε := s229b_eps_pos hk
  calc ∑ ω' ∈ (C.filter (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0)).filter
          (fun ω' => ¬ s233_D t ω' = s233_D t ω),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x)
      = ∑ ω' ∈ (C.filter (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0)).filter
          (fun ω' => ¬ s233_D t ω' = s233_D t ω),
          (fun _ => (1 : ℝ)) ω' *
            pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) :=
        Finset.sum_congr rfl fun _ _ => (one_mul _).symm
    _ ≤ ∑ κ ∈ N, ((n * (k + m) : ℕ) : ℝ) *
          pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x) := hclose
    _ = ((n * (k + m) : ℕ) : ℝ) * ∑ κ ∈ N,
          pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x) := by
        rw [Finset.mul_sum]
    _ = ((n * (k + m) : ℕ) : ℝ) * ∑ i ∈ Finset.Ioo i0 k,
          ∑ κ ∈ N with (s233_D t ω ∩ κ).card = i,
            pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x) := by
        rw [Finset.sum_fiberwise_of_maps_to (g := fun κ => (s233_D t ω ∩ κ).card) fun κ hκ =>
          Finset.mem_Ioo.2 (mem_filter.1 hκ).2]
    _ ≤ ((n * (k + m) : ℕ) : ℝ) * ∑ i ∈ Finset.Ioo i0 k,
          (s233_pi t n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ((k.choose i : ℝ) * (((n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1)) ^ (k - i) /
              (k - i).factorial))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        refine le_trans ?_ (s233_closeA_sum hk hn F (Finset.mem_Ioo.1 hi).2)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_)
          fun _ _ _ => pr_nonneg hp hp1 _
        obtain ⟨h1, h2⟩ := mem_filter.1 hκ
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    _ = _ := by
        unfold s233_SA
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **The second moment of `Y` at a fixed size** (Lemma 3). -/
theorem s233_second (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n) (i0 : ℕ) :
    ex (1 / 2) (fun x => s233_Y t n k m x ^ 2) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) *
        (s233_pi t n k m * (1 + ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m /
            (1 - (1 / 2 : ℝ) ^ k)) +
            ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0) +
          s233_pi t n k m ^ 2 * s233_KF t n k m i0) := by
  classical
  unfold s233_Y
  rw [gsm_ex_W_sq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  have e : ∑ ω' ∈ s062Cfg n (s233_sz t k m), (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) =
      ∑ ω' ∈ s062Cfg n (s233_sz t k m),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) :=
    Finset.sum_congr rfl fun _ _ => by simp
  rw [e, ← Finset.sum_filter_add_sum_filter_not (s062Cfg n (s233_sz t k m))
    (fun ω' => (s233_D t ω ∩ s233_D t ω').card ≤ i0),
    ← Finset.sum_filter_add_sum_filter_not
      ((s062Cfg n (s233_sz t k m)).filter
        (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0))
      (fun ω' => s233_D t ω' = s233_D t ω)]
  have h1 := s233_far_sum hk hm hω i0
  have h2 := s233_closeA_total hk hm hn hω i0
  have h3 : ∑ ω' ∈ ((s062Cfg n (s233_sz t k m)).filter
        (fun ω' => ¬ (s233_D t ω ∩ s233_D t ω').card ≤ i0)).filter
        (fun ω' => s233_D t ω' = s233_D t ω),
      pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m * (1 + ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m /
        (1 - (1 / 2 : ℝ) ^ k))) := by
    refine le_trans ?_ (s233_same_sum hk hm (by omega) hω)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hω' => ?_)
      fun _ _ _ => pr_nonneg (by norm_num) (by norm_num) _
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
  linarith

end second

end Modal.S233
