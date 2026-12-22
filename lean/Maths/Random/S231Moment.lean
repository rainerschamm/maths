import Maths.Random.S231Pair
import Maths.Random.S235Moment

/-!
# S231, part 2: the two moments at a fixed size (Theorem 229 for the siblings)

`Y` counts the configurations with `F_ω` (`s231_spec f ω`), `Z ≤ Y` those with the event of
`s231_specZ f ω`. With `N` the number of configurations and `π = P(F_ω)` (`s235_pi`):

* `s231_ex_Y`: `E[Y] = N π`; `s231_ex_Z`: `E[Z] = N π (1 - 2^{-(m-1)})^{n-k-m}`;
* `s231_second` (**Lemma 3 at a fixed size**):
  `E[Y²] ≤ N (π (1 + c_S + c_M S_A) + π² · 2 K_F)`, the terms being the diagonal, the pairs
  with the same `D` (`s231_cS`), the pairs with `i₀ < |D ∩ D'| < k` (`s231_cM`, with the sum
  `s229b_SA` of Theorem 229) and the pairs with `|D ∩ D'| ≤ i₀` (`s235_KF` of Theorem 235);
* `s231_pz`: Paley–Zygmund for any count `W ≤ Y` of configurations with events that imply
  `F_ω` (used for `Z` here and for the frames of part (b));
* `s231_prob_ge`: `P(𝒢_n realises the type) ≥ P(Z ≠ 0) - P(¬H)`.

The pairs with `i₀ < |D ∩ D'| < k`: for a given frame at most one configuration holds for a
given `(D', p', q')`, and then `D'` is independent and `q'` has no arrow into `D' \ {p'}`. The
`k (k + m)` triples with `q' ∈ U` cost nothing more; for the at most `k n` triples with `q'`
outside `U` the `k - 1` absent arrows from `q'` give the factor `2^{-(k-1)}/ε`. So the
multiplicity `k m` of Theorem 235 becomes `c_M = k (k + m + n 2^{-(k-1)}/ε)`.
-/

namespace Modal.S231

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S235

variable {n : ℕ}

/-- `Y`: the number of configurations with `F_ω`. -/
noncomputable def s231_Y (f : Bool) (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) (fun ω => (s231_spec f ω).Holds) x

/-- `Z`: the number of configurations with the event of `s231_specZ`. -/
noncomputable def s231_Z (f : Bool) (n k m : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) (fun ω => (s231_specZ f ω).Holds) x

lemma s231_ex_Y {k m : ℕ} (f : Bool) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ex (1 / 2) (s231_Y f n k m) = ((s062Cfg n (s235_sz k m)).card : ℝ) * s235_pi n k m := by
  unfold s231_Y
  rw [gsm_ex_W, Finset.sum_congr rfl fun ω hω => by rw [one_mul, s231_pr_spec hω hk hm],
    Finset.sum_const, nsmul_eq_mul]

lemma s231_ex_Z {k m : ℕ} (f : Bool) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ex (1 / 2) (s231_Z f n k m) = ((s062Cfg n (s235_sz k m)).card : ℝ) *
      ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
        ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (m - 1))) ^ (n - (k + m))) := by
  unfold s231_Z
  rw [gsm_ex_W, Finset.sum_congr rfl fun ω hω => by rw [one_mul, s231_pr_specZ hω hk hm],
    Finset.sum_const, nsmul_eq_mul]

/-- **Paley–Zygmund** for a count of configurations with events that imply `F_ω`, with the
second moment of `Y`. -/
theorem s231_pz (f : Bool) (k m : ℕ)
    (G : (Fin 4 → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop)
    (hG : ∀ ω x, G ω x → (s231_spec f ω).Holds x) :
    ex (1 / 2) (gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) G) ^ 2 ≤
      ex (1 / 2) (fun x => s231_Y f n k m x ^ 2) *
        pr (1 / 2) (fun x => gsm_W (s062Cfg n (s235_sz k m)) (fun _ => (1 : ℝ)) G x ≠ 0) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (gsm_pz hp hp1 _).trans ?_
  refine mul_le_mul_of_nonneg_right (ex_mono hp hp1 fun x => ?_) (pr_nonneg hp hp1 _)
  refine pow_le_pow_left₀ (gsm_W_nonneg (fun _ _ => zero_le_one) _ x) ?_ 2
  unfold s231_Y gsm_W
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ zero_le_one
  unfold ind
  by_cases h : G ω x
  · simp only [h, hG ω x h, ↓reduceIte, le_refl]
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

/-- **Paley–Zygmund** for `Z`. -/
theorem s231_pz_Z (f : Bool) (k m : ℕ) :
    ex (1 / 2) (s231_Z f n k m) ^ 2 ≤
      ex (1 / 2) (fun x => s231_Y f n k m x ^ 2) *
        pr (1 / 2) (fun x => s231_Z f n k m x ≠ 0) :=
  s231_pz f k m (fun ω => (s231_specZ f ω).Holds) fun _ _ h => s231_holds_of_Z h

/-- **From `Z ≠ 0` to the type.** -/
theorem s231_prob_ge (f : Bool) (k m : ℕ) :
    pr (1 / 2) (fun x => s231_Z f n k m x ≠ 0) -
        prob (1 / 2) (fun E : Config n => ¬ Modal.S228.HH (rel E)) ≤
      prob (1 / 2) (fun E : Config n => Modal.S228.Realises (s231_type f) E) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [prob_eq_pr, prob_eq_pr]
  have h : pr (1 / 2) (fun x => s231_Z f n k m x ≠ 0) ≤
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        Modal.S228.Realises (s231_type f) (fun u v => x (u, v))) +
      pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
        ¬ Modal.S228.HH (rel fun u v => x (u, v))) := by
    refine (pr_mono hp hp1 fun x hx => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases hH : Modal.S228.HH (rel fun u v => x (u, v))
    · obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
      exact Or.inl (s231_realises hω hG hH)
    · exact Or.inr hH
  linarith

/-! ## The second moment -/

/-- The factor of the pairs with the same `D`. -/
noncomputable def s231_cS (f : Bool) (n k m : ℕ) : ℝ :=
  if f then ((k * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m - 1)
  else ((k * n : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + m - 2) / (1 - (1 / 2 : ℝ) ^ k))

/-- The multiplicity of the pairs with `i₀ < |D ∩ D'| < k`. -/
noncomputable def s231_cM (n k m : ℕ) : ℝ :=
  (k : ℝ) * (((k + m : ℕ) : ℝ) + (n : ℝ) * ((1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)))

/-- The bound for `F_ω` and "`κ` independent". -/
noncomputable def s231_B (k m : ℕ) (ω : Fin 4 → Finset (Fin n)) (κ : Finset (Fin n)) : ℝ :=
  s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - (s235_D ω ∩ κ).card ^ 2) *
    (∏ v ∈ κ \ s235_D ω, s235_w k ω v) / (1 - (1 / 2 : ℝ) ^ k) ^ k

section second

variable {k m : ℕ} {f : Bool} {ω : Fin 4 → Finset (Fin n)}

lemma s231_B_nonneg (hk : 1 ≤ k) (κ : Finset (Fin n)) : 0 ≤ s231_B k m ω κ := by
  unfold s231_B
  have hε := s229b_eps_pos hk
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have : 0 ≤ ∏ v ∈ κ \ s235_D ω, s235_w k ω v :=
    Finset.prod_nonneg fun v _ => s235_w_nonneg k ω v
  positivity

lemma s231_far_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m)) (i0 : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
          (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m ^ 2 * (2 * s235_KF n k m i0) := by
  classical
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  calc ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
          (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x)
      ≤ ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter
            (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
          s235_pi n k m ^ 2 * (2 * (B ^ n / ε ^ (2 * (k + m)))) *
            ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
        refine Finset.sum_le_sum fun ω' hω' => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hω'
        refine (s231_far_pair hk hm hω h1 h2).trans (le_of_eq ?_)
        rw [← hεdef, ← hB]; ring
    _ ≤ ∑ ω' ∈ s062Cfg n (s235_sz k m),
          s235_pi n k m ^ 2 * (2 * (B ^ n / ε ^ (2 * (k + m)))) *
            ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = s235_pi n k m ^ 2 * (2 * (B ^ n / ε ^ (2 * (k + m)))) *
          ∑ ω' ∈ s062Cfg n (s235_sz k m), ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
        rw [Finset.mul_sum]
    _ ≤ s235_pi n k m ^ 2 * (2 * (B ^ n / ε ^ (2 * (k + m)))) *
          s062P n (s235_sz k m) (2 ^ (i0 + 4)) :=
        mul_le_mul_of_nonneg_left (s062_sum_theta _ hω (by positivity)) (by positivity)
    _ = _ := by unfold s235_KF; rw [← hεdef, ← hB]; ring

/-! ### The pairs with the same `D` -/

lemma s231_same_sum_t (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter (fun ω' => s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω').Holds x) ≤
      s235_pi n k m * (1 + ((k * m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) := by
  classical
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s235_pi n k m * (1 / 2 : ℝ) ^ (m - 1) := ⟨_, rfl⟩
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
  have hterm : ∀ ω' ∈ S,
      pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω').Holds x) ≤
        (if ω' = ω then s235_pi n k m else 0) + (if s235_E ω' = s235_E ω then c else 0) := by
    intro ω' hω'
    rw [hS] at hω'
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    by_cases he : ω' = ω
    · rw [he]
      simp only [↓reduceIte]
      have : pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω).Holds x) =
          s235_pi n k m := by
        rw [← s231_pr_spec (f := true) hω hk hm]; exact pr_congr fun x => and_self_iff
      linarith
    · simp only [he, ↓reduceIte, zero_add]
      by_cases hE : s235_E ω' = s235_E ω
      · simp only [hE, ↓reduceIte]; rw [hc]; exact s231_same_t hk hm hω h1 h2 hE he
      · simp only [hE, ↓reduceIte]; exact le_of_eq (s231_pair_zero_t hω h1 h2 hE)
  rw [← hS]
  calc ∑ ω' ∈ S, pr (1 / 2) (fun x => (s231_spec true ω).Holds x ∧ (s231_spec true ω').Holds x)
      ≤ ∑ ω' ∈ S, ((if ω' = ω then s235_pi n k m else 0) +
          (if s235_E ω' = s235_E ω then c else 0)) := Finset.sum_le_sum hterm
    _ = s235_pi n k m + ((S.filter fun ω' => s235_E ω' = s235_E ω).card : ℝ) * c := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ s235_pi n k m + ((k * m : ℕ) : ℝ) * c :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hc0)
    _ = _ := by rw [hc]; ring

/-- At most `k n` configurations with given `D` and `E₀`. -/
lemma s231_card_same_f (hk : 1 ≤ k) (κ F : Finset (Fin n))
    (T : Finset (Fin 4 → Finset (Fin n)))
    (hT : ∀ ω ∈ T, ω ∈ s062Cfg n (s235_sz k m) ∧ s235_D ω = κ ∧ ω 1 = F) :
    T.card ≤ k * n := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hκ : κ.card = k := by
    obtain ⟨h1, h2, -⟩ := hT ω₀ hω₀
    rw [← h2]; exact s235_card_D h1 hk
  have hmaps : ∀ ω ∈ T, (ω 2, ω 3) ∈ powersetCard 1 κ ×ˢ powersetCard 1 univ := by
    intro ω hω
    obtain ⟨h1, h2, -⟩ := hT ω hω
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, s235_card2 h1⟩,
      mem_powersetCard.2 ⟨subset_univ _, s235_card3 h1⟩⟩
    rw [← h2]; intro v hv; exact s235_mem_D.2 (Or.inr hv)
  have hinj : Set.InjOn (fun ω : Fin 4 → Finset (Fin n) => (ω 2, ω 3)) ↑T := by
    intro ω hω ω' hω' h
    obtain ⟨h1, h2, h3⟩ := hT ω (mem_coe.1 hω)
    obtain ⟨h1', h2', h3'⟩ := hT ω' (mem_coe.1 hω')
    have e := Prod.mk.inj h
    refine (s235_ext h1 h1' (h2'.trans h2.symm) ?_ e.1.symm e.2.symm).symm
    unfold s235_E; rw [h3, h3', e.2]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard, hκ, Nat.choose_one_right,
    Nat.choose_one_right, card_univ, Fintype.card_fin] at this
  exact this

lemma s231_same_sum_f (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter (fun ω' => s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧ (s231_spec false ω').Holds x) ≤
      s235_pi n k m * (1 + ((k * n : ℕ) : ℝ) *
        ((1 / 2 : ℝ) ^ (k + m - 2) / (1 - (1 / 2 : ℝ) ^ k))) := by
  classical
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hε := s229b_eps_pos hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s235_pi n k m *
      ((1 / 2 : ℝ) ^ (k + m - 2) / (1 - (1 / 2 : ℝ) ^ k)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = (s062Cfg n (s235_sz k m)).filter
      (fun ω' => s235_D ω' = s235_D ω) := ⟨_, rfl⟩
  have hωS : ω ∈ S := by rw [hS]; exact mem_filter.2 ⟨hω, rfl⟩
  have hcard : (S.filter fun ω' => ω' 1 = ω 1).card ≤ k * n :=
    s231_card_same_f (k := k) (m := m) hk (s235_D ω) (ω 1) _ fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      rw [hS] at h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact ⟨h3, h4, h2⟩
  have e1 : ∑ ω' ∈ S, (if ω' = ω then s235_pi n k m else 0) = s235_pi n k m := by
    rw [Finset.sum_ite_eq' S ω]; simp only [hωS, ↓reduceIte]
  have e2 : ∑ ω' ∈ S, (if ω' 1 = ω 1 then c else 0) =
      ((S.filter fun ω' => ω' 1 = ω 1).card : ℝ) * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ ω' ∈ S,
      pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧ (s231_spec false ω').Holds x) ≤
        (if ω' = ω then s235_pi n k m else 0) + (if ω' 1 = ω 1 then c else 0) := by
    intro ω' hω'
    rw [hS] at hω'
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    by_cases he : ω' = ω
    · rw [he]
      simp only [↓reduceIte]
      have : pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧ (s231_spec false ω).Holds x) =
          s235_pi n k m := by
        rw [← s231_pr_spec (f := false) hω hk hm]; exact pr_congr fun x => and_self_iff
      linarith
    · simp only [he, ↓reduceIte, zero_add]
      rw [hc]
      exact s231_same_f hk hm hn hω h1 h2 he
  rw [← hS]
  calc ∑ ω' ∈ S,
        pr (1 / 2) (fun x => (s231_spec false ω).Holds x ∧ (s231_spec false ω').Holds x)
      ≤ ∑ ω' ∈ S, ((if ω' = ω then s235_pi n k m else 0) +
          (if ω' 1 = ω 1 then c else 0)) := Finset.sum_le_sum hterm
    _ = s235_pi n k m + ((S.filter fun ω' => ω' 1 = ω 1).card : ℝ) * c := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ s235_pi n k m + ((k * n : ℕ) : ℝ) * c :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hc0)
    _ = _ := by rw [hc]; ring

/-- **The pairs with the same `D`.** -/
lemma s231_same_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) :
    ∑ ω' ∈ (s062Cfg n (s235_sz k m)).filter (fun ω' => s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m * (1 + s231_cS f n k m) := by
  cases f
  · simpa [s231_cS] using s231_same_sum_f hk hm hn hω
  · simpa [s231_cS] using s231_same_sum_t (n := n) hk hm hω

/-! ### The pairs with `i₀ < |D ∩ D'| < k` -/

/-- The sum of the bounds over the `κ` with `|D ∩ κ| = i`. -/
lemma s231_B_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m)) {i : ℕ} :
    ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s235_D ω ∩ κ).card = i), s231_B k m ω κ ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + m * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial)) := by
  classical
  have hε := s229b_eps_pos hk
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hsum : ∑ v ∈ univ \ s235_D ω, s235_w k ω v ≤ (n : ℝ) + m * 2 ^ (k + 1) := by
    calc ∑ v ∈ univ \ s235_D ω, s235_w k ω v ≤ ∑ v : Fin n, s235_w k ω v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => s235_w_nonneg k ω v
      _ ≤ ∑ v : Fin n, (1 + if v ∈ s235_E ω then (2 : ℝ) ^ (k + 1) else 0) :=
          Finset.sum_le_sum fun v _ => by
            unfold s235_w; split_ifs
            · linarith
            · linarith
      _ = (n : ℝ) + m * 2 ^ (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one,
            s235_card_E hω hm]
  have hmeet := s062_sum_meet_le (k := k) (i := i) (s235_D ω) (s235_card_D hω hk) (s235_w k ω)
    (s235_w_nonneg k ω)
  calc ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s235_D ω ∩ κ).card = i), s231_B k m ω κ
      = ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun κ => (s235_D ω ∩ κ).card = i),
          s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ∏ v ∈ κ \ s235_D ω, s235_w k ω v := by
        refine Finset.sum_congr rfl fun κ hκ => ?_
        unfold s231_B
        rw [(mem_filter.1 hκ).2]
        ring
    _ = s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
          ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun κ => (s235_D ω ∩ κ).card = i),
            ∏ v ∈ κ \ s235_D ω, s235_w k ω v := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hmeet.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hsum _) (by positivity)
        exact Finset.sum_nonneg fun v _ => s235_w_nonneg k ω v

/-- The event of a key `(κ, P, Q)`. -/
def s231_J (t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  (s229b_ind t.1).Pre x ∧ ∀ i ∈ t.2.2 ×ˢ (t.1 \ t.2.1), x i = false

/-- **`F_ω` and the event of a key.** -/
lemma s231_key_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) {κ : Finset (Fin n)} (hκ : κ.card = k)
    (hi : (s235_D ω ∩ κ).card < k) {p q : Fin n} (hp : p ∈ κ) (hq : q ∉ κ) :
    pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ s231_J (κ, {p}, {q}) x) ≤
      s231_B k m ω κ * ((if q ∈ s062U ω then 1 else 0) +
        (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k)) := by
  classical
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hε := s229b_eps_pos hk
  have hB := s231_B_nonneg (m := m) (ω := ω) hk κ
  have hc0 : 0 ≤ (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k) := by positivity
  by_cases hqU : q ∈ s062U ω
  · simp only [hqU, ↓reduceIte]
    have h := s231_close_pair (f := f) hk hm hω hκ hi ∅ ∅ (by simp; omega) (by simp) (by simp)
    simp only [card_empty, pow_zero, div_one, mul_one] at h
    refine le_trans (pr_mono hp0 hp1 fun x hx => ?_) (h.trans ?_)
    · exact ⟨hx.1, hx.2.1, fun i hi => absurd hi (notMem_empty _)⟩
    · change s231_B k m ω κ ≤ _
      nlinarith
  · simp only [hqU, ↓reduceIte, zero_add]
    have hQ : Disjoint ({q} : Finset (Fin n)) (s062U ω ∪ κ) := by
      rw [disjoint_singleton_left, mem_union]; tauto
    have hX : ({q} : Finset (Fin n)) ×ˢ (κ \ {p}) ⊆ {q} ×ˢ (s062U ω ∪ κ) :=
      product_subset_product subset_rfl (sdiff_subset.trans subset_union_right)
    have h := s231_close_pair (f := f) hk hm hω hκ hi {q} (({q} : Finset (Fin n)) ×ˢ (κ \ {p}))
      (by rw [card_singleton]; exact hn) hQ hX
    have hcard : (({q} : Finset (Fin n)) ×ˢ (κ \ {p})).card = k - 1 := by
      rw [card_product, card_singleton, one_mul, card_sdiff_of_subset (singleton_subset_iff.2 hp),
        hκ, card_singleton]
    rw [hcard, card_singleton, pow_one] at h
    exact h

lemma s231_closeA_total (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) (i0 : ℕ) :
    ∑ ω' ∈ ((s062Cfg n (s235_sz k m)).filter
            (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => ¬ s235_D ω' = s235_D ω),
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m * (s231_cM n k m * s229b_SA n k m i0) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hε := s229b_eps_pos hk
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = (1 / 2 : ℝ) ^ (k - 1) / (1 - (1 / 2 : ℝ) ^ k) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by rw [hc1]; positivity
  set C := s062Cfg n (s235_sz k m) with hC
  set N0 := (powersetCard k (univ : Finset (Fin n))).filter
    (fun κ => i0 < (s235_D ω ∩ κ).card ∧ (s235_D ω ∩ κ).card < k) with hN0
  set I := (N0 ×ˢ ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)))).filter
    (fun t => t.2.1 ∈ t.1 ∧ t.2.2 ∉ t.1) with hI
  set emb : Finset (Fin n) × Fin n × Fin n → Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
    fun t => (t.1, {t.2.1}, {t.2.2}) with hemb
  have hinj : Set.InjOn emb ↑I := by
    rintro ⟨κ, p, q⟩ - ⟨κ', p', q'⟩ - h
    simp only [hemb, Prod.mk.injEq, singleton_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  set T := (C.filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
      (fun ω' => ¬ s235_D ω' = s235_D ω) with hT
  have hclose := gsm_close_le (p := (1 / 2 : ℝ)) hp hp1 C (fun _ => (1 : ℝ))
    (fun ω' => (s231_spec f ω').Holds) (fun ω' => (s235_D ω', ω' 2, ω' 3)) (I.image emb)
    (fun _ => (1 : ℝ)) s231_J (s231_spec f ω).Holds T
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun ω' hω' => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have hc' := s235_card_D h3 hk
      obtain ⟨p', hp'⟩ := card_eq_one.1 (s235_card2 h3)
      obtain ⟨q', hq'⟩ := card_eq_one.1 (s235_card3 h3)
      refine mem_image.2 ⟨(s235_D ω', p', q'), mem_filter.2 ⟨mem_product.2
        ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc'⟩, not_le.1 h4, ?_⟩,
          mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, ?_, ?_⟩, by rw [hemb, hp', hq']⟩
      · have hle : (s235_D ω ∩ s235_D ω').card ≤ k := by
          rw [← s235_card_D hω hk]; exact card_le_card inter_subset_left
        refine lt_of_le_of_ne hle fun heq => h2 ?_
        have e1 : s235_D ω ∩ s235_D ω' = s235_D ω :=
          eq_of_subset_of_card_le inter_subset_left (by rw [heq, s235_card_D hω hk])
        have hsub : s235_D ω ⊆ s235_D ω' := by rw [← e1]; exact inter_subset_right
        exact (eq_of_subset_of_card_le hsub (by rw [hc', s235_card_D hω hk])).symm
      · exact s235_mem_D.2 (Or.inr (by rw [hp']; exact mem_singleton_self _))
      · intro hqD
        exact Finset.disjoint_left.1 (s235_disj_DE h3) hqD
          (s235_mem_E.2 (Or.inr (by rw [hq']; exact mem_singleton_self _))))
    (fun _ _ => zero_le_one)
    (fun κ' _ x => by
      have h := gsm_mult_of_card C (fun ω' => (s231_spec f ω').Holds)
        (fun ω' => (s235_D ω', ω' 2, ω' 3)) κ' (s231_J κ') 1 ?_ ?_ x
      · simpa using h
      · intro ω' hω' x hkey hG
        have hk1 : s235_D ω' = κ'.1 := congrArg Prod.fst hkey
        have hk2 : ω' 2 = κ'.2.1 := congrArg (fun t => t.2.1) hkey
        have hk3 : ω' 3 = κ'.2.2 := congrArg (fun t => t.2.2) hkey
        have := s231_key_event hω' hG
        unfold s231_J
        rw [← hk1, ← hk2, ← hk3]
        exact this
      · intro x _ T' hT' hTk
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨ka, hGa⟩ := hTk a ha
        obtain ⟨kb, hGb⟩ := hTk b hb
        have hab : (s235_D a, a 2, a 3) = (s235_D b, b 2, b 3) := ka.trans kb.symm
        simp only [Prod.mk.injEq] at hab
        exact s231_ext_key (hT' hb) (hT' ha) hGb hGa hab.1 hab.2.1 hab.2.2)
  -- the bound for one key
  have hkey : ∀ t ∈ I, pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ s231_J (emb t) x) ≤
      s231_B k m ω t.1 * ((if t.2.2 ∈ s062U ω then 1 else 0) + c1) := by
    rintro ⟨κ, p, q⟩ ht
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
    obtain ⟨h4, -⟩ := mem_product.1 h1
    obtain ⟨h5, h6⟩ := mem_filter.1 h4
    rw [hc1]
    exact s231_key_pair hk hm hn hω (mem_powersetCard.1 h5).2 h6.2 h2 h3
  have hBn : ∀ κ, 0 ≤ s231_B k m ω κ := fun κ => s231_B_nonneg hk κ
  -- the sum over the keys with a given `κ`
  have hinner : ∀ κ ∈ N0, ∑ pq ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)),
      (if pq.1 ∈ κ ∧ pq.2 ∉ κ then
        s231_B k m ω κ * ((if pq.2 ∈ s062U ω then 1 else 0) + c1) else 0) ≤
      s231_B k m ω κ * s231_cM n k m := by
    intro κ hκ
    have hκk : κ.card = k := (mem_powersetCard.1 (mem_filter.1 hκ).1).2
    calc ∑ pq ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)),
          (if pq.1 ∈ κ ∧ pq.2 ∉ κ then
            s231_B k m ω κ * ((if pq.2 ∈ s062U ω then 1 else 0) + c1) else 0)
        ≤ ∑ pq ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)),
            (if pq.1 ∈ κ then s231_B k m ω κ * ((if pq.2 ∈ s062U ω then 1 else 0) + c1)
              else 0) := by
          refine Finset.sum_le_sum fun pq _ => ?_
          have h0 : 0 ≤ s231_B k m ω κ * ((if pq.2 ∈ s062U ω then (1 : ℝ) else 0) + c1) :=
            mul_nonneg (hBn κ) (by split_ifs <;> linarith)
          by_cases h1 : pq.1 ∈ κ <;> by_cases h2 : pq.2 ∉ κ <;> simp [h1, h2, h0]
      _ = ∑ p ∈ κ, ∑ q : Fin n,
            s231_B k m ω κ * ((if q ∈ s062U ω then 1 else 0) + c1) := by
          rw [Finset.sum_product]
          refine ((Finset.sum_subset (subset_univ κ) ?_).symm).trans ?_
          · intro x _ hx; simp [hx]
          · exact Finset.sum_congr rfl fun p hp => by simp [hp]
      _ = s231_B k m ω κ * s231_cM n k m := by
          have hq : ∑ q : Fin n, s231_B k m ω κ * ((if q ∈ s062U ω then 1 else 0) + c1) =
              s231_B k m ω κ * (((k + m : ℕ) : ℝ) + (n : ℝ) * c1) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
              Fintype.card_fin, mul_one, s235_card_U hω hk hm]
          rw [Finset.sum_congr rfl fun p _ => hq, Finset.sum_const, nsmul_eq_mul, hκk]
          unfold s231_cM
          rw [← hc1]; ring
  have hcM0 : 0 ≤ s231_cM n k m := by
    unfold s231_cM
    rw [← hc1]; positivity
  calc ∑ ω' ∈ T, pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x)
      = ∑ ω' ∈ T, (fun _ => (1 : ℝ)) ω' *
          pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) :=
        Finset.sum_congr rfl fun _ _ => (one_mul _).symm
    _ ≤ ∑ κ' ∈ I.image emb, (fun _ => (1 : ℝ)) κ' *
          pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ s231_J κ' x) := hclose
    _ = ∑ t ∈ I, pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ s231_J (emb t) x) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun _ _ => one_mul _
    _ ≤ ∑ t ∈ I, s231_B k m ω t.1 * ((if t.2.2 ∈ s062U ω then 1 else 0) + c1) :=
        Finset.sum_le_sum hkey
    _ = ∑ κ ∈ N0, ∑ pq ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)),
          (if pq.1 ∈ κ ∧ pq.2 ∉ κ then
            s231_B k m ω κ * ((if pq.2 ∈ s062U ω then 1 else 0) + c1) else 0) := by
        rw [hI, Finset.sum_filter, Finset.sum_product]
    _ ≤ ∑ κ ∈ N0, s231_B k m ω κ * s231_cM n k m := Finset.sum_le_sum hinner
    _ = s231_cM n k m * ∑ κ ∈ N0, s231_B k m ω κ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = s231_cM n k m * ∑ i ∈ Finset.Ioo i0 k, ∑ κ ∈ N0 with (s235_D ω ∩ κ).card = i,
          s231_B k m ω κ := by
        rw [Finset.sum_fiberwise_of_maps_to (g := fun κ => (s235_D ω ∩ κ).card) fun κ hκ =>
          Finset.mem_Ioo.2 (mem_filter.1 hκ).2]
    _ ≤ s231_cM n k m * ∑ i ∈ Finset.Ioo i0 k,
          (s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ((k.choose i : ℝ) * (((n : ℝ) + m * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hcM0
        refine le_trans ?_ (s231_B_sum hk hm hω)
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ _ _ => hBn κ
        obtain ⟨h1, h2⟩ := mem_filter.1 hκ
        exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
    _ = _ := by
        unfold s229b_SA
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **The second moment of `Y` at a fixed size** (Lemma 3). -/
theorem s231_second (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m + 1 ≤ n) (i0 : ℕ) :
    ex (1 / 2) (fun x => s231_Y f n k m x ^ 2) ≤
      ((s062Cfg n (s235_sz k m)).card : ℝ) *
        (s235_pi n k m * (1 + s231_cS f n k m + s231_cM n k m * s229b_SA n k m i0) +
          s235_pi n k m ^ 2 * (2 * s235_KF n k m i0)) := by
  classical
  unfold s231_Y
  rw [gsm_ex_W_sq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ω hω => ?_
  have e : ∑ ω' ∈ s062Cfg n (s235_sz k m), (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) =
      ∑ ω' ∈ s062Cfg n (s235_sz k m),
        pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) :=
    Finset.sum_congr rfl fun _ _ => by simp
  rw [e, ← Finset.sum_filter_add_sum_filter_not (s062Cfg n (s235_sz k m))
    (fun ω' => (s235_D ω ∩ s235_D ω').card ≤ i0),
    ← Finset.sum_filter_add_sum_filter_not
      ((s062Cfg n (s235_sz k m)).filter (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0))
      (fun ω' => s235_D ω' = s235_D ω)]
  have h1 := s231_far_sum (f := f) hk hm hω i0
  have h2 := s231_closeA_total (f := f) hk hm hn hω i0
  have h3 : ∑ ω' ∈ ((s062Cfg n (s235_sz k m)).filter
        (fun ω' => ¬ (s235_D ω ∩ s235_D ω').card ≤ i0)).filter
          (fun ω' => s235_D ω' = s235_D ω),
      pr (1 / 2) (fun x => (s231_spec f ω).Holds x ∧ (s231_spec f ω').Holds x) ≤
      s235_pi n k m * (1 + s231_cS f n k m) := by
    refine le_trans ?_ (s231_same_sum hk hm (by omega) hω)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' hω' => ?_)
      fun _ _ _ => pr_nonneg (by norm_num) (by norm_num) _
    obtain ⟨h1, h2⟩ := mem_filter.1 hω'
    exact mem_filter.2 ⟨(mem_filter.1 h1).1, h2⟩
  linarith

end second

end Modal.S231
