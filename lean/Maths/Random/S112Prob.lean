import Maths.Random.S112Map

/-!
# S112, part 3: the failure event is unlikely

For the construction of `Maths/Random/S112Frame.lean`, given an independent-set candidate `S`
(`k` points) and a disjoint class `a` (`c` points), with lower bounds `ℓ` for the blocks
`R_t` (`t ∈ T'`) and `ℓ0` for the big block `R0`:

`s112_pr_fail`: `P(Fail) ≤ s112eps n m k c ℓ ℓ0` at `p = 1/2`, through two stages of
conditioning (`s059_stage`): first on the arrows into `a` (which fix `z = Z(a) \ (S ∪ a)`),
then on the arrows from `a` into the blocks of the points `t` with `c ↛ t` and from `S` into
`R0 \ z` (which fix the pools and `Rs`). `s112_dep_Fail`: the failure event does not read the
arrows into `S`, as `s059_present_of_W''` requires.
-/

namespace Modal.Random

open Finset

variable {m n : ℕ} (P : S112D m)

/-! ## Dependencies -/

/-- The coordinates fixed in stage 2. -/
def s112K2 (w : ℕ) (S a z : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | (i.1 ∈ a ∧ ∃ t, P.fc t = false ∧ i.2 ∈ s112base P w S a z t) ∨
    (i.1 ∈ S ∧ i.2 ∈ s112R0 m w S a \ z)}

/-- The coordinates read by stage 2. -/
def s112KF (w : ℕ) (S a z : Finset (Fin n)) (β : Fin m → Finset (Fin n))
    (ρ : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | (∃ t ∈ s112T' P, i.1 ∈ (if P.fc t then univ else aᶜ) ∧ i.2 ∈ β t) ∨
    (i.1 ∉ S ∧ i.2 ∈ ρ) ∨ (i.1 ∉ S ∧ i.2 ∈ s112R0 m w S a \ z)}

variable {P}

lemma s112_dep_F2 (w : ℕ) (S a z : Finset (Fin n)) (β : Fin m → Finset (Fin n))
    (ρ : Finset (Fin n)) : DependsOn (s112F2 P w S a z β ρ) (s112KF P w S a z β ρ) := by
  intro x y h
  unfold s112F2
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine exists_congr fun t => and_congr_right fun ht => ?_
    exact s059_dep_exNoSee _ _ x y fun i hi => h i (Or.inl ⟨t, ht, hi.1, hi.2⟩)
  · refine and_congr_right fun _ => ?_
    exact s059_dep_exNoSee _ _ x y fun i hi =>
      h i (Or.inr (Or.inl ⟨mem_compl.1 hi.1, hi.2⟩))
  · exact s059_dep_exNoSee _ _ x y fun i hi =>
      h i (Or.inr (Or.inr ⟨mem_compl.1 hi.1, (mem_sdiff.1 hi.2).1⟩))

lemma s112_dep_g2 {w : ℕ} {S a z : Finset (Fin n)} {x y : Fin n × Fin n → Bool}
    (h : ∀ i ∈ s112K2 P w S a z, x i = y i) :
    s112g2 P w S a z x = s112g2 P w S a z y := by
  unfold s112g2
  congr 1
  · funext t
    unfold s112pool
    split_ifs with hf
    · rfl
    · refine filter_congr fun u hu => ?_
      simp only [s112NF]
      exact forall₂_congr fun v hv => by
        rw [h (v, u) (Or.inl ⟨hv, t, by simpa using hf, hu⟩)]
  · unfold s112Rs
    exact filter_congr fun u hu => forall₂_congr fun v hv => by
      rw [h (v, u) (Or.inr ⟨hv, hu⟩)]

lemma s112_dep_F1 {w : ℕ} {S a z : Finset (Fin n)} :
    DependsOn (s112F1 P w S a z) {i | i.2 ∉ S ∪ a} := by
  intro x y h
  have hD : ∀ i : Fin n × Fin n, i.2 ∈ (S ∪ a)ᶜ → x i = y i := fun i hi => h i (mem_compl.1 hi)
  have hR0 : s112R0 m w S a ⊆ (S ∪ a)ᶜ := s112_R0_sub
  have hg : s112g2 P w S a z x = s112g2 P w S a z y := by
    refine s112_dep_g2 fun i hi => hD i ?_
    rcases hi with ⟨-, t, -, ht⟩ | ⟨-, ht⟩
    · exact s112_R_sub t (s112_base_sub t ht)
    · exact hR0 (mem_sdiff.1 ht).1
  unfold s112F1
  rw [hg]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · exact s059_dep_exNoSee _ _ x y fun i hi => hD i (hR0 (mem_inter.1 hi.2).1)
  · exact s059_dep_exNoSee _ _ x y fun i hi => hD i (hR0 (mem_sdiff.1 hi.2).1)
  · refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [filter_congr (s := s112base P w S a z t) (q := fun v => ∀ u ∈ a, y (u, v) = false)
      fun v hv => forall₂_congr fun u _ => by
        rw [hD (u, v) (s112_R_sub t (s112_base_sub t hv))]]
  · refine and_congr_right fun _ => ?_
    rw [filter_congr (s := s112R0 m w S a \ z) (q := fun v => ∀ u ∈ S, y (u, v) = false)
      fun v hv => forall₂_congr fun u _ => by rw [hD (u, v) (hR0 (mem_sdiff.1 hv).1)]]
  · refine s112_dep_F2 w S a z _ _ x y fun i hi => hD i ?_
    rcases hi with ⟨t, -, -, ht⟩ | ⟨-, ht⟩ | ⟨-, ht⟩
    · exact s112_pool_sub_compl t ht
    · exact hR0 (mem_sdiff.1 (filter_subset _ _ ht)).1
    · exact hR0 (mem_sdiff.1 ht).1

lemma s112_dep_Dev (R a : Finset (Fin n)) : DependsOn (s112Dev R a) {i | i.2 ∈ a} := by
  intro x y h
  unfold s112Dev
  rw [filter_congr (s := R) (q := fun u => ∀ v ∈ a, y (u, v) = false)
    fun u _ => forall₂_congr fun v hv => by rw [h (u, v) hv]]

/-- The failure event does not read the arrows into `S`. -/
lemma s112_dep_Fail (w : ℕ) (S a : Finset (Fin n)) (had : Disjoint a S) :
    DependsOn (s112Fail P w S a) {i : Fin n × Fin n | i.2 ∈ S}ᶜ := by
  intro x y h
  have ha : ∀ i ∈ {i : Fin n × Fin n | i.2 ∈ a}, x i = y i := fun i hi =>
    h i fun hiS => Finset.disjoint_left.1 had hi hiS
  have hQ : s055Qa S a x = s055Qa S a y := s055_dep_Qa S a ha
  unfold s112Fail
  rw [hQ]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · exact s059_dep_exNoSee _ _ x y fun i hi => ha i hi.2
  · exact exists_congr fun t => and_congr_right fun _ => s112_dep_Dev _ _ x y ha
  · exact s112_dep_Dev _ _ x y ha
  · exact s112_dep_F1 x y fun i hi => h i fun hS =>
      hi (mem_union_left _ hS)

/-! ## Probability bounds -/

lemma s112_T'_card : ((s112T' P).card : ℝ) ≤ m := by
  have := card_le_univ (s112T' P); rw [Fintype.card_fin] at this; exact_mod_cast this

lemma s112_card_le_n (U : Finset (Fin n)) : (U.card : ℝ) ≤ n := by
  have := card_le_univ U; rw [Fintype.card_fin] at this; exact_mod_cast this

lemma s112_pr_exists_le {κ : Type*} (s : Finset κ) (A : κ → (Fin n × Fin n → Bool) → Prop)
    {e : ℝ} (he : ∀ j ∈ s, pr (1 / 2) (A j) ≤ e) :
    pr (1 / 2) (fun x => ∃ j ∈ s, A j x) ≤ s.card * e :=
  (pr_exists_le (by norm_num) (by norm_num) s A).trans ((Finset.sum_le_sum he).trans (by simp))

lemma s112_pr_noSee (U T : Finset (Fin n)) {X : ℝ} (hX : X ≤ T.card) :
    pr (1 / 2) (fun x => ∃ u ∈ U, ¬ s055Sees x u T) ≤ n * (1 / 2 : ℝ) ^ X := by
  have := s059_pr_exists_noSee (p := 1 / 2) (by norm_num) (by norm_num) U T hX
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
  exact this.trans (mul_le_mul_of_nonneg_right (s112_card_le_n U) (by positivity))

/-- Stage 2. -/
lemma s112_pr_F2 {w : ℕ} {S a z : Finset (Fin n)} {β : Fin m → Finset (Fin n)}
    {ρ : Finset (Fin n)} {X1 X2 X3 : ℝ} (hβ : ∀ t ∈ s112T' P, X1 ≤ (β t).card)
    (hρ : P.r.isSome = true → X2 ≤ ρ.card)
    (hA : X3 ≤ ((s112R0 m w S a \ z) \ (if P.r.isSome then ρ else ∅)).card) :
    pr (1 / 2) (s112F2 P w S a z β ρ) ≤
      m * (n * (1 / 2 : ℝ) ^ X1) + n * (1 / 2 : ℝ) ^ X2 + n * (1 / 2 : ℝ) ^ X3 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h1 : pr (1 / 2) (fun x => ∃ t ∈ s112T' P, ∃ u ∈ (if P.fc t then univ else aᶜ),
      ¬ s055Sees x u (β t)) ≤ m * (n * (1 / 2 : ℝ) ^ X1) := by
    refine (s112_pr_exists_le _ _ fun t ht => s112_pr_noSee _ _ (hβ t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right s112_T'_card (by positivity)
  have h2 : pr (1 / 2) (fun x => P.r.isSome = true ∧ ∃ u ∈ Sᶜ, ¬ s055Sees x u ρ) ≤
      n * (1 / 2 : ℝ) ^ X2 := by
    by_cases hr : P.r.isSome = true
    · exact (pr_mono hp hp1 fun x hx => hx.2).trans (s112_pr_noSee _ _ (hρ hr))
    · refine (pr_mono hp hp1 (B := fun _ => False) fun x hx => hr hx.1).trans ?_
      rw [pr_false]; positivity
  have h3 := s112_pr_noSee (n := n) Sᶜ _ hA
  have o1 := pr_or_le hp hp1 (fun x => ∃ t ∈ s112T' P, ∃ u ∈ (if P.fc t then univ else aᶜ),
      ¬ s055Sees x u (β t))
    (fun x => (P.r.isSome = true ∧ ∃ u ∈ Sᶜ, ¬ s055Sees x u ρ) ∨
      (∃ u ∈ Sᶜ, ¬ s055Sees x u ((s112R0 m w S a \ z) \ (if P.r.isSome then ρ else ∅))))
  have o2 := pr_or_le hp hp1 (fun x => P.r.isSome = true ∧ ∃ u ∈ Sᶜ, ¬ s055Sees x u ρ)
    (fun x => ∃ u ∈ Sᶜ, ¬ s055Sees x u ((s112R0 m w S a \ z) \ (if P.r.isSome then ρ else ∅)))
  unfold s112F2
  linarith

/-! ## Stage 1 -/

/-- `R ∩ z` has about `|R| t` points. -/
def s112Sz (R z : Finset (Fin n)) (t : ℝ) : Prop :=
  1 / 2 * (R.card * t) < (R ∩ z).card ∧ ((R ∩ z).card : ℝ) < 3 / 2 * (R.card * t)

lemma s112_card_sdiff (R z : Finset (Fin n)) :
    ((R \ z).card : ℝ) = R.card - (R ∩ z).card := by
  have h := card_sdiff_add_card_inter R z
  have : ((R \ z).card : ℝ) + (R ∩ z).card = R.card := by exact_mod_cast h
  linarith

lemma s112_sdiff_ge {R z : Finset (Fin n)} {t ℓ : ℝ} (ht : t ≤ 1 / 2) (hℓ : ℓ ≤ R.card)
    (h : s112Sz R z t) : ℓ * (1 - 3 / 2 * t) ≤ (R \ z).card := by
  rw [s112_card_sdiff]
  have := mul_le_mul_of_nonneg_right hℓ (by linarith : (0 : ℝ) ≤ 1 - 3 / 2 * t)
  linarith [h.2]

lemma s112_base_ge {w : ℕ} {S a z : Finset (Fin n)} {t ℓ : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hl : 0 ≤ ℓ) (τ : Fin m) (hℓ : ℓ ≤ (s112R w S a τ).card) (h : s112Sz (s112R w S a τ) z t) :
    ℓ * t / 2 ≤ (s112base P w S a z τ).card := by
  have h1 := mul_le_mul_of_nonneg_right hℓ ht0
  unfold s112base
  split_ifs
  · have := s112_sdiff_ge ht hℓ h
    have h2 : ℓ * t / 2 ≤ ℓ * (1 - 3 / 2 * t) := by nlinarith
    linarith
  · linarith [h.1]

/-- The bound of stage 1. -/
noncomputable def s112eps1 (n m : ℕ) (k t s ℓ ℓ0 : ℝ) : ℝ :=
  n * (1 / 2 : ℝ) ^ (ℓ0 * t / 2) + k * (1 / 2 : ℝ) ^ (ℓ0 * (1 - 3 / 2 * t)) +
    m * (8 / (ℓ * t ^ 2)) + 144 / (ℓ0 * (1 - 3 / 2 * t) * s) +
    (m * (n * (1 / 2 : ℝ) ^ (ℓ * t ^ 2 / 4)) +
      n * (1 / 2 : ℝ) ^ (11 / 12 * (ℓ0 * (1 - 3 / 2 * t)) * s) +
      n * (1 / 2 : ℝ) ^ (ℓ0 * (1 - 3 / 2 * t) * (1 - 13 / 12 * s)))

lemma s112_pool_filter {w : ℕ} {S a z : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    {τ : Fin m} (hf : P.fc τ = false) :
    s112pool P w S a z x τ =
      (s112base P w S a z τ).filter fun v => ∀ u ∈ a, x (u, v) = false := by
  unfold s112pool
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rfl

lemma s112_pool_true {w : ℕ} {S a z : Finset (Fin n)} {x : Fin n × Fin n → Bool}
    {τ : Fin m} (hf : P.fc τ = true) : s112pool P w S a z x τ = s112base P w S a z τ := by
  unfold s112pool; simp [hf]

lemma s112_inv_le {B ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (hb : ℓ * t / 2 ≤ B) :
    1 / ((1 / 2 : ℝ) ^ 2 * (B * t)) ≤ 8 / (ℓ * t ^ 2) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hb ht.le
  nlinarith

set_option maxHeartbeats 1000000 in
-- long chains of real inequalities (linarith, nlinarith)
theorem s112_pr_F1 {w : ℕ} {S a z : Finset (Fin n)} {ℓ ℓ0 : ℝ} (hℓ : 0 < ℓ) (hℓ0 : 0 < ℓ0)
    (hc : 1 ≤ a.card) (hk : 1 ≤ S.card)
    (hRt : ∀ τ ∈ s112T' P, ℓ ≤ (s112R w S a τ).card ∧
      s112Sz (s112R w S a τ) z ((1 - 1 / 2 : ℝ) ^ a.card))
    (hR0 : ℓ0 ≤ (s112R0 m w S a).card ∧ s112Sz (s112R0 m w S a) z ((1 - 1 / 2 : ℝ) ^ a.card)) :
    pr (1 / 2) (s112F1 P w S a z) ≤ s112eps1 n m S.card ((1 - 1 / 2 : ℝ) ^ a.card)
      ((1 - 1 / 2 : ℝ) ^ S.card) ℓ ℓ0 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set t : ℝ := (1 - 1 / 2 : ℝ) ^ a.card with htdef
  set s : ℝ := (1 - 1 / 2 : ℝ) ^ S.card with hsdef
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [htdef]; calc (1 - 1 / 2 : ℝ) ^ a.card ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ = 1 / 2 := by norm_num
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef]; calc (1 - 1 / 2 : ℝ) ^ S.card ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  set R0 := s112R0 m w S a with hR0def
  set Y : ℝ := ℓ0 * (1 - 3 / 2 * t) with hYdef
  have hY0 : 0 < Y := mul_pos hℓ0 (by linarith)
  have hRz : Y ≤ ((R0 \ z).card : ℝ) := s112_sdiff_ge ht2 hR0.1 hR0.2
  have hRz0 : (0 : ℝ) < (R0 \ z).card := lt_of_lt_of_le hY0 hRz
  -- the events
  set EA : (Fin n × Fin n → Bool) → Prop := fun x =>
    ∃ u ∈ (univ : Finset (Fin n)), ¬ s055Sees x u (R0 ∩ z) with hEA
  set EB : (Fin n × Fin n → Bool) → Prop := fun x => ∃ u ∈ S, ¬ s055Sees x u (R0 \ z)
    with hEB
  set EC : (Fin n × Fin n → Bool) → Prop := fun x =>
    ∃ τ ∈ (s112T' P).filter (fun t => P.fc t = false),
      1 / 2 * ((s112base P w S a z τ).card * t) ≤
        |(((s112base P w S a z τ).filter fun v => ∀ u ∈ a, x (u, v) = false).card : ℝ) -
          (s112base P w S a z τ).card * t| with hEC
  set ED : (Fin n × Fin n → Bool) → Prop := fun x => P.r.isSome = true ∧
      1 / 12 * ((R0 \ z).card * s) ≤
        |(((R0 \ z).filter fun v => ∀ u ∈ S, x (u, v) = false).card : ℝ) -
          (R0 \ z).card * s| with hED
  set G2 : (Fin m → Finset (Fin n)) × Finset (Fin n) → Prop := fun v =>
    (∀ τ ∈ s112T' P, v.1 τ ⊆ s112base P w S a z τ ∧ ℓ * t ^ 2 / 4 ≤ (v.1 τ).card) ∧
      v.2 ⊆ R0 \ z ∧ (P.r.isSome = true → 11 / 12 * ((R0 \ z).card * s) < v.2.card ∧
        (v.2.card : ℝ) < 13 / 12 * ((R0 \ z).card * s)) with hG2
  set EE : (Fin n × Fin n → Bool) → Prop := fun x => G2 (s112g2 P w S a z x) ∧
    s112F2 P w S a z (s112g2 P w S a z x).1 (s112g2 P w S a z x).2 x with hEE
  have hincl : ∀ x, s112F1 P w S a z x → EA x ∨ EB x ∨ EC x ∨ ED x ∨ EE x := by
    intro x hx
    rcases hx with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hC : EC x
      · exact Or.inr (Or.inr (Or.inl hC))
      by_cases hD : ED x
      · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨?_, filter_subset _ _, ?_⟩, h⟩)))
      · intro τ hτ
        refine ⟨s112_pool_sub_base τ, ?_⟩
        have hb := s112_base_ge (P := P) (z := z) ht0.le ht2 hℓ.le τ (hRt τ hτ).1 (hRt τ hτ).2
        by_cases hf : P.fc τ = true
        · change ℓ * t ^ 2 / 4 ≤ (s112pool P w S a z x τ).card
          rw [s112_pool_true hf]
          have : ℓ * t ^ 2 / 4 ≤ ℓ * t / 2 := by
            have : ℓ * t * t ≤ ℓ * t * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            nlinarith
          linarith
        · simp only [Bool.not_eq_true] at hf
          change ℓ * t ^ 2 / 4 ≤ (s112pool P w S a z x τ).card
          rw [s112_pool_filter hf]
          have hn : ¬ (1 / 2 * ((s112base P w S a z τ).card * t) ≤
              |(((s112base P w S a z τ).filter fun v => ∀ u ∈ a, x (u, v) = false).card : ℝ) -
                (s112base P w S a z τ).card * t|) := fun h' =>
            hC ⟨τ, mem_filter.2 ⟨hτ, hf⟩, h'⟩
          have := (s059_dev_le hn).1
          have h3 := mul_le_mul_of_nonneg_right hb ht0.le
          nlinarith
      · intro hr
        have hn : ¬ (1 / 12 * ((R0 \ z).card * s) ≤
            |(((R0 \ z).filter fun v => ∀ u ∈ S, x (u, v) = false).card : ℝ) -
              (R0 \ z).card * s|) := fun h' => hD ⟨hr, h'⟩
        have := s059_dev_le hn
        constructor
        · change 11 / 12 * ((R0 \ z).card * s) < (s112Rs (m := m) w S a z x).card
          unfold s112Rs; linarith [this.1]
        · change ((s112Rs (m := m) w S a z x).card : ℝ) < 13 / 12 * ((R0 \ z).card * s)
          unfold s112Rs; linarith [this.2]
  -- bounds
  have hA : pr (1 / 2) EA ≤ n * (1 / 2 : ℝ) ^ (ℓ0 * t / 2) := by
    refine s112_pr_noSee _ _ ?_
    have := hR0.2.1
    have := mul_le_mul_of_nonneg_right hR0.1 ht0.le
    linarith
  have hB : pr (1 / 2) EB ≤ S.card * (1 / 2 : ℝ) ^ Y := by
    have := s059_pr_exists_noSee (p := 1 / 2) (by norm_num) (by norm_num) S (R0 \ z) hRz
    rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
  have hC : pr (1 / 2) EC ≤ m * (8 / (ℓ * t ^ 2)) := by
    refine (s112_pr_exists_le (e := 8 / (ℓ * t ^ 2)) _ _ fun τ hτ => ?_).trans ?_
    · have hτ' := (mem_filter.1 hτ).1
      have hb := s112_base_ge (P := P) (z := z) ht0.le ht2 hℓ.le τ (hRt τ hτ').1 (hRt τ hτ').2
      have hμ : 0 < ((s112base P w S a z τ).card : ℝ) * (1 - 1 / 2) ^ a.card :=
        mul_pos (lt_of_lt_of_le (by positivity) hb) ht0
      exact (s059_dev_cols hp hp1 _ a (δ := 1 / 2) (by norm_num) hμ).trans
        (s112_inv_le hℓ ht0 hb)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Nat.cast_le.2 (card_filter_le _ _)).trans s112_T'_card
  have hD : pr (1 / 2) ED ≤ 144 / (Y * s) := by
    by_cases hr : P.r.isSome = true
    · refine (pr_mono hp hp1 fun x hx => hx.2).trans ?_
      have hμ : 0 < ((R0 \ z).card : ℝ) * (1 - 1 / 2) ^ S.card := mul_pos hRz0 hs0
      refine (s059_dev_cols hp hp1 _ S (δ := 1 / 12) (by norm_num) hμ).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hRz hs0.le
      nlinarith
    · refine (pr_mono hp hp1 (B := fun _ => False) fun x hx => hr hx.1).trans ?_
      rw [pr_false]; positivity
  set ε2 : ℝ := m * (n * (1 / 2 : ℝ) ^ (ℓ * t ^ 2 / 4)) +
      n * (1 / 2 : ℝ) ^ (11 / 12 * Y * s) + n * (1 / 2 : ℝ) ^ (Y * (1 - 13 / 12 * s))
    with hε2
  have hE : pr (1 / 2) EE ≤ ε2 := by
    refine s059_stage hp hp1 (K := s112K2 P w S a z) (s112g2 P w S a z)
      (fun x y h => s112_dep_g2 h) G2 (fun v => s112F2 P w S a z v.1 v.2) ?_
      (by positivity) ?_
    · intro v hv
      refine (s112_dep_F2 w S a z v.1 v.2).mono ?_
      intro i hi hK
      have hWB : ∀ τ, i.2 ∈ s112base P w S a z τ → i.2 ∈ s112W w τ := fun τ h =>
        (mem_sdiff.1 (s112_base_sub τ h)).1
      have hBg : i.2 ∈ R0 \ z → i.2 ∈ s112Big m w := fun h =>
        (mem_sdiff.1 (mem_sdiff.1 h).1).1
      rcases hi with ⟨τ, hτ, hu, hv'⟩ | ⟨hu, hv'⟩ | ⟨hu, hv'⟩ <;>
        rcases hK with ⟨ha, t', hf, hb⟩ | ⟨hS, hR⟩
      · have hb1 := hWB τ ((hv.1 τ hτ).1 hv')
        have hτt : τ = t' := by
          by_contra hne
          exact Finset.disjoint_left.1 (s112_W_disj hne) hb1 (hWB t' hb)
        subst hτt
        simp only [hf, Bool.false_eq_true, ↓reduceIte, mem_compl] at hu
        exact hu ha
      · exact Finset.disjoint_left.1 (s112_W_Big_disj τ) (hWB τ ((hv.1 τ hτ).1 hv')) (hBg hR)
      · exact Finset.disjoint_left.1 (s112_W_Big_disj t') (hWB t' hb) (hBg (hv.2.1 hv'))
      · exact hu hS
      · exact Finset.disjoint_left.1 (s112_W_Big_disj t') (hWB t' hb) (hBg hv')
      · exact hu hS
    · intro v hv
      obtain ⟨hv1, hv2, hv3⟩ := hv
      refine s112_pr_F2 (fun τ hτ => (hv1 τ hτ).2) (fun hr => ?_) ?_
      · have := (hv3 hr).1
        have := mul_le_mul_of_nonneg_right hRz hs0.le
        nlinarith
      · have hs13 : 0 ≤ 1 - 13 / 12 * s := by linarith
        by_cases hr : P.r.isSome = true
        · simp only [hr, ↓reduceIte]
          have e := s112_card_sdiff (R0 \ z) v.2
          rw [inter_eq_right.2 hv2] at e
          rw [e]
          have := (hv3 hr).2
          have := mul_le_mul_of_nonneg_right hRz hs13
          nlinarith
        · simp only [hr, Bool.false_eq_true, ↓reduceIte, sdiff_empty]
          have : Y * (1 - 13 / 12 * s) ≤ Y := by nlinarith
          linarith
  have hm := pr_mono hp hp1 hincl
  have o1 := pr_or_le hp hp1 EA (fun x => EB x ∨ EC x ∨ ED x ∨ EE x)
  have o2 := pr_or_le hp hp1 EB (fun x => EC x ∨ ED x ∨ EE x)
  have o3 := pr_or_le hp hp1 EC (fun x => ED x ∨ EE x)
  have o4 := pr_or_le hp hp1 ED EE
  have e : s112eps1 n m S.card t s ℓ ℓ0 = n * (1 / 2 : ℝ) ^ (ℓ0 * t / 2) +
      S.card * (1 / 2 : ℝ) ^ Y + m * (8 / (ℓ * t ^ 2)) + 144 / (Y * s) + ε2 := by
    simp only [s112eps1, hYdef, hε2]
  rw [e]
  linarith

/-! ## The failure event -/

/-- The bound for the failure event (`t = 2^{-c}`, `s = 2^{-k}`). -/
noncomputable def s112eps (n m k c : ℕ) (ℓ ℓ0 : ℝ) : ℝ :=
  (k + c) * (1 / 2 : ℝ) ^ c + m * (4 / (ℓ * (1 / 2 : ℝ) ^ c)) + 4 / (ℓ0 * (1 / 2 : ℝ) ^ c) +
    s112eps1 n m k ((1 / 2 : ℝ) ^ c) ((1 / 2 : ℝ) ^ k) ℓ ℓ0

lemma s112_filter_eq {S a R : Finset (Fin n)} (hR : R ⊆ (S ∪ a)ᶜ) (x : Fin n × Fin n → Bool) :
    R.filter (fun u => ∀ v ∈ a, x (u, v) = false) = R ∩ s055Qa S a x := by
  ext u
  simp only [mem_filter, mem_inter, s055Qa]
  constructor
  · rintro ⟨hu, h⟩; exact ⟨hu, hR hu, h⟩
  · rintro ⟨hu, -, h⟩; exact ⟨hu, h⟩

lemma s112_Sz_of {S a R : Finset (Fin n)} (hR : R ⊆ (S ∪ a)ᶜ) {x : Fin n × Fin n → Bool}
    (h : ¬ s112Dev R a x) : s112Sz R (s055Qa S a x) ((1 - 1 / 2 : ℝ) ^ a.card) := by
  unfold s112Dev at h
  have := s059_dev_le h
  rw [s112_filter_eq hR] at this
  constructor <;> linarith [this.1, this.2]

set_option maxHeartbeats 1000000 in
-- long chains of real inequalities (linarith, nlinarith)
/-- **The failure event is unlikely**: `P(Fail) ≤ s112eps n m k c ℓ ℓ0` at `p = 1/2`. -/
theorem s112_pr_fail {w : ℕ} (S a : Finset (Fin n)) {ℓ ℓ0 : ℝ} (hℓ : 0 < ℓ) (hℓ0 : 0 < ℓ0)
    (hc : 1 ≤ a.card) (hk : 1 ≤ S.card)
    (hRt : ∀ τ ∈ s112T' P, ℓ ≤ (s112R w S a τ).card) (hR0 : ℓ0 ≤ (s112R0 m w S a).card) :
    pr (1 / 2) (s112Fail P w S a) ≤ s112eps n m S.card a.card ℓ ℓ0 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  set t : ℝ := (1 - 1 / 2 : ℝ) ^ a.card with htdef
  set s : ℝ := (1 - 1 / 2 : ℝ) ^ S.card with hsdef
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [htdef]; calc (1 - 1 / 2 : ℝ) ^ a.card ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
      _ = 1 / 2 := by norm_num
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef]; calc (1 - 1 / 2 : ℝ) ^ S.card ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  set G1 : Finset (Fin n) → Prop := fun z =>
    (∀ τ ∈ s112T' P, s112Sz (s112R w S a τ) z t) ∧ s112Sz (s112R0 m w S a) z t with hG1
  set E0 : (Fin n × Fin n → Bool) → Prop := fun x => ∃ u ∈ S ∪ a, ¬ s055Sees x u a with hE0
  set E1 : (Fin n × Fin n → Bool) → Prop := fun x =>
    ∃ τ ∈ s112T' P, s112Dev (s112R w S a τ) a x with hE1
  set E2 : (Fin n × Fin n → Bool) → Prop := fun x => s112Dev (s112R0 m w S a) a x with hE2
  set E3 : (Fin n × Fin n → Bool) → Prop := fun x =>
    G1 (s055Qa S a x) ∧ s112F1 P w S a (s055Qa S a x) x with hE3
  have hincl : ∀ x, s112Fail P w S a x → E0 x ∨ E1 x ∨ E2 x ∨ E3 x := by
    intro x hx
    rcases hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · by_cases h1 : E1 x
      · exact Or.inr (Or.inl h1)
      by_cases h2 : E2 x
      · exact Or.inr (Or.inr (Or.inl h2))
      exact Or.inr (Or.inr (Or.inr ⟨⟨fun τ hτ => s112_Sz_of (s112_R_sub τ)
        fun h' => h1 ⟨τ, hτ, h'⟩, s112_Sz_of s112_R0_sub h2⟩, h⟩))
  have b0 : pr (1 / 2) E0 ≤ (S.card + a.card) * t := by
    refine (s055_pr_exists_noSee hp hp1 (S ∪ a) a).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le S a) ht0.le
  have b1 : pr (1 / 2) E1 ≤ m * (4 / (ℓ * t)) := by
    refine (s112_pr_exists_le (e := 4 / (ℓ * t)) _ _ fun τ hτ => ?_).trans
      (mul_le_mul_of_nonneg_right s112_T'_card (by positivity))
    have hμ : 0 < ((s112R w S a τ).card : ℝ) * (1 - 1 / 2) ^ a.card :=
      mul_pos (lt_of_lt_of_le hℓ (hRt τ hτ)) ht0
    refine (s059_dev_rows hp hp1 _ a (δ := 1 / 2) (by norm_num) hμ).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right (hRt τ hτ) ht0.le
    nlinarith
  have b2 : pr (1 / 2) E2 ≤ 4 / (ℓ0 * t) := by
    have hμ : 0 < ((s112R0 m w S a).card : ℝ) * (1 - 1 / 2) ^ a.card :=
      mul_pos (lt_of_lt_of_le hℓ0 hR0) ht0
    refine (s059_dev_rows hp hp1 _ a (δ := 1 / 2) (by norm_num) hμ).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hR0 ht0.le
    nlinarith
  have hY : 0 < ℓ0 * (1 - 3 / 2 * t) := mul_pos hℓ0 (by linarith)
  have hε10 : 0 ≤ s112eps1 n m S.card t s ℓ ℓ0 := by
    unfold s112eps1
    have e1 : 0 ≤ 144 / (ℓ0 * (1 - 3 / 2 * t) * s) :=
      div_nonneg (by norm_num) (mul_pos hY hs0).le
    have e2 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (ℓ0 * t / 2) := by positivity
    have e3 : 0 ≤ (S.card : ℝ) * (1 / 2 : ℝ) ^ (ℓ0 * (1 - 3 / 2 * t)) := by positivity
    have e4 : 0 ≤ (m : ℝ) * (8 / (ℓ * t ^ 2)) := by positivity
    have e5 : 0 ≤ (m : ℝ) * (n * (1 / 2 : ℝ) ^ (ℓ * t ^ 2 / 4)) := by positivity
    have e6 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (11 / 12 * (ℓ0 * (1 - 3 / 2 * t)) * s) := by
      positivity
    have e7 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (ℓ0 * (1 - 3 / 2 * t) * (1 - 13 / 12 * s)) := by
      positivity
    linarith
  have b3 : pr (1 / 2) E3 ≤ s112eps1 n m S.card t s ℓ ℓ0 := by
    refine s059_stage hp hp1 (K := {i : Fin n × Fin n | i.2 ∈ a}) (s055Qa S a)
      (fun x y h => s055_dep_Qa S a h) G1 (s112F1 P w S a)
      (fun z _ => s112_dep_F1.mono fun i hi hia => hi (mem_union_right _ hia)) hε10 ?_
    intro z hz
    exact s112_pr_F1 hℓ hℓ0 hc hk (fun τ hτ => ⟨hRt τ hτ, hz.1 τ hτ⟩) ⟨hR0, hz.2⟩
  have hm := pr_mono hp hp1 hincl
  have o1 := pr_or_le hp hp1 E0 (fun x => E1 x ∨ E2 x ∨ E3 x)
  have o2 := pr_or_le hp hp1 E1 (fun x => E2 x ∨ E3 x)
  have o3 := pr_or_le hp hp1 E2 E3
  have ht' : (1 / 2 : ℝ) ^ a.card = t := by rw [htdef, hq]
  have hs' : (1 / 2 : ℝ) ^ S.card = s := by rw [hsdef, hq]
  rw [s112eps, ht', hs']
  linarith

end Modal.Random
