import Maths.Random.S191BMain
import Maths.Random.S185Good

/-!
# S191B, part 11: Theorem 191 with leaf groups

`s191b_present_groups`: the frame `F` (`RF'`) has leaf groups; `F̂` (`RF`) is `F` with every group
merged into one leaf (`π`, `idx`, `r`: the point `g` of `F̂` stands for `r g` twins of `F`, as in
`S185`), and `F̂` has a scheme with a pair root without groups (`s191Valid RF S`). The proof is
that of `s191b_present` with the good event of Theorem 185 (`s185Good`: the event for `F̂` and the
requirements of the parts of each group, `s185_pr_good_ge` by Harris's inequality, `η → 0` by
`s185_eta_tendsto`) and the partition of `F` from the parts (`s191b_mapsOnto_groups`, a copy of
`s185_mapsOnto` with the central point given directly).

**Restriction (as in `S185`)**: every group source `Y` has window start with `r < 2^{a_Y}`
(`hr`), so the book's Poisson regime `β_Y < r` is not covered; then the book's sizes, exponent
(`ℓ_r(β_Y) = 0`) and `κ = max(r, 2^{a_Y+1}) = 2^{a_Y+1}` are those of `F̂`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

section partition

variable {m m' n : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]
  {sc : S184Scheme m} {RF' : Option (Fin m') → Option (Fin m') → Prop}

/-- **Lemma A(b)** with groups: a good configuration of `F̂` with clusters of at least `r`
points gives a partition of `F`. -/
theorem s191b_mapsOnto_groups (hcen : Modal.IsCentral RF none) (π : Fin m' → Fin m)
    (idx : Fin m' → ℕ)
    (r : Fin m → ℕ) (hF : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    {k : Fin m → ℕ} {ω : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    {x : Fin n × Fin n → Bool} (hG : s185Good RF sc r ω x) (hk : ∀ g, r g ≤ k g)
    (hA : ∃ v, v ∉ s062U ω) (hout : ∀ u, ∃ v ∉ s062U ω, x (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF' := by
  classical
  set X := s185ωF π idx r ω with hXdef
  have hXsub : ∀ a, X a ⊆ ω (π a) := fun a => s185_part_sub _ _ _
  have hX : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    by_cases hp : π a = π b
    · have hi : idx a ≠ idx b := fun h => hab (hinj a b hp h)
      simp only [hXdef, s185ωF, hp]
      exact s185_part_disj _ _ hi
    · exact ((s062_mem_cfg.1 hω).2 _ _ hp).mono (hXsub a) (hXsub b)
  have hcov : ∀ g u, u ∈ ω g → ∃ a, π a = g ∧ u ∈ X a := by
    intro g u hu
    obtain ⟨j, hj, hu'⟩ := s185_part_cover (r := r g) (by have := hr1 g; omega) hu
    obtain ⟨a, rfl, rfl⟩ := hsurj g j hj
    exact ⟨a, rfl, hu'⟩
  have hne : ∀ a, (X a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := s185_part_card (ω (π a)) (hidx a)
    rw [(s062_mem_cfg.1 hω).1] at h1
    have h2 : 1 ≤ k (π a) / r (π a) :=
      (Nat.one_le_div_iff (by have := hr1 (π a); omega)).2 (hk (π a))
    exact lt_of_lt_of_le h2 h1
  have hnone : ∀ v, v ∉ s062U ω → s059toF X v = none := fun v hv =>
    s059toF_none fun i hi => hv (s062_sub_U ω _ (hXsub i hi))
  -- the cluster of `F̂` of a point of `X a`
  have hmapF : ∀ u, (s059toF X u).map π = none ∨
      ∃ a, s059toF X u = some a ∧ u ∈ X a := by
    intro u
    rcases h : s059toF X u with _ | a
    · exact Or.inl rfl
    · exact Or.inr ⟨a, rfl, (s059toF_eq_some hX u a).1 h⟩
  refine s059_mapsOnto_toF RF' x X hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hA
    exact ⟨v, fun i hi => hv (s062_sub_U ω _ (hXsub i hi))⟩
  · intro u v h
    rw [hF] at h
    rcases hu : s059toF X u with _ | a
    · rw [hu] at h; exact absurd (hcen.2 _).1 h
    rcases hv : s059toF X v with _ | b
    · rw [hv] at h; exact absurd (hcen.2 _).2 h
    rw [hu, hv] at h
    exact hG.1.1 _ (s184_mem_A.2 ⟨π a, π b, h, hXsub a ((s059toF_eq_some hX u a).1 hu),
      hXsub b ((s059toF_eq_some hX v b).1 hv)⟩)
  · intro u t ht
    rcases t with _ | c
    · obtain ⟨v, hv, hx⟩ := hout u
      exact ⟨v, hnone v hv, hx⟩
    · set g := π c
      have happ : s184App RF ω u (g, true) := by
        intro c' hc'
        simp only [↓reduceIte]
        obtain ⟨a', rfl, ha'⟩ := hcov c' u hc'
        rw [s059toF_some hX ha', hF] at ht
        exact ht
      by_cases h2 : 2 ≤ r g
      · obtain ⟨w, hw, hx⟩ := hG.2 u g h2 happ (idx c) (hidx c)
        exact ⟨w, s059toF_some hX hw, hx⟩
      · have hr : r g = 1 := by have := hr1 g; omega
        have hic : idx c = 0 := by have h' : idx c < r g := hidx c; omega
        obtain ⟨r', hr'⟩ := s184_rq_surj sc (tb := (g, true)) (Or.inl rfl)
        have happ' : s184App RF ω u (s184rq sc r') := by rw [hr']; exact happ
        obtain ⟨i, hi, hx⟩ := hG.1.2 u r' happ'
        simp only [s062H, hr', ↓reduceIte, mem_product, mem_singleton] at hi
        have hw : i.2 ∈ X c := by
          simp only [hXdef, s185ωF, hic]
          rw [show r (π c) = 1 from hr, s185_part_one]
          exact hi.2
        refine ⟨i.2, s059toF_some hX hw, ?_⟩
        rw [show (u, i.2) = i from Prod.ext hi.1.symm rfl]; exact hx

end partition

variable {m : ℕ}

-- many real-number estimates in one proof
set_option maxHeartbeats 1600000 in
/-- **Theorem 191 with leaf groups** (all non-central points small; group sources with
`r < 2^{a_Y}`). The frame `RF'` is `F`; `RF` is `F̂`, `F` with every group merged into one leaf
(`π`, `idx`, `r` as in `S185`), with a scheme with a pair root `S` without groups. -/
theorem s191b_present_groups {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (S : S191Scheme m) (hV : s191Valid RF S) (hcen : Modal.IsCentral RF none) (a : Fin m → ℝ)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s184Phi (s191bSc S) (fun t => s184β a t n) +
      s191bBonus S (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S191Overlap RF S (s184κ (s191bSc S) a) τ)
    (hr : ∀ g, 2 ≤ r g → ¬ (s191bSc S).Crit g ∧
      (r g : ℝ) < (2 : ℝ) ^ a ((s191bSc S).par g)) :
    Modal.Present (1 / 2) RF' := by
  classical
  set sc := s191bSc S with hscdef
  set k : ℕ → Fin m → ℕ := fun n => s184k sc a n with hkdef
  set A := s184Aa a with hAdef
  have hA1 : 1 ≤ A := s184_A_pos a
  set K₀ : ℝ := (m + 1) * (2 : ℝ) ^ (A + 1) + 2 with hK₀
  have h2A : (0 : ℝ) < (2 : ℝ) ^ (A + 1) := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  set T : ℕ → ℕ := fun n => ∑ t, k n t with hT
  set R := s184R sc
  set ε : ℕ → ℝ := fun n => K₀ * s059L n / n with hε
  set ι : ℕ → ℝ := fun n => (1 - ε n) ^ (R * T n) * (1 - ((R * T n : ℕ) : ℝ) * ε n) with hι
  have hF := s184_facts sc a
  have hne := s191b_ne hV
  have hc1 : sc.Crit S.s1 := s191b_crit_s1
  have hc2 : sc.Crit S.s2 := s191b_crit_s2 hV
  -- the total size
  have hTK : ∀ᶠ n in atTop, (T n : ℝ) ≤ K₀ * s059L n := by
    filter_upwards [hF] with n F
    have hL1 : 1 ≤ s059L n := by linarith [F.L2]
    have h1 : ∀ t, (k n t : ℝ) ≤ (2 : ℝ) ^ (A + 1) * s059L n := fun t => by
      have := F.kK t
      have e : (2 : ℝ) ^ (A + 1) = 2 * (2 : ℝ) ^ A := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      have : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
      nlinarith
    have : (T n : ℝ) ≤ m * ((2 : ℝ) ^ (A + 1) * s059L n) := by
      simp only [hT]; push_cast
      calc ∑ t, (k n t : ℝ) ≤ ∑ _t : Fin m, (2 : ℝ) ^ (A + 1) * s059L n :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = _ := by simp
    have hL0 : 0 ≤ s059L n := by linarith
    nlinarith
  -- the requirements
  have hεr : ∀ᶠ n in atTop, ∀ t, (1 - 1 / 2 : ℝ) ^ k n t ≤ ε n := by
    filter_upwards [hF] with n F t
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have h := F.nx t
    have hL0 : 0 ≤ s059L n := by linarith [F.L2]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hε]
    simp only
    rw [le_div_iff₀ hn0, mul_comm]
    have : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
      refine mul_le_mul_of_nonneg_right ?_ hL0
      have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
      rw [hK₀]; nlinarith
    linarith
  -- `R T ε → 0`
  have hRTε : Tendsto (fun n => ((R * T n : ℕ) : ℝ) * ε n) atTop (𝓝 0) := by
    have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos (R * K₀ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards with n
      have := s184_L_nonneg n
      simp only [hε]; positivity
    · filter_upwards [hTK, eventually_ge_atTop 1] with n hTn hn
      have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
      rw [e2]
      simp only [hε]
      push_cast
      have hL0 : 0 ≤ s059L n := s184_L_nonneg n
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have : (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) ≤ R * (K₀ * s059L n) * (K₀ * s059L n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTn hR0) (by positivity)
      calc (R : ℝ) * (T n : ℝ) * (K₀ * s059L n / n)
          = (R : ℝ) * (T n : ℝ) * (K₀ * s059L n) * (n : ℝ)⁻¹ := by ring
        _ ≤ R * (K₀ * s059L n) * (K₀ * s059L n) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = R * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by ring
  have hε0 : ∀ n, 0 ≤ ε n := fun n => by
    have := s184_L_nonneg n
    simp only [hε]; positivity
  have hεsmall : ∀ᶠ n in atTop, ε n ≤ 1 / 2 := by
    have hlim := s062_tendsto_L_pow 1 (b := 1) one_pos K₀
    filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hn hn1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn1]
    rw [e2, pow_one] at hn
    simp only [hε]
    calc K₀ * s059L n / n = K₀ * (s059L n * (n : ℝ)⁻¹) := by ring
      _ ≤ 1 / 2 := hn
  -- `ι → 1`
  have hιbd : ∀ᶠ n in atTop, (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2 ≤ ι n ∧ ι n ≤ 1 := by
    filter_upwards [hRTε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hεsmall]
      with n hn hεn
    have h0 : 0 ≤ 1 - ((R * T n : ℕ) : ℝ) * ε n := by linarith
    have h1 := one_sub_pow_ge (x := ε n) (by linarith) (R * T n)
    have h2 : (1 - ε n) ^ (R * T n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hε0 n])
    have h4 : 1 - ((R * T n : ℕ) : ℝ) * ε n ≤ 1 := by
      have : 0 ≤ ((R * T n : ℕ) : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
      linarith
    simp only [hι]
    push_cast at h1 h0 h4 ⊢
    constructor
    · rw [sq]; exact mul_le_mul_of_nonneg_right h1 h0
    · calc (1 - ε n) ^ (R * T n) * (1 - (R : ℝ) * (T n : ℝ) * ε n) ≤ 1 * 1 :=
            mul_le_mul h2 h4 h0 zero_le_one
        _ = 1 := one_mul 1
  have hιlim : Tendsto ι atTop (𝓝 1) := by
    have hlo : Tendsto (fun n => (1 - ((R * T n : ℕ) : ℝ) * ε n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRTε).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hιbd] with n h; exact h.1
    · filter_upwards [hιbd] with n h; exact h.2
  have hιh : ∀ᶠ n in atTop, 1 / 2 ≤ ι n := hιlim.eventually (le_mem_nhds (by norm_num))
  have hT2 : ∀ᶠ n in atTop, ((T n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (2 * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hTK, hlim, eventually_ge_atTop 1] with n hTn hs hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2] at hs
    have hb : 2 * K₀ ^ 2 * s059L n ^ 2 ≤ n := by
      have : 2 * K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rwa [mul_inv_le_iff₀ hn0, one_mul] at this
    have hT0 : (0 : ℝ) ≤ T n := Nat.cast_nonneg _
    have : ((T n : ℕ) : ℝ) ^ 2 ≤ (K₀ * s059L n) ^ 2 := pow_le_pow_left₀ hT0 hTn 2
    nlinarith
  have hsmall : ∀ᶠ n : ℕ in atTop,
      4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2 ≤ 1 := by
    have hlim := s062_ev_small 2 (b := 1) one_pos (4 * m * K₀ ^ 2) (c := 1) one_pos
    filter_upwards [hF, hlim] with n F hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2] at hs
    have hL0 := s184_L_nonneg n
    have h1 : ∀ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2 ≤
        K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ := by
      intro t
      have hx := F.nx t
      have hK : ((2 : ℝ) ^ (A + 1) + 2) * s059L n ≤ K₀ * s059L n := by
        refine mul_le_mul_of_nonneg_right ?_ hL0
        have : (0 : ℝ) ≤ m * (2 : ℝ) ^ (A + 1) := by positivity
        rw [hK₀]; nlinarith
      have hx' : (n : ℝ) * (1 / 2 : ℝ) ^ k n t ≤ K₀ * s059L n := hx.trans hK
      have hx0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k n t := by positivity
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ k n t) ^ 2 ≤ (K₀ * s059L n) ^ 2 :=
        pow_le_pow_left₀ hx0 hx' 2
      calc (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2
          = ((n : ℝ) * (1 / 2 : ℝ) ^ k n t) ^ 2 * (n : ℝ)⁻¹ := by
            field_simp
        _ ≤ (K₀ * s059L n) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ k n t) ^ 2
        ≤ 4 * ∑ _t : Fin m, K₀ ^ 2 * s059L n ^ 2 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 4 * m * K₀ ^ 2 * (s059L n ^ 2 * (n : ℝ)⁻¹) := by simp; ring
      _ ≤ 1 := hs
  -- `err ≤ φ L`
  have herr : ∀ φ : ℝ, 0 < φ → ∀ c₀ : ℝ, ∀ᶠ n in atTop,
      c₀ + m * s184err a (s059L n) ≤ φ * s059L n := by
    intro φ hφ c₀
    filter_upwards [s184_ev_sqrt (c₀ + m * (s184Aa a * s184Bb a + s184Bb a + 3))
      (m * (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a))) hφ,
      s059_tendsto_L.eventually_ge_atTop 1] with n h hL1
    have := s184_err_le a hL1
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  -- the data
  set D := fun n => s184D RF sc n (k n) with hD
  set α : ℕ → ℕ := fun n => ∑ t, k n t * k n (s191bY S t) with hα
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set εP : ℝ := (1 - τ) / 32 with hεP
  have hεP0 : 0 < εP := by rw [hεP]; linarith
  have hεP1 : εP ≤ 1 / 32 := by rw [hεP]; linarith
  set c : ℝ := (1 + τ) / 2 with hc
  set i₁ : ℕ → ℕ := fun n => ⌊εP * s059L n⌋₊ with hi₁
  set Kn : ℕ → ℕ := fun n => max (k n S.s1) (k n S.s2) with hKn
  set W : ℕ → ℝ := fun n => (n : ℝ) + ((∑ t, k n t : ℕ) : ℝ) * (2 : ℝ) ^ Kn n with hW
  set e0 : ℕ → ℝ := fun n => s062e0 (1 - 1 / 2) (k n) (s184rq sc) with he0
  set Cl : ℕ → ℝ := fun n => (e0 n)⁻¹ ^ (k n S.s1 + k n S.s2) / ι n *
    ∑ I ∈ s191bIdx (k n S.s1) (k n S.s2) (i₁ n), s191bT (k n S.s1) (k n S.s2) (W n) I with hCl
  -- the first moment
  have hElowPhi : ∀ᶠ n in atTop, 1 / 4 * Real.exp (φ₀ / 2 * s059L n) ≤ Elow n := by
    filter_upwards [hF, hιh, hT2, hsmall, hΦ, herr (φ₀ / 2) (by positivity) (2 * m + 1)]
      with n F hιn hTn hsn hΦn hen
    refine le_trans ?_ (s191b_Elow_Phi hV F hιn hTn hsn)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have hL0 := s184_L_nonneg n
    have : φ₀ * s059L n ≤ s059L n * (s184Phi sc (fun c => s184β a c n) +
        s191bBonus S (fun c => s184β a c n)) := by nlinarith
    linarith
  set C' : ℝ := m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3 with hC'
  have hC'0 : 0 ≤ C' := by
    have := s184_A_pos a
    unfold s184Bb at hC'
    rw [hC']; positivity
  have hElowTk : ∀ᶠ n in atTop, (n.choose (k n S.s1) : ℝ) * (n.choose (k n S.s2) : ℝ) *
      (1 / 2 : ℝ) ^ (2 * (k n S.s1 * k n S.s2)) * Real.exp (-(C' * s059L n)) ≤ Elow n := by
    filter_upwards [hF, hιh, hT2, hsmall, herr 1 one_pos 0] with n F hιn hTn hsn hen
    have hen' : s184err a (s059L n) ≤ s059L n := by
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos S.s1
      have he0' : 0 ≤ s184err a (s059L n) := by
        unfold s184err
        have := s184_A_pos a
        have hL1 : (1 : ℝ) ≤ s059L n := by linarith [F.L2]
        have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
        have : 0 ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (s059L n + 1) + 1)) :=
          Real.log_nonneg (by
            have : (1 : ℝ) ≤ Real.exp 1 := by
              have := Real.add_one_le_exp (1 : ℝ); linarith
            have : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a * (s059L n + 1) := by positivity
            nlinarith)
        unfold s184Bb; positivity
      nlinarith
    have h := s191b_Elow_Tk hV F hιn hTn hsn hen'
    rw [s191b_G12 hV] at h
    exact h
  -- the far pairs
  have hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
      s191bFar S (i₁ n) ω ω' →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s184θ c n ^ (s062U ω ∩ s062U ω').card := by
    filter_upwards [hF, s059_tendsto_L.eventually_ge_atTop (4 * τ / (1 - τ) + 1)] with n F hLb
      ω hω ω' hω' hfar
    have hL0 := s184_L_nonneg n
    have hM : (0 : ℝ) < s059L n + 1 := by linarith
    have hi : ∀ x y, s191bRC S x y → ((ω x ∩ ω' y).card : ℝ) ≤ εP * s059L n := by
      intro x y hxy
      obtain ⟨f1, f2, f3, f4⟩ := hfar
      have hfl : ∀ j : ℕ, j ≤ i₁ n → (j : ℝ) ≤ εP * s059L n := fun j hj =>
        le_trans (by exact_mod_cast hj) (Nat.floor_le (by positivity))
      rcases hxy with ⟨rfl | rfl, rfl | rfl⟩
      · exact hfl _ f1
      · exact hfl _ f2
      · exact hfl _ f3
      · exact hfl _ f4
    have h := s191b_card_AA_le (RF := RF) (S := S) hω hω' hτ hτ0 hM (fun t => F.kκ t) hi
    have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
    have hcoef : τ * (s059L n + 1) + 8 * (εP * s059L n) ≤ c * s059L n := by
      have h1 : τ ≤ (1 - τ) / 4 * s059L n := by
        have : 4 * τ / (1 - τ) ≤ s059L n := by linarith
        rw [div_le_iff₀ (by linarith)] at this
        nlinarith
      rw [hc, hεP]; nlinarith
    have hcard : (((D n).A ω ∩ (D n).A ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef hU0)
    unfold s184θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard
  -- the probability of one configuration
  have hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω) := by
    filter_upwards [hεr, hεsmall] with n hr hεn ω hω
    have h := s184_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) hω
      (ε := ε n) (fun r => hr _) (hε0 n) (by linarith)
    rw [s191b_card_A hV hω] at h
    exact h
  -- the close pairs
  have hclose : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s,
      ∑ ω' ∈ (s062Cfg n (D n).s).filter (fun ω' => ¬ s191bFar S (i₁ n) ω ω'),
        pr (1 / 2) (fun x => (D n).Good ω x ∧ (D n).Good ω' x) ≤
          pr (1 / 2) ((D n).Good ω) * Cl n := by
    filter_upwards [hπ, hιh, hεr, hεsmall, hT2, hF,
      s062_ev_small 1 (b := 1) one_pos (4 * R * K₀) (c := 1 / 2) (by norm_num),
      eventually_ge_atTop 1] with n hπn hιn hr hεn hTn F he hn ω hω
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have he0 : 0 < e0 n := by
      have h1 : 1 - (R : ℝ) * ε n ≤ e0 n :=
        s062_e0_ge (q := 1 - 1 / 2) (by norm_num) (by norm_num) (k n) (s184rq sc)
          (ε := ε n) fun r => hr _
      have : (R : ℝ) * ε n ≤ 1 / 2 := by
        have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
        rw [e2, pow_one] at he
        simp only [hε]
        have : (R : ℝ) * (K₀ * s059L n / n) = R * K₀ * (s059L n * (n : ℝ)⁻¹) := by ring
        rw [this]
        have hR0 : (0 : ℝ) ≤ R * K₀ * (s059L n * (n : ℝ)⁻¹) := by
          have := s184_L_nonneg n; positivity
        nlinarith
      linarith
    have hnt : ∑ a, k n a + (k n S.s1 + k n S.s2) ≤ n := by
      have h12 : k n S.s1 + k n S.s2 ≤ ∑ a, k n a := by
        have := Finset.sum_le_sum_of_subset (f := k n) (subset_univ {S.s1, S.s2})
        rwa [Finset.sum_pair hne] at this
      have h3 : (((∑ a, k n a : ℕ) : ℝ)) ^ 2 ≤ n / 2 := hTn
      have h4 : 1 ≤ ∑ a, k n a := le_trans (F.k1 S.s1) (le_trans (Nat.le_add_right _ _) h12)
      have : (2 * (∑ a, k n a) : ℝ) ≤ n := by
        have h5 : (1 : ℝ) ≤ ((∑ a, k n a : ℕ) : ℝ) := by exact_mod_cast h4
        push_cast at h3 h5 ⊢
        nlinarith
      have : 2 * (∑ a, k n a) ≤ n := by exact_mod_cast this
      omega
    have hπω : (1 - 1 / 2 : ℝ) ^ (s184A RF ω).card * ι n *
        e0 n ^ (n - ∑ a, k n a) ≤ pr (1 / 2) (s184Good RF sc ω) := by
      rw [s191b_card_A hV hω]; exact hπn ω hω
    have := s191b_close hV hω (i₁ n) (K := Kn n) (le_max_left _ _) (le_max_right _ _)
      (by linarith : 0 < ι n) he0 hπω hnt
    exact this
  -- the bound for `Cl / E_low`
  set C1 : ℝ := (2 : ℝ) ^ (A + 1) + 2 with hC1
  have hC10 : 0 < C1 := by positivity
  set cW : ℝ := 1 + K₀ * (2 : ℝ) ^ A with hcWdef
  have hcW : 1 ≤ cW := by
    have : 0 ≤ K₀ * (2 : ℝ) ^ A := by positivity
    linarith
  set μ : ℕ → ℕ := fun n => ⌈2 * εP * s059L n⌉₊ with hμ
  set kmin : ℕ → ℕ := fun n => min (k n S.s1) (k n S.s2) with hkmin
  have evx := s062_ev_small 3 (b := 1 - 4 * εP) (by linarith) (16 * cW * C1 ^ 2) (c := 1 / 4)
    (by norm_num)
  have eve := s062_ev_small 2 (b := 1) one_pos (2 * R * K₀) (c := 1 / 2) (by norm_num)
  have evpb := s184_ev_sqrt A 3 (φ := 7 / 16) (by norm_num)
  have evE0 : ∀ᶠ n in atTop, (e0 n)⁻¹ ^ (k n S.s1 + k n S.s2) ≤ 2 := by
    filter_upwards [hF, hεr, eve, eventually_ge_atTop 1] with n F hr he hn
    set L := s059L n
    have hL0 : 0 ≤ L := by linarith [F.L2]
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hk1L : (k n S.s1 : ℝ) ≤ L := (F.crit_L _ hc1).1
    have hk2L : (k n S.s2 : ℝ) ≤ L := (F.crit_L _ hc2).1
    have h1 : 1 - (R : ℝ) * ε n ≤ e0 n :=
      s062_e0_ge (q := 1 - 1 / 2) (by norm_num) (by norm_num) (k n) (s184rq sc)
        (ε := ε n) fun r => hr _
    have hRε0 : 0 ≤ (R : ℝ) * ε n := mul_nonneg (Nat.cast_nonneg _) (hε0 n)
    have e2 : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul, hinv]
    rw [e2] at he
    have hjL : ((k n S.s1 + k n S.s2 : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
    have hsm : ((k n S.s1 + k n S.s2 : ℕ) : ℝ) * ((R : ℝ) * ε n) ≤ 1 / 2 := by
      simp only [hε]
      have : ((k n S.s1 + k n S.s2 : ℕ) : ℝ) * ((R : ℝ) * (K₀ * L / n)) ≤
          2 * L * ((R : ℝ) * (K₀ * L / n)) := by
        refine mul_le_mul_of_nonneg_right hjL ?_
        have := s184_L_nonneg n
        positivity
      have e : 2 * L * ((R : ℝ) * (K₀ * L / n)) = 2 * R * K₀ * (L ^ 2 * (n : ℝ)⁻¹) := by
        field_simp
      linarith
    have hRε1 : (R : ℝ) * ε n ≤ 1 := by
      have h1k : (1 : ℝ) ≤ ((k n S.s1 + k n S.s2 : ℕ) : ℝ) := by
        have h := F.k1 S.s1
        have : (1 : ℝ) ≤ k n S.s1 := by exact_mod_cast h
        push_cast
        linarith [(Nat.cast_nonneg (k n S.s2) : (0 : ℝ) ≤ k n S.s2)]
      nlinarith only [h1k, hsm, hRε0]
    have hpow := one_sub_pow_ge hRε1 (k n S.s1 + k n S.s2)
    have hge : 1 / 2 ≤ e0 n ^ (k n S.s1 + k n S.s2) :=
      le_trans (by linarith) (hpow.trans (pow_le_pow_left₀ (by linarith) h1 _))
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hClB : ∀ᶠ n in atTop, Cl n / Elow n ≤ 128 * Real.exp (-(φ₀ / 2 * s059L n)) +
      4 * Real.exp ((4 + 6 * Real.log 2 + 2 * Real.log cW + C') * s059L n +
        4 * (s059L n * Real.sqrt (s059L n)) - εP ^ 2 * Real.log 2 * s059L n ^ 2) := by
    filter_upwards [hF, hιh, hTK, hElowPhi, hElowTk, evx, evE0, evpb] with n F hιn hTn hEP hET
      hx hE0 hpb
    exact s191b_ClB hV F hεP0 hεP1 hιn hK₀0.le hTn
      (pow_nonneg (inv_nonneg.2 (s062e0_nonneg (by norm_num) (by norm_num) _ _)) _) hE0 hEP hET
      hx hpb
  have hClE : Tendsto (fun n => Cl n / Elow n) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ => 128 * Real.exp (-(φ₀ / 2 * s059L n))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (s059_tendsto_L.const_mul_atTop (by positivity : (0 : ℝ) < φ₀ / 2))).const_mul 128
      simpa [Function.comp] using this
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have t2 := (s191b_tendsto_quad (4 + 6 * Real.log 2 + 2 * Real.log cW + C') 4
      (c := εP ^ 2 * Real.log 2) (by positivity)).const_mul 4
    have t := t1.add t2
    simp only [mul_zero, add_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ hClB
    filter_upwards [hElowPhi, hιh] with n hEP hιn
    have hEpos : 0 < Elow n := lt_of_lt_of_le (by positivity) hEP
    refine div_nonneg ?_ hEpos.le
    simp only [hCl]
    refine mul_nonneg (div_nonneg (pow_nonneg (inv_nonneg.2 (s062e0_nonneg (by norm_num)
      (by norm_num) _ _)) _) (by linarith)) (Finset.sum_nonneg fun I _ => ?_)
    unfold s191bT
    have hW0 : (0 : ℝ) ≤ W n := by simp only [hW]; positivity
    have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s1) I.1.1 I.1.2 hW0
    have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s2) I.2.1 I.2.2 hW0
    positivity
  -- the groups: the good event with the part requirements
  set D' := fun n => s185D RF sc r n (k n) with hD'
  set η : ℕ → ℝ := fun n => s185η (1 - 1 / 2) r (k n) n with hη
  have hηlim : Tendsto η atTop (𝓝 0) := s185_eta_tendsto sc a r hr
  have hη0 : ∀ n, 0 ≤ η n := fun n => s185_η_nonneg (by norm_num) r (k n) n
  have hηh : ∀ᶠ n in atTop, η n ≤ 1 / 2 := hηlim.eventually (ge_mem_nhds (by norm_num))
  set ι' : ℕ → ℝ := fun n => ι n * (1 - η n) with hι'
  have hι'lim : Tendsto ι' atTop (𝓝 1) := by
    have := hιlim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim)
    simpa using this
  have hEl : ∀ n, s062Elow (1 / 2) (D' n) (α n) (ι' n) = (1 - η n) * Elow n := by
    intro n
    simp only [s062Elow, hD', hD, hElow, s185D, s184D, hι']
    ring
  set Cl' : ℕ → ℝ := fun n => Cl n / (1 - η n) with hCl'
  have hπ' : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D' n).s, (1 - 1 / 2 : ℝ) ^ α n * ι' n *
      s062e0 (1 - 1 / 2) (D' n).s (D' n).rq ^ (n - ∑ a, (D' n).s a) ≤
        pr (1 / 2) ((D' n).Good ω) := by
    filter_upwards [hπ, hηh] with n hπn hηn ω hω
    have h1 := hπn ω hω
    have h2 := s185_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num)
      r hω
    have h0 : 0 ≤ 1 - η n := by linarith
    calc (1 - 1 / 2 : ℝ) ^ α n * ι' n *
          s062e0 (1 - 1 / 2) (D' n).s (D' n).rq ^ (n - ∑ a, (D' n).s a)
        = (1 - η n) * ((1 - 1 / 2 : ℝ) ^ α n * ι n *
            s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a)) := by
          simp only [hι', hD', hD, s185D, s184D]; ring
      _ ≤ (1 - η n) * pr (1 / 2) ((D n).Good ω) := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ _ := h2
  have hclose' : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D' n).s,
      ∑ ω' ∈ (s062Cfg n (D' n).s).filter (fun ω' => ¬ s191bFar S (i₁ n) ω ω'),
        pr (1 / 2) (fun x => (D' n).Good ω x ∧ (D' n).Good ω' x) ≤
          pr (1 / 2) ((D' n).Good ω) * Cl' n := by
    filter_upwards [hclose, hηh, hιh] with n hcn hηn hιn ω hω
    have h0 : 0 < 1 - η n := by linarith
    have h1 : ∑ ω' ∈ (s062Cfg n (D' n).s).filter (fun ω' => ¬ s191bFar S (i₁ n) ω ω'),
        pr (1 / 2) (fun x => (D' n).Good ω x ∧ (D' n).Good ω' x) ≤
        ∑ ω' ∈ (s062Cfg n (D n).s).filter (fun ω' => ¬ s191bFar S (i₁ n) ω ω'),
          pr (1 / 2) (fun x => (D n).Good ω x ∧ (D n).Good ω' x) :=
      Finset.sum_le_sum fun ω' _ => pr_mono (by norm_num) (by norm_num)
        fun x hx => ⟨hx.1.1, hx.2.1⟩
    have h2 := hcn ω hω
    have h3 : (1 - η n) * pr (1 / 2) ((D n).Good ω) ≤ pr (1 / 2) ((D' n).Good ω) :=
      s185_pr_good_ge (RF := RF) (sc := sc) (p := 1 / 2) (by norm_num) (by norm_num) r hω
    have hCl0 : 0 ≤ Cl n := by
      simp only [hCl]
      refine mul_nonneg (div_nonneg (pow_nonneg (inv_nonneg.2 (s062e0_nonneg (by norm_num)
        (by norm_num) _ _)) _) (by linarith)) (Finset.sum_nonneg fun I _ => ?_)
      unfold s191bT
      have hW0 : (0 : ℝ) ≤ W n := by simp only [hW]; positivity
      have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s1) I.1.1 I.1.2 hW0
      have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s2) I.2.1 I.2.2 hW0
      positivity
    have h4 : pr (1 / 2) ((D n).Good ω) ≤ pr (1 / 2) ((D' n).Good ω) / (1 - η n) := by
      rw [le_div_iff₀ h0]; nlinarith
    calc _ ≤ _ := h1
      _ ≤ pr (1 / 2) ((D n).Good ω) * Cl n := h2
      _ ≤ pr (1 / 2) ((D' n).Good ω) / (1 - η n) * Cl n := mul_le_mul_of_nonneg_right h4 hCl0
      _ = pr (1 / 2) ((D' n).Good ω) * Cl' n := by simp only [hCl']; ring
  have hClE' : Tendsto (fun n => Cl' n / s062Elow (1 / 2) (D' n) (α n) (ι' n)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => (1 - η n) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hηlim).pow 2
    have := hClE.div hsq one_ne_zero
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [hηh] with n hηn
    have h0 : 0 < 1 - η n := by linarith
    simp only [hCl', hEl, Pi.div_apply]
    rw [div_div, div_div]
    congr 1
    ring
  -- assemble
  refine s191b_present_half RF' D' (c := c) (by rw [hc]; linarith) (by rw [hc]; linarith)
    (fun n x => Deg (T n) x) α ι' Cl' (fun n => s191bFar S (i₁ n)) (K := K₀) hK₀0
    (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n ω hω => s191b_card_A hV hω) ?_ hι'lim hπ' hTK ?_ hΛ ?_ hclose'
    ?_ hClE' ?_ ?_
  · have h := s191b_valid (RF := RF) S n (k n)
    exact ⟨h.rq_inj, h.A_sub, fun ω hω x hG => h.good_A ω hω x hG.1,
      fun ω hω x hG => h.good_E ω hω x hG.1⟩
  · filter_upwards [hιh, hηh] with n h h'
    simp only [hι']
    have : 0 < 1 - η n := by linarith
    positivity
  · filter_upwards [hεr] with n hr r
    exact hr _
  · filter_upwards [hιh, hηh] with n hιn hηn
    simp only [hCl', hCl]
    refine div_nonneg (mul_nonneg (div_nonneg (pow_nonneg (inv_nonneg.2 (s062e0_nonneg
      (by norm_num) (by norm_num) _ _)) _) (by linarith)) (Finset.sum_nonneg fun I _ => ?_))
      (by linarith)
    unfold s191bT
    have hW0 : (0 : ℝ) ≤ W n := by simp only [hW]; positivity
    have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s1) I.1.1 I.1.2 hW0
    have := s191bM_nonneg (k n S.s1) (k n S.s2) (k n S.s2) I.2.1 I.2.2 hW0
    positivity
  · filter_upwards [hElowPhi, hηh] with n h hηn
    rw [hEl]
    have : 0 < 1 - η n := by linarith
    exact mul_pos this (lt_of_lt_of_le (by positivity) h)
  · -- the partition
    filter_upwards [hF, hTK, s062_ev_small 1 (b := 1) one_pos (2 * K₀) (c := 1) one_pos,
      s185_r_le_k sc a r hr1 hr]
      with n F hTn hs hrk x ω hω hG hDeg
    have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
    have e2 : (2 : ℝ) ^ (-(1 * s059L n)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n F.n1]
    rw [e2, pow_one] at hs
    have hTn' : 2 * (T n : ℝ) ≤ n := by
      have : 2 * K₀ * s059L n * (n : ℝ)⁻¹ ≤ 1 := by linarith
      rw [mul_inv_le_iff₀ hn0, one_mul] at this
      linarith
    have hTlt : T n < n := by
      have hT1 : 1 ≤ T n := by
        have := Finset.single_le_sum (f := fun t => k n t) (fun _ _ => Nat.zero_le _)
          (mem_univ S.s1)
        exact le_trans (F.k1 S.s1) this
      have : (T n : ℝ) < n := by
        have : (1 : ℝ) ≤ T n := by exact_mod_cast hT1
        linarith
      exact_mod_cast this
    have hU : (s062U ω).card = T n := s062_card_U hω
    refine s191b_mapsOnto_groups hcen π idx r hbl hidx hinj hsurj hr1 hω hG hrk ?_
      (s059_out_of_deg hTlt.le hDeg _ hU.le)
    · by_contra h
      push Not at h
      have : (univ : Finset (Fin n)) ⊆ s062U ω := fun v _ => h v
      have := card_le_card this
      rw [card_univ, Fintype.card_fin, hU] at this
      omega
  · -- the degree event
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s184_deg_tendsto K₀ hK₀0 T hTK) (Eventually.of_forall fun n =>
        pr_nonneg (by norm_num) (by norm_num) _) (Eventually.of_forall fun n => ?_)
    exact pr_not_deg_le (by norm_num) (by norm_num) (T n)

end Modal.Random
