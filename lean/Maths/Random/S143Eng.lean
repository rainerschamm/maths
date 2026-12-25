import Maths.Random.S184Asym

/-!
# S143, part 1: the second moment of a configuration count with multiplicity

The generic second moment (`S062Data`, `s062_ex_W_sq_le`, `s062_ratio_le`, `s184_present_half`)
asks that a good configuration be determined by its first set (`S062Data.Valid.uniq`). For the
thin anchor of Theorem 143 the book determines the cluster `P_y` by label orderings and by the
set `D`; here instead we allow **at most `M` good configurations with the same first set**
(`S143Val`, field `mult`). Every other property of `S062Data.Valid` is kept.

* `s143Restr`, `s143_restr_valid`: the data with `Good` restricted to two configurations is
  valid in the old sense when their first sets differ (or they are equal), so the bounds of a
  far pair (`s062_far_pair`) and of the close term (`s062_close_term`) apply unchanged;
* `s143_sum_mult`: `∑_j Pr(A ∧ B_j) ≤ M Pr(A ∧ D)` if at most `M` of the `B_j` hold at once;
* `s143_ex_W_sq_le`: `E[W²] ≤ |Cfg| Far + M² Mid + M ι⁻¹ E[W] Close` (the old bound with the
  middle part multiplied by `M²` and the close part by `M`);
* `s143_ratio_le` and `s143_present_half`: the ratio and presence at `p = 1/2`, where the
  lower bound `E_low` of the first moment is replaced by `E_low / M` in the middle and close
  terms.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n m R : ℕ} {p : ℝ}

/-- The properties of a configuration with multiplicity at most `M` given the first set. -/
structure S143Val (D : S062Data n m R) (M : ℕ) : Prop where
  rq_inj : Function.Injective D.rq
  A_sub : ∀ ω ∈ s062Cfg n D.s, D.A ω ⊆ s062U ω ×ˢ s062U ω
  ind_sub : ∀ ω ∈ s062Cfg n D.s, ω D.a0 ×ˢ ω D.a0 ⊆ D.A ω
  good_A : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = false
  good_E : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ v ∉ s062U ω, s062E D.rq ω v x
  mult : ∀ (S : Finset (Fin n)) (x : Fin n × Fin n → Bool) (T : Finset (Fin m → Finset (Fin n))),
    (∀ ω ∈ T, ω ∈ s062Cfg n D.s ∧ ω D.a0 = S ∧ D.Good ω x) → T.card ≤ M
  close : ∀ ω ∈ s062Cfg n D.s, ∀ u, u ∉ ω D.a0 → ∀ w ∈ ω D.a0,
    (u ∉ s062U ω → (u, w) ∉ D.A ω ∧ (w, u) ∉ D.A ω) ∧ ((u, w) ∉ D.A ω ∨ (w, u) ∉ D.A ω)

/-- The data with `Good` restricted to the configurations `ω` and `ω'`. -/
def s143Restr (D : S062Data n m R) (ω ω' : Fin m → Finset (Fin n)) : S062Data n m R where
  s := D.s
  a0 := D.a0
  rq := D.rq
  A := D.A
  Good := fun η x => D.Good η x ∧ (η = ω ∨ η = ω')

lemma s143_restr_valid {D : S062Data n m R} {M : ℕ} (hD : S143Val D M)
    {ω ω' : Fin m → Finset (Fin n)} (h : ω D.a0 ≠ ω' D.a0 ∨ ω = ω') :
    (s143Restr D ω ω').Valid where
  rq_inj := hD.rq_inj
  A_sub := hD.A_sub
  ind_sub := hD.ind_sub
  good_A := fun η hη x hG => hD.good_A η hη x hG.1
  good_E := fun η hη x hG => hD.good_E η hη x hG.1
  uniq := by
    intro η _ η' _ x hG hG' he
    rcases hG.2 with rfl | rfl <;> rcases hG'.2 with rfl | rfl
    · rfl
    · rcases h with h | h
      · exact absurd he h
      · exact h
    · rcases h with h | h
      · exact absurd he.symm h
      · exact h.symm
    · rfl
  close := hD.close

lemma s143_pr_restr (D : S062Data n m R) (ω ω' : Fin m → Finset (Fin n)) :
    pr p (fun x => (s143Restr D ω ω').Good ω x ∧ (s143Restr D ω ω').Good ω' x) =
      pr p (fun x => D.Good ω x ∧ D.Good ω' x) :=
  pr_congr fun x => by simp [s143Restr]

lemma s143_pr_restr1 (D : S062Data n m R) (ω : Fin m → Finset (Fin n)) (S' : Finset (Fin n)) :
    pr p (fun x => (s143Restr D ω ω).Good ω x ∧ Ind S' x) =
      pr p (fun x => D.Good ω x ∧ Ind S' x) :=
  pr_congr fun x => by simp [s143Restr]

/-- **Multiplicity**: if at most `M` of the `B_j` hold at once, and each implies `D`,
`∑_j Pr(A ∧ B_j) ≤ M Pr(A ∧ D)`. -/
theorem s143_sum_mult {ι : Type*} (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι)
    (A D : (Fin n × Fin n → Bool) → Prop) (B : ι → (Fin n × Fin n → Bool) → Prop) (M : ℕ)
    (hM : ∀ x (T : Finset ι), T ⊆ J → (∀ j ∈ T, B j x) → T.card ≤ M)
    (hD : ∀ x, ∀ j ∈ J, B j x → D x) :
    ∑ j ∈ J, pr p (fun x => A x ∧ B j x) ≤ M * pr p (fun x => A x ∧ D x) := by
  classical
  simp_rw [← ex_ind]
  rw [← ex_sum]
  have hc : (M : ℝ) * ex p (ind fun x => A x ∧ D x) =
      ex p (fun x => (M : ℝ) * ind (fun x => A x ∧ D x) x) := by
    unfold ex; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [hc]
  refine ex_mono hp hp1 fun x => ?_
  by_cases h : A x ∧ ∃ j ∈ J, B j x
  · obtain ⟨hA, j, hj, hB⟩ := h
    have hDx := hD x j hj hB
    have e : ∑ j ∈ J, ind (fun x => A x ∧ B j x) x = ((J.filter fun j => B j x).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ind]
      by_cases hb : B j x <;> simp [hA, hb]
    rw [e]
    have : ind (fun x => A x ∧ D x) x = 1 := by simp [ind, hA, hDx]
    rw [this, mul_one]
    exact_mod_cast hM x _ (filter_subset _ _) fun j hj => (mem_filter.1 hj).2
  · rw [Finset.sum_eq_zero fun j hj => by
      simp only [ind]
      split_ifs with h'
      · exact absurd ⟨h'.1, j, hj, h'.2⟩ h
      · rfl]
    exact mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _ _)

section main

variable (D : S062Data n m R)

/-- **Grouping the second configurations by their first set**, with multiplicity. -/
theorem s143_sum_first {M : ℕ} (hD : S143Val D M) (hp : 0 < p) (hp1 : p < 1)
    {ω : Fin m → Finset (Fin n)} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => P (ω' D.a0)),
        pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      M * ∑ S' ∈ (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P,
        pr p (fun x => D.Good ω x ∧ Ind S' x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω' : Fin m → Finset (Fin n) => ω' D.a0)
    (t := (powersetCard (D.s D.a0) (univ : Finset (Fin n))).filter P), Finset.mul_sum]
  · refine Finset.sum_le_sum fun S' _ => ?_
    refine s143_sum_mult hp.le hp1.le _ _ _ _ M (fun x T hT hB => ?_) (fun x ω1 h1 g1 => ?_)
    · refine hD.mult S' x T fun ω1 h1 => ?_
      have h2 := mem_filter.1 (hT h1)
      exact ⟨(mem_filter.1 h2.1).1, h2.2, hB ω1 h1⟩
    · obtain ⟨h1, e1⟩ := mem_filter.1 h1
      rw [← e1]
      exact fun i hi => hD.good_A ω1 (mem_filter.1 h1).1 x g1 i
        (hD.ind_sub ω1 (mem_filter.1 h1).1 hi)
  · intro ω' hω'
    obtain ⟨hc, hP⟩ := mem_filter.1 hω'
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hP⟩
    exact (s062_mem_cfg.1 hc).1 _

/-- **The second moment of `W` at a fixed `n`, with multiplicity `M`.** -/
theorem s143_ex_W_sq_le {M : ℕ} (hD : S143Val D M) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ : ℕ) (hi₁ : i₁ < D.s D.a0)
    (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) :
    ex p (fun x => s062W D x ^ 2) ≤
      (s062Cfg n D.s).card * ((1 - p) ^ (2 * α) *
          s062e0 (1 - p) D.s D.rq ^ (2 * (n - 2 * ∑ a, D.s a)) *
          (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) * s062P n D.s θ +
            s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) +
        (M : ℝ) ^ 2 * ((n.choose (D.s D.a0) : ℝ) * ∑ i ∈ Ioc i₁ i₂, ((D.s D.a0).choose i : ℝ) *
          ((n - D.s D.a0).choose (D.s D.a0 - i) : ℝ) * (1 - p) ^ (2 * D.s D.a0 ^ 2 - i ^ 2)) +
        M * (ex p (s062W D) / ι * ∑ i ∈ Ioc i₂ (D.s D.a0), ((D.s D.a0).choose i : ℝ) *
          (((((∑ a, D.s a : ℕ) : ℝ) * (1 - p) ^ i + n * (1 - p) ^ (2 * i)) /
            s062e0 (1 - p) D.s D.rq) ^ (D.s D.a0 - i) / (D.s D.a0 - i).factorial)) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := s062e0 q D.s D.rq with he0def
  set k := D.s D.a0 with hk
  set cfg := s062Cfg n D.s with hcfg
  set iS : Finset (Fin n) → Finset (Fin n) → ℕ := fun S S' => (S ∩ S').card with hiS
  set FarB := q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
    (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * s062P n D.s θ +
      s062Dl R n ε e0 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) with hFarB
  set CS := ∑ i ∈ Ioc i₂ k, (k.choose i : ℝ) *
    (((((∑ a, D.s a : ℕ) : ℝ) * q ^ i + n * q ^ (2 * i)) / e0) ^ (k - i) / (k - i).factorial)
    with hCS
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun i _ => by positivity
  set f : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → ℝ :=
    fun ω ω' => pr p (fun x => D.Good ω x ∧ D.Good ω' x) with hf
  have hf0 : ∀ ω ω', 0 ≤ f ω ω' := fun _ _ => pr_nonneg hp.le hp1.le _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  -- the three parts for one `ω`
  have hsplit : ∀ ω, ∑ ω' ∈ cfg, f ω ω' =
      ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' +
      ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' +
      ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' := by
    intro ω
    rw [← Finset.sum_filter_add_sum_filter_not cfg (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁),
      ← Finset.sum_filter_add_sum_filter_not (cfg.filter fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁)
        (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₂), Finset.filter_filter, Finset.filter_filter]
    ring
  -- far
  have hfar : ∀ ω ∈ cfg,
      ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' ≤ FarB := by
    intro ω hω
    calc ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω'
        ≤ ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁),
            q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
              (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
                s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum fun ω' hω' => ?_
          obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
          have hne : ω D.a0 ≠ ω' D.a0 := by
            intro he
            have h1 : iS (ω D.a0) (ω' D.a0) = k := by
              simp only [iS, he, inter_self]; exact (s062_mem_cfg.1 hω'c).1 _
            omega
          have hV := s143_restr_valid hD (Or.inl hne)
          have := s062_far_pair (s143Restr D ω ω') hV hp hp1 hω hω'c (hα ω hω) (hα ω' hω'c) x₀
            hε0 hε hθ hθ' he0 (hΛ ω hω ω' hω'c hi)
          rw [s143_pr_restr] at this
          exact this
      _ ≤ ∑ ω' ∈ cfg, q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
              (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
                s062Dl R n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => ?_
          have := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
          have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
          have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
          positivity
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
            (s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0 * ∑ ω' ∈ cfg, θ ^ (s062U ω ∩ s062U ω').card +
              s062Dl R n ε e0 / θ' ^ (x₀ + 1) *
                ∑ ω' ∈ cfg, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ FarB := by
          have h1 := s062_sum_theta D.s hω hθ
          have h2 := s062_sum_theta D.s hω (mul_nonneg hθ (by linarith : (0 : ℝ) ≤ θ'))
          have := s062Dl_nonneg R n (b := ε ^ 2 * q⁻¹ ^ x₀) (e := e0) (by positivity)
          have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
          have : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
          rw [hFarB]
          gcongr
  -- the middle and close parts, grouped by the first set
  have hmid1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤
      M * ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
        pr p (fun x => D.Good ω x ∧ Ind S' x) := fun ω _ =>
    s143_sum_first D hD hp hp1 (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂)
  have hclose1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤ M * (pr p (D.Good ω) / ι * CS) := by
    intro ω hω
    have hV := s143_restr_valid hD (ω := ω) (ω' := ω) (Or.inr rfl)
    refine (s143_sum_first D hD hp hp1
      (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => iS (ω D.a0) S') (t := Ioc i₂ k)]
    · calc ∑ i ∈ Ioc i₂ k, ∑ S' ∈ ((powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂)).filter
              (fun S' => iS (ω D.a0) S' = i), pr p (fun x => D.Good ω x ∧ Ind S' x)
          ≤ ∑ i ∈ Ioc i₂ k, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => (ω D.a0 ∩ S').card = i), pr p (fun x => D.Good ω x ∧ Ind S' x) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ => pr_nonneg hp.le hp1.le _
            intro S' hS'
            simp only [mem_filter] at hS' ⊢
            exact ⟨hS'.1.1, hS'.2⟩
        _ ≤ ∑ i ∈ Ioc i₂ k, q ^ α * e0 ^ (n - ∑ a, D.s a) * ((k.choose i : ℝ) *
              (((((∑ a, D.s a : ℕ) : ℝ) * q ^ i + n * q ^ (2 * i)) / e0) ^ (k - i) /
                (k - i).factorial)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := s062_close_sum (s143Restr D ω ω) hV hp hp1 hω (hα ω hω) he0 htn i
            simp only [s143_pr_restr1] at h
            exact h
        _ = q ^ α * e0 ^ (n - ∑ a, D.s a) * CS := by rw [hCS, Finset.mul_sum]
        _ ≤ pr p (D.Good ω) / ι * CS := by
            refine mul_le_mul_of_nonneg_right ?_ hCS0
            rw [le_div_iff₀ hι]
            have := hπ ω hω
            linarith
    · intro S' hS'
      obtain ⟨h1, h2, h3⟩ := by simpa only [mem_filter] using hS'
      have hle : iS (ω D.a0) S' ≤ k := by
        have := card_le_card (inter_subset_right (s₁ := ω D.a0) (s₂ := S'))
        rw [(mem_powersetCard.1 h1).2] at this; exact this
      simp only [Finset.mem_Ioc]
      omega
  -- the middle part, summed over `ω`
  have hmid2 : ∑ ω ∈ cfg, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
        pr p (fun x => D.Good ω x ∧ Ind S' x) ≤
      M * ((n.choose k : ℝ) * ∑ i ∈ Ioc i₁ i₂, (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
        q ^ (2 * k ^ 2 - i ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Fin m → Finset (Fin n) => ω D.a0)
      (t := powersetCard k (univ : Finset (Fin n)))]
    · calc ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ ω ∈ cfg.filter (fun ω => ω D.a0 = S),
            ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS (ω D.a0) S' ≤ i₁ ∧ iS (ω D.a0) S' ≤ i₂),
              pr p (fun x => D.Good ω x ∧ Ind S' x)
          = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              ∑ ω ∈ cfg.filter (fun ω => ω D.a0 = S), pr p (fun x => Ind S' x ∧ D.Good ω x) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_comm' (t' := (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂))
              (s' := fun _ => cfg.filter (fun ω => ω D.a0 = S))]
            · refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun ω _ =>
                pr_congr fun x => and_comm
            · intro ω S'
              constructor
              · rintro ⟨hω, hS'⟩
                have e := (mem_filter.1 hω).2
                rw [e] at hS'
                exact ⟨hω, hS'⟩
              · rintro ⟨hω, hS'⟩
                have e := (mem_filter.1 hω).2
                rw [← e] at hS'
                exact ⟨hω, hS'⟩
        _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              M * pr p (fun x => Ind S' x ∧ Ind S x) := by
            refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun S' _ => ?_
            refine s143_sum_mult hp.le hp1.le _ _ _ _ M (fun x T hT hB => ?_)
              (fun x ω1 h1 g1 => ?_)
            · refine hD.mult S x T fun ω1 h1 => ?_
              have h2 := mem_filter.1 (hT h1)
              exact ⟨h2.1, h2.2, hB ω1 h1⟩
            · obtain ⟨h1, e1⟩ := mem_filter.1 h1
              rw [← e1]
              exact fun i hi => hD.good_A ω1 h1 x g1 i (hD.ind_sub ω1 h1 hi)
        _ = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), ∑ S' ∈ (powersetCard k
              (univ : Finset (Fin n))).filter (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂),
              M * q ^ (2 * k ^ 2 - (iS S S') ^ 2) := by
            refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun S' hS' => ?_
            have hSk := (mem_powersetCard.1 hS).2
            have hS'k := (mem_powersetCard.1 (mem_filter.1 hS').1).2
            rw [show (fun x => Ind S' x ∧ Ind S x) = fun x => ∀ i ∈ S ×ˢ S ∪ S' ×ˢ S',
                x i = false from funext fun x => propext (by
                  simp only [Ind, mem_union]; constructor
                  · rintro ⟨h1, h2⟩ i (hi | hi)
                    · exact h2 i hi
                    · exact h1 i hi
                  · intro h; exact ⟨fun i hi => h i (Or.inr hi), fun i hi => h i (Or.inl hi)⟩),
              pr_allFalse]
            congr 2
            have := card_sq_union S S'
            rw [hSk, hS'k] at this
            simp only [iS]
            omega
        _ ≤ ∑ S ∈ powersetCard k (univ : Finset (Fin n)), M * ∑ i ∈ Ioc i₁ i₂,
              (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * q ^ (2 * k ^ 2 - i ^ 2) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hM0
            have hSk := (mem_powersetCard.1 hS).2
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => iS S S') (t := Ioc i₁ i₂)]
            · refine Finset.sum_le_sum fun i _ => ?_
              rw [Finset.sum_congr rfl fun S' hS' => by rw [(mem_filter.1 hS').2],
                Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h := card_meet_le (i := i) S hSk
              have hsub : ((powersetCard k (univ : Finset (Fin n))).filter
                  (fun S' => ¬ iS S S' ≤ i₁ ∧ iS S S' ≤ i₂)).filter (fun S' => iS S S' = i) ⊆
                  (powersetCard k (univ : Finset (Fin n))).filter
                    (fun S' => (S ∩ S').card = i) := by
                intro S' hS'; simp only [mem_filter] at hS' ⊢; exact ⟨hS'.1.1, hS'.2⟩
              have := (card_le_card hsub).trans h
              exact_mod_cast this
            · intro S' hS'
              simp only [mem_filter] at hS'
              simp only [Finset.mem_Ioc]
              omega
        _ = _ := by rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    · intro ω hω
      exact mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hω).1 _⟩
  -- assemble
  rw [s062_ex_W_sq, s062_ex_W]
  change ∑ ω ∈ cfg, ∑ ω' ∈ cfg, f ω ω' ≤ _
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₁), f ω ω' ≤
      cfg.card * FarB := by
    calc _ ≤ ∑ ω ∈ cfg, FarB := Finset.sum_le_sum fun ω hω => hfar ω hω
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤
      (M : ℝ) ^ 2 * ((n.choose k : ℝ) * ∑ i ∈ Ioc i₁ i₂, (k.choose i : ℝ) *
        ((n - k).choose (k - i) : ℝ) * q ^ (2 * k ^ 2 - i ^ 2)) := by
    refine (Finset.sum_le_sum fun ω hω => hmid1 ω hω).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hmid2 hM0).trans (le_of_eq (by ring))
  have e3 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤
      M * ((∑ ω ∈ cfg, pr p (D.Good ω)) / ι * CS) := by
    calc _ ≤ ∑ ω ∈ cfg, M * (pr p (D.Good ω) / ι * CS) :=
          Finset.sum_le_sum fun ω hω => hclose1 ω hω
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  linarith

end main

section ratio

variable (D : S062Data n m R)

/-- **The ratio at a fixed `n`.** -/
theorem s143_ratio_le {M : ℕ} (hD : S143Val D M) (hM1 : 1 ≤ M) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ : ℕ) (hi₁ : i₁ < D.s D.a0)
    (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * (s062e0 (1 - p) D.s D.rq)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      s062Mid p n (D.s D.a0) i₁ i₂ / ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)) / M) ^ 2 +
      s062Close p n (D.s D.a0) (∑ a, D.s a) i₂ (s062e0 (1 - p) D.s D.rq) /
        (ι * ((s062Cfg n D.s).card * ((1 - p) ^ α * ι *
          s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a)) / M)) := by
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
  have hmain := s143_ex_W_sq_le D hD hp hp1 hα hι hπ he0 x₀ i₁ i₂ hi₁ hε0 hε hθ hθ' hΛ htn
  rw [← hq, ← he0def, ← hN, ← ht] at hmain
  set D1 := s062Dl R n (ε ^ 2 * q⁻¹ ^ x₀) e0
  set D2 := s062Dl R n ε e0
  have hD1 : 0 ≤ D1 := s062Dl_nonneg R n (by positivity)
  have hD2 : 0 ≤ D2 := s062Dl_nonneg R n hε0
  have hθθ : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
  have hθx : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set Mid := s062Mid p n (D.s D.a0) i₁ i₂
  set Cl := s062Close p n (D.s D.a0) t i₂ e0
  have hMid0 : 0 ≤ Mid := by
    unfold Mid s062Mid
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  have hCl0 : 0 ≤ Cl := Finset.sum_nonneg fun i _ => by positivity
  have hmain' : ex p (fun x => s062W D x ^ 2) ≤
      N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + (M : ℝ) ^ 2 * Mid +
        M * (ex p (s062W D) / ι * Cl) := by
    convert hmain using 3 <;> rfl
  -- the far part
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
  have hfar : N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
        D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2
        ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / (N * π) ^ 2 :=
          div_le_div_of_nonneg_left hX (by positivity)
            (pow_le_pow_left₀ (by positivity) hEW 2)
      _ = ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * s062P n D.s θ +
            D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ')) / N := by
          rw [hπdef, he2t]
          have : q ^ (2 * α) = (q ^ α) ^ 2 := by ring
          rw [this]
          have : e0 ^ (2 * (n - t)) = (e0 ^ (n - t)) ^ 2 := by ring
          rw [this]
          field_simp
      _ ≤ ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) * (D1 * (Cp * Q1) + D2 / θ' ^ (x₀ + 1) * (Cp * Q2)) /
            (Cp * (1 - (t : ℝ) ^ 2 / n)) := by
          gcongr
      _ = _ := by field_simp
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hmid : (M : ℝ) ^ 2 * Mid / ex p (s062W D) ^ 2 ≤ Mid / (N * π / M) ^ 2 := by
    rw [show Mid / (N * π / M) ^ 2 = (M : ℝ) ^ 2 * Mid / (N * π) ^ 2 by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hEW 2)
  have hcl : M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 ≤ Cl / (ι * (N * π / M)) := by
    rw [show M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 =
      M * Cl / (ι * ex p (s062W D)) by field_simp,
      show Cl / (ι * (N * π / M)) = M * Cl / (ι * (N * π)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hEW hι.le)
  calc ex p (fun x => s062W D x ^ 2) / ex p (s062W D) ^ 2
      ≤ (N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) + (M : ℝ) ^ 2 * Mid +
          M * (ex p (s062W D) / ι * Cl)) /
          ex p (s062W D) ^ 2 := div_le_div_of_nonneg_right hmain' (by positivity)
    _ = N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (D1 * s062P n D.s θ +
          D2 / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) / ex p (s062W D) ^ 2 +
        (M : ℝ) ^ 2 * Mid / ex p (s062W D) ^ 2 +
        M * (ex p (s062W D) / ι * Cl) / ex p (s062W D) ^ 2 := by
        rw [add_div, add_div]
    _ ≤ _ := by
        have := add_le_add (add_le_add hfar hmid) hcl
        convert this using 2

end ratio

set_option maxHeartbeats 1000000 in
-- many real-number estimates in one proof
/-- **Presence at `p = 1/2` from a configuration with multiplicity at most `M`.** -/
theorem s143_present_half {F : Type*} (RF : F → F → Prop) (D : (n : ℕ) → S062Data n m R)
    (M : ℕ → ℕ) (hM1 : ∀ᶠ n in atTop, 1 ≤ M n)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) (α : ℕ → ℕ) (ι : ℕ → ℝ) (i₁ i₂ : ℕ → ℕ)
    {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, S143Val (D n) (M n))
    (hi₁k : ∀ᶠ n in atTop, i₁ n < (D n).s (D n).a0)
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      s062e0 (1 - 1 / 2) (D n).s (D n).rq ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
      (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s184θ c n ^ (s062U ω ∩ s062U ω').card)
    (hi₂ : ∀ᶠ n in atTop, 3 / 5 * s059L n ≤ i₂ n)
    (hE : Tendsto (fun n => s062Elow (1 / 2) (D n) (α n) (ι n) / M n) atTop atTop)
    (hMid : Tendsto (fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) /
      (s062Elow (1 / 2) (D n) (α n) (ι n) / M n) ^ 2) atTop (𝓝 0))
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  set Elow := fun n => s062Elow (1 / 2) (D n) (α n) (ι n) with hElow
  set Elm := fun n => Elow n / M n with hElm
  set Mid := fun n => s062Mid (1 / 2) n ((D n).s (D n).a0) (i₁ n) (i₂ n) with hMiddef
  set G := fun n : ℕ => s184G c R K (s059L n) (ι n) (Mid n) (Elm n) with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (4 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
      (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (4 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-((1 - c) * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 * (1 - c) / 4 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have hB : Tendsto (fun n => 2 / (ι n * Elm n)) atTop (𝓝 0) := by
      have := (hι.pos_mul_atTop one_pos hE)
      exact (tendsto_const_nhds (x := (2 : ℝ))).div_atTop this
    have := (hA.add hMid).add hB
    have h10 : (1 : ℝ) + 0 + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => rfl
  refine s062_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap ?_ G ?_ hG1 hEv
  · -- `E W > 0`
    filter_upwards [hE.eventually_gt_atTop 0, hπ, hM1] with n hpos hπn hMn
    have hM0 : (0 : ℝ) < M n := by exact_mod_cast hMn
    have hpos' : 0 < Elow n := by
      have : 0 < Elow n / M n := hpos
      exact (div_pos_iff_of_pos_right hM0).1 this
    calc 0 < Elow n := hpos'
      _ ≤ ex (1 / 2) (s062W (D n)) := by
          rw [s062_ex_W]
          simp only [Elow, s062Elow]
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ω hω => hπn ω hω
  · -- the ratio is at most `G`
    have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
    have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
    have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
    have e4 := s062_ev_small 2 (b := (1 - c) / 2) (by linarith) (4 * K ^ 2) (c := 1) one_pos
    have e5 := s062_ev_small 2 (b := 3 / 5) (by norm_num) (2 * K ^ 2) (c := 1 / 4) (by norm_num)
    have e6 := s062_ev_small 1 (b := 1 / 5) (by norm_num) (2 * K) (c := 1 / 4) (by norm_num)
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hi₂, e1, e2, e3, e4, e5, e6, e7,
      eventually_ge_atTop 1, hM1, hi₁k] with n hv hαn hι0n hπn htn hεn hΛn hi₂n h1 h2 h3 h4 h5 h6
      h7 hn hMn hi₁n
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set k := (D n).s (D n).a0 with hkdef
    set e0 := s062e0 (1 - 1 / 2) (D n).s (D n).rq with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
    have hkt : (k : ℝ) ≤ t := by
      have : k ≤ t := Finset.single_le_sum (f := (D n).s) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact_mod_cast this
    have hkK : (k : ℝ) ≤ K * L := hkt.trans htn
    have ht0 : (0 : ℝ) ≤ t := by positivity
    have ht2 : (t : ℝ) ^ 2 < n := by
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have h2' : K ^ 2 * L ^ 2 ≤ 1 / 2 * n := by
        rw [← hinv] at h2
        have hn' : (n : ℝ) ≠ 0 := hn0.ne'
        calc K ^ 2 * L ^ 2 = K ^ 2 * (L ^ 2 * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
          _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith
    have h2t : 2 * t ≤ n := by
      have : 2 * (t : ℝ) ≤ n := by
        have h3' : 2 * K * L ≤ 1 / 2 * n := by
          rw [← hinv] at h3
          have hn' : (n : ℝ) ≠ 0 := hn0.ne'
          calc 2 * K * L = 2 * K * (L * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
            _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h3 hn0.le
        nlinarith
      exact_mod_cast this
    -- `e₀`
    set ε := K * L / n with hεdef
    have hε0 : 0 ≤ ε := by positivity
    have hx : (R : ℝ) * ε ≤ 1 / 2 := by
      rw [hεdef, div_eq_mul_inv, hinv]
      have : (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) ≤ 4 * R * K * (L * (2 : ℝ) ^ (-L)) := by
        have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
        nlinarith
      linarith
    have he0ge : 1 - R * ε ≤ e0 := s062_e0_ge (by norm_num) (by norm_num) _ _ hεn
    have he0h : 1 / 2 ≤ e0 := by linarith
    have he0 : 0 < e0 := by linarith
    have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
    -- the ratio bound
    have hθ : 0 ≤ s184θ c n := by unfold s184θ; positivity
    have hθ' : 1 ≤ s184θ' c n := by
      unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s,
        (ω (D n).a0 ∩ ω' (D n).a0).card ≤ i₁ n →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s184θ c n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := s143_ratio_le (D n) hv hMn (by norm_num) (by norm_num) hαn hι0n hπn he0 (s062x0 n)
      (i₁ n) (i₂ n) hi₁n hε0 hεn hθ hθ' hΛ' h2t ht2
    refine hr.trans ?_
    simp only [G, s184G]
    rw [← he0def]
    -- the pieces
    have hp1 : e0⁻¹ ^ (2 * t) ≤ Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) := by
      have hxR : (R : ℝ) * ε ≤ 1 / 2 := hx
      have h1' : e0⁻¹ ≤ (1 - R * ε)⁻¹ := inv_anti₀ (by nlinarith) he0ge
      have h2' := s062_inv_le_exp (by positivity) hxR
      calc e0⁻¹ ^ (2 * t) ≤ (Real.exp (2 * (R * ε))) ^ (2 * t) :=
            pow_le_pow_left₀ (by positivity) (h1'.trans h2') _
        _ = Real.exp (4 * t * (R * ε)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ _ := by
            refine Real.exp_le_exp.2 ?_
            rw [hεdef, div_eq_mul_inv, hinv]
            have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
            have e : 4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) =
                4 * (K * L) * (R * (K * L * (2 : ℝ) ^ (-L))) := by ring_nf
            rw [e]
            exact mul_le_mul_of_nonneg_right (by linarith) this
    have hp2 : (t : ℝ) ^ 2 / n ≤ K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
      rw [div_eq_mul_inv, hinv]
      have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have e : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        ring_nf
      rw [e]; exact mul_le_mul_of_nonneg_right this h2L.le
    have hb1 : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) < 1 := by
      have : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-L)) := by
        ring_nf
      rw [this]; linarith
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by linarith
    -- `D₁`
    have hD1 : s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 ≤
        Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have hx0 : (2 : ℝ) ^ s062x0 n ≤ (2 : ℝ) ^ (L / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num, hεdef]
      have hnε : (n : ℝ) * (K * L / n) ^ 2 = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
        rw [← hinv]; field_simp
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ((K * L / n) ^ 2 * 2 ^ s062x0 n) / e0 ^ 2)
          = (R : ℝ) ^ 2 * ((n : ℝ) * (K * L / n) ^ 2) * 2 ^ s062x0 n * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 2) * 4 := by
            rw [hnε]; gcongr
        _ = 4 * R ^ 2 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L / 2))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `Q₁`
    have hnt : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * t : ℝ) ≤ n := by exact_mod_cast h2t
      linarith
    have hntpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by linarith
    have hQ : ∀ z : ℝ, 0 ≤ z → (((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (2 * t * (t * z + t) / n) := by
      intro z hz
      have e : ((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ) = 1 + (t * z + t) / ((n - t : ℕ) : ℝ) := by
        have hne : ((n - t : ℕ) : ℝ) ≠ 0 := hntpos.ne'
        field_simp
        rw [Nat.cast_sub (by omega)]; ring
      rw [e]
      refine (one_add_pow_le_exp (by positivity) t).trans (Real.exp_le_exp.2 ?_)
      have : (t * z + t) / ((n - t : ℕ) : ℝ) ≤ 2 * ((t * z + t) / n) := by
        rw [div_le_iff₀ hntpos]
        rw [show 2 * ((t * z + t) / (n : ℝ)) * ((n - t : ℕ) : ℝ) =
          (t * z + t) * (2 * ((n - t : ℕ) : ℝ) / n) by field_simp]
        have : 1 ≤ 2 * ((n - t : ℕ) : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
        have h0 : 0 ≤ (t : ℝ) * z + t := by positivity
        nlinarith
      rw [show 2 * (t : ℝ) * (t * z + t) / n = t * (2 * ((t * z + t) / n)) by ring]
      exact mul_le_mul_of_nonneg_left this ht0
    have hθ2 : s184θ c n + 1 ≤ 2 * (2 : ℝ) ^ (c * L) := by
      unfold s184θ
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (c * L) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hQ1 : (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s184θ c n + t) / n = 2 * t ^ 2 * (s184θ c n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s184θ c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ (c * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (c * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    -- `D₂ Q₂ / θ'^{x₀+1}`
    have hD2 : s062Dl R n ε e0 ≤ Real.exp (4 * R ^ 2 * K * L) := by
      unfold s062Dl
      refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
      have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      calc (n : ℝ) * ((R : ℝ) ^ 2 * ε / e0 ^ 2) = (R : ℝ) ^ 2 * (n * ε) * (e0 ^ 2)⁻¹ := by ring
        _ ≤ (R : ℝ) ^ 2 * (K * L) * 4 := by
            rw [hεdef, show (n : ℝ) * (K * L / n) = K * L by field_simp]; gcongr
        _ = _ := by ring
    have hQ2 : (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s184θ c n * s184θ' c n) + t) / n =
          2 * t ^ 2 * (s184θ c n * s184θ' c n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s184θ c n * s184θ' c n + 1 ≤ 2 * (2 : ℝ) ^ ((1 + c) / 2 * L) := by
        unfold s184θ s184θ'
        rw [← Real.rpow_add (by norm_num)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + c) / 2 * L) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have e2 : c * L + (1 - c) / 2 * L = (1 + c) / 2 * L := by ring
        rw [e2]; linarith
      calc 2 * (t : ℝ) ^ 2 * (s184θ c n * s184θ' c n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ ((1 + c) / 2 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ ((1 + c) / 2 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) / 2 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) ≤ s184θ' c n ^ (s062x0 n + 1) := by
      unfold s184θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc' : 0 ≤ (1 - c) / 2 * L := mul_nonneg (by linarith) hL0
      have : (1 - c) / 2 * L * (L / 2) ≤ (1 - c) / 2 * L * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx hc'
      have := mul_le_mul_of_nonneg_left this hl2.le
      calc Real.log 2 * (1 - c) / 4 * L ^ 2 = Real.log 2 * ((1 - c) / 2 * L * (L / 2)) := by ring
        _ ≤ _ := this
    have hp6 : s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2) := by
      have hpos : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) *
              Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- the close term
    have hcl : s062Close (1 / 2) n k t (i₂ n) e0 ≤ 2 := by
      refine s062_close_le_two hn hK he0h hkK htn hi₂n ?_
      simp only [pow_one]
      linarith
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elm n := by
      simp only [Elm, Elow, s062Elow]; positivity
    have hMid0 : 0 ≤ Mid n := by
      simp only [Mid, s062Mid]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have hT3 : s062Close (1 / 2) n k t (i₂ n) e0 / (ι n * Elm n) ≤ 2 / (ι n * Elm n) := by
      gcongr
    have e_mid : s062Mid (1 / 2) n k (i₁ n) (i₂ n) /
        ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t)) / M n) ^ 2 =
        Mid n / Elm n ^ 2 := rfl
    have e_cl : s062Close (1 / 2) n k t (i₂ n) e0 /
        (ι n * ((s062Cfg n (D n).s).card * ((1 - 1 / 2 : ℝ) ^ α n * ι n * e0 ^ (n - t)) /
          M n)) = s062Close (1 / 2) n k t (i₂ n) e0 / (ι n * Elm n) := rfl
    rw [e_mid, e_cl]
    linarith

end Modal.Random
