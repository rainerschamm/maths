import Maths.Random.S104Good

/-!
# S104, part 3: the second moment at a fixed `n` (the engine)

`s104_ex_W_sq_le`: for data with multiplicity `M` (`S143Val`), the second moment of the count
splits by `i = |S ∩ S'|` into far pairs (`i ≤ i₁`, the pair bound with `Λ`), middle pairs
(`i₁ < i ≤ i₂`, `M²` times the pairs of independent seeds), close pairs (`i₂ < i ≤ i₃`, `M` times
one configuration and an independent seed) and the pairs with the same seed, provided no two good
configurations have `i₃ < i < k`. This is `s143_ex_W_sq_le` (`Maths/Random/S143Eng.lean`) with
the close range cut at `i₃` and the same-seed pairs kept apart; the proof is a copy of it.
For frame 16119775 the pairs with `k - 4 ≤ i < k` are excluded by `N1` (`s104_N1_pair`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

variable {n m R : ℕ} {p : ℝ}

section main

variable (D : S062Data n m R)

/-- **The second moment of `W` at a fixed `n`, with multiplicity `M`**, with the close range cut
at `i₃` and the pairs with the same first set kept apart. -/
theorem s104_ex_W_sq_le {M : ℕ} (hD : S143Val D M) (hp : 0 < p) (hp1 : p < 1)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * s062e0 (1 - p) D.s D.rq ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < s062e0 (1 - p) D.s D.rq) {ε θ θ' : ℝ} (x₀ i₁ i₂ i₃ : ℕ) (hi₁ : i₁ < D.s D.a0)
    (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, (ω D.a0 ∩ ω' D.a0).card ≤ i₁ →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (htn : 2 * ∑ a, D.s a ≤ n)
    (hK : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, i₃ < (ω D.a0 ∩ ω' D.a0).card →
      (ω D.a0 ∩ ω' D.a0).card < D.s D.a0 → ∀ x, ¬ (D.Good ω x ∧ D.Good ω' x)) :
    ex p (fun x => s062W D x ^ 2) ≤
      (s062Cfg n D.s).card * ((1 - p) ^ (2 * α) *
          s062e0 (1 - p) D.s D.rq ^ (2 * (n - 2 * ∑ a, D.s a)) *
          (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (s062e0 (1 - p) D.s D.rq) * s062P n D.s θ +
            s062Dl R n ε (s062e0 (1 - p) D.s D.rq) / θ' ^ (x₀ + 1) * s062P n D.s (θ * θ'))) +
        (M : ℝ) ^ 2 * ((n.choose (D.s D.a0) : ℝ) * ∑ i ∈ Ioc i₁ i₂, ((D.s D.a0).choose i : ℝ) *
          ((n - D.s D.a0).choose (D.s D.a0 - i) : ℝ) * (1 - p) ^ (2 * D.s D.a0 ^ 2 - i ^ 2)) +
        M * (ex p (s062W D) / ι * ∑ i ∈ Ioc i₂ i₃, ((D.s D.a0).choose i : ℝ) *
          (((((∑ a, D.s a : ℕ) : ℝ) * (1 - p) ^ i + n * (1 - p) ^ (2 * i)) /
            s062e0 (1 - p) D.s D.rq) ^ (D.s D.a0 - i) / (D.s D.a0 - i).factorial)) +
        ∑ ω ∈ s062Cfg n D.s, ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => ω' D.a0 = ω D.a0),
          pr p (fun x => D.Good ω x ∧ D.Good ω' x) := by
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
  set CS := ∑ i ∈ Ioc i₂ i₃, (k.choose i : ℝ) *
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
  have hclose1 : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => (¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂) ∧ iS (ω D.a0) (ω' D.a0) ≤ i₃), f ω ω' ≤
        M * (pr p (D.Good ω) / ι * CS) := by
    intro ω hω
    have hV := s143_restr_valid hD (ω := ω) (ω' := ω) (Or.inr rfl)
    refine (s143_sum_first D hD hp hp1
      (fun S' => (¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂) ∧
        iS (ω D.a0) S' ≤ i₃)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S' => iS (ω D.a0) S') (t := Ioc i₂ i₃)]
    · calc ∑ i ∈ Ioc i₂ i₃, ∑ S' ∈ ((powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => (¬ iS (ω D.a0) S' ≤ i₁ ∧ ¬ iS (ω D.a0) S' ≤ i₂) ∧
                iS (ω D.a0) S' ≤ i₃)).filter
              (fun S' => iS (ω D.a0) S' = i), pr p (fun x => D.Good ω x ∧ Ind S' x)
          ≤ ∑ i ∈ Ioc i₂ i₃, ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun S' => (ω D.a0 ∩ S').card = i), pr p (fun x => D.Good ω x ∧ Ind S' x) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun _ _ _ => pr_nonneg hp.le hp1.le _
            intro S' hS'
            simp only [mem_filter] at hS' ⊢
            exact ⟨hS'.1.1, hS'.2⟩
        _ ≤ ∑ i ∈ Ioc i₂ i₃, q ^ α * e0 ^ (n - ∑ a, D.s a) * ((k.choose i : ℝ) *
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
      obtain ⟨-, ⟨-, h3⟩, h4⟩ := by simpa only [mem_filter] using hS'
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
  have hrest : ∀ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => (¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂) ∧ ¬ iS (ω D.a0) (ω' D.a0) ≤ i₃), f ω ω' ≤
      ∑ ω' ∈ cfg.filter (fun ω' => ω' D.a0 = ω D.a0), f ω ω' := by
    intro ω hω
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω' => ω' D.a0 = ω D.a0)]
    rw [Finset.sum_eq_zero (s := (cfg.filter _).filter fun ω' => ¬ ω' D.a0 = ω D.a0), add_zero]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hf0 _ _
      intro ω' h'
      simp only [mem_filter] at h' ⊢
      exact ⟨h'.1.1, h'.2⟩
    · intro ω' h'
      simp only [mem_filter] at h'
      obtain ⟨⟨hω'c, -, h3⟩, hne⟩ := h'
      have hk0 : (ω D.a0).card = k := (s062_mem_cfg.1 hω).1 _
      have hk0' : (ω' D.a0).card = k := (s062_mem_cfg.1 hω'c).1 _
      have hlt : (ω D.a0 ∩ ω' D.a0).card < k := by
        rcases lt_or_eq_of_le (card_le_card (inter_subset_left (s₁ := ω D.a0) (s₂ := ω' D.a0)))
          with h | h
        · rwa [hk0] at h
        · exfalso; apply hne
          have h1 : ω D.a0 ∩ ω' D.a0 = ω D.a0 := eq_of_subset_of_card_le inter_subset_left h.ge
          have h2 : ω D.a0 ⊆ ω' D.a0 := h1 ▸ inter_subset_right
          exact (eq_of_subset_of_card_le h2 (by rw [hk0, hk0'])).symm
      refine le_antisymm ?_ (hf0 _ _)
      refine (pr_mono hp.le hp1.le (B := fun _ => False) fun x hx =>
        hK ω hω ω' hω'c (by simp only [iS] at h3; omega) hlt x hx).trans (le_of_eq ?_)
      unfold pr; simp
  have e3 : ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ¬ iS (ω D.a0) (ω' D.a0) ≤ i₁ ∧
        ¬ iS (ω D.a0) (ω' D.a0) ≤ i₂), f ω ω' ≤
      M * ((∑ ω ∈ cfg, pr p (D.Good ω)) / ι * CS) +
        ∑ ω ∈ cfg, ∑ ω' ∈ cfg.filter (fun ω' => ω' D.a0 = ω D.a0), f ω ω' := by
    calc _ ≤ ∑ ω ∈ cfg, (M * (pr p (D.Good ω) / ι * CS) +
            ∑ ω' ∈ cfg.filter (fun ω' => ω' D.a0 = ω D.a0), f ω ω') := by
          refine Finset.sum_le_sum fun ω hω => ?_
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun ω' => iS (ω D.a0) (ω' D.a0) ≤ i₃),
            Finset.filter_filter, Finset.filter_filter]
          exact add_le_add (hclose1 ω hω) (hrest ω hω)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
  linarith

end main

end Modal.Random
