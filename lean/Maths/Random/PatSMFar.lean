import Maths.Random.PatSM
import Maths.Random.S079Asym

/-!
# PatSM, part 2: the far pairs and presence at `p = 1/2` (pattern requirements)

The asymptotic layer of the pattern engine (`Maths/Random/PatSM.lean` has the probability layer).
It generalises `S064Valid` / `s064_far_pair` / `s064_ratio_le` / `s064_present_half`
(`Maths/Random/S064Gen.lean`), whose outside points could only have requirements "an arrow into
`ω a`" or "from `ω a`", to **arbitrary outside events**.

## The data (`PatData n m R`)

Configurations are tuples `ω : Fin m → Finset (Fin n)` of pairwise disjoint sets of sizes `s`
(`s062Cfg n s`), support `U ω = ⋃ ω a`. An application supplies

* `A ω`: the prescribed arrows (inside `U × U`), with values (any values: present or absent);
* `Good ω`: the good event;
* `Out ω v`: the **outside event** of a point `v ∉ U ω`: any event on the arrows between `v` and
  `U ω` (for example `PatSM.Avoid` of failure patterns);
* `e0`: a number with `Pr(Out ω v) = e0` in mind (used only through the hypotheses below);
* `rq : Fin R → Fin m × Bool`: *shadow requirements*, used only to measure how the failures of
  two configurations at one point overlap.

## The hypotheses (`PatData.Valid`)

* `A_sub`, `good_A`: `A ω ⊆ U × U`, and `Good ω` fixes the arrows of `A ω` to values `val`;
* `good_E`: `Good ω` implies `Out ω v` for every `v ∉ U ω`;
* `out_dep`: `Out ω v` depends only on the arrows between `v` and `U ω`;
* **`out_pair`** (the per-point pair bound, constants kept): for `v` outside both supports,
  `Pr(Out ω v ∧ Out ω' v) ≤ e0² + ∑_{r, r'} 2^{-|H_r(v) ∪ H'_{r'}(v)|}`, where `H_r(v)` are the
  arrow sets of the shadow requirements (`s062H`). With failure patterns this follows from
  `PatSM.psm_pr_avoid_pair_le` when `Pr(Out) = e0` and every failure pattern `r` of `Out ω v`
  contains the arrows `H_{ρ r}(v)` of a shadow requirement `ρ r` (`psm_out_pair_of_avoid`).
* `0 < e0 ≤ 1`.

## The theorem (`psm_present_half`)

At `p = 1/2`, `L = log₂ n`, `θ = 2^{(31/32)(L+1)}` (`s079θ`): if eventually the data are valid,
`|A ω| = α`, `Pr(Good ω) ≥ 2^{-α} ι e0^{n - t}` with `ι → 1`, the sizes are `O(L)`
(`t = ∑ s a ≤ K L`), the shadow requirements have `2^{-s_a} ≤ K L/n`, `e0 ≥ 1 - R K L/n`, the
far pairs (`far ω ω'`, any decidable relation) satisfy `2^{|A ω ∩ A ω'|} ≤ θ^{|U ∩ U'|}`, the
other pairs of each `ω` contribute at most `Pr(Good ω) Cl`, `E_low = |Cfg| 2^{-α} ι e0^{n-t} > 0`
and `Cl / E_low → 0`, and a good configuration gives a partition on an event `Ev` with
`Pr(¬Ev) → 0`, then the frame is present.

The theorem is in three layers: `psm_ratio_half` (the second-moment ratio is at most some
`G n → 1`), `psm_W0_tendsto` (hence `Pr(W = 0) → 0`, which is what a statement like
`S107Count` asks for) and `psm_present_half` (presence, given the partition map).

The proof is that of `s064_present_half` with `s062e0` replaced by `e0` and the pair bound
`s064_pr_pair_le` replaced by `psm_far_pr_pair_le` (built on `out_pair`).
-/

namespace Modal.PatSM

open Finset Filter Topology Modal.Random Modal.S045

variable {n m R : ℕ} {p : ℝ}

local notation "Dep" => Modal.Random.DependsOn

/-- The data of a configuration with pattern requirements. -/
structure PatData (n m R : ℕ) where
  s : Fin m → ℕ
  rq : Fin R → Fin m × Bool
  A : (Fin m → Finset (Fin n)) → Finset (Fin n × Fin n)
  Good : (Fin m → Finset (Fin n)) → (Fin n × Fin n → Bool) → Prop
  Out : (Fin m → Finset (Fin n)) → Fin n → (Fin n × Fin n → Bool) → Prop
  e0 : ℝ

/-- The hypotheses on the data. -/
structure PatData.Valid (D : PatData n m R) : Prop where
  A_sub : ∀ ω, D.A ω ⊆ s062U ω ×ˢ s062U ω
  good_A : ∀ ω ∈ s062Cfg n D.s, ∃ val : Fin n × Fin n → Bool,
    ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = val i
  good_E : ∀ ω ∈ s062Cfg n D.s, ∀ x, D.Good ω x → ∀ v ∉ s062U ω, D.Out ω v x
  out_dep : ∀ ω ∈ s062Cfg n D.s, ∀ v ∉ s062U ω, Dep (D.Out ω v) ↑(s062KK (s062U ω) v)
  out_pair : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, ∀ v, v ∉ s062U ω → v ∉ s062U ω' →
    pr (1 / 2) (fun x => D.Out ω v x ∧ D.Out ω' v x) ≤
      D.e0 ^ 2 + ∑ rs : Fin R × Fin R,
        (1 - 1 / 2 : ℝ) ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card
  e0_pos : 0 < D.e0
  e0_le : D.e0 ≤ 1

/-- `W`: the number of good configurations. -/
noncomputable def psmW (D : PatData n m R) (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ ω ∈ s062Cfg n D.s, ind (D.Good ω) x

lemma psm_ex_W (D : PatData n m R) :
    ex p (psmW D) = ∑ ω ∈ s062Cfg n D.s, pr p (D.Good ω) := by
  unfold psmW; rw [ex_sum]; simp_rw [ex_ind]

lemma psm_ex_W_sq (D : PatData n m R) :
    ex p (fun x => psmW D x ^ 2) =
      ∑ ω ∈ s062Cfg n D.s, ∑ ω' ∈ s062Cfg n D.s, pr p (fun x => D.Good ω x ∧ D.Good ω' x) := by
  unfold psmW
  simp_rw [sq, Finset.sum_mul_sum, ind_mul_ind]
  rw [ex_sum]; simp_rw [ex_sum, ex_ind]

/-- The lower bound `|Cfg| q^α ι e₀^{n-t}` for `E W`. -/
noncomputable def psmElow (p : ℝ) (D : PatData n m R) (α : ℕ) (ι : ℝ) : ℝ :=
  (s062Cfg n D.s).card * ((1 - p) ^ α * ι * D.e0 ^ (n - ∑ a, D.s a))

/-- **The per-point pair bound from failure patterns.** If the outside event is `Avoid F P` with
probability `e0`, and every failure pattern `r` contains the arrows of the shadow requirement
`ρ r` (an injection is not needed), then `out_pair` holds at this point. -/
theorem psm_out_pair_of_avoid {ι ι' : Type*} (F : Finset ι) (P : ι → Pat n) (F' : Finset ι')
    (P' : ι' → Pat n) (rq : Fin R → Fin m × Bool) (ω ω' : Fin m → Finset (Fin n)) (v : Fin n)
    (ρ : ι → Fin R) (ρ' : ι' → Fin R)
    (hρ : ∀ r ∈ F, s062H rq ω v (ρ r) ⊆ (P r).K) (hρ' : ∀ r ∈ F', s062H rq ω' v (ρ' r) ⊆ (P' r).K)
    (hinj : Set.InjOn ρ F) (hinj' : Set.InjOn ρ' F') {e0 : ℝ}
    (he : pr (1 / 2) (Avoid F P) = e0) (he' : pr (1 / 2) (Avoid F' P') = e0) :
    pr (1 / 2) (fun x => Avoid F P x ∧ Avoid F' P' x) ≤
      e0 ^ 2 + ∑ rs : Fin R × Fin R,
        (1 - 1 / 2 : ℝ) ^ (s062H rq ω v rs.1 ∪ s062H rq ω' v rs.2).card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (psm_pr_avoid_pair_le hp hp1 F P F' P').trans ?_
  rw [he, he', sq]
  refine add_le_add le_rfl ?_
  have hterm : ∀ r ∈ F, ∀ r' ∈ F', pr (1 / 2) (fun x => (P r).Cyl x ∧ (P' r').Cyl x) ≤
      (1 - 1 / 2 : ℝ) ^ (s062H rq ω v (ρ r) ∪ s062H rq ω' v (ρ' r')).card := fun r hr r' hr' => by
    refine (psm_pr_cyl_pair_half _ _).trans ?_
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact psm_half_pow_anti (union_subset_union (hρ r hr) (hρ' r' hr'))
  calc ∑ r ∈ F, ∑ r' ∈ F', pr (1 / 2) (fun x => (P r).Cyl x ∧ (P' r').Cyl x)
      ≤ ∑ r ∈ F, ∑ r' ∈ F',
          (1 - 1 / 2 : ℝ) ^ (s062H rq ω v (ρ r) ∪ s062H rq ω' v (ρ' r')).card :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => hterm r hr r' hr'
    _ = ∑ rs ∈ F ×ˢ F', (fun ab : Fin R × Fin R =>
          (1 - 1 / 2 : ℝ) ^ (s062H rq ω v ab.1 ∪ s062H rq ω' v ab.2).card)
            (ρ rs.1, ρ' rs.2) := by rw [Finset.sum_product]
    _ = ∑ ab ∈ (F ×ˢ F').image (fun rs => (ρ rs.1, ρ' rs.2)),
          (1 - 1 / 2 : ℝ) ^ (s062H rq ω v ab.1 ∪ s062H rq ω' v ab.2).card := by
        rw [Finset.sum_image]
        rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
        simp only [Prod.mk.injEq] at h
        simp only [coe_product, Set.mem_prod, mem_coe] at hab hcd
        rw [hinj (mem_coe.2 hab.1) (mem_coe.2 hcd.1) h.1,
          hinj' (mem_coe.2 hab.2) (mem_coe.2 hcd.2) h.2]
    _ ≤ ∑ ab : Fin R × Fin R, (1 - 1 / 2 : ℝ) ^ (s062H rq ω v ab.1 ∪ s062H rq ω' v ab.2).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

/-- **Two configurations** (the far-pair bound): prescribed arrows of both and the exact
per-point bound `out_pair` at every point outside both supports. -/
theorem psm_far_pr_pair_le (D : PatData n m R) (hD : D.Valid) (hph : p = 1 / 2)
    {ω ω' : Fin m → Finset (Fin n)} (hω : ω ∈ s062Cfg n D.s) (hω' : ω' ∈ s062Cfg n D.s)
    {val val' : Fin n × Fin n → Bool}
    (hval : ∀ x, D.Good ω x → ∀ i ∈ D.A ω, x i = val i)
    (hval' : ∀ x, D.Good ω' x → ∀ i ∈ D.A ω', x i = val' i) :
    pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      (1 - p) ^ (D.A ω ∪ D.A ω').card *
        ∏ v ∈ univ \ (s062U ω ∪ s062U ω'),
          (D.e0 ^ 2 + ∑ rs : Fin R × Fin R,
            (1 - p) ^ (s062H D.rq ω v rs.1 ∪ s062H D.rq ω' v rs.2).card) := by
  classical
  subst hph
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set g : Fin n × Fin n → Bool := fun i => if i ∈ D.A ω then val i else val' i with hg
  set V := s062U ω ∪ s062U ω'
  set Vc := univ \ V
  have hVc : ∀ v ∈ Vc, v ∉ V := fun v hv => (mem_sdiff.1 hv).2
  have hmono : pr (1 / 2 : ℝ) (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      pr (1 / 2 : ℝ) (fun x => (∀ i ∈ D.A ω ∪ D.A ω', x i = g i) ∧
        ∀ v ∈ Vc, D.Out ω v x ∧ D.Out ω' v x) := by
    refine pr_mono hp hp1 fun x ⟨hg', hg''⟩ => ⟨fun i hi => ?_, fun v hv =>
      ⟨hD.good_E ω hω x hg' v ?_, hD.good_E ω' hω' x hg'' v ?_⟩⟩
    · by_cases h : i ∈ D.A ω
      · rw [hg]; simp only [h, ↓reduceIte]; exact hval x hg' i h
      · rw [hg]; simp only [h, ↓reduceIte]
        exact hval' x hg'' i ((mem_union.1 hi).resolve_left h)
    · exact fun h => hVc v hv (mem_union_left _ h)
    · exact fun h => hVc v hv (mem_union_right _ h)
  refine hmono.trans ?_
  have hdep1 : ∀ v ∈ Vc, Dep (fun x => D.Out ω v x ∧ D.Out ω' v x) ↑(s062KK V v) :=
    fun v hv => ((hD.out_dep ω hω v fun h => hVc v hv (mem_union_left _ h)).mono
      (Finset.coe_subset.2 (psm_KK_mono subset_union_left v))).and
      ((hD.out_dep ω' hω' v fun h => hVc v hv (mem_union_right _ h)).mono
      (Finset.coe_subset.2 (psm_KK_mono subset_union_right v))) |>.mono
      (Set.union_subset subset_rfl subset_rfl)
  have hdep := DependsOn.forall_finset Vc (fun v x => D.Out ω v x ∧ D.Out ω' v x)
    (fun v => ↑(s062KK V v)) hdep1
  have hAV : D.A ω ∪ D.A ω' ⊆ V ×ˢ V := by
    intro i hi
    rcases mem_union.1 hi with hi | hi
    · have := hD.A_sub ω hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hD.A_sub ω' hi; simp only [mem_product] at this ⊢
      exact ⟨mem_union_right _ this.1, mem_union_right _ this.2⟩
  have hdepA : Dep (fun x : Fin n × Fin n → Bool => ∀ i ∈ D.A ω ∪ D.A ω', x i = g i)
      ↑(D.A ω ∪ D.A ω') := fun x y h => forall₂_congr fun i hi => by rw [h i hi]
  have hprA : pr (1 / 2 : ℝ) (fun x : Fin n × Fin n → Bool => ∀ i ∈ D.A ω ∪ D.A ω', x i = g i) =
      (1 - 1 / 2 : ℝ) ^ (D.A ω ∪ D.A ω').card := by
    rw [pr_allEq, Finset.prod_congr rfl fun i _ => (by cases g i <;> norm_num [af] :
      af (1 / 2 : ℝ) (g i) = 1 - 1 / 2), Finset.prod_const]
  rw [pr_and hdepA hdep, hprA, pr_forall_finset Vc
    (fun v x => D.Out ω v x ∧ D.Out ω' v x) (fun v => ↑(s062KK V v)) hdep1
    (fun v hv w hw h => Finset.disjoint_coe.2 (s062_KK_disj (hVc v hv) (hVc w hw) h))]
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => hD.out_pair ω hω ω' hω' v (fun h => hVc v hv (mem_union_left _ h))
        (fun h => hVc v hv (mem_union_right _ h))) (pow_nonneg (by norm_num) _)
  · exact Set.disjoint_iUnion₂_right.2 fun v hv =>
      Finset.disjoint_coe.2 (s062_KK_disj_A hAV (hVc v hv))

/-- **Presence from the second moment of `W`** (as `s062_present_of_ratio`). -/
theorem psm_present_of_ratio {F : Type*} (RF : F → F → Prop) (hp : 0 < p) (hp1 : p < 1)
    (D : (n : ℕ) → PatData n m R) (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop)
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < ex p (psmW (D n)))
    (G : ℕ → ℝ) (hG : ∀ᶠ n : ℕ in atTop,
      ex p (fun x => psmW (D n) x ^ 2) / ex p (psmW (D n)) ^ 2 ≤ G n)
    (hG1 : Tendsto G atTop (𝓝 1))
    (hEv : Tendsto (fun n => pr p (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop (𝓝 0)) :
    Modal.Present p RF := by
  refine Modal.GenSM.gsm_present_of_ratio RF hp hp1 (fun n => psmW (D n)) Ev ?_ hpos G hG hG1
    hEv
  filter_upwards [hmap] with n hm x hx hE
  obtain ⟨ω, hω, hg⟩ : ∃ ω ∈ s062Cfg n (D n).s, (D n).Good ω x := by
    by_contra hno
    push Not at hno
    exact hx (Finset.sum_eq_zero fun ω hω => by simp [ind, hno ω hω])
  exact hm x ω hω hg hE

section main

variable (D : PatData n m R)

theorem psm_far_pair (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) (hph : p = 1 / 2)
    {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n D.s) (hω' : ω' ∈ s062Cfg n D.s) {α : ℕ} (hα : (D.A ω).card = α)
    (hα' : (D.A ω').card = α) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (he0 : 0 < D.e0)
    (hΛ : (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤
      (1 - p) ^ (2 * α) * D.e0 ^ (2 * (n - 2 * ∑ a, D.s a)) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (D.e0) *
            θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl R n ε (D.e0) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := D.e0 with he0def
  have he1 : e0 ≤ 1 := hD.e0_le
  set t := ∑ a, D.s a with ht
  set a := (s062U ω ∩ s062U ω').card with ha
  obtain ⟨val, hval⟩ := hD.good_A ω hω
  obtain ⟨val', hval'⟩ := hD.good_A ω' hω'
  have h1 := psm_far_pr_pair_le D hD hph hω hω' hval hval'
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
theorem psm_ratio_le (hD : D.Valid) (hp : 0 < p) (hp1 : p < 1) (hph : p = 1 / 2)
    {α : ℕ} (hα : ∀ ω ∈ s062Cfg n D.s, (D.A ω).card = α) {ι : ℝ} (hι : 0 < ι)
    (hπ : ∀ ω ∈ s062Cfg n D.s, (1 - p) ^ α * ι * D.e0 ^ (n - ∑ a, D.s a) ≤
      pr p (D.Good ω))
    (he0 : 0 < D.e0) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - p) ^ D.s (D.rq r).1 ≤ ε) (hθ : 0 ≤ θ) (hθ' : 1 ≤ θ')
    (far : (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop) [DecidableRel far]
    (hΛ : ∀ ω ∈ s062Cfg n D.s, ∀ ω' ∈ s062Cfg n D.s, far ω ω' →
      (1 - p)⁻¹ ^ (D.A ω ∩ D.A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hclose : ∀ ω ∈ s062Cfg n D.s, ∑ ω' ∈ (s062Cfg n D.s).filter (fun ω' => ¬ far ω ω'),
      pr p (fun x => D.Good ω x ∧ D.Good ω' x) ≤ pr p (D.Good ω) * Cl)
    (htn : 2 * ∑ a, D.s a ≤ n) (ht2 : ((∑ a, D.s a : ℕ) : ℝ) ^ 2 < n) :
    ex p (fun x => psmW D x ^ 2) / ex p (psmW D) ^ 2 ≤
      ι⁻¹ ^ 2 * (D.e0)⁻¹ ^ (2 * ∑ a, D.s a) /
          (1 - ((∑ a, D.s a : ℕ) : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - p)⁻¹ ^ x₀) (D.e0) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * θ) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^ (∑ a, D.s a) +
          s062Dl R n ε (D.e0) / θ' ^ (x₀ + 1) *
            (((n : ℝ) + (∑ a, D.s a : ℕ) * (θ * θ')) / ((n - ∑ a, D.s a : ℕ) : ℝ)) ^
              (∑ a, D.s a)) +
      Cl / psmElow p D α ι := by
  classical
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  set e0 := D.e0 with he0def
  have he1 : e0 ≤ 1 := hD.e0_le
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
  have hEW : N * π ≤ ex p (psmW D) := by
    rw [psm_ex_W]
    calc N * π = ∑ ω ∈ s062Cfg n D.s, π := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω => hπ ω hω
  have hEW0 : 0 < ex p (psmW D) := lt_of_lt_of_le (mul_pos hN0 hπ0) hEW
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
          exact psm_far_pair D hD hp hp1 hph hω hω'c (hα ω hω) (hα ω' hω'c) x₀ hε0 hε hθ hθ' he0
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
  have hmain : ex p (fun x => psmW D x ^ 2) ≤ N * FarB + ex p (psmW D) * Cl := by
    rw [psm_ex_W_sq, psm_ex_W, Finset.sum_mul]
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
  have hFar : N * FarB / ex p (psmW D) ^ 2 ≤
      ι⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 / θ' ^ (x₀ + 1) * Q2) := by
    have hX : 0 ≤ N * FarB := by
      have := s062P_nonneg (n := n) D.s hθ
      have := s062P_nonneg (n := n) D.s hθθ
      positivity
    calc N * FarB / ex p (psmW D) ^ 2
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
  have hcl : ex p (psmW D) * Cl / ex p (psmW D) ^ 2 ≤ Cl / psmElow p D α ι := by
    rw [show ex p (psmW D) * Cl / ex p (psmW D) ^ 2 = Cl / ex p (psmW D) by field_simp]
    refine div_le_div_of_nonneg_left hCl (by unfold psmElow; positivity) ?_
    unfold psmElow; exact hEW
  calc ex p (fun x => psmW D x ^ 2) / ex p (psmW D) ^ 2
      ≤ (N * FarB + ex p (psmW D) * Cl) / ex p (psmW D) ^ 2 :=
        div_le_div_of_nonneg_right hmain (by positivity)
    _ = N * FarB / ex p (psmW D) ^ 2 + ex p (psmW D) * Cl / ex p (psmW D) ^ 2 := by
        rw [add_div]
    _ ≤ _ := add_le_add hFar hcl

end main

variable {m R : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The second-moment ratio tends to `1`**, at `p = 1/2` (the hypotheses of the module
docstring). -/
theorem psm_ratio_half (D : (n : ℕ) → PatData n m R) (α : ℕ → ℕ) (ι : ℕ → ℝ) (Cl : ℕ → ℝ)
    (far : (n : ℕ) → (Fin m → Finset (Fin n)) → (Fin m → Finset (Fin n)) → Prop)
    [∀ n, DecidableRel (far n)] {K : ℝ} (hK : 0 < K)
    (hval : ∀ᶠ n in atTop, (D n).Valid)
    (he0 : ∀ᶠ n in atTop, 1 - R * (K * s059L n / n) ≤ (D n).e0)
    (hα : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ((D n).A ω).card = α n)
    (hι0 : ∀ᶠ n in atTop, 0 < ι n) (hι : Tendsto ι atTop (𝓝 1))
    (hπ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, (1 - 1 / 2 : ℝ) ^ α n * ι n *
      (D n).e0 ^ (n - ∑ a, (D n).s a) ≤ pr (1 / 2) ((D n).Good ω))
    (ht : ∀ᶠ n in atTop, ((∑ a, (D n).s a : ℕ) : ℝ) ≤ K * s059L n)
    (hε : ∀ᶠ n in atTop, ∀ r, (1 - 1 / 2 : ℝ) ^ (D n).s ((D n).rq r).1 ≤ K * s059L n / n)
    (hΛ : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (2 : ℝ) ^ ((D n).A ω ∩ (D n).A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card)
    (hCl0 : ∀ᶠ n in atTop, 0 ≤ Cl n)
    (hclose : ∀ᶠ n in atTop, ∀ ω ∈ s062Cfg n (D n).s,
      ∑ ω' ∈ (s062Cfg n (D n).s).filter (fun ω' => ¬ far n ω ω'),
        pr (1 / 2) (fun x => (D n).Good ω x ∧ (D n).Good ω' x) ≤ pr (1 / 2) ((D n).Good ω) * Cl n)
    (hE : ∀ᶠ n in atTop, 0 < psmElow (1 / 2) (D n) (α n) (ι n))
    (hClE : Tendsto (fun n => Cl n / psmElow (1 / 2) (D n) (α n) (ι n)) atTop (𝓝 0)) :
    ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 1) ∧ (∀ᶠ n in atTop, 0 < ex (1 / 2) (psmW (D n))) ∧
      ∀ᶠ n in atTop,
        ex (1 / 2) (fun x => psmW (D n) x ^ 2) / ex (1 / 2) (psmW (D n)) ^ 2 ≤ G n := by
  set Elow := fun n => psmElow (1 / 2) (D n) (α n) (ι n) with hElow
  set G := fun n : ℕ => s079G R K (s059L n) (ι n) + Cl n / Elow n with hGdef
  -- `G → 1`
  have hG1 : Tendsto G atTop (𝓝 1) := by
    have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * R * K ^ 2)
    have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
    have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * R ^ 2 * K ^ 2)
    have t4 := s062_tendsto_L_pow 2 (b := 1 / 32) (by norm_num) (8 * K ^ 2)
    have t5 := (tendsto_exp_quad (4 * R ^ 2 * K) 1 (C := Real.log 2 / 160)
      (by positivity)).comp s059_tendsto_L
    have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (hι.inv₀ one_ne_zero).pow 2
    have hA : Tendsto (fun n : ℕ => (ι n)⁻¹ ^ 2 *
        Real.exp (4 * R * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) /
        (1 - K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 2 * s059L n)))) *
          Real.exp (8 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 32 * s059L n)))) +
        Real.exp (4 * R ^ 2 * K * s059L n + 1 - Real.log 2 / 160 * s059L n ^ 2))) atTop
        (𝓝 1) := by
      have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
        (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
          (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
      simpa using this
    have := hA.add hClE
    have h10 : (1 : ℝ) + 0 = 1 := by norm_num
    rw [h10] at this
    exact this.congr fun n => rfl
  refine ⟨G, hG1, ?_, ?_⟩
  · -- `E W > 0`
    filter_upwards [hE, hπ] with n hpos hπn
    calc 0 < Elow n := hpos
      _ ≤ ex (1 / 2) (psmW (D n)) := by
          rw [psm_ex_W]
          simp only [Elow, psmElow]
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun ω hω => hπn ω hω
  · -- the ratio is at most `G`
    have e1 := s062_ev_small 1 (b := 1) one_pos (4 * R * K) (c := 1 / 2) (by norm_num)
    have e2 := s062_ev_small 2 (b := 1) one_pos (K ^ 2) (c := 1 / 2) (by norm_num)
    have e3 := s062_ev_small 1 (b := 1) one_pos (2 * K) (c := 1 / 2) (by norm_num)
    have e4 := s062_ev_small 2 (b := 3 / 160) (by norm_num) (8 * K ^ 2) (c := 1) one_pos
    have e7 := s059_tendsto_L.eventually_ge_atTop 1
    filter_upwards [hval, hα, hι0, hπ, ht, hε, hΛ, hCl0, hclose, hE, e1, e2, e3, e4, e7,
      eventually_ge_atTop 1, he0] with n hv hαn hι0n hπn htn hεn hΛn hCl0n hclosen hEn h1 h2 h3 h4
      h7 hn he0n
    set L := s059L n with hL
    set t := ∑ a, (D n).s a with htdef
    set e0 := (D n).e0 with he0def
    have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 ≤ L := by linarith
    have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
    simp only [one_mul, pow_one] at h1 h2 h3
    -- sizes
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
    have he0ge : 1 - R * ε ≤ e0 := he0n
    have he0h : 1 / 2 ≤ e0 := by linarith
    have he0 : 0 < e0 := by linarith
    have he01 : e0 ≤ 1 := hv.e0_le
    -- the ratio bound
    have hθ : 0 ≤ s079θ n := by unfold s079θ; positivity
    have hθ' : 1 ≤ s079θ' n := by
      unfold s079θ'; exact Real.one_le_rpow (by norm_num) (by positivity)
    have hΛ' : ∀ ω ∈ s062Cfg n (D n).s, ∀ ω' ∈ s062Cfg n (D n).s, far n ω ω' →
        (1 - 1 / 2 : ℝ)⁻¹ ^ ((D n).A ω ∩ (D n).A ω').card ≤ s079θ n ^ (s062U ω ∩ s062U ω').card :=
      fun ω hω ω' hω' hi => by rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hΛn ω hω ω' hω' hi
    have hr := psm_ratio_le (D n) hv (by norm_num) (by norm_num) rfl hαn hι0n hπn he0 (s062x0 n)
      hε0 hεn hθ hθ' (far n) hΛ' hCl0n hclosen h2t ht2
    refine hr.trans ?_
    simp only [G, s079G]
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
    have hθ2 : s079θ n + 1 ≤ 4 * (2 : ℝ) ^ (31 / 32 * L) := s079_θ_le hL0
    have hQ1 : (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 32 * L)))) := by
      refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * s079θ n + t) / n = 2 * t ^ 2 * (s079θ n + 1) * (n : ℝ)⁻¹ := by
        field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      calc 2 * (t : ℝ) ^ 2 * (s079θ n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ (31 / 32 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (31 / 32 * L) * (2 : ℝ) ^ (-L))) := by ring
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
    have hQ2 : (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤ Real.exp 1 := by
      refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
      have e : 2 * (t : ℝ) * (t * (s079θ n * s079θ' n) + t) / n =
          2 * t ^ 2 * (s079θ n * s079θ' n + 1) * (n : ℝ)⁻¹ := by field_simp
      rw [e, hinv]
      have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
      have hθθ : s079θ n * s079θ' n + 1 ≤ 4 * (2 : ℝ) ^ (157 / 160 * L) := s079_θθ_le hL0
      calc 2 * (t : ℝ) ^ 2 * (s079θ n * s079θ' n + 1) * (2 : ℝ) ^ (-L)
          ≤ 2 * (K ^ 2 * L ^ 2) * (4 * (2 : ℝ) ^ (157 / 160 * L)) * (2 : ℝ) ^ (-L) := by
            gcongr
        _ = 8 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (157 / 160 * L) * (2 : ℝ) ^ (-L))) := by ring
        _ = 8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 160 * L))) := by
            rw [← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ 1 := h4
    have hθ'x : Real.exp (Real.log 2 / 160 * L ^ 2) ≤ s079θ' n ^ (s062x0 n + 1) := by
      unfold s079θ'
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
        unfold s062x0; push_cast
        have := Nat.lt_floor_add_one (L / 2); linarith
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : L / 80 * (L / 2) ≤ L / 80 * ((s062x0 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have := mul_le_mul_of_nonneg_left this hl2.le
      push_cast at this ⊢
      nlinarith
    have hp6 : s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
        (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
        Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 160 * L ^ 2) := by
      have hpos : 0 < s079θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
      have hQ2' : 0 ≤ (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        positivity
      calc s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t
          ≤ Real.exp (4 * R ^ 2 * K * L) / Real.exp (Real.log 2 / 160 * L ^ 2) * Real.exp 1 := by
            gcongr
        _ = _ := by
            rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
    -- assemble
    have hι' := hι0n
    have hElow0 : 0 ≤ Elow n := by
      simp only [Elow, psmElow]; positivity
    have hT1 : (ι n)⁻¹ ^ 2 * e0⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
        (s062Dl R n (ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) e0 *
            (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t +
          s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
            (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t) ≤
        (ι n)⁻¹ ^ 2 * Real.exp (4 * R * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
          (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
        (Real.exp (4 * R ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
            Real.exp (8 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 32 * L)))) +
          Real.exp (4 * R ^ 2 * K * L + 1 - Real.log 2 / 160 * L ^ 2)) := by
      have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * (1 - 1 / 2 : ℝ)⁻¹ ^ s062x0 n) (e := e0)
        (by positivity)
      have hQ10 : 0 ≤ (((n : ℝ) + t * s079θ n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
      have hp60 : 0 ≤ s062Dl R n ε e0 / s079θ' n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s079θ n * s079θ' n)) / ((n - t : ℕ) : ℝ)) ^ t := by
        have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
        have : 0 < s079θ' n ^ (s062x0 n + 1) := pow_pos (by linarith) _
        positivity
      gcongr
    have e_cl : Cl n / psmElow (1 / 2) (D n) (α n) (ι n) = Cl n / Elow n := rfl
    rw [e_cl]
    linarith



/-- **`P(W = 0) → 0`** under the hypotheses of `psm_ratio_half`. -/
theorem psm_W0_tendsto {D : (n : ℕ) → PatData n m R} {G : ℕ → ℝ} (hG1 : Tendsto G atTop (𝓝 1))
    (hpos : ∀ᶠ n in atTop, 0 < ex (1 / 2) (psmW (D n)))
    (hG : ∀ᶠ n in atTop,
      ex (1 / 2) (fun x => psmW (D n) x ^ 2) / ex (1 / 2) (psmW (D n)) ^ 2 ≤ G n) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => psmW (D n) x = 0)) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun n => G n - 1) atTop (𝓝 0) := by simpa using hG1.sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [hpos, hG] with n hp hg
  have := pr_eq_zero_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (psmW (D n)) hp
  linarith

/-- **Presence at `p = 1/2`** under the hypotheses of `psm_ratio_half`, when a good
configuration gives a partition on an event `Ev` with `Pr(¬Ev) → 0`. -/
theorem psm_present_half {F : Type*} (RF : F → F → Prop) {D : (n : ℕ) → PatData n m R}
    (Ev : (n : ℕ) → (Fin n × Fin n → Bool) → Prop) {G : ℕ → ℝ} (hG1 : Tendsto G atTop (𝓝 1))
    (hpos : ∀ᶠ n in atTop, 0 < ex (1 / 2) (psmW (D n)))
    (hG : ∀ᶠ n in atTop,
      ex (1 / 2) (fun x => psmW (D n) x ^ 2) / ex (1 / 2) (psmW (D n)) ^ 2 ≤ G n)
    (hmap : ∀ᶠ n in atTop, ∀ x, ∀ ω ∈ s062Cfg n (D n).s, (D n).Good ω x → Ev n x →
      Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF)
    (hEv : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ Ev n x)) atTop
      (𝓝 0)) :
    Modal.Present (1 / 2) RF :=
  psm_present_of_ratio RF (by norm_num) (by norm_num) D Ev hmap hpos G hG hG1 hEv

end Modal.PatSM
